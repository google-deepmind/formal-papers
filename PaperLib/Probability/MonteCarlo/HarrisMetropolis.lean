module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Ergodic.MarkovErgodic
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.Tail.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Harris Recurrence, Ergodicity, and Mixing of 1D Random-Walk Metropolis–Hastings Chains

Reusable Layer 3 theory covering Harris recurrence from pointwise total-variation ergodicity,
Bradley's (2007, Theorem 21.5) $\alpha$-mixing bridge for stationary Markov chains, and
minorization, strong aperiodicity, $L^2(\pi)$ spectral ergodicity, total-variation ergodicity,
Harris recurrence, and $\alpha$-mixing for 1D Random-Walk Metropolis–Hastings chains with connected
support $\{f > 0\}$ and locally positive symmetric proposal density $h$.
-/

public section

noncomputable section

open MeasureTheory Filter Set TauCeti.Probability
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Harris Recurrence from Pointwise Total-Variation Ergodicity -/

namespace Kernel

section HarrisRecurrence

variable {E : Type*} [MeasurableSpace E]

/-- **Harris recurrence on $S \subseteq E$**: from every $x \in S$, every measurable set $A$ with
$\pi(A) > 0$ is visited infinitely often almost surely under `markovChainLaw (Measure.dirac x) κ`.
-/
@[expose] def IsHarrisRecurrentOn (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < π A →
    markovChainLaw (Measure.dirac x) κ {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = 1

/-- Definitional expansion of `ProbabilityTheory.Kernel.IsHarrisRecurrentOn`. -/
theorem isHarrisRecurrentOn_def (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) (S : Set E) :
    κ.IsHarrisRecurrentOn π S =
      (∀ x ∈ S, ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < π A →
        markovChainLaw (Measure.dirac x) κ {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = 1) := rfl

/-- Characterization of `ProbabilityTheory.Kernel.IsHarrisRecurrentOn`. -/
@[simp, grind =]
theorem isHarrisRecurrentOn_iff {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} {S : Set E} :
    κ.IsHarrisRecurrentOn π S ↔
      ∀ x ∈ S, ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < π A →
        markovChainLaw (Measure.dirac x) κ {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = 1 := Iff.rfl

/-- Harris recurrence is antitone in the state set $S$. -/
theorem IsHarrisRecurrentOn.mono_set {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    {S S' : Set E} (h : κ.IsHarrisRecurrentOn π S) (hS' : S' ⊆ S) :
    κ.IsHarrisRecurrentOn π S' := fun x hx _ hA hπA ↦ h x (hS' hx) hA hπA

private lemma measurableSet_frequently_mem {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} := by
  rw [show {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = ⋂ m, ⋃ n ≥ m, (fun ω : ℕ → E ↦ ω n) ⁻¹' A by
    ext ω; simp [Filter.frequently_atTop]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)

omit [MeasurableSpace E] in
private lemma preimage_shift_frequently_mem (A : Set E) :
    shift E ⁻¹' {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} := by
  ext ω; simp only [mem_preimage, mem_ofPred_eq, Filter.frequently_atTop, shift_apply]
  refine ⟨fun h m ↦ let ⟨n, hn, hm⟩ := h m; ⟨n + 1, by omega, hm⟩, fun h m ↦ ?_⟩
  obtain ⟨n, hn, hm⟩ := h (m + 1)
  exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

private lemma integral_pow_pathEventProb_eq (κ : Kernel E E) [IsMarkovKernel κ]
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hinv : shift E ⁻¹' S = S) (n : ℕ) (x : E) :
    ∫ y, κ.pathEventProb S y ∂((κ ^ n) x) = κ.pathEventProb S x := by
  rw [κ.integral_pathEventProb ((κ ^ n) x) hS]
  have hshift := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ n
  rw [Measure.dirac_bind (Kernel.measurable _)] at hshift
  rw [← hshift, measureReal_def, Measure.map_apply (measurable_shift_iterate n) hS,
    Function.IsFixedPt.preimage_iterate hinv n, ← measureReal_def, pathEventProb_apply]

/-- **Harris recurrence from pointwise total-variation ergodicity**: if $\kappa$ is invariant for
$\pi$, $\pi(S^c) = 0$, and $\mathrm{tvDist}(\kappa^n(x, \cdot), \pi) \to 0$ for every $x \in S$,
then $\kappa$ is Harris recurrent on $S$ with respect to $\pi$. -/
theorem isHarrisRecurrentOn_of_tendsto_tvDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) {S : Set E}
    (hS_ae : ∀ᵐ x ∂π, x ∈ S)
    (htv : ∀ x ∈ S, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) :
    κ.IsHarrisRecurrentOn π S := by
  have herg : Ergodic (shift E) (markovChainLaw π κ) := by
    rw [hinv.ergodic_shift_markovChainLaw_iff_isAEHarmonic]
    intro h ⟨C, hC⟩ hh
    have hBnd : ∀ x, |h x| ≤ max C 0 := fun x ↦ (hC x).trans (le_max_left C 0)
    have hpow : ∀ n : ℕ, ∀ᵐ x ∂π, ∫ y, h y ∂((κ ^ n) x) = h x := fun n ↦ by
      induction n with
      | zero =>
        exact ae_of_all _ fun x ↦ by
          rw [pow_zero, Kernel.one_def, Kernel.id_apply,
            integral_dirac' _ x hh.measurable.stronglyMeasurable]
      | succ n ih =>
        have hstep : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := by rw [Kernel.pow_add κ n 1, pow_one]
        filter_upwards [hh.ae_integral_eq,
          Measure.ae_ae_of_ae_comp (by rw [hinv.def]; exact ih)] with x hx hxy
        rw [hstep, Kernel.integral_comp (Integrable.of_bound hh.measurable.aestronglyMeasurable
          (max C 0) (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hBnd z))),
          integral_congr_ae hxy, hx]
    refine ⟨∫ y, h y ∂π, ?_⟩
    filter_upwards [hS_ae, ae_all_iff.mpr hpow] with x hxS hxn
    have hlim : Tendsto (fun n : ℕ ↦ ∫ y, h y ∂((κ ^ n) x)) atTop (𝓝 (∫ y, h y ∂π)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n ↦ max C 0 * tvDist ((κ ^ n) x) π)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using (htv x hxS).const_mul (max C 0))
      rw [Real.norm_eq_abs]; exact abs_integral_sub_integral_le_mul_tvDist hh.measurable hBnd
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hxn n).symm) hlim
  intro x hxS A hA hπA
  let E_io : Set (ℕ → E) := {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A}
  have hE_meas : MeasurableSet E_io := measurableSet_frequently_mem hA
  have hE_shift : shift E ⁻¹' E_io = E_io := preimage_shift_frequently_mem A
  have hpt_eq : κ.pathEventProb E_io x = (markovChainLaw π κ).real E_io := by
    rw [← κ.integral_pathEventProb π hE_meas]
    have hlim : Tendsto (fun n : ℕ ↦ ∫ y, κ.pathEventProb E_io y ∂((κ ^ n) x)) atTop
        (𝓝 (∫ y, κ.pathEventProb E_io y ∂π)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n ↦ 1 * tvDist ((κ ^ n) x) π)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using (htv x hxS).const_mul (1 : ℝ))
      rw [Real.norm_eq_abs]
      exact abs_integral_sub_integral_le_mul_tvDist (α := (κ ^ n) x) (β := π)
        (κ.measurable_pathEventProb hE_meas) (C := 1) fun y ↦ by
          rw [abs_of_nonneg (κ.pathEventProb_nonneg E_io y)]; exact κ.pathEventProb_le_one E_io y
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦
      (integral_pow_pathEventProb_eq κ hE_meas hE_shift n x).symm) hlim
  have hpos_io : 0 < markovChainLaw π κ E_io := by
    let tailU : ℕ → Set (ℕ → E) := fun m ↦ ⋃ n ≥ m, (fun ω : ℕ → E ↦ ω n) ⁻¹' A
    have hE_eq : E_io = ⋂ m : ℕ, tailU m := by ext ω; simp [E_io, tailU, Filter.frequently_atTop]
    have hU_meas : ∀ m, MeasurableSet (tailU m) := fun _ ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)
    have hU_anti : Antitone tailU := fun m₁ m₂ hm ω hω ↦ by
      simp only [tailU, mem_iUnion, mem_preimage] at hω ⊢
      obtain ⟨n, hn, hmem⟩ := hω; exact ⟨n, hm.trans hn, hmem⟩
    have htend := tendsto_measure_iInter_atTop (μ := markovChainLaw π κ)
      (fun m ↦ (hU_meas m).nullMeasurableSet) hU_anti ⟨0, measure_ne_top _ _⟩
    rw [← hE_eq] at htend; refine hπA.trans_le (ge_of_tendsto' htend fun m ↦ ?_)
    calc π A = ((κ ^ m : Kernel E E) ∘ₘ π) A := by rw [hinv.pow_comp m]
      _ = markovChainLaw π κ ((fun ω : ℕ → E ↦ ω m) ⁻¹' A) := by
        rw [← Measure.map_apply (measurable_pi_apply m) hA, Measure.markovChainLaw_map_eval]
      _ ≤ markovChainLaw π κ (tailU m) :=
        measure_mono (subset_iUnion_of_subset m (subset_iUnion_of_subset le_rfl Subset.rfl))
  have hP_one : markovChainLaw π κ E_io = 1 := by
    rcases herg.ae_empty_or_univ hE_meas.nullMeasurableSet (by rw [hE_shift]) with hemp | huniv
    · exact absurd ((measure_congr hemp).trans measure_empty) hpos_io.ne'
    · exact (measure_congr huniv).trans measure_univ
  exact (ENNReal.toReal_eq_one_iff _).mp (by
    rw [← measureReal_def, ← pathEventProb_apply, hpt_eq, measureReal_def, hP_one,
      ENNReal.toReal_one])

end HarrisRecurrence

end Kernel

/-! ### 2. Bradley (2007) Theorem 21.5 Bridge: TV Ergodicity $\implies$ Rosenblatt $\alpha$-Mixing
-/

section BradleyAlphaMixing

variable {E : Type*} [MeasurableSpace E]

/-- Measurability of $x \mapsto \mathrm{etvDist}(\kappa(x), \pi)$ under
`CountableOrCountablyGenerated E E`. -/
theorem measurable_etvDist_kernel [MeasurableSpace.CountableOrCountablyGenerated E E]
    (κ : Kernel E E) [IsFiniteKernel κ] (π : Measure E) [IsFiniteMeasure π] :
    Measurable fun x : E ↦ etvDist (κ x) π := by
  let η : Kernel E E := Kernel.const E π
  rw [show (fun x : E ↦ etvDist (κ x) π) = fun x ↦
      (∫⁻ y, ‖1 - (Kernel.rnDeriv κ η x y).toReal‖ₑ ∂π) + Kernel.singularPart κ η x univ by
    ext x; rw [etvDist_eq_lintegral_eNorm_rnDeriv_add_singularPart]; congr 1
    · refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
      simp only [η, Kernel.const_apply] at hy; rw [hy]
    · rw [Kernel.singularPart_eq_singularPart_measure]; rfl]
  exact (((measurable_const.sub
    (Kernel.measurable_rnDeriv κ η).ennreal_toReal).eNorm).lintegral_prod_right').add
    ((Kernel.singularPart κ η).measurable_coe MeasurableSet.univ)

/-- Measurability of $x \mapsto \mathrm{tvDist}(\kappa(x), \pi)$ under
`CountableOrCountablyGenerated E E`. -/
theorem measurable_tvDist_kernel [MeasurableSpace.CountableOrCountablyGenerated E E]
    (κ : Kernel E E) [IsFiniteKernel κ] (π : Measure E) [IsFiniteMeasure π] :
    Measurable fun x : E ↦ tvDist (κ x) π := (measurable_etvDist_kernel κ π).ennreal_toReal

/-- **Uniform Markov $\alpha$-mixing covariance bound**:
for any stationary Markov chain `P = markovChainLaw π κ` on a `CountableOrCountablyGenerated`
state space, any `A ∈ Filtration.piLE k`, and any `B ∈ tailFamily eval (k + r)`,
$|P_{\mathbb{R}}(A \cap B) - P_{\mathbb{R}}(A)\,P_{\mathbb{R}}(B)| \le
\int \mathrm{tvDist}(\kappa^r(x, \cdot), \pi)\,\pi(\mathrm{d}x)$. -/
theorem abs_markovChainLaw_inter_sub_mul_le_integral_tvDist
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (k r : ℕ) {A B : Set (ℕ → E)}
    (hA : MeasurableSet[Filtration.piLE k] A)
    (hB : MeasurableSet[tailFamily (fun (i : ℕ) (ω : ℕ → E) ↦ ω i) (k + r)] B) :
    |(markovChainLaw π κ).real (A ∩ B) -
      (markovChainLaw π κ).real A * (markovChainLaw π κ).real B| ≤
        ∫ x, tvDist ((κ ^ r) x) π ∂π := by
  set P := markovChainLaw π κ
  have hA_amb : MeasurableSet A := Filtration.le _ k _ hA
  obtain ⟨B', hB', rfl⟩ :
      MeasurableSet[MeasurableSpace.comap ((shift E)^[k + r]) inferInstance] B :=
    (show tailFamily (fun (i : ℕ) (ω : ℕ → E) ↦ ω i) (k + r) =
      MeasurableSpace.comap ((shift E)^[k + r]) inferInstance by
      rw [tailFamily_eq_comap_shift]; congr 1; funext ω n
      rw [shift_iterate_apply, Nat.add_comm]) ▸ hB
  let g : E → ℝ := κ.pathEventProb B'
  let B_r : Set (ℕ → E) := (shift E)^[r] ⁻¹' B'
  have hBr_meas : MeasurableSet B_r := hB'.preimage (measurable_shift_iterate r)
  let h : E → ℝ := κ.pathEventProb B_r
  have hshift_comp : (shift E)^[k + r] ⁻¹' B' = (shift E)^[k] ⁻¹' B_r := by
    ext ω; simp only [mem_preimage, B_r]
    rw [← Function.comp_apply (f := (shift E)^[r]), ← Function.iterate_add, Nat.add_comm]
  have hh_eq : ∀ x : E, h x = ∫ y, g y ∂((κ ^ r) x) := fun x ↦ by
    rw [κ.integral_pathEventProb ((κ ^ r) x) hB']
    have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ r
    rw [Measure.dirac_bind (Kernel.measurable _)] at hmap
    rw [← hmap, measureReal_def, Measure.map_apply (measurable_shift_iterate r) hB',
      ← measureReal_def]; exact Kernel.pathEventProb_apply κ B_r x
  have hPB : P.real ((shift E)^[k + r] ⁻¹' B') = ∫ y, g y ∂π := by
    rw [κ.integral_pathEventProb π hB', measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_shift_iterate (k + r)) hB',
      (hinv.measurePreserving_shift_markovChainLaw.iterate (k + r)).map_eq]
  have hPAB : P.real (A ∩ (shift E)^[k + r] ⁻¹' B') = ∫ ω in A, h (ω k) ∂P := by
    rw [hshift_comp]
    have h1 : P.real (A ∩ (shift E)^[k] ⁻¹' B_r) =
        ∫ ω in A, ((shift E)^[k] ⁻¹' B_r).indicator (1 : (ℕ → E) → ℝ) ω ∂P := by
      rw [← integral_indicator_one (hA_amb.inter (hBr_meas.preimage (measurable_shift_iterate k))),
        ← integral_indicator hA_amb]; congr 1; ext ω
      by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ (shift E)^[k] ⁻¹' B_r <;> simp [h1, h2]
    have hce_int : ∫ ω in A, P[((shift E)^[k] ⁻¹' B_r).indicator (1 : (ℕ → E) → ℝ) |
        Filtration.piLE k] ω ∂P =
        ∫ ω in A, ((shift E)^[k] ⁻¹' B_r).indicator (1 : (ℕ → E) → ℝ) ω ∂P :=
      setIntegral_condExp (Filtration.le _ k)
        ((integrable_const (1 : ℝ)).indicator (hBr_meas.preimage (measurable_shift_iterate k))) hA
    rw [h1, ← hce_int]
    exact setIntegral_congr_ae hA_amb ((Measure.condExp_indicator_shift_iterate_markovChainLaw
      π κ k hBr_meas).mono fun ω hω _ ↦ by simpa only [P, h, Kernel.pathEventProb_apply] using hω)
  have hh_int : Integrable (fun ω : ℕ → E ↦ h (ω k)) P :=
    Integrable.of_bound ((κ.measurable_pathEventProb hBr_meas).comp
      (measurable_pi_apply k)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (κ.pathEventProb_nonneg B_r (ω k))]
        exact κ.pathEventProb_le_one B_r (ω k))
  have hdiff_int : Integrable (fun x : E ↦ |h x - ∫ y, g y ∂π|) π :=
    ((κ.integrable_pathEventProb π hBr_meas).sub (integrable_const _)).abs
  have htv_int : Integrable (fun x : E ↦ tvDist ((κ ^ r) x) π) π :=
    Integrable.of_bound (measurable_tvDist_kernel (κ ^ r) π).aestronglyMeasurable 2
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg tvDist_nonneg]
        exact tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num))
  have hmap_k : P.map (fun ω : ℕ → E ↦ ω k) = π := by
    rw [Measure.markovChainLaw_map_eval, hinv.pow_comp k]
  rw [hPAB, hPB, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub hh_int.integrableOn integrableOn_const]
  calc |∫ ω in A, (h (ω k) - ∫ y, g y ∂π) ∂P|
    _ ≤ ∫ ω in A, |h (ω k) - ∫ y, g y ∂π| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |h (ω k) - ∫ y, g y ∂π| ∂P :=
      setIntegral_le_integral (hh_int.sub (integrable_const _)).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)
    _ = ∫ x, |h x - ∫ y, g y ∂π| ∂π := by
      have him := integral_map (μ := P) (f := fun x : E ↦ |h x - ∫ y, g y ∂π|)
        (measurable_pi_apply k).aemeasurable (hmap_k.symm ▸ hdiff_int.aestronglyMeasurable)
      rw [hmap_k] at him; exact him.symm
    _ ≤ ∫ x, tvDist ((κ ^ r) x) π ∂π := integral_mono hdiff_int htv_int fun x ↦ by
      rw [hh_eq x]
      simpa only [one_mul] using abs_integral_sub_integral_le_mul_tvDist (α := (κ ^ r) x) (β := π)
        (κ.measurable_pathEventProb hB') (C := 1) fun y ↦ by
        rw [abs_of_nonneg (κ.pathEventProb_nonneg B' y)]; exact κ.pathEventProb_le_one B' y

/-- **Dominated convergence of expected total-variation distance**: $\pi$-a.e. pointwise TV
ergodicity implies $\int \mathrm{tvDist}(\kappa^r(x, \cdot), \pi)\,\pi(\mathrm{d}x) \to 0$. -/
theorem tendsto_integral_tvDist_pow_zero [MeasurableSpace.CountableOrCountablyGenerated E E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (htv : ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ ↦ ∫ x, tvDist ((κ ^ r) x) π ∂π) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (fun _ : E ↦ (2 : ℝ))
    (fun r ↦ (measurable_tvDist_kernel (κ ^ r) π).aestronglyMeasurable) (integrable_const (2 : ℝ))
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg tvDist_nonneg]
      exact tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num)) htv

/-- **Bradley's total-variation $\alpha$-mixing bridge**: any stationary Markov chain
`markovChainLaw π κ` on a `CountableOrCountablyGenerated` state space with $\pi$-a.e. pointwise TV
ergodicity is uniformly Rosenblatt $\alpha$-mixing across `Filtration.piLE k` and
`tailFamily eval (k + r)`. -/
theorem bradley_alpha_mixing_of_ae_tendsto_tvDist
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π)
    (htv : ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ (k : ℕ) {A B : Set (ℕ → E)},
      MeasurableSet[Filtration.piLE k] A →
      MeasurableSet[tailFamily (fun (i : ℕ) (ω : ℕ → E) ↦ ω i) (k + r)] B →
      |(markovChainLaw π κ).real (A ∩ B) -
        (markovChainLaw π κ).real A * (markovChainLaw π κ).real B| ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_integral_tvDist_pow_zero htv) ε hε
  refine eventually_atTop.mpr ⟨R, fun r hr k A B hA hB ↦ ?_⟩
  have hRr := hR r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ tvDist_nonneg)] at hRr
  exact (abs_markovChainLaw_inter_sub_mul_le_integral_tvDist hinv k r hA hB).trans hRr.le

end BradleyAlphaMixing

/-! ### 3. One-Dimensional Random-Walk Metropolis–Hastings Kernel and Recursion -/

section RWMHDefinitions

/-- Translation-invariant random-walk proposal transition density $q_h(x, y) = h(y - x)$. -/
@[expose] def rwmhProposalDensity (h : ℝ → ℝ) (x y : ℝ) : ℝ := h (y - x)

/-- Definitional unfolding of `ProbabilityTheory.rwmhProposalDensity`. -/
theorem rwmhProposalDensity_def (h : ℝ → ℝ) (x y : ℝ) :
    rwmhProposalDensity h x y = h (y - x) := rfl

/-- Joint measurability of `ProbabilityTheory.rwmhProposalDensity` for measurable $h$. -/
theorem measurable_uncurry_rwmhProposalDensity {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (Function.uncurry (rwmhProposalDensity h)) :=
  hh.comp (measurable_snd.sub measurable_fst)

/-- Symmetry of `ProbabilityTheory.rwmhProposalDensity` when $h(-z) = h(z)$. -/
theorem rwmhProposalDensity_symm {h : ℝ → ℝ} (hsymm : ∀ z, h (-z) = h z) (x y : ℝ) :
    rwmhProposalDensity h x y = rwmhProposalDensity h y x := by
  simp only [rwmhProposalDensity, show x - y = -(y - x) by ring, hsymm]

/-- Normalization of `ProbabilityTheory.rwmhProposalDensity` against Lebesgue measure. -/
theorem lintegral_rwmhProposalDensity_eq_one {h : ℝ → ℝ}
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1) (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (rwmhProposalDensity h x y) ∂volume = 1 := by
  simpa [rwmhProposalDensity] using
    (lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun z ↦ ENNReal.ofReal (h z)) x).trans hh_prob

/-- The **one-dimensional Random-Walk Metropolis–Hastings (RWMH) kernel** on $\mathbb{R}$ with
unnormalized target density $f$ and increment density $h$ against `volume`. -/
@[expose] def rwmhKernel (f h : ℝ → ℝ) : Kernel ℝ ℝ :=
  mhKernel volume (fun x ↦ ENNReal.ofReal (f x))
    (fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y))

/-- Definitional unfolding of `ProbabilityTheory.rwmhKernel`. -/
theorem rwmhKernel_def (f h : ℝ → ℝ) :
    rwmhKernel f h = mhKernel volume (fun x ↦ ENNReal.ofReal (f x))
      (fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)) := rfl

/-- `ProbabilityTheory.rwmhKernel` is a Markov kernel. -/
theorem isMarkovKernel_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1) : IsMarkovKernel (rwmhKernel f h) :=
  isMarkovKernel_mhKernel volume hf.ennreal_ofReal
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
    (lintegral_rwmhProposalDensity_eq_one hh_prob)

/-- Reversibility of `ProbabilityTheory.rwmhKernel` with respect to the target measure. -/
theorem isReversible_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h) :
    (rwmhKernel f h).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) :=
  isReversible_mhKernel_normalizedDensityMeasure volume hf.ennreal_ofReal
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity of the target measure under `ProbabilityTheory.rwmhKernel`. -/
theorem invariant_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1) :
    (rwmhKernel f h).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) :=
  invariant_mhKernel_normalizedDensityMeasure volume hf.ennreal_ofReal
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_rwmhProposalDensity_eq_one hh_prob)

/-- Target-ratio characterization of `ProbabilityTheory.rwmhKernel` for even $h$. -/
theorem rwmhKernel_eq_acceptRejectKernel_of_symm {f h : ℝ → ℝ} (hf : Measurable f)
    (hh : Measurable h) (hsymm : ∀ z, h (-z) = h z) :
    rwmhKernel f h = acceptRejectKernel
      (proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)))
      (targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (f x))) :=
  mhKernel_eq_acceptRejectKernel_of_symm volume hf.ennreal_ofReal
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
    (fun x y ↦ congrArg ENNReal.ofReal (rwmhProposalDensity_symm hsymm x y))
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- The **explicit 1D RWMH one-step recursion** $X_{j+1} = X_j + Z_{j+1}\,\mathbf{1}\{U_{j+1} \le
\psi(X_j, X_j + Z_{j+1})\}$. -/
@[expose] def rwmhStep (f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  x + if ENNReal.ofReal p.2 ≤ targetRatioAcceptProb (fun t ↦ ENNReal.ofReal (f t)) x (x + p.1)
    then p.1 else 0

/-- Definitional unfolding of `ProbabilityTheory.rwmhStep`. -/
theorem rwmhStep_def (f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :
    rwmhStep f x p = x + if ENNReal.ofReal p.2 ≤
        targetRatioAcceptProb (fun t ↦ ENNReal.ofReal (f t)) x (x + p.1)
      then p.1 else 0 := rfl

/-- Exact distributional equivalence between `ProbabilityTheory.rwmhStep` driven by
`(volume.withDensity (ENNReal.ofReal ∘ h)) ⊗ Unif(0, 1)` and `ProbabilityTheory.rwmhKernel`. -/
theorem map_rwmhStep_eq_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hsymm : ∀ z, h (-z) = h z)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1) (x : ℝ) :
    Measure.map (rwmhStep f x)
      ((volume.withDensity (fun z ↦ ENNReal.ofReal (h z))).prod
        (TauCeti.Probability.uniformMeasure 0 1)) = rwmhKernel f h x := by
  let Q : ℝ → ℝ → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (rwmhProposalDensity h a b)
  let α : ℝ → ℝ → ℝ≥0∞ := targetRatioAcceptProb (fun t ↦ ENNReal.ofReal (f t))
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
  have hα_meas := measurable_uncurry_targetRatioAcceptProb hf.ennreal_ofReal
  have := isMarkovKernel_proposalDensityKernel volume hQ_meas
    (lintegral_rwmhProposalDensity_eq_one hh_prob)
  have hprob_h : IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (h z))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hh_prob]⟩
  have hpush : Measure.map (fun z : ℝ ↦ x + z) (volume.withDensity (fun z ↦ ENNReal.ofReal (h z))) =
      proposalDensityKernel volume Q x := by
    rw [proposalDensityKernel_apply volume hQ_meas x]; ext s hs
    rw [Measure.map_apply (measurable_const_add x) hs,
      withDensity_apply _ (hs.preimage (measurable_const_add x)), withDensity_apply _ hs,
      ← lintegral_indicator (hs.preimage (measurable_const_add x)), ← lintegral_indicator hs]
    calc ∫⁻ z : ℝ, ((fun z ↦ x + z) ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal (h z)) z ∂volume
      _ = ∫⁻ z : ℝ, s.indicator (Q x) (x + z) ∂volume := lintegral_congr fun z ↦ by
        by_cases hz : x + z ∈ s <;> simp [Q, rwmhProposalDensity, hz]
      _ = ∫⁻ y : ℝ, s.indicator (Q x) y ∂volume :=
        lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (s.indicator (Q x)) x
  have hcomp : rwmhStep f x = acceptRejectStep α x ∘ Prod.map (fun z : ℝ ↦ x + z) id := by
    ext ⟨z, u⟩
    simp only [rwmhStep, Function.comp_apply, Prod.map_apply, id_eq, acceptRejectStep_apply, α]
    split_ifs <;> ring
  rw [rwmhKernel_eq_acceptRejectKernel_of_symm hf hh hsymm,
    ← map_acceptRejectStep_prod_eq_acceptRejectKernel (proposalDensityKernel volume Q) hα_meas
      (targetRatioAcceptProb_le_one _) x, ← hpush, hcomp,
    ← Measure.map_map (measurable_acceptRejectStep hα_meas x)
      ((measurable_const_add x).prodMap measurable_id),
    show Measure.map (Prod.map (fun z : ℝ ↦ x + z) (id : ℝ → ℝ)) _ = _ from by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map (volume.withDensity (fun z ↦ ENNReal.ofReal (h z)))
          (TauCeti.Probability.uniformMeasure 0 1) (measurable_const_add x) measurable_id).symm]

end RWMHDefinitions

/-! ### 4. Small-Set Minorization and Strong Aperiodicity for 1D RWMH -/

section MinorizationAndAperiodicity

private lemma targetRatioAcceptProb_ofReal_ge_of_mem {f : ℝ → ℝ} {a b m M : ℝ}
    (hm : 0 < m) (hM : m ≤ M)
    (hbd : ∀ t ∈ Icc a b, m ≤ f t ∧ f t ≤ M) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ENNReal.ofReal (m / M) ≤ targetRatioAcceptProb (fun t ↦ ENNReal.ofReal (f t)) x y := by
  have hfx_pos : 0 < f x := hm.trans_le (hbd x hx).1
  rw [targetRatioAcceptProb_of_ne_zero (π := fun t ↦ ENNReal.ofReal (f t))
    (ENNReal.ofReal_pos.mpr hfx_pos).ne', le_min_iff]
  refine ⟨ENNReal.ofReal_le_one.mpr ((div_le_one (hm.trans_le hM)).mpr hM), ?_⟩
  rw [← ENNReal.ofReal_div_of_pos hfx_pos]
  exact ENNReal.ofReal_le_ofReal (div_le_div₀ (hm.le.trans (hbd y hy).1) (hbd y hy).1 hfx_pos
    (hbd x hx).2)

/-- **Small-set Lebesgue minorization for 1D RWMH**: if $0 < m \le f \le M$ on $[a, b]$ and $h$ is
even with $h(z) \ge k_h > 0$ on $[-\eta, \eta]$ ($\eta = (b - a)/3$), then for all $x \in C =
[a + \eta, b - \eta]$ and measurable $B \subseteq C$,
$\mathrm{ofReal}(k_h (m/M))\,\mathrm{volume}(B) \le \mathrm{rwmhKernel}(f, h)(x, B)$. -/
theorem rwmhKernel_minorization_volume {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hsymm : ∀ z, h (-z) = h z) {a b m M k_h : ℝ} (hab : a < b) (hm : 0 < m) (hM : m ≤ M)
    (hkh : 0 < k_h) (hbd : ∀ t ∈ Icc a b, m ≤ f t ∧ f t ≤ M)
    (hh_lb : ∀ z, |z| ≤ (b - a) / 3 → k_h ≤ h z) :
    let η := (b - a) / 3
    let C := Icc (a + η) (b - η)
    ∀ x ∈ C, ∀ ⦃B : Set ℝ⦄, MeasurableSet B → B ⊆ C →
      ENNReal.ofReal (k_h * (m / M)) * volume B ≤ rwmhKernel f h x B := by
  intro η C x hx B hB hBC
  have hQ_meas :
      Measurable (Function.uncurry fun u v ↦ ENNReal.ofReal (rwmhProposalDensity h u v)) :=
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
  have hα_meas := measurable_uncurry_targetRatioAcceptProb hf.ennreal_ofReal
  have := isSFiniteKernel_proposalDensityKernel volume
    (fun _ _ ↦ ENNReal.ofReal_ne_top : ∀ u v, ENNReal.ofReal (rwmhProposalDensity h u v) ≠ ⊤)
  rw [rwmhKernel_eq_acceptRejectKernel_of_symm hf hh hsymm,
    acceptRejectKernel_apply' _ hα_meas x hB, proposalDensityKernel_apply volume hQ_meas x,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hQ_meas.of_uncurry_left
      hα_meas.of_uncurry_left hB]
  refine le_trans ?_ le_self_add
  calc ENNReal.ofReal (k_h * (m / M)) * volume B
    _ = ∫⁻ _ in B, ENNReal.ofReal (k_h * (m / M)) ∂volume := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (rwmhProposalDensity h x y) *
          targetRatioAcceptProb (fun t ↦ ENNReal.ofReal (f t)) x y ∂volume := by
      refine setLIntegral_mono' hB fun y hy ↦ ?_
      have hx1 : a + (b - a) / 3 ≤ x := hx.1; have hx2 : x ≤ b - (b - a) / 3 := hx.2
      have hy1 : a + (b - a) / 3 ≤ y := (hBC hy).1; have hy2 : y ≤ b - (b - a) / 3 := (hBC hy).2
      rw [ENNReal.ofReal_mul hkh.le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hh_lb (y - x)
        (abs_le.mpr ⟨by linarith, by linarith⟩)))
        (targetRatioAcceptProb_ofReal_ge_of_mem hm hM hbd ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩)

/-- **Small-set Doeblin minorization** (`ProbabilityTheory.IsSmallSetDoeblinMinorized`) for 1D
RWMH on $C = [a + \eta, b - \eta]$ with `uniformMeasure (a + η) (b - η)` and weight
$\varepsilon = \eta \cdot k_h \cdot (m / M)$. -/
theorem isSmallSetDoeblinMinorized_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hsymm : ∀ z, h (-z) = h z) {a b m M k_h : ℝ} (hab : a < b) (hm : 0 < m) (hM : m ≤ M)
    (hkh : 0 < k_h) (hbd : ∀ t ∈ Icc a b, m ≤ f t ∧ f t ≤ M)
    (hh_lb : ∀ z, |z| ≤ (b - a) / 3 → k_h ≤ h z) :
    let η := (b - a) / 3
    let C := Icc (a + η) (b - η)
    IsSmallSetDoeblinMinorized (rwmhKernel f h) C (η * k_h * (m / M))
      (TauCeti.Probability.uniformMeasure (a + η) (b - η)) := by
  intro η C
  have hη : 0 < η := by dsimp [η]; linarith
  have hlt : a + η < b - η := by dsimp [η]; linarith
  have hlen : (b - η) - (a + η) = η := by dsimp [η]; ring
  have hM_pos : 0 < M := hm.trans_le hM
  refine isSmallSetDoeblinMinorized_iff.mpr
    ⟨by positivity, TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt,
      fun x hx B hB ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hlen]
  calc ENNReal.ofReal (η * k_h * (m / M)) *
        ((ENNReal.ofReal η)⁻¹ * volume (B ∩ Ioc (a + η) (b - η)))
    _ = (ENNReal.ofReal η * (ENNReal.ofReal η)⁻¹) *
          (ENNReal.ofReal (k_h * (m / M)) * volume (B ∩ Ioc (a + η) (b - η))) := by
      rw [mul_assoc, ENNReal.ofReal_mul hη.le]; ring
    _ = ENNReal.ofReal (k_h * (m / M)) * volume (B ∩ Ioc (a + η) (b - η)) := by
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ rwmhKernel f h x (B ∩ Ioc (a + η) (b - η)) :=
      rwmhKernel_minorization_volume hf hh hsymm hab hm hM hkh hbd hh_lb x hx
        (hB.inter measurableSet_Ioc) fun _ hy ↦ ⟨hy.2.1.le, hy.2.2⟩
    _ ≤ rwmhKernel f h x B := measure_mono inter_subset_left

private lemma rwmh_rejection_prob_pos_of_witness {f h : ℝ → ℝ} (hf : Measurable f)
    (hh : Measurable h) (hsymm : ∀ z, h (-z) = h z) (hf_int : Integrable f volume)
    (hf_nn : ∀ x, 0 ≤ f x) (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    {η k_h : ℝ} (hkh : 0 < k_h) (hh_lb : ∀ z, |z| ≤ η → k_h ≤ h z)
    {J : Set ℝ} (hJ_pos : 0 < volume J)
    (hwit : ∀ x ∈ J, 0 < f x ∧ ∃ u v : ℝ, u < v ∧
      ∀ y ∈ Ioo u v, |y - x| ≤ η ∧ f y < f x) :
    let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
    let Q : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)
    0 < ∫⁻ x, acceptRejectRejectionProb (proposalDensityKernel volume Q) (mhAcceptProb p Q) x
      ∂(normalizedDensityMeasure volume p) := by
  intro p Q
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
  have hp_meas : Measurable p := hf.ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hp_meas hQ_meas
  have := isMarkovKernel_proposalDensityKernel volume hQ_meas
    (lintegral_rwmhProposalDensity_eq_one hh_prob)
  have hZ_top : ∫⁻ x, p x ∂volume ≠ ⊤ :=
    ne_top_of_le_ne_top hf_int.hasFiniteIntegral.ne
      (lintegral_mono fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)])
  rw [lintegral_normalizedDensityMeasure volume hp_meas
    (measurable_acceptRejectRejectionProb _ hα_meas)]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hZ_top) (fun h0 ↦ hJ_pos.ne'
    (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp ((lintegral_eq_zero_iff
      (hp_meas.mul (measurable_acceptRejectRejectionProb _ hα_meas))).mp h0))))
  obtain ⟨hfx_pos, u, v, huv, hI⟩ := hwit x hx
  refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hfx_pos).ne' ?_).ne'
  have hm_sub : Measurable fun y : ℝ ↦ (1 : ℝ≥0∞) - mhAcceptProb p Q x y :=
    measurable_const.sub hα_meas.of_uncurry_left
  rw [acceptRejectRejectionProb_apply, proposalDensityKernel_apply volume hQ_meas x,
    lintegral_withDensity_eq_lintegral_mul volume hQ_meas.of_uncurry_left hm_sub]
  refine ((pos_iff_ne_zero.mpr fun h0' ↦ ?_).trans_le
    (setLIntegral_le_lintegral (Ioo u v) _)).ne'
  have hnull : volume (Ioo u v) = 0 :=
    measure_mono_null (fun y hy ↦ show ¬ (y ∈ Ioo u v →
      (Q x * fun y ↦ 1 - mhAcceptProb p Q x y) y = 0) from fun hfun ↦ by
        obtain ⟨hdist, hfy_lt⟩ := hI y hy
        have hq_pos : 0 < Q x y := ENNReal.ofReal_pos.mpr (hkh.trans_le (hh_lb (y - x) hdist))
        have hα_lt : mhAcceptProb p Q x y < 1 := by
          rw [mhAcceptProb_eq_targetRatioAcceptProb_of_symm
            (congrArg ENNReal.ofReal (rwmhProposalDensity_symm hsymm x y)) hq_pos
            ENNReal.ofReal_ne_top,
            targetRatioAcceptProb_of_ne_zero (π := p) (ENNReal.ofReal_pos.mpr hfx_pos).ne']
          refine (min_le_right _ _).trans_lt ?_
          rw [← ENNReal.ofReal_div_of_pos hfx_pos, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one hfx_pos).mpr hfy_lt)
        exact (ENNReal.mul_pos hq_pos.ne' (tsub_pos_of_lt hα_lt).ne').ne' (hfun hy))
      (ae_iff.mp ((setLIntegral_eq_zero_iff measurableSet_Ioo
        (hQ_meas.of_uncurry_left.mul hm_sub)).mp h0'))
  rw [Real.volume_Ioo] at hnull; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' hnull

/-- **Strong aperiodicity (antitone target case)**: if $f$ is antitone on $[a, b]$ ($a < b$) with
$f(b) > 0$ and no constancy subinterval of length $> (b - a)/4$, and $h(z) \ge k_h > 0$ on
$[-(b - a)/3, (b - a)/3]$, then the stationary rejection probability is strictly positive. -/
theorem rwmh_rejection_prob_pos_of_antitone {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hsymm : ∀ z, h (-z) = h z) (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    {a b k_h : ℝ} (hab : a < b) (hfb : 0 < f b) (hkh : 0 < k_h)
    (hanti : AntitoneOn f (Icc a b))
    (hnoflat : ∀ x y, a ≤ x → y ≤ b → (b - a) / 4 < y - x → f y < f x)
    (hh_lb : ∀ z, |z| ≤ (b - a) / 3 → k_h ≤ h z) :
    let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
    let Q : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)
    0 < ∫⁻ x, acceptRejectRejectionProb (proposalDensityKernel volume Q) (mhAcceptProb p Q) x
      ∂(normalizedDensityMeasure volume p) :=
  rwmh_rejection_prob_pos_of_witness hf hh hsymm hf_int hf_nn hh_prob hkh hh_lb
    (J := Icc a (b - (b - a) / 3))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith))
    fun x hx ↦ ⟨hfb.trans_le (hanti ⟨hx.1, by linarith [hx.2]⟩ ⟨hab.le, le_rfl⟩
      (by linarith [hx.2])), x + (b - a) / 4, x + (b - a) / 3, by linarith, fun y hy ↦
        ⟨abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,
          hnoflat x y hx.1 (by linarith [hx.2, hy.2]) (by linarith [hy.1])⟩⟩

/-- **Strong aperiodicity (monotone target case)**: symmetric counterpart of
`ProbabilityTheory.rwmh_rejection_prob_pos_of_antitone` when $f$ is non-decreasing on $[a, b]$
with $f(a) > 0$ and no constancy interval of length $> (b - a)/4$. -/
theorem rwmh_rejection_prob_pos_of_monotone {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hsymm : ∀ z, h (-z) = h z) (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    {a b k_h : ℝ} (hab : a < b) (hfa : 0 < f a) (hkh : 0 < k_h)
    (hmono : MonotoneOn f (Icc a b))
    (hnoflat : ∀ x y, a ≤ x → y ≤ b → (b - a) / 4 < y - x → f x < f y)
    (hh_lb : ∀ z, |z| ≤ (b - a) / 3 → k_h ≤ h z) :
    let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
    let Q : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)
    0 < ∫⁻ x, acceptRejectRejectionProb (proposalDensityKernel volume Q) (mhAcceptProb p Q) x
      ∂(normalizedDensityMeasure volume p) :=
  rwmh_rejection_prob_pos_of_witness hf hh hsymm hf_int hf_nn hh_prob hkh hh_lb
    (J := Icc (a + (b - a) / 3) b)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith))
    fun x hx ↦ ⟨hfa.trans_le (hmono ⟨le_rfl, hab.le⟩ ⟨by linarith [hx.1], hx.2⟩
      (by linarith [hx.1])), x - (b - a) / 3, x - (b - a) / 4, by linarith, fun y hy ↦
        ⟨abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,
          hnoflat y x (by linarith [hx.1, hy.1]) hx.2 (by linarith [hy.2])⟩⟩

end MinorizationAndAperiodicity

/-! ### 5. Connected-Support 1D RWMH Spectral Ergodicity, TV Ergodicity, Harris Recurrence,
and $\alpha$-Mixing -/

section ConnectedSupportRWMH

variable {f h : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
  (hf_int : Integrable f volume)
  (hS_conn : IsConnected {x : ℝ | 0 < f x})
  {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (ha₀ : 0 < f a₀) (hb₀ : 0 < f b₀)
  (hh_meas : Measurable h) (hh_symm : ∀ z, h (-z) = h z)
  (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
  {η k_h : ℝ} (hη : 0 < η) (hkh : 0 < k_h)
  (hh_lb : ∀ z, |z| ≤ η → k_h ≤ h z)

private lemma lintegral_ofReal_ne_top (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂volume ≠ ⊤ :=
  ne_top_of_le_ne_top hf_int.hasFiniteIntegral.ne
    (lintegral_mono fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)])

private lemma isFiniteMeasure_normalizedDensity_ofReal (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) :
    IsFiniteMeasure (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [normalizedDensityMeasure_apply volume _ MeasurableSet.univ, Measure.restrict_univ]
  by_cases h0 : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 0
  · simp [h0]
  · rw [ENNReal.inv_mul_cancel h0 (lintegral_ofReal_ne_top hf_nn hf_int)]; exact ENNReal.one_lt_top

private lemma isProbabilityMeasure_target_of_connected
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hS_conn : IsConnected {x : ℝ | 0 < f x})
    {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (ha₀ : 0 < f a₀) (hb₀ : 0 < f b₀) :
    IsProbabilityMeasure (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) := by
  refine isProbabilityMeasure_normalizedDensityMeasure (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
    (lintegral_ofReal_ne_top hf_nn hf_int)
  have hnull : volume (Icc a₀ b₀) = 0 :=
    measure_mono_null (fun x hx ↦ (ENNReal.ofReal_pos.mpr (hS_conn.Icc_subset ha₀ hb₀ hx)).ne')
      (ae_iff.mp ((lintegral_eq_zero_iff hf_meas.ennreal_ofReal).mp h0))
  rw [Real.volume_Icc] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab₀)).ne' hnull

private lemma target_ae_mem_support (hf_meas : Measurable f) :
    ∀ᵐ x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))), 0 < f x := by
  have hS_meas : MeasurableSet {x : ℝ | 0 < f x} := measurableSet_lt measurable_const hf_meas
  rw [ae_iff]; change normalizedDensityMeasure volume _ {x : ℝ | 0 < f x}ᶜ = 0
  rw [normalizedDensityMeasure_apply volume _ hS_meas.compl]
  suffices ∫⁻ x in {x : ℝ | 0 < f x}ᶜ, ENNReal.ofReal (f x) ∂volume = 0 by simp [this]
  exact (setLIntegral_eq_zero_iff hS_meas.compl hf_meas.ennreal_ofReal).mpr
    (ae_of_all _ fun _ hx ↦ ENNReal.ofReal_of_nonpos (not_lt.mp hx))

private lemma volume_restrict_support_ac_target
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) :
    volume.restrict {x : ℝ | 0 < f x} ≪
      normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)) :=
  Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ by
    rw [normalizedDensityMeasure_apply volume _ hA] at h0
    rw [Measure.restrict_apply hA]
    exact measure_mono_null (fun x ⟨hxA, hxS⟩ ↦ show ¬ (x ∈ A → ENNReal.ofReal (f x) = 0) from
      fun hfun ↦ (ENNReal.ofReal_pos.mpr hxS).ne' (hfun hxA))
      (ae_iff.mp ((setLIntegral_eq_zero_iff hA hf_meas.ennreal_ofReal).mp
        ((mul_eq_zero.mp h0).resolve_left
          (ENNReal.inv_ne_zero.mpr (lintegral_ofReal_ne_top hf_nn hf_int)))))

private lemma setLIntegral_inter_add_diff_eq {g : ℝ → ℝ≥0∞} {A S : Set ℝ} (hA : MeasurableSet A)
    (hS : MeasurableSet S) :
    ∫⁻ x in A, g x ∂volume = (∫⁻ x in A ∩ S, g x ∂volume) + ∫⁻ x in A \ S, g x ∂volume := by
  conv_lhs => rw [← inter_union_sdiff A S]
  exact lintegral_union (hA.diff hS) (disjoint_sdiff_self_right.mono_left inter_subset_right)

private lemma target_ac_volume_restrict_support (hf_meas : Measurable f) :
    normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)) ≪
      volume.restrict {x : ℝ | 0 < f x} :=
  Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ by
    have hS_meas : MeasurableSet {x : ℝ | 0 < f x} := measurableSet_lt measurable_const hf_meas
    rw [Measure.restrict_apply hA] at h0; rw [normalizedDensityMeasure_apply volume _ hA]
    suffices ∫⁻ x in A, ENNReal.ofReal (f x) ∂volume = 0 by simp [this]
    rw [setLIntegral_inter_add_diff_eq hA hS_meas, setLIntegral_measure_zero _ _ h0, zero_add]
    exact (setLIntegral_eq_zero_iff (hA.diff hS_meas) hf_meas.ennreal_ofReal).mpr
      (ae_of_all _ fun _ hx ↦ ENNReal.ofReal_of_nonpos (not_lt.mp hx.2))

/-- **Local product domination on $D_\eta = \{(x, y) \in S \times S \mid |y - x| \le \eta\}$**:
for a 1D RWMH kernel with symmetric $h(z) \ge k_h > 0$ on $[-\eta, \eta]$, Lebesgue product measure
restricted to $D_\eta$ is absolutely continuous w.r.t. $\pi \otimes_m \mathrm{rwmhKernel}(f, h)$.
-/
theorem strip_absolutelyContinuous_compProd_rwmhKernel
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hh_meas : Measurable h) (hh_symm : ∀ z, h (-z) = h z)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    {η k_h : ℝ} (hkh : 0 < k_h) (hh_lb : ∀ z, |z| ≤ η → k_h ≤ h z) :
    let S : Set ℝ := {x : ℝ | 0 < f x}
    let D : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ∈ S ∧ z.2 ∈ S ∧ |z.2 - z.1| ≤ η}
    ((volume : Measure ℝ).prod volume).restrict D ≪
      normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)) ⊗ₘ rwmhKernel f h := by
  intro S D
  let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let Q : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)
  have hp_meas : Measurable p := hf_meas.ennreal_ofReal
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (measurable_uncurry_rwmhProposalDensity hh_meas).ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hp_meas hQ_meas
  have := isFiniteMeasure_normalizedDensity_ofReal hf_nn hf_int
  have := isMarkovKernel_rwmhKernel hf_meas hh_meas hh_prob
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_meas
  have hD_meas : MeasurableSet D :=
    (hS_meas.preimage measurable_fst).inter ((hS_meas.preimage measurable_snd).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub measurable_fst))
        measurable_const))
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
  rw [Measure.compProd_apply hA, lintegral_normalizedDensityMeasure volume hp_meas
    (Kernel.measurable_kernel_prodMk_left hA)] at h0
  have hlint0 := (mul_eq_zero.mp h0).resolve_left
    (ENNReal.inv_ne_zero.mpr (lintegral_ofReal_ne_top hf_nn hf_int))
  let g : ℝ × ℝ → ℝ≥0∞ := fun z ↦ min (p z.1 * Q z.1 z.2) (p z.2 * Q z.2 z.1)
  have hg_meas : Measurable g := ((hp_meas.comp measurable_fst).mul hQ_meas).min
    ((hp_meas.comp measurable_snd).mul (hQ_meas.comp measurable_swap))
  have hle : ∫⁻ z in A ∩ D, g z ∂(volume.prod volume) ≤
      ∫⁻ x, p x * rwmhKernel f h x (Prod.mk x ⁻¹' A) ∂volume := by
    refine (lintegral_mono_set inter_subset_left).trans ?_
    rw [← lintegral_indicator hA, lintegral_prod _ (hg_meas.indicator hA).aemeasurable]
    refine lintegral_mono fun x ↦ ?_
    have hAx : MeasurableSet (Prod.mk x ⁻¹' A) := hA.preimage measurable_prodMk_left
    have h1 : ∫⁻ y, A.indicator g (x, y) ∂volume =
        p x * ∫⁻ y in Prod.mk x ⁻¹' A, Q x y * mhAcceptProb p Q x y ∂volume := by
      rw [← lintegral_const_mul (p x) (show Measurable fun y ↦ Q x y * mhAcceptProb p Q x y from
            hQ_meas.of_uncurry_left.mul hα_meas.of_uncurry_left), ← lintegral_indicator hAx]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (x, y) ∈ A
      · rw [indicator_of_mem hy, indicator_of_mem (mem_preimage.mpr hy), ← mul_assoc]
        exact (mul_mhAcceptProb_eq_min (ENNReal.mul_ne_top (a := p x) (b := Q x y)
          ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm
      · simp [hy]
    rw [h1]; refine mul_le_mul_right ?_ (p x)
    rw [rwmhKernel_def, mhKernel_apply volume hp_meas hQ_meas (fun _ _ ↦ ENNReal.ofReal_ne_top) x,
      add_apply, withDensity_apply _ hAx, setLIntegral_withDensity_eq_setLIntegral_mul volume
        hQ_meas.of_uncurry_left hα_meas.of_uncurry_left hAx]
    exact le_self_add
  rw [Measure.restrict_apply hA]
  refine measure_mono_null (fun z ⟨hzA, hzD⟩ ↦ show ¬ (z ∈ A ∩ D → g z = 0) from fun hfun ↦ ?_)
    (ae_iff.mp ((setLIntegral_eq_zero_iff (hA.inter hD_meas) hg_meas).mp
      (le_antisymm (hle.trans_eq hlint0) bot_le)))
  have hq1 : 0 < Q z.1 z.2 := ENNReal.ofReal_pos.mpr (hkh.trans_le (hh_lb (z.2 - z.1) hzD.2.2))
  have hq2 : 0 < Q z.2 z.1 := by
    rwa [show Q z.2 z.1 = Q z.1 z.2 from
      congrArg ENNReal.ofReal (rwmhProposalDensity_symm hh_symm z.2 z.1)]
  exact (lt_min (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hzD.1).ne' hq1.ne')
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hzD.2.1).ne' hq2.ne')).ne' (hfun ⟨hzA, hzD⟩)

private lemma ae_restrict_Icc_union {P : ℝ → Prop} {u₁ v₁ u₂ v₂ u v : ℝ}
    (hsub : Icc u v ⊆ Icc u₁ v₁ ∪ Icc u₂ v₂)
    (h1 : ∀ᵐ x ∂volume.restrict (Icc u₁ v₁), P x)
    (h2 : ∀ᵐ x ∂volume.restrict (Icc u₂ v₂), P x) :
    ∀ᵐ x ∂volume.restrict (Icc u v), P x := by
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Icc.union measurableSet_Icc),
    inter_union_distrib_left]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at h1 h2
  exact measure_union_null h1 h2

private lemma exists_of_ae_restrict_Icc {u v : ℝ} (huv : u < v) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂volume.restrict (Icc u v), P x) : ∃ x, P x := by
  by_contra hnot; push Not at hnot; rw [ae_iff] at hP
  have h0 : volume (Icc u v) = 0 := by
    rw [← Measure.restrict_apply_univ]; exact measure_mono_null (fun x _ ↦ hnot x) hP
  rw [Real.volume_Icc] at h0; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' h0

private lemma Icc_prod_subset_strip {S : Set ℝ} {u v η : ℝ} (hlen : v - u ≤ η)
    (hsub : Icc u v ⊆ S) :
    Icc u v ×ˢ Icc u v ⊆ {z : ℝ × ℝ | z.1 ∈ S ∧ z.2 ∈ S ∧ |z.2 - z.1| ≤ η} :=
  fun _ ⟨hx, hy⟩ ↦ ⟨hsub hx, hsub hy,
    abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩⟩

private lemma ae_restrict_of_endpoint_union {S U : Set ℝ} (hS_meas : MeasurableSet S)
    {P : ℝ → Prop}
    (hsub : S ⊆ {x ∈ S | ∀ y ∈ S, x ≤ y} ∪ {x ∈ S | ∀ y ∈ S, y ≤ x} ∪ U)
    (hU : volume ({x | ¬ P x} ∩ U) = 0) : ∀ᵐ x ∂volume.restrict S, P x := by
  have hEL : ({x ∈ S | ∀ y ∈ S, x ≤ y} : Set ℝ).Subsingleton :=
    fun _ hx _ hy ↦ le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)
  have hER : ({x ∈ S | ∀ y ∈ S, y ≤ x} : Set ℝ).Subsingleton :=
    fun _ hx _ hy ↦ le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  rw [ae_iff, Measure.restrict_apply' hS_meas]
  refine measure_mono_null (inter_subset_inter_right _ hsub) ?_
  rw [inter_union_distrib_left, inter_union_distrib_left]
  exact measure_union_null (measure_union_null
    (measure_mono_null inter_subset_right (hEL.countable.measure_zero volume))
    (measure_mono_null inter_subset_right (hER.countable.measure_zero volume))) hU

private lemma ae_eq_const_on_connected_of_strip_ae_eq {S : Set ℝ} (hS_conn : IsConnected S)
    (hS_meas : MeasurableSet S) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∈ S)
    {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hstrip : ∀ᵐ z ∂((volume : Measure ℝ).prod volume).restrict
        {z : ℝ × ℝ | z.1 ∈ S ∧ z.2 ∈ S ∧ |z.2 - z.1| ≤ η}, g z.2 = g z.1) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict S, g x = c := by
  let δ : ℝ := min (η / 2) ((b₀ - a₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hη) (half_pos (sub_pos.mpr hab₀))
  have h2δ_le_η : 2 * δ ≤ η := by linarith [min_le_left (η / 2) ((b₀ - a₀) / 2)]
  have hconst_sub : ∀ (u v : ℝ), u < v → v - u ≤ η → Icc u v ⊆ S →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (Icc u v), g y = c := fun u v huv hlen hsub ↦ by
    have hae : ∀ᵐ z ∂(volume.restrict (Icc u v)).prod (volume.restrict (Icc u v)),
        g z.2 = g z.1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_of_ae_restrict_of_subset (Icc_prod_subset_strip hlen hsub) hstrip
    obtain ⟨x₀, hx₀⟩ := exists_of_ae_restrict_Icc huv (Measure.ae_ae_of_ae_prod hae)
    exact ⟨g x₀, hx₀⟩
  have hbase_sub : Icc a₀ (a₀ + δ) ⊆ S :=
    (Icc_subset_Icc le_rfl (by linarith [min_le_right (η / 2) ((b₀ - a₀) / 2)])).trans
      (hS_conn.Icc_subset ha₀ hb₀)
  obtain ⟨c, hc_base⟩ := hconst_sub a₀ (a₀ + δ) (by linarith) (by linarith) hbase_sub
  have hoverlap : ∀ {u₁ v₁ u₂ v₂ c₁ c₂ : ℝ}, max u₁ u₂ < min v₁ v₂ →
      (∀ᵐ x ∂volume.restrict (Icc u₁ v₁), g x = c₁) →
      (∀ᵐ x ∂volume.restrict (Icc u₂ v₂), g x = c₂) → c₁ = c₂ := fun hlt h1 h2 ↦
    let ⟨_, hx1, hx2⟩ := exists_of_ae_restrict_Icc hlt
      ((ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)) h1).and
      (ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)) h2))
    hx1.symm.trans hx2
  have hright : ∀ (n : ℕ) (t : ℝ), t ∈ S → a₀ ≤ t → t ≤ a₀ + ((n : ℝ) + 1) * δ →
      ∀ᵐ x ∂volume.restrict (Icc a₀ t), g x = c := by
    intro n; induction n with
    | zero =>
      intro t _ _ htle
      exact ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc le_rfl (by push_cast at htle; linarith)) hc_base
    | succ n ih =>
      intro t ht hat htle
      by_cases hle : t ≤ a₀ + ((n : ℝ) + 1) * δ
      · exact ih t ht hat hle
      · push Not at hle
        let m : ℝ := a₀ + ((n : ℝ) + 1) * δ
        have hm_gt : a₀ < m := lt_add_of_pos_right a₀ (mul_pos (by positivity) hδ)
        have hu_ge : a₀ ≤ m - δ := by
          dsimp [m]; have : 0 ≤ (n : ℝ) * δ := by positivity
          linarith
        have hprev := ih m (hS_conn.Icc_subset ha₀ ht ⟨hm_gt.le, hle.le⟩) hm_gt.le le_rfl
        obtain ⟨c', hc'⟩ := hconst_sub (m - δ) t (by linarith)
          (by dsimp [m]; push_cast at htle; linarith)
          ((Icc_subset_Icc hu_ge le_rfl).trans (hS_conn.Icc_subset ha₀ ht))
        rw [← hoverlap (u₁ := a₀) (v₁ := m) (u₂ := m - δ) (v₂ := t)
          (by rw [max_eq_right hu_ge, min_eq_left hle.le]; linarith) hprev hc'] at hc'
        exact ae_restrict_Icc_union (fun x hx ↦
          if hxm : x ≤ m then Or.inl ⟨hx.1, hxm⟩ else Or.inr ⟨by linarith, hx.2⟩) hprev hc'
  have hleft : ∀ (n : ℕ) (s : ℝ), s ∈ S → s ≤ a₀ → a₀ - (n : ℝ) * δ ≤ s →
      ∀ᵐ x ∂volume.restrict (Icc s (a₀ + δ)), g x = c := by
    intro n; induction n with
    | zero => intro s _ hsa hsge
              simpa [le_antisymm hsa (by push_cast at hsge; linarith)] using hc_base
    | succ n ih =>
      intro s hs hsa hsge; by_cases hge : a₀ - (n : ℝ) * δ ≤ s
      · exact ih s hs hsa hge
      · push Not at hge; let m : ℝ := a₀ - (n : ℝ) * δ
        have hm_le : m ≤ a₀ := sub_le_self a₀ (mul_nonneg (Nat.cast_nonneg n) hδ.le)
        have hprev := ih m (hS_conn.Icc_subset hs ha₀ ⟨hge.le, hm_le⟩) hm_le le_rfl
        obtain ⟨c', hc'⟩ := hconst_sub s (m + δ) (by linarith)
          (by dsimp [m]; push_cast at hsge; linarith)
          ((Icc_subset_Icc le_rfl (by linarith)).trans
            (hS_conn.Icc_subset hs (hbase_sub ⟨by linarith, le_rfl⟩)))
        rw [hoverlap (u₁ := s) (v₁ := m + δ) (u₂ := m) (v₂ := a₀ + δ)
          (by rw [max_eq_right hge.le, min_eq_left (by linarith)]; linarith) hc' hprev] at hc'
        exact ae_restrict_Icc_union (fun x hx ↦
          if hxv : x ≤ m + δ then Or.inl ⟨hx.1, hxv⟩ else Or.inr ⟨by linarith, hx.2⟩) hc' hprev
  refine ⟨c, ae_restrict_of_endpoint_union hS_meas
    (U := (⋃ q : {q : ℚ // (q : ℝ) ∈ S ∧ (q : ℝ) ≤ a₀}, Icc (q : ℝ) a₀) ∪
          (⋃ q : {q : ℚ // (q : ℝ) ∈ S ∧ a₀ ≤ (q : ℝ)}, Icc a₀ (q : ℝ))) (fun x hx ↦ ?_) ?_⟩
  · by_cases hxL : x ∈ {x ∈ S | ∀ y ∈ S, x ≤ y}; · exact Or.inl (Or.inl hxL)
    by_cases hxR : x ∈ {x ∈ S | ∀ y ∈ S, y ≤ x}; · exact Or.inl (Or.inr hxR)
    rcases le_total x a₀ with hxa | hax
    · simp only [mem_ofPred_eq, not_and, not_forall, not_le] at hxL
      obtain ⟨y, hyS, hyx⟩ := hxL hx; obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hyx
      exact Or.inr (Or.inl (mem_iUnion.mpr
        ⟨⟨q, hS_conn.Icc_subset hyS hx ⟨hyq.le, hqx.le⟩, hqx.le.trans hxa⟩, hqx.le, hxa⟩))
    · simp only [mem_ofPred_eq, not_and, not_forall, not_le] at hxR
      obtain ⟨y, hyS, hxy⟩ := hxR hx; obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
      exact Or.inr (Or.inr (mem_iUnion.mpr
        ⟨⟨q, hS_conn.Icc_subset hx hyS ⟨hxq.le, hqy.le⟩, hax.trans hxq.le⟩, hax, hxq.le⟩))
  · rw [inter_union_distrib_left]; refine measure_union_null ?_ ?_
    · rw [inter_iUnion]; refine measure_iUnion_null fun q ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ((a₀ - (q : ℝ)) / δ)
      have hq : ∀ᵐ x ∂volume.restrict (Icc (q : ℝ) a₀), g x = c :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl (by linarith))
          (hleft n (q : ℝ) q.property.1 q.property.2 (by have := (div_le_iff₀ hδ).mp hn; linarith))
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hq
    · rw [inter_iUnion]; refine measure_iUnion_null fun q ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (((q : ℝ) - a₀) / δ)
      have hq := hright n (q : ℝ) q.property.1 q.property.2
        (by have := (div_le_iff₀ hδ).mp hn; linarith)
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hq

private lemma ae_eq_zero_on_connected_of_strip_ae_neg {S : Set ℝ} (hS_conn : IsConnected S)
    (hS_meas : MeasurableSet S) {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hstrip : ∀ᵐ z ∂((volume : Measure ℝ).prod volume).restrict
        {z : ℝ × ℝ | z.1 ∈ S ∧ z.2 ∈ S ∧ |z.2 - z.1| ≤ η}, g z.2 + g z.1 = 0) :
    ∀ᵐ x ∂volume.restrict S, g x = 0 := by
  have hzero_sub : ∀ (u v : ℝ), u < v → v - u ≤ η → Icc u v ⊆ S →
      ∀ᵐ y ∂volume.restrict (Icc u v), g y = 0 := fun u v huv hlen hsub ↦ by
    have hae_prod : ∀ᵐ z ∂(volume.restrict (Icc u v)).prod (volume.restrict (Icc u v)),
        g z.2 + g z.1 = 0 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_of_ae_restrict_of_subset (Icc_prod_subset_strip hlen hsub) hstrip
    have hae := Measure.ae_ae_of_ae_prod hae_prod
    obtain ⟨x₀, hx₀⟩ := exists_of_ae_restrict_Icc huv hae
    obtain ⟨x₁, hx₁_ae, hx₁_eq⟩ := exists_of_ae_restrict_Icc huv (hae.and hx₀)
    obtain ⟨y₀, hy₀_1, hy₀_0⟩ := exists_of_ae_restrict_Icc huv (hx₁_ae.and hx₀)
    exact hx₀.mono fun y hy ↦ by linarith
  refine ae_restrict_of_endpoint_union hS_meas
    (U := ⋃ p : {p : ℚ × ℚ // (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) - (p.1 : ℝ) ≤ η ∧
        Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ S}, Icc (p.val.1 : ℝ) (p.val.2 : ℝ)) (fun x hx ↦ ?_) ?_
  · by_cases hxL : x ∈ {x ∈ S | ∀ y ∈ S, x ≤ y}; · exact Or.inl (Or.inl hxL)
    by_cases hxR : x ∈ {x ∈ S | ∀ y ∈ S, y ≤ x}; · exact Or.inl (Or.inr hxR)
    simp only [mem_ofPred_eq, not_and, not_forall, not_le] at hxL hxR
    obtain ⟨y₁, hy₁S, hy₁x⟩ := hxL hx; obtain ⟨y₂, hy₂S, hxy₂⟩ := hxR hx
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (max_lt hy₁x (show x - η / 2 < x by linarith))
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_min hxy₂ (show x < x + η / 2 by linarith))
    exact Or.inr (mem_iUnion.mpr ⟨⟨(q₁, q₂), hq₁_lt.trans hq₂_gt,
      by linarith [(le_max_right _ _).trans_lt hq₁_gt, hq₂_lt.trans_le (min_le_right _ _)],
      hS_conn.Icc_subset
        (hS_conn.Icc_subset hy₁S hx ⟨((le_max_left _ _).trans_lt hq₁_gt).le, hq₁_lt.le⟩)
        (hS_conn.Icc_subset hx hy₂S ⟨hq₂_gt.le, (hq₂_lt.trans_le (min_le_left _ _)).le⟩)⟩,
      hq₁_lt.le, hq₂_gt.le⟩)
  · rw [inter_iUnion]; refine measure_iUnion_null fun p ↦ ?_
    have hp := hzero_sub (p.val.1 : ℝ) (p.val.2 : ℝ) p.property.1 p.property.2.1 p.property.2.2
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hp

include hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob hη hkh hh_lb in
/-- **$L^2(\pi)$ spectral ergodicity for connected-support 1D RWMH**:
for every $g \in L^2(\pi)$ with $\int g\,\mathrm{d}\pi = 0$, $(P_\kappa)^n g \to 0$ in $L^2(\pi)$.
-/
theorem tendsto_pow_markovOp_rwmhKernel_zero
    [IsProbabilityMeasure (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)))]
    [IsMarkovKernel (rwmhKernel f h)]
    {g : Lp ℝ 2 (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)))}
    (hg0 : ∫ x, g x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) = 0) :
    Tendsto (fun n : ℕ ↦ ((markovOp (rwmhKernel f h)
      (invariant_rwmhKernel hf_meas hh_meas hh_prob)) ^ n) g) atTop (𝓝 0) := by
  let π := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))
  let κ := rwmhKernel f h; let S : Set ℝ := {x : ℝ | 0 < f x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_meas
  have hrev : κ.IsReversible π := isReversible_rwmhKernel hf_meas hh_meas
  have hdom := strip_absolutelyContinuous_compProd_rwmhKernel hf_meas hf_nn hf_int hh_meas hh_symm
    hh_prob hkh hh_lb
  have hπ_ac : π ≪ volume.restrict S := target_ac_volume_restrict_support hf_meas
  let oneLp : Lp ℝ 2 π := (memLp_const (1 : ℝ)).toLp (fun _ : ℝ ↦ (1 : ℝ))
  have hfst_map : (π ⊗ₘ κ).map Prod.fst = π := Measure.fst_compProd π κ
  have hsnd_map : (π ⊗ₘ κ).map Prod.snd = π := (Measure.snd_compProd π κ).trans hrev.invariant.def
  refine tendsto_pow_apply_zero_of_isSymmetric_of_norm_le_one
    (inner_markovOp_eq hrev) (norm_markovOp_le hrev.invariant) (K := Submodule.span ℝ {oneLp})
    (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_
  · have h0 := integral_sq_sub_compProd_eq hrev u
    rw [hu, real_inner_self_eq_norm_sq, sub_self, mul_zero] at h0
    have hint : Integrable (fun z : ℝ × ℝ ↦ (u z.2 - u z.1) ^ 2) (π ⊗ₘ κ) :=
      (((Lp.memLp u).comp_measurePreserving ⟨measurable_snd, hsnd_map⟩).sub
        ((Lp.memLp u).comp_measurePreserving ⟨measurable_fst, hfst_map⟩)).integrable_sq
    obtain ⟨c, hc⟩ := ae_eq_const_on_connected_of_strip_ae_eq hS_conn hS_meas hab₀ ha₀ hb₀ hη
      ((hdom.ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0)).mono
        fun _ hz ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
    rw [Submodule.mem_span_singleton]; refine ⟨c, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul c oneLp, MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
      hπ_ac.ae_eq hc] with y hsm h1 hy
    simp only [Pi.smul_apply, smul_eq_mul] at hsm; rw [hsm, show oneLp y = 1 from h1, mul_one, hy]
  · have h0 := integral_sq_add_compProd_eq hrev u
    rw [hu, inner_neg_left, real_inner_self_eq_norm_sq, add_neg_cancel, mul_zero] at h0
    have hint : Integrable (fun z : ℝ × ℝ ↦ (u z.2 + u z.1) ^ 2) (π ⊗ₘ κ) :=
      (((Lp.memLp u).comp_measurePreserving ⟨measurable_snd, hsnd_map⟩).add
        ((Lp.memLp u).comp_measurePreserving ⟨measurable_fst, hfst_map⟩)).integrable_sq
    have hzero := ae_eq_zero_on_connected_of_strip_ae_neg hS_conn hS_meas hη
      ((hdom.ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0)).mono
        fun _ hz ↦ sq_eq_zero_iff.mp hz)
    refine Lp.ext ?_
    filter_upwards [hπ_ac.ae_eq hzero, Lp.coeFn_zero ℝ 2 π] with y hy hz; rw [hy, hz, Pi.zero_apply]
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, L2.inner_def, ← hg0]
    exact integral_congr_ae ((MemLp.coeFn_toLp (memLp_const (1 : ℝ))).mono fun x hx ↦ by
      dsimp only; rw [show oneLp x = 1 from hx, RCLike.inner_apply, conj_trivial, one_mul])

private lemma tvDist_pow_comp_le_trunc_add_norm_general {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {ν : Measure E} [IsProbabilityMeasure ν] (hν : ν ≪ π) (m n : ℕ)
    (hgm_lp : MemLp (fun x ↦ min ((ν.rnDeriv π x).toReal) (m : ℝ)) 2 π) :
    let g : E → ℝ := fun x ↦ (ν.rnDeriv π x).toReal
    let gm : E → ℝ := fun x ↦ min (g x) (m : ℝ)
    let c : ℝ := ∫ x, gm x ∂π
    tvDist ((κ ^ n : Kernel E E) ∘ₘ ν) π ≤ 2 * ((∫ x, (g x - gm x) ∂π) +
      ‖((markovOp κ hrev.invariant) ^ n) (hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c))‖) := by
  intro g gm c
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν π).ennreal_toReal
  have hg_int : Integrable g π := Measure.integrable_toReal_rnDeriv
  have hc_le : c ≤ 1 := by
    rw [show (1 : ℝ) = ∫ x, g x ∂π by
      simpa [Measure.real] using (Measure.setIntegral_toReal_rnDeriv hν (s := univ)).symm]
    exact integral_mono (hgm_lp.integrable one_le_two) hg_int fun _ ↦ min_le_left _ _
  have hsymm_pow : ∀ (k : ℕ) (u v : Lp ℝ 2 π),
      ⟪((markovOp κ hrev.invariant) ^ k) u, v⟫ = ⟪u, ((markovOp κ hrev.invariant) ^ k) v⟫ := by
    intro k; induction k with
    | zero => intros; simp
    | succ k ih =>
      intro u v; conv_lhs => rw [pow_succ', mul_apply_eq_comp]
      rw [inner_markovOp_eq hrev, ih, ← mul_apply_eq_comp, ← pow_succ]
  let f₀ : Lp ℝ 2 π := hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c)
  have hnn : 0 ≤ (∫ x, (g x - gm x) ∂π) + ‖((markovOp κ hrev.invariant) ^ n) f₀‖ :=
    add_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (min_le_left _ _)) (norm_nonneg _)
  have hetv : etvDist ((κ ^ n : Kernel E E) ∘ₘ ν) π ≤ 2 * ENNReal.ofReal
      ((∫ x, (g x - gm x) ∂π) + ‖((markovOp κ hrev.invariant) ^ n) f₀‖) := by
    rw [etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]; intro A hA
    let hA_fn : E → ℝ := fun x ↦ ((κ ^ n) x A).toReal
    have hhA1 : ∀ x, hA_fn x ≤ 1 := fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hmul : ∀ {w : E → ℝ}, Measurable w → Integrable w π →
        Integrable (fun x ↦ w x * hA_fn x) π := fun hw hi ↦
      hi.norm.mono' (hw.mul ((κ ^ n).measurable_coe hA).ennreal_toReal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right (abs_nonneg _) (hhA1 x))
    have hint_hA : Integrable hA_fn π :=
      (hmul measurable_const (integrable_const 1)).congr (ae_of_all _ fun _ ↦ one_mul _)
    have hL : (((κ ^ n : Kernel E E) ∘ₘ ν) A).toReal = ∫ x, g x * hA_fn x ∂π := by
      conv_lhs => rw [← ν.withDensity_rnDeriv_eq π hν]
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_withDensity_eq_lintegral_mul π (Measure.measurable_rnDeriv ν π)
          ((κ ^ n).measurable_coe hA), ← integral_toReal ((Measure.measurable_rnDeriv ν π).mul
            ((κ ^ n).measurable_coe hA)).aemeasurable
          ((Measure.rnDeriv_lt_top ν π).mono fun _ hx ↦ ENNReal.mul_lt_top hx (measure_lt_top _ _))]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_mul)
    have hR : (π A).toReal = ∫ x, hA_fn x ∂π := by
      conv_lhs => rw [← (hrev.invariant.pow n).def]
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        ← integral_toReal ((κ ^ n).measurable_coe hA).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    let indA : E → ℝ := A.indicator (fun _ ↦ 1)
    have hindA_bd : ∀ᵐ x ∂π, ‖indA x‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [indA, hx]
    have hindA_lp : MemLp indA 2 π :=
      MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1 hindA_bd
    have hinner : ∫ x, (gm x - c) * hA_fn x ∂π =
        ⟪((markovOp κ hrev.invariant) ^ n) f₀, hindA_lp.toLp indA⟫ := by
      rw [hsymm_pow, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hgm_lp.toLp gm) _, MemLp.coeFn_toLp hgm_lp,
        MemLp.coeFn_toLp (memLp_const c), markovOp_pow_coeFn hrev.invariant n (hindA_lp.toLp indA),
        Measure.ae_ae_of_ae_comp (by
          rw [(hrev.invariant.pow n).def]; exact MemLp.coeFn_toLp hindA_lp)]
        with x hsub h1 h2 hpow hcongr
      rw [hsub, Pi.sub_apply, h1, h2, hpow, integral_congr_ae hcongr, integral_indicator hA,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hint_sub : Integrable (fun x ↦ g x - gm x) π := hg_int.sub (hgm_lp.integrable one_le_two)
    have hint_gm : Integrable (fun x ↦ (gm x - c) * hA_fn x) π :=
      hmul ((hg_meas.min measurable_const).sub measurable_const)
        ((hgm_lp.integrable one_le_two).sub (integrable_const c))
    have h1 : (∫ x, g x * hA_fn x ∂π) - ∫ x, hA_fn x ∂π ≤
        (∫ x, (g x - gm x) ∂π) + ∫ x, (gm x - c) * hA_fn x ∂π := by
      rw [← integral_sub (hmul hg_meas hg_int) hint_hA, ← integral_add hint_sub hint_gm]
      exact integral_mono ((hmul hg_meas hg_int).sub hint_hA) (hint_sub.add hint_gm) fun x ↦ by
        dsimp only
        have := mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left (g x) m)) (hhA1 x)
        have := mul_nonpos_of_nonpos_of_nonneg (show c - 1 ≤ 0 by linarith)
          (ENNReal.toReal_nonneg (a := (κ ^ n) x A)); linarith
    have hnorm_ind : ‖hindA_lp.toLp indA‖ ≤ 1 := by
      rw [Lp.norm_toLp]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (by
        simpa using eLpNorm_le_of_ae_bound (p := 2) hindA_lp.aestronglyMeasurable hindA_bd)
    have hcs := (real_inner_le_norm (((markovOp κ hrev.invariant) ^ n) f₀)
      (hindA_lp.toLp indA)).trans
      ((mul_le_mul_of_nonneg_left hnorm_ind (norm_nonneg _)).trans_eq (mul_one _))
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ A), ← ENNReal.ofReal_toReal (measure_ne_top π A),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal (by rw [hL, hR]; linarith [hinner ▸ h1])
  rw [tvDist]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv

include hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob hη hkh hh_lb in
/-- **Total-variation ergodicity from absolutely continuous initial laws** for connected-support
1D RWMH: for every probability measure $\nu \ll \pi$, $\mathrm{tvDist}((\kappa^n) \circ_m \nu, \pi)
\to 0$. -/
theorem tendsto_tvDist_pow_rwmhKernel_comp_zero_of_ac {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν ≪ normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) :
    Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) ∘ₘ ν)
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)))) atTop (𝓝 0) := by
  have := isProbabilityMeasure_target_of_connected hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
  have := isMarkovKernel_rwmhKernel hf_meas hh_meas hh_prob
  have hrev := isReversible_rwmhKernel hf_meas hh_meas
  set π := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))
  let g : ℝ → ℝ := fun x ↦ (ν.rnDeriv π x).toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν π).ennreal_toReal
  rw [Metric.tendsto_atTop]; intro ε hε
  have htrunc : Tendsto (fun m : ℕ ↦ ∫ x, (g x - min (g x) (m : ℝ)) ∂π) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence g
      (fun m : ℕ ↦ show AEStronglyMeasurable (fun x ↦ g x - min (g x) (m : ℝ)) π from
        (hg_meas.sub (hg_meas.min measurable_const)).aestronglyMeasurable)
      Measure.integrable_toReal_rnDeriv (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        linarith [le_min (ENNReal.toReal_nonneg (a := ν.rnDeriv π x)) (Nat.cast_nonneg m)])
      (ae_of_all _ fun x ↦ let ⟨M, hM⟩ := exists_nat_ge (g x)
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ by
          dsimp only; rw [min_eq_left (hM.trans (Nat.cast_le.mpr hm)), sub_self]⟩))
    rwa [integral_zero] at h
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htrunc (ε / 4) (by linarith)
  have hm' := hm m le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (min_le_left _ _))] at hm'
  let gm : ℝ → ℝ := fun x ↦ min (g x) (m : ℝ)
  have hgm_lp : MemLp gm 2 π := MemLp.of_bound (hg_meas.min measurable_const).aestronglyMeasurable
    m (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min ENNReal.toReal_nonneg (Nat.cast_nonneg m))]
      exact min_le_right _ _)
  set c : ℝ := ∫ x, gm x ∂π
  let f₀ : Lp ℝ 2 π := hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c)
  have hf₀_mean : ∫ x, f₀ x ∂π = 0 := by
    rw [integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub (hgm_lp.toLp gm) _, MemLp.coeFn_toLp hgm_lp,
          MemLp.coeFn_toLp (memLp_const c)] with x hsub h1 h2; rw [hsub, Pi.sub_apply, h1, h2]),
      integral_sub (hgm_lp.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul, sub_self]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_pow_markovOp_rwmhKernel_zero hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas
      hh_symm hh_prob hη hkh hh_lb hf₀_mean)) (ε / 4) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN_n := hN n hn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg,
    abs_of_nonneg (norm_nonneg _)] at hN_n ⊢
  have := tvDist_pow_comp_le_trunc_add_norm_general hrev hν m n hgm_lp; linarith

private lemma rwmh_rejectionProb_lt_one_on_support
    (hf_meas : Measurable f) (hS_conn : IsConnected {x : ℝ | 0 < f x})
    {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (ha₀ : 0 < f a₀) (hb₀ : 0 < f b₀)
    (hh_meas : Measurable h) (hh_symm : ∀ z, h (-z) = h z)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    {η k_h : ℝ} (hη : 0 < η) (hkh : 0 < k_h) (hh_lb : ∀ z, |z| ≤ η → k_h ≤ h z)
    {x : ℝ} (hx : 0 < f x) :
    let p : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
    let Q : ℝ → ℝ → ℝ≥0∞ := fun z w ↦ ENNReal.ofReal (rwmhProposalDensity h z w)
    acceptRejectRejectionProb (proposalDensityKernel volume Q) (mhAcceptProb p Q) x < 1 := by
  intro p Q
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (measurable_uncurry_rwmhProposalDensity hh_meas).ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hf_meas.ennreal_ofReal hQ_meas
  have := isMarkovKernel_proposalDensityKernel volume hQ_meas
    (lintegral_rwmhProposalDensity_eq_one hh_prob)
  rw [acceptRejectRejectionProb_eq_one_sub _ hα_meas x (mhAcceptProb_le_one p Q x),
    proposalDensityKernel_apply volume hQ_meas x,
    lintegral_withDensity_eq_lintegral_mul volume hQ_meas.of_uncurry_left hα_meas.of_uncurry_left]
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero fun h0 ↦ ?_
  obtain ⟨u, v, huv, hI_sub, hI_near⟩ :
      ∃ u v : ℝ, u < v ∧ Icc u v ⊆ {t : ℝ | 0 < f t} ∧ ∀ y ∈ Icc u v, |y - x| ≤ η := by
    by_cases hxb : x < b₀
    · refine ⟨x, min b₀ (x + η), lt_min hxb (by linarith),
        (Icc_subset_Icc le_rfl (min_le_left _ _)).trans (hS_conn.Icc_subset hx hb₀),
        fun y hy ↦ abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2, min_le_right b₀ (x + η)]⟩⟩
    · refine ⟨max a₀ (x - η), x, max_lt (lt_of_lt_of_le hab₀ (not_lt.mp hxb)) (by linarith),
        (Icc_subset_Icc (le_max_left _ _) le_rfl).trans (hS_conn.Icc_subset ha₀ hx),
        fun y hy ↦ abs_le.mpr ⟨by linarith [hy.1, le_max_right a₀ (x - η)], by linarith [hy.2]⟩⟩
  have hnull : volume (Icc u v) = 0 :=
    measure_mono_null (fun y hy ↦ show ¬ (Q x y * mhAcceptProb p Q x y = 0) from fun hzero ↦ by
      have hq_pos : 0 < Q x y :=
        ENNReal.ofReal_pos.mpr (hkh.trans_le (hh_lb (y - x) (hI_near y hy)))
      have hq_rev : 0 < Q y x := by
        rwa [show Q y x = Q x y from
          congrArg ENNReal.ofReal (rwmhProposalDensity_symm hh_symm y x)]
      have hmin : 0 < min (p x * Q x y) (p y * Q y x) :=
        lt_min (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hx).ne' hq_pos.ne')
          (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hI_sub hy)).ne' hq_rev.ne')
      rw [← mul_mhAcceptProb_eq_min (π := p) (q := Q) (θ := x) (θ' := y)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc, hzero,
        mul_zero] at hmin
      exact lt_irrefl 0 hmin)
      (ae_iff.mp ((lintegral_eq_zero_iff (hQ_meas.of_uncurry_left.mul
        hα_meas.of_uncurry_left)).mp h0))
  rw [Real.volume_Icc] at hnull; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' hnull

private lemma exists_pow_rwmhKernel_comp_eq_rejection_add_ac
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hh_meas : Measurable h) (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    {μ₀ : Measure ℝ} (hμ₀_supp : ∀ᵐ x ∂μ₀, 0 < f x) (m : ℕ) :
    let p : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
    let Q : ℝ → ℝ → ℝ≥0∞ := fun z w ↦ ENNReal.ofReal (rwmhProposalDensity h z w)
    let r : ℝ → ℝ≥0∞ :=
      acceptRejectRejectionProb (proposalDensityKernel volume Q) (mhAcceptProb p Q)
    ∃ ν : Measure ℝ,
      (rwmhKernel f h ^ m : Kernel ℝ ℝ) ∘ₘ μ₀ = μ₀.withDensity (fun x ↦ r x ^ m) + ν ∧
        ν ≪ normalizedDensityMeasure volume p := by
  intro p Q r
  have hp_meas : Measurable p := hf_meas.ennreal_ofReal
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (measurable_uncurry_rwmhProposalDensity hh_meas).ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hp_meas hQ_meas
  have := isMarkovKernel_proposalDensityKernel volume hQ_meas
    (lintegral_rwmhProposalDensity_eq_one hh_prob)
  have := isMarkovKernel_rwmhKernel hf_meas hh_meas hh_prob
  have hr_meas : Measurable r := measurable_acceptRejectRejectionProb _ hα_meas
  have hS_ac_π := volume_restrict_support_ac_target hf_meas hf_nn hf_int
  let κ_acc : Kernel ℝ ℝ := Kernel.withDensity (proposalDensityKernel volume Q) (mhAcceptProb p Q)
  let κ_rej : Kernel ℝ ℝ := Kernel.withDensity Kernel.id (fun x _ ↦ r x)
  have hrej_comp : ∀ α : Measure ℝ, κ_rej ∘ₘ α = α.withDensity r := fun α ↦ by
    ext s hs
    rw [Measure.bind_apply hs κ_rej.aemeasurable, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.withDensity_apply _ (show Measurable (Function.uncurry fun x (_ : ℝ) ↦ r x) from
        hr_meas.comp measurable_fst) x, Kernel.id_apply, withDensity_apply _ hs, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.dirac_apply' x hs]
    by_cases hx : x ∈ s <;> simp [hx]
  have hacc_ac : ∀ (α : Measure ℝ), (∀ᵐ x ∂α, 0 < f x) →
      κ_acc ∘ₘ α ≪ volume.restrict {x : ℝ | 0 < f x} := fun α hα_supp ↦
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.restrict_apply hs] at h0; rw [Measure.bind_apply hs κ_acc.aemeasurable]
      refine (lintegral_eq_zero_iff (κ_acc.measurable_coe hs)).mpr ?_
      filter_upwards [hα_supp] with x hfx; dsimp only [κ_acc, Pi.zero_apply]
      rw [Kernel.withDensity_apply _ hα_meas x, proposalDensityKernel_apply volume hQ_meas x,
        withDensity_apply _ hs, setLIntegral_withDensity_eq_setLIntegral_mul volume
          hQ_meas.of_uncurry_left hα_meas.of_uncurry_left hs]
      have hS_meas : MeasurableSet {t : ℝ | 0 < f t} := measurableSet_lt measurable_const hf_meas
      rw [setLIntegral_inter_add_diff_eq hs hS_meas, setLIntegral_measure_zero _ _ h0, zero_add]
      refine (setLIntegral_eq_zero_iff (hs.diff hS_meas)
        (hQ_meas.of_uncurry_left.mul hα_meas.of_uncurry_left)).mpr (ae_of_all _ fun y ⟨_, hyS⟩ ↦ ?_)
      have hpy : p y = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp hyS)
      by_cases hq0 : Q x y = 0
      · simp [hq0]
      · have hfwd : p x * Q x y ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hfx).ne' hq0
        simp [mhAcceptProb_of_mul_ne_zero hfwd, hpy]
  have hinv_π := invariant_rwmhKernel hf_meas hh_meas hh_prob
  induction m with
  | zero => exact ⟨0, by simp [Kernel.one_def], Measure.AbsolutelyContinuous.zero _⟩
  | succ m ih =>
    obtain ⟨ν, hdecomp, hν_ac⟩ := ih
    have hwd_supp : ∀ᵐ x ∂(μ₀.withDensity (fun x ↦ r x ^ m)), 0 < f x :=
      ae_iff.mpr ((withDensity_absolutelyContinuous μ₀ _) (ae_iff.mp hμ₀_supp))
    refine ⟨κ_acc ∘ₘ (μ₀.withDensity (fun x ↦ r x ^ m)) + rwmhKernel f h ∘ₘ ν, ?_,
      ((hacc_ac _ hwd_supp).trans hS_ac_π).add_left
        (hinv_π.def ▸ hν_ac.comp_right (rwmhKernel f h))⟩
    have h1 : rwmhKernel f h ∘ₘ (μ₀.withDensity (fun x ↦ r x ^ m)) =
        κ_acc ∘ₘ (μ₀.withDensity (fun x ↦ r x ^ m)) + μ₀.withDensity (fun x ↦ r x ^ (m + 1)) := by
      rw [rwmhKernel_def, mhKernel_def, acceptRejectKernel_eq _ hα_meas, Measure.add_comp,
        hrej_comp, ← withDensity_mul _ (hr_meas.pow_const m) hr_meas]
      congr 2; ext x; rw [Pi.mul_apply, pow_succ]
    rw [show rwmhKernel f h ^ (m + 1) = rwmhKernel f h ∘ₖ (rwmhKernel f h ^ m) by
      rw [Nat.add_comm m 1, Kernel.pow_add (rwmhKernel f h) 1 m, pow_one],
      ← Measure.comp_assoc, hdecomp, Measure.comp_add, h1]; abel

include hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob hη hkh hh_lb in
/-- **Total-variation ergodicity for connected-support 1D RWMH** from any initial probability
measure $\mu_0$ supported on $\{x \mid f(x) > 0\}$. -/
theorem tendsto_tvDist_pow_rwmhKernel_comp_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀_supp : ∀ᵐ x ∂μ₀, 0 < f x) :
    Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) ∘ₘ μ₀)
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)))) atTop (𝓝 0) := by
  have := isProbabilityMeasure_target_of_connected hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
  have := isMarkovKernel_rwmhKernel hf_meas hh_meas hh_prob
  let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let Q : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (rwmhProposalDensity h x y)
  set π := normalizedDensityMeasure volume p; set κ : Kernel ℝ ℝ := rwmhKernel f h
  let r : ℝ → ℝ≥0∞ := acceptRejectRejectionProb (proposalDensityKernel volume Q) (mhAcceptProb p Q)
  have := isMarkovKernel_proposalDensityKernel volume
    (measurable_uncurry_rwmhProposalDensity hh_meas).ennreal_ofReal
    (lintegral_rwmhProposalDensity_eq_one hh_prob)
  have hr_meas : Measurable r := measurable_acceptRejectRejectionProb _
    (measurable_uncurry_mhAcceptProb hf_meas.ennreal_ofReal
      (measurable_uncurry_rwmhProposalDensity hh_meas).ennreal_ofReal)
  have hr_le1 : ∀ x, r x ≤ 1 := fun x ↦ by
    rw [show r x = ∫⁻ y, (1 - mhAcceptProb p Q x y) ∂(proposalDensityKernel volume Q x) from rfl]
    exact (lintegral_mono fun _ ↦ tsub_le_self).trans_eq (by simp [measure_univ])
  have hrej_tend : Tendsto (fun m : ℕ ↦ ∫⁻ x, r x ^ m ∂μ₀) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (μ := μ₀) (fun _ ↦ (1 : ℝ≥0∞))
      (fun m ↦ hr_meas.pow_const m) (fun _ ↦ ae_of_all _ fun x ↦ pow_le_one₀ bot_le (hr_le1 x))
      (by simp) (hμ₀_supp.mono fun _ hx ↦ ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (rwmh_rejectionProb_lt_one_on_support hf_meas hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob
          hη hkh hh_lb hx))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hrej_tend).2
    (ENNReal.ofReal (min (ε / 4) (1 / 2)))
    (ENNReal.ofReal_pos.mpr (lt_min (by linarith) (by norm_num))))
  obtain ⟨νm, hdecomp, hνm_ac⟩ :=
    exists_pow_rwmhKernel_comp_eq_rejection_add_ac hf_meas hf_nn hf_int hh_meas hh_prob hμ₀_supp m
  set ρm : Measure ℝ := μ₀.withDensity (fun x ↦ r x ^ m)
  have hρm_univ : ρm univ < ENNReal.ofReal (min (ε / 4) (1 / 2)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hm m le_rfl
  have hsum : ρm univ + νm univ = 1 := by
    simpa [measure_univ] using (congrArg (fun M : Measure ℝ ↦ M univ) hdecomp).symm
  have hνm_le : νm univ ≤ 1 := le_add_self.trans_eq hsum
  have hνm_ne : νm univ ≠ 0 := fun h0 ↦
    (hρm_univ.trans_le ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      (ENNReal.ofReal_le_one.mpr (by norm_num)))).ne (by simpa [h0] using hsum)
  let νtilde : Measure ℝ := (νm univ)⁻¹ • νm
  have : IsProbabilityMeasure νtilde := ⟨by
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hνm_ne (ne_top_of_le_ne_top ENNReal.one_ne_top hνm_le)]⟩
  have htv_m : tvDist ((κ ^ m : Kernel ℝ ℝ) ∘ₘ μ₀) νtilde < ε / 2 := by
    have hetv : etvDist ((κ ^ m : Kernel ℝ ℝ) ∘ₘ μ₀) νtilde ≤ 2 * ρm univ := by
      rw [etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]; intro A _
      rw [hdecomp, add_apply]
      refine (add_le_add (measure_mono (subset_univ A)) ?_).trans_eq (add_comm _ _)
      rw [smul_apply, smul_eq_mul]
      exact (one_mul _).symm.trans_le (mul_le_mul_left (ENNReal.one_le_inv.mpr hνm_le) _)
    have hlt : 2 * ρm univ < ENNReal.ofReal (ε / 2) :=
      (ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hρm_univ).trans_le
        ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) 2).trans_eq (by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring))
    simpa [ENNReal.toReal_ofReal (half_pos hε).le, tvDist] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hetv.trans_lt hlt)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_tvDist_pow_rwmhKernel_comp_zero_of_ac hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
      hh_meas hh_symm hh_prob hη hkh hh_lb (ν := νtilde) (hνm_ac.smul_left (νm univ)⁻¹))
    (ε / 2) (half_pos hε)
  refine ⟨m + K, fun n hn ↦ ?_⟩
  have hK_n := hK (n - m) (Nat.le_sub_of_add_le' hn)
  have htri : tvDist ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) π ≤
      tvDist ((κ ^ m : Kernel ℝ ℝ) ∘ₘ μ₀) νtilde +
        tvDist ((κ ^ (n - m) : Kernel ℝ ℝ) ∘ₘ νtilde) π := by
    rw [show (κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀ = (κ ^ (n - m) : Kernel ℝ ℝ) ∘ₘ ((κ ^ m : Kernel ℝ ℝ) ∘ₘ μ₀)
      by rw [Measure.comp_assoc, ← Kernel.pow_add, Nat.sub_add_cancel (by omega)]]
    exact (tvDist_triangle ..).trans (add_le_add_left
      (tvDist_comp_le (κ ^ (n - m) : Kernel ℝ ℝ) (measure_univ.trans measure_univ.symm)) _)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hK_n ⊢; linarith

include hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob hη hkh hh_lb in
/-- **Pointwise total-variation ergodicity on $\{x \mid f(x) > 0\}$**:
from every $x \in \{f > 0\}$, $\mathrm{tvDist}(\mathrm{rwmhKernel}(f, h)^n(x, \cdot), \pi) \to 0$.
-/
theorem tendsto_tvDist_pow_rwmhKernel_apply_zero {x₀ : ℝ} (hx₀ : 0 < f x₀) :
    Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) x₀)
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)))) atTop (𝓝 0) := by
  have hsupp : ∀ᵐ x ∂Measure.dirac x₀, 0 < f x := by
    rw [ae_iff]; change Measure.dirac x₀ {x : ℝ | 0 < f x}ᶜ = 0
    rw [Measure.dirac_apply' x₀ (measurableSet_lt measurable_const hf_meas).compl]; simp [hx₀]
  exact (tendsto_tvDist_pow_rwmhKernel_comp_zero hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
    hh_meas hh_symm hh_prob hη hkh hh_lb hsupp).congr fun _ ↦
      congrArg (tvDist · _) (Measure.dirac_bind (Kernel.measurable _) x₀)

include hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob hη hkh hh_lb in
/-- **Harris recurrence on the connected support $\{x \mid f(x) > 0\}$** for 1D RWMH. -/
theorem isHarrisRecurrentOn_rwmhKernel [IsMarkovKernel (rwmhKernel f h)] :
    (rwmhKernel f h).IsHarrisRecurrentOn
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) {x : ℝ | 0 < f x} := by
  have := isProbabilityMeasure_target_of_connected hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
  exact Kernel.isHarrisRecurrentOn_of_tendsto_tvDist
    (invariant_rwmhKernel hf_meas hh_meas hh_prob) (target_ae_mem_support hf_meas)
    fun _ hx ↦ tendsto_tvDist_pow_rwmhKernel_apply_zero hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
      hh_meas hh_symm hh_prob hη hkh hh_lb hx

include hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm hh_prob hη hkh hh_lb in
/-- **Total-variation ergodicity, Harris recurrence, and Rosenblatt $\alpha$-mixing** for 1D
Random-Walk Metropolis–Hastings with connected support $\{f > 0\}$ and locally positive even
proposal density $h$. -/
theorem rwmhKernel_harris_ergodic_mixing [IsMarkovKernel (rwmhKernel f h)] :
    let π := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))
    (rwmhKernel f h).IsReversible π ∧
    (rwmhKernel f h).Invariant π ∧
    (∀ x : ℝ, 0 < f x → Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) x) π)
      atTop (𝓝 0)) ∧
    (rwmhKernel f h).IsHarrisRecurrentOn π {x : ℝ | 0 < f x} ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ (k : ℕ) {A B : Set (ℕ → ℝ)},
      MeasurableSet[Filtration.piLE k] A →
      MeasurableSet[tailFamily (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (k + r)] B →
      |(markovChainLaw π (rwmhKernel f h)).real (A ∩ B) -
        (markovChainLaw π (rwmhKernel f h)).real A *
          (markovChainLaw π (rwmhKernel f h)).real B| ≤ ε) := by
  intro π
  have := isProbabilityMeasure_target_of_connected hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
  have hinv := invariant_rwmhKernel hf_meas hh_meas hh_prob
  have htv : ∀ x : ℝ, 0 < f x →
      Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) x) π) atTop (𝓝 0) :=
    fun _ hx ↦ tendsto_tvDist_pow_rwmhKernel_apply_zero hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀
      hh_meas hh_symm hh_prob hη hkh hh_lb hx
  exact ⟨isReversible_rwmhKernel hf_meas hh_meas, hinv, htv,
    isHarrisRecurrentOn_rwmhKernel hf_meas hf_nn hf_int hS_conn hab₀ ha₀ hb₀ hh_meas hh_symm
      hh_prob hη hkh hh_lb,
    bradley_alpha_mixing_of_ae_tendsto_tvDist hinv ((target_ae_mem_support hf_meas).mono htv)⟩

end ConnectedSupportRWMH

/-! ### 6. Concrete Positive Witness: Exponential Target with Uniform Random-Walk Proposal -/

section Witness

/-- **Non-vacuous witness**: the exponential target $f(x) = \mathbf{1}_{x > 0} e^{-x}$ and uniform
proposal $h(z) = \frac{1}{2}\mathbf{1}_{|z| \le 1}$ satisfy small-set minorization, pointwise TV
ergodicity on $(0, \infty)$, and Harris recurrence on $(0, \infty)$. -/
theorem rwmhKernel_exp_unif_witness :
    let f : ℝ → ℝ := Set.indicator (Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x))
    let h : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ))
    let π := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))
    IsMarkovKernel (rwmhKernel f h) ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) x) π)
      atTop (𝓝 0)) ∧
    (∃ (_ : IsMarkovKernel (rwmhKernel f h)),
      (rwmhKernel f h).IsHarrisRecurrentOn π (Ioi (0 : ℝ))) ∧
    IsSmallSetDoeblinMinorized (rwmhKernel f h) (Icc (4 / 3 : ℝ) (5 / 3))
      ((1 / 3) * (1 / 2) * (Real.exp (-2) / Real.exp (-1)))
      (TauCeti.Probability.uniformMeasure (4 / 3) (5 / 3)) := by
  intro f h π
  have hf_meas : Measurable f :=
    (Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi
  have hh_meas : Measurable h := measurable_const.indicator measurableSet_Icc
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    by_cases hx : 0 < x <;> simp [f, hx, (Real.exp_pos _).le]
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa [one_mul] using integrableOn_exp_neg_Ioi (0 : ℝ)
  have hS_eq : {x : ℝ | 0 < f x} = Ioi (0 : ℝ) := by
    ext x; by_cases hx : 0 < x <;> simp [f, hx, Real.exp_pos]
  have hS_conn : IsConnected {x : ℝ | 0 < f x} := hS_eq ▸ isConnected_Ioi
  have hh_symm : ∀ z, h (-z) = h z := fun z ↦ by
    by_cases hz : z ∈ Icc (-1 : ℝ) 1
    · simp [h, hz, show -z ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hz.2], by linarith [hz.1]⟩]
    · simp [h, hz, show -z ∉ Icc (-1 : ℝ) 1 from
        fun hm ↦ hz ⟨by linarith [hm.2], by linarith [hm.1]⟩]
  have hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1 := by
    rw [show (fun z : ℝ ↦ ENNReal.ofReal (h z)) =
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) from
      funext fun z ↦ by by_cases hz : z ∈ Icc (-1 : ℝ) 1 <;> simp [h, hz],
      lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hh_lb : ∀ z, |z| ≤ (1 / 3 : ℝ) → (1 / 2 : ℝ) ≤ h z := fun z hz ↦ by
    have := abs_le.mp hz; simp [h, show z ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩]
  have hM : IsMarkovKernel (rwmhKernel f h) := isMarkovKernel_rwmhKernel hf_meas hh_meas hh_prob
  have hbd : ∀ t ∈ Icc (1 : ℝ) 2, Real.exp (-2) ≤ f t ∧ f t ≤ Real.exp (-1) := fun t ht ↦ by
    rw [show f t = Real.exp (-t) from indicator_of_mem (lt_of_lt_of_le zero_lt_one ht.1) _]
    exact ⟨Real.exp_le_exp.mpr (by linarith [ht.2]), Real.exp_le_exp.mpr (by linarith [ht.1])⟩
  refine ⟨hM, fun x hx ↦ tendsto_tvDist_pow_rwmhKernel_apply_zero hf_meas hf_nn hf_int hS_conn
      (a₀ := 1) (b₀ := 2) (by norm_num) (by simp [f, Real.exp_pos]) (by simp [f, Real.exp_pos])
      hh_meas hh_symm hh_prob (η := 1 / 3) (k_h := 1 / 2) (by norm_num) (by norm_num) hh_lb
      (by simp [f, hx, Real.exp_pos]),
    ⟨hM, hS_eq ▸ isHarrisRecurrentOn_rwmhKernel hf_meas hf_nn hf_int hS_conn (a₀ := 1) (b₀ := 2)
      (by norm_num) (by simp [f, Real.exp_pos]) (by simp [f, Real.exp_pos]) hh_meas hh_symm
      hh_prob (η := 1 / 3) (k_h := 1 / 2) (by norm_num) (by norm_num) hh_lb⟩, by
    convert isSmallSetDoeblinMinorized_rwmhKernel hf_meas hh_meas hh_symm
      (a := 1) (b := 2) (m := Real.exp (-2)) (M := Real.exp (-1)) (k_h := 1 / 2)
      (by norm_num) (Real.exp_pos _) (Real.exp_le_exp.mpr (by norm_num)) (by norm_num) hbd
      (fun z hz ↦ hh_lb z (by linarith)) using 2 <;> norm_num⟩

end Witness

end ProbabilityTheory

end
