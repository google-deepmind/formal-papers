module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import Mathlib.Order.LiminfLimsup

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strong Solutions, Itô Calculus, and Lyapunov Bounds for Locally Lipschitz SDEs

This module develops the strong $L^2$ solution framework, non-autonomous $C^2$ Itô formula,
localized nonnegative Lyapunov expectation inequalities, and base-case (under standard Lean axioms)
and
sharpness witnesses for finite-dimensional multivariate Itô stochastic differential equations
$$\mathrm{d}U_t = f(t, U_t)\,\mathrm{d}t + \sum_{k=1}^m \sigma_k(t, U_t)\,\mathrm{d}W^{(k)}_t,
  \qquad U_0 = \xi_0,$$
driven by a finite family of mutually independent continuous filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ W P` on a raw filtration `ℱ`:

1. **Strong $L^2$ SDE solutions on $[0, T]$ and $[0, \infty)$**:
   `ProbabilityTheory.IsStrongItoSDESolutionOn` and `ProbabilityTheory.IsStrongItoSDESolution`,
   simultaneous pathwise integral representation (`ae_forall_le_eq`), and horizon restriction
   (`mono_horizon`).
2. **Time-space $C^2$ Itô formula and trace-Hessian generator**:
   `ProbabilityTheory.itoHessianMatrix`, `ProbabilityTheory.itoGeneratorMatrix`,
   `ProbabilityTheory.trace_mul_itoHessianMatrix_eq_sum_fderiv`,
   `ProbabilityTheory.IsStrongItoSDESolutionOn.ito_formula_contDiff`, and
   `ProbabilityTheory.IsStrongItoSDESolutionOn.ito_formula_timeSpace_contDiff`.
3. **Localized nonnegative $C^2$ Lyapunov expectation and Cesàro $\limsup$ bounds**:
   `ProbabilityTheory.IsStrongItoSDESolutionOn.integral_setIntegral_le_of_lyapunov` and
   `ProbabilityTheory.IsStrongItoSDESolution.limsup_cesaro_le_of_lyapunov`.
4. **Bridge from autonomous globally Lipschitz Itô SDE solutions**:
   `ProbabilityTheory.IsMultidimItoSDESolution.isStrongItoSDESolution`.

## Main declarations

* `ProbabilityTheory.IsStrongItoSDESolutionOn`, `ProbabilityTheory.IsStrongItoSDESolution`.
* `ProbabilityTheory.itoHessianMatrix`, `ProbabilityTheory.itoGeneratorMatrix`,
  `ProbabilityTheory.trace_mul_itoHessianMatrix_eq_sum_fderiv`.
* `ProbabilityTheory.IsStrongItoSDESolutionOn.ito_formula_contDiff`,
  `ProbabilityTheory.IsStrongItoSDESolutionOn.ito_formula_timeSpace_contDiff`.
* `ProbabilityTheory.IsStrongItoSDESolutionOn.integral_setIntegral_le_of_lyapunov`,
  `ProbabilityTheory.IsStrongItoSDESolution.limsup_cesaro_le_of_lyapunov`.
* `ProbabilityTheory.IsMultidimItoSDESolution.isStrongItoSDESolution`.

## References

* Tomás Caraballo, Macarena Gómez-Mármol, Ignacio Roldán, *A Stochastic Model of Intracellular
  Calcium Concentrations*, arXiv:2609.13213 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology Matrix

namespace ProbabilityTheory

/-! ### 1. Independent Brownian Cross-Orthogonality and Measure Helpers -/

private lemma timeMeasure_eq_restrict_Ioc (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
  rw [nnvolume_def, timeMeasure_def]

private lemma nnvolume_restrict_Iic_eq_Ioc_aux (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc_aux]

private lemma integrableOn_Iic_iff_Ioc_aux {E : Type*} [NormedAddCommGroup E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc_aux]

private lemma ae_forall_Icc_of_rat_and_endpoints {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0} {F G : ℝ≥0 → Ω → ℝ}
    (hFc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F t ω) (Icc 0 T))
    (hGc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ G t ω) (Icc 0 T))
    (hfix : ∀ t ≤ T, F t =ᵐ[P] G t) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F t ω = G t ω := by
  have hQ : ∀ᵐ ω ∂P, ∀ q : ℚ, (hq0 : (0 : ℝ) ≤ (q : ℝ)) → (q : ℝ) ≤ (T : ℝ) →
      F ⟨q, hq0⟩ ω = G ⟨q, hq0⟩ ω := by
    rw [ae_all_iff]; intro q
    by_cases hq : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (T : ℝ)
    · filter_upwards [hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)] with ω hω _ _
      exact hω
    · exact .of_forall fun _ h0 hT ↦ False.elim (hq ⟨h0, hT⟩)
  filter_upwards [hFc, hGc, hfix 0 (zero_le : (0 : ℝ≥0) ≤ T), hfix T le_rfl, hQ]
    with ω hcF hcG h0 hT hq t ht
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0t | ht0
  · rw [← h0t]; exact h0
  rcases eq_or_lt_of_le ht with rfl | htT
  · exact hT
  have hseq : ∃ u : ℕ → ℚ, (∀ n, (0 : ℝ) < (u n : ℝ) ∧ (u n : ℝ) < (t : ℝ)) ∧
      Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hd := Rat.denseRange_cast (𝕜 := ℝ)
    have hmem : ∀ n : ℕ, ∃ q : ℚ,
        max (0 : ℝ) ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) := by
      intro n
      have hlt : max (0 : ℝ) ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (t : ℝ) :=
        max_lt (NNReal.coe_pos.mpr ht0) (sub_lt_self _ (by positivity))
      exact hd.exists_mem_open isOpen_Ioo ⟨(max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)) + (t : ℝ)) / 2,
        by constructor <;> linarith⟩
    choose u hu using hmem
    refine ⟨u, fun n ↦ ⟨(le_max_left _ _).trans_lt (hu n).1, (hu n).2⟩, ?_⟩
    have hlow : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (le_max_right _ _).trans (hu n).1.le) (fun n ↦ (hu n).2.le)
  obtain ⟨u, hu_mem, hu_lim⟩ := hseq
  let v : ℕ → ℝ≥0 := fun n ↦ ⟨u n, (hu_mem n).1.le⟩
  have hv_lim : Tendsto v atTop (𝓝 t) := NNReal.tendsto_coe.mp hu_lim
  have hv_Icc (n : ℕ) : v n ∈ Icc 0 T :=
    ⟨zero_le, NNReal.coe_le_coe.mp ((hu_mem n).2.le.trans htT.le)⟩
  have ht_Icc : t ∈ Icc 0 T := ⟨zero_le, ht⟩
  have hFv := (hcF t ht_Icc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv_lim, .of_forall hv_Icc⟩)
  have hGv := (hcG t ht_Icc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv_lim, .of_forall hv_Icc⟩)
  exact tendsto_nhds_unique hFv (hGv.congr fun n ↦ (hq (u n)
    (hu_mem n).1.le ((hu_mem n).2.le.trans htT.le)).symm)

/-! ### 2. Strong $L^2$ Solutions of Non-Autonomous Multivariate Itô SDEs -/

section StrongSDESolution

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- `IsStrongItoSDESolutionOn hB T f σ U₀ U` states that `U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)`
is a strong $L^2$ solution on `[0, T]` of the non-autonomous multivariate Itô SDE
$$\mathrm{d}U_t = f(t, U_t)\,\mathrm{d}t + \sum_{k=1}^m \sigma_k(t, U_t)\,\mathrm{d}W^{(k)}_t,
  \qquad U_0 = U_0,$$
driven by mutually independent filtered Brownian motions `W`: `U₀ ∈ L²(ℱ 0, P)`, `U` is strongly
predictable with `P`-almost surely continuous sample paths, `U t ∈ L²(P)` for every `t ≤ T`,
`U ∈ L²((0, T] × Ω; ℝ^d)`, the stopped diffusion coefficients belong to
`LocallyBrownianIntegrable ℱ P`, the drift trajectories are pathwise Lebesgue integrable on
`[0, T]`, and the Itô integral equation holds at every `t ≤ T` `P`-almost surely. -/
def IsStrongItoSDESolutionOn (hB : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U₀ : Ω → EuclideanSpace ℝ (Fin d)) (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  StronglyMeasurable[ℱ 0] U₀ ∧
    MemLp U₀ 2 P ∧
    IsStronglyPredictable ℱ U ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω)) ∧
    (∀ t ≤ T, MemLp (U t) 2 P) ∧
    MemLp (Function.uncurry U) 2 ((timeMeasure T).prod P) ∧
    (∀ (k : Fin m) (i : Fin d),
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0)) ∧
    (∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (f s (U s ω)).ofLp i) (Iic T) nnvolume) ∧
    ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ i : Fin d,
      (U t ω).ofLp i = (U₀ ω).ofLp i +
        (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω

/-- Definitional unfolding of `ProbabilityTheory.IsStrongItoSDESolutionOn`. -/
theorem isStrongItoSDESolutionOn_def (hB : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U₀ : Ω → EuclideanSpace ℝ (Fin d)) (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsStrongItoSDESolutionOn hB T f σ U₀ U =
      (StronglyMeasurable[ℱ 0] U₀ ∧
        MemLp U₀ 2 P ∧
        IsStronglyPredictable ℱ U ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω)) ∧
        (∀ t ≤ T, MemLp (U t) 2 P) ∧
        MemLp (Function.uncurry U) 2 ((timeMeasure T).prod P) ∧
        (∀ (k : Fin m) (i : Fin d),
          LocallyBrownianIntegrable ℱ P
            (fun s ω ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0)) ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (f s (U s ω)).ofLp i) (Iic T) nnvolume) ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ i : Fin d,
          (U t ω).ofLp i = (U₀ ω).ofLp i +
            (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
            multiLocalItoIntegral hB
              (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω) := rfl

/-- Characterization of `ProbabilityTheory.IsStrongItoSDESolutionOn`. -/
@[simp, grind =]
theorem isStrongItoSDESolutionOn_iff {hB : IsFilteredIndepPreBrownian ℱ W P} {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStrongItoSDESolutionOn hB T f σ U₀ U ↔
      StronglyMeasurable[ℱ 0] U₀ ∧
        MemLp U₀ 2 P ∧
        IsStronglyPredictable ℱ U ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω)) ∧
        (∀ t ≤ T, MemLp (U t) 2 P) ∧
        MemLp (Function.uncurry U) 2 ((timeMeasure T).prod P) ∧
        (∀ (k : Fin m) (i : Fin d),
          LocallyBrownianIntegrable ℱ P
            (fun s ω ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0)) ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (f s (U s ω)).ofLp i) (Iic T) nnvolume) ∧
        ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ i : Fin d,
          (U t ω).ofLp i = (U₀ ω).ofLp i +
            (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
            multiLocalItoIntegral hB
              (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω := Iff.rfl

/-- `IsStrongItoSDESolution hB f σ U₀ U` states that `U` is a global strong $L^2$ solution on every
compact horizon `[0, T]` (`T : ℝ≥0`). -/
def IsStrongItoSDESolution (hB : IsFilteredIndepPreBrownian ℱ W P)
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U₀ : Ω → EuclideanSpace ℝ (Fin d)) (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ T : ℝ≥0, IsStrongItoSDESolutionOn hB T f σ U₀ U

/-- Definitional unfolding of `ProbabilityTheory.IsStrongItoSDESolution`. -/
theorem isStrongItoSDESolution_def (hB : IsFilteredIndepPreBrownian ℱ W P)
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U₀ : Ω → EuclideanSpace ℝ (Fin d)) (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsStrongItoSDESolution hB f σ U₀ U =
      ∀ T : ℝ≥0, IsStrongItoSDESolutionOn hB T f σ U₀ U := rfl

/-- Characterization of `ProbabilityTheory.IsStrongItoSDESolution`. -/
@[simp, grind =]
theorem isStrongItoSDESolution_iff {hB : IsFilteredIndepPreBrownian ℱ W P}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStrongItoSDESolution hB f σ U₀ U ↔
      ∀ T : ℝ≥0, IsStrongItoSDESolutionOn hB T f σ U₀ U := Iff.rfl

section SolutionProjections

variable {hB : IsFilteredIndepPreBrownian ℱ W P} {T : ℝ≥0}
  {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Initial condition `U₀` of a strong SDE solution on `[0, T]` is `ℱ 0`-strongly measurable. -/
theorem IsStrongItoSDESolutionOn.stronglyMeasurable_init
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) : StronglyMeasurable[ℱ 0] U₀ := hU.1

/-- Initial condition `U₀` of a strong SDE solution on `[0, T]` belongs to `L²(P)`. -/
theorem IsStrongItoSDESolutionOn.memLp_init
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) : MemLp U₀ 2 P := hU.2.1

/-- Strong predictability of a strong SDE solution on `[0, T]`. -/
theorem IsStrongItoSDESolutionOn.isStronglyPredictable
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) : IsStronglyPredictable ℱ U := hU.2.2.1

/-- Adaptedness of a strong SDE solution on `[0, T]`. -/
theorem IsStrongItoSDESolutionOn.adapted
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) : Adapted ℱ U :=
  fun t ↦ (hU.isStronglyPredictable.stronglyAdapted t).measurable

/-- Almost sure sample-path continuity of a strong SDE solution on `[0, T]`. -/
theorem IsStrongItoSDESolutionOn.ae_continuous
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω) := hU.2.2.2.1

/-- Marginal `L²(P)` integrability of `U t` for every `t ≤ T`. -/
theorem IsStrongItoSDESolutionOn.memLp
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (U t) 2 P := hU.2.2.2.2.1 t ht

/-- Product-space $\mathcal{M}^2([0, T]; \mathbb{R}^d)$ integrability of `U`. -/
theorem IsStrongItoSDESolutionOn.memLp_timeMeasure
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) :
    MemLp (Function.uncurry U) 2 ((timeMeasure T).prod P) := hU.2.2.2.2.2.1

/-- Local Brownian integrability of the stopped diffusion coordinates on `[0, T]`. -/
theorem IsStrongItoSDESolutionOn.locallyBrownianIntegrable_diff
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) (k : Fin m) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0) :=
  hU.2.2.2.2.2.2.1 k i

/-- Pathwise Lebesgue integrability on `[0, T]` of the drift coordinates. -/
theorem IsStrongItoSDESolutionOn.ae_integrableOn_drift
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) (i : Fin d) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (f s (U s ω)).ofLp i) (Iic T) nnvolume :=
  hU.2.2.2.2.2.2.2.1 i

/-- Fixed-time `P`-almost-sure coordinatewise integral equation for `t ≤ T`. -/
theorem IsStrongItoSDESolutionOn.ae_eq_at
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, ∀ i : Fin d,
      (U t ω).ofLp i = (U₀ ω).ofLp i +
        (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω :=
  hU.2.2.2.2.2.2.2.2 t ht

/-- At `t = 0`, a strong SDE solution satisfies `U 0 =ᵐ[P] U₀`. -/
theorem IsStrongItoSDESolutionOn.zero_ae_eq
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) :
    U 0 =ᵐ[P] U₀ := by
  have h0 := hU.ae_eq_at (zero_le : (0 : ℝ≥0) ≤ T)
  have hM0 : ∀ i : Fin d,
      multiLocalItoIntegral hB
        (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) 0 =ᵐ[P] 0 :=
    fun i ↦ hB.multiLocalItoIntegral_zero_time_ae_eq hcW
      (fun k ↦ hU.locallyBrownianIntegrable_diff k i)
  filter_upwards [h0, ae_all_iff.mpr hM0] with ω hω hM
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  have hi := hω i
  have hMi : multiLocalItoIntegral hB
      (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) 0 ω = 0 := hM i
  simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero, hMi] at hi
  exact hi

/-- Simultaneous `P`-almost-sure coordinatewise integral representation across all `t ≤ T`. -/
theorem IsStrongItoSDESolutionOn.ae_forall_le_eq
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      (U t ω).ofLp i = (U₀ ω).ofLp i +
        (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω := by
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      (U t ω).ofLp i = (U₀ ω).ofLp i +
        (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω := by
    intro i
    let M := multiLocalItoIntegral hB
      (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0)
    have hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) :=
      hB.ae_continuous_multiLocalItoIntegral hcW
        (fun k ↦ hU.locallyBrownianIntegrable_diff k i)
    have hRHS_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ (U₀ ω).ofLp i +
        (∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) + M t ω) (Icc 0 T) := by
      filter_upwards [ae_continuousOn_vector_ito_rhs hMc (hU.ae_integrableOn_drift i)] with ω hc
      have hc' : ContinuousOn (fun t ↦ (U₀ ω).ofLp i +
          (M t ω + ∫ s in Iic t, (f s (U s ω)).ofLp i ∂nnvolume)) (Icc 0 T) :=
        continuousOn_const.add hc
      refine hc'.congr fun t _ ↦ ?_
      dsimp only
      rw [integral_Iic_eq_Ioc_aux]; ring
    have hLHS_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ (U t ω).ofLp i) (Icc 0 T) := by
      filter_upwards [hU.ae_continuous] with ω hc
      exact ((EuclideanSpace.proj i).continuous.comp hc).continuousOn
    exact ae_forall_Icc_of_rat_and_endpoints hLHS_cont hRHS_cont
      fun t ht ↦ (hU.ae_eq_at ht).mono fun ω hω ↦ hω i
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t ht i
  exact hω i t ht

/-- Restricting a strong $L^2$ SDE solution from `[0, T₂]` to `[0, T₁]` (`T₁ ≤ T₂`). -/
theorem IsStrongItoSDESolutionOn.mono_horizon
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (hU : IsStrongItoSDESolutionOn hB T₂ f σ U₀ U) :
    IsStrongItoSDESolutionOn hB T₁ f σ U₀ U := by
  have := hB.isProbabilityMeasure
  have hfun_eq (k : Fin m) (i : Fin d) :
      (fun t (ω : Ω) ↦ if t ≤ T₁ then (if t ≤ T₂ then (σ k t (U t ω)).ofLp i else 0) else 0) =
      fun t ω ↦ if t ≤ T₁ then (σ k t (U t ω)).ofLp i else 0 := by
    ext t ω
    by_cases ht : t ≤ T₁
    · simp [ht, ht.trans hT]
    · simp [ht]
  refine ⟨hU.stronglyMeasurable_init, hU.memLp_init, hU.isStronglyPredictable, hU.ae_continuous,
    fun t ht ↦ hU.memLp (ht.trans hT), ?_, ?_, ?_, ?_⟩
  · have hle : timeMeasure T₁ ≤ timeMeasure T₂ := by
      rw [timeMeasure_eq_restrict_Ioc, timeMeasure_eq_restrict_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc_right hT) le_rfl
    exact hU.memLp_timeMeasure.mono_measure (Measure.prod_mono hle le_rfl)
  · intro k i
    have h := (hU.locallyBrownianIntegrable_diff k i).ite_le_const T₁
    rwa [hfun_eq k i] at h
  · intro i
    exact (hU.ae_integrableOn_drift i).mono fun ω hω ↦ hω.mono_set (Iic_subset_Iic.mpr hT)
  · intro t ht
    have hdiff (k : Fin m) (i : Fin d) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T₂ then (σ k s (U s ω')).ofLp i else 0) t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T₁ then (σ k s (U s ω')).ofLp i else 0) t := by
      let H₂ := fun s ω' ↦ if s ≤ T₂ then (σ k s (U s ω')).ofLp i else 0
      let H₁ := fun s ω' ↦ if s ≤ T₁ then (σ k s (U s ω')).ofLp i else 0
      have hH₂ := hU.locallyBrownianIntegrable_diff k i
      have hH₁ : LocallyBrownianIntegrable ℱ P H₁ := by
        have h := hH₂.ite_le_const T₁
        dsimp only [H₂] at h
        rwa [hfun_eq k i] at h
      have hsub := (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hcW k)
        hH₂ hH₁
      have hzero := (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_zero_on_event_ae
        (hcW k) (hH₂.sub hH₁) t
      filter_upwards [hsub.ae_eq_eval t, hzero] with ω hsubω hzω
      have h0 : (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H₂ - H₁) t ω = 0 :=
        hzω fun s hs ↦ by
          have hs1 : s ≤ T₁ := hs.2.trans ht
          dsimp only [Pi.sub_apply, H₂, H₁]
          rw [ite_eq_left (hs1.trans hT), ite_eq_left hs1, sub_self]
      linarith [show (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H₂ - H₁) t ω =
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral H₂ t ω -
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral H₁ t ω from hsubω]
    filter_upwards [hU.ae_eq_at (ht.trans hT),
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hdiff k i] with ω hω hd i
    rw [hω i]; congr 1
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hd k i

/-- Simultaneous pure-drift coordinate integral equation on `[0, T]` when channel `i` has zero
diffusion across all Brownian coordinates. -/
theorem IsStrongItoSDESolutionOn.ae_forall_le_drift_coord_eq_of_zero_diff
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) (i : Fin d)
    (hσ0 : ∀ k s x, (σ k s x).ofLp i = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (U t ω).ofLp i = (U₀ ω).ofLp i + ∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume := by
  have hzero (k : Fin m) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) ≡ᵐ[P] 0 := by
    have heq : (fun s (ω' : Ω) ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) = 0 := by
      ext s ω'; simp [hσ0]
    rw [heq]
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hcW k)
  filter_upwards [hU.ae_forall_le_eq hcW, ae_all_iff.mpr hzero] with ω hω hz t ht
  rw [hω t ht i]
  have hsum : multiLocalItoIntegral hB
      (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω = 0 := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_eq_zero fun k _ ↦ hz k t
  rw [hsum, add_zero]

end SolutionProjections

/-- Simultaneous pure-drift coordinate integral representation across all `t : ℝ≥0` for a global
strong SDE solution when coordinate `i` has zero diffusion. -/
theorem IsStrongItoSDESolution.ae_forall_drift_coord_eq_of_zero_diff
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolution hB f σ U₀ U) (i : Fin d)
    (hσ0 : ∀ k s x, (σ k s x).ofLp i = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (U t ω).ofLp i = (U₀ ω).ofLp i + ∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume := by
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0),
      (U t ω).ofLp i = (U₀ ω).ofLp i + ∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume :=
    fun N ↦ (hU N).ae_forall_le_drift_coord_eq_of_zero_diff hcW i hσ0
  filter_upwards [ae_all_iff.mpr hN] with ω hω t
  obtain ⟨N, hN_gt⟩ := exists_nat_ge (t : ℝ)
  exact hω N t (NNReal.coe_le_coe.mp hN_gt)

end StrongSDESolution

/-! ### 3. Trace-Hessian Generator and Time-Space $C^2$ Itô Formula -/

section ItoFormulaAndGenerator

/-- Second-derivative Hessian matrix $H_{ij}(x) = D^2 V(x)(e_i, e_j)$ of `V` on
`EuclideanSpace ℝ (Fin d)`. -/
def itoHessianMatrix {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `ProbabilityTheory.itoHessianMatrix`. -/
theorem itoHessianMatrix_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    itoHessianMatrix V x = fun i j ↦
      fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.itoHessianMatrix`. -/
@[simp, grind =]
theorem itoHessianMatrix_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    itoHessianMatrix V x i j =
      fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

private lemma euclidean_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
  simp [Pi.single_apply]

/-- Trace identity $\mathrm{Tr}(g^\top H(x) g) = \sum_{k=1}^m D^2 V(x)(g_{\cdot, k}, g_{\cdot, k})$
connecting matrix-form and column-form Itô second-order diffusion terms. -/
theorem trace_mul_itoHessianMatrix_eq_sum_fderiv {d m : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (g : Matrix (Fin d) (Fin m) ℝ) :
    (gᵀ * itoHessianMatrix V x * g).trace =
      ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ V) x (matrixColVec g k) (matrixColVec g k) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : matrixColVec g k =
      ∑ i : Fin d, g i k • EuclideanSpace.single i (1 : ℝ) := by
    simpa [matrixColVec_apply] using euclidean_eq_sum_single (matrixColVec g k)
  let B := fderiv ℝ (fderiv ℝ V) x
  have hbilin : B (matrixColVec g k) (matrixColVec g k) =
      ∑ i : Fin d, ∑ j : Fin d, g i k * B (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * g j k := by
    rw [hcol, map_sum]
    have hswap : (∑ j : Fin d, (B (∑ i : Fin d, g i k • EuclideanSpace.single i 1))
        (g j k • EuclideanSpace.single j 1)) =
        ∑ j : Fin d, ∑ i : Fin d, g i k * B (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * g j k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hswap, Finset.sum_comm]
  rw [hbilin]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, itoHessianMatrix_apply, B]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]

/-- Non-autonomous matrix-form Itô generator
$$LV(t, x) = \frac{\partial V}{\partial t}(t, x) + \mathrm{fderiv}_x V(t, x)(f(t, x))
  + \frac{1}{2}\,\mathrm{Tr}\bigl(g(t, x)^\top H_x V(t, x)\,g(t, x)\bigr).$$ -/
def itoGeneratorMatrix {d m : ℕ}
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun r : ℝ ↦ V (r, x)) (t : ℝ) +
    fderiv ℝ (fun y ↦ V ((t : ℝ), y)) x (f t x) +
    (1 / 2 : ℝ) * ((g t x)ᵀ * itoHessianMatrix (fun y ↦ V ((t : ℝ), y)) x * (g t x)).trace

/-- Definitional unfolding of `ProbabilityTheory.itoGeneratorMatrix`. -/
theorem itoGeneratorMatrix_def {d m : ℕ}
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    itoGeneratorMatrix f g V = fun (t : ℝ≥0) x ↦
      deriv (fun r : ℝ ↦ V (r, x)) (t : ℝ) +
        fderiv ℝ (fun y ↦ V ((t : ℝ), y)) x (f t x) +
        (1 / 2 : ℝ) * ((g t x)ᵀ * itoHessianMatrix (fun y ↦ V ((t : ℝ), y)) x * (g t x)).trace :=
  rfl

/-- Explicit evaluation of `ProbabilityTheory.itoGeneratorMatrix`. -/
@[simp, grind =]
theorem itoGeneratorMatrix_apply {d m : ℕ}
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    itoGeneratorMatrix f g V t x =
      deriv (fun r : ℝ ↦ V (r, x)) (t : ℝ) +
        fderiv ℝ (fun y ↦ V ((t : ℝ), y)) x (f t x) +
        (1 / 2 : ℝ) *
          ((g t x)ᵀ * itoHessianMatrix (fun y ↦ V ((t : ℝ), y)) x * (g t x)).trace := rfl

section SolutionIto

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Autonomous `C²` Itô formula for `IsStrongItoSDESolutionOn`**: for any `V : ℝ^d → ℝ` of class
`ContDiff ℝ 2`, `V(U_t) - V(U_0)` decomposes simultaneously across all `t ≤ T` `P`-almost surely
into its drift-plus-Hessian Lebesgue integral and `multiLocalItoIntegral` martingale term. -/
theorem IsStrongItoSDESolutionOn.ito_formula_contDiff
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, V (U t ω) - V (U 0 ω) =
      multiLocalItoIntegral hB
        (fun k s ω' ↦
          fderiv ℝ V (U s ω') (if s ≤ T then σ k s (U s ω') else 0)) t ω +
      ∫ s in Ioc 0 t, (fderiv ℝ V (U s ω) (f s (U s ω)) +
        (1 / 2) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ V) (U s ω) (σ k s (U s ω)) (σ k s (U s ω))) ∂nnvolume := by
  let σT : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k s ω ↦ if s ≤ T then σ k s (U s ω) else 0
  let b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ f s (U s ω)
  have hσT : ∀ (k : Fin m) (i : Fin d),
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σT k s ω).ofLp i) := by
    intro k i
    have heq : (fun s (ω : Ω) ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0) =
        fun s ω ↦ (σT k s ω).ofLp i := by
      ext s ω; dsimp only [σT]; split_ifs <;> simp
    have h := hU.locallyBrownianIntegrable_diff k i
    rwa [heq] at h
  have hU_eq : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T, (U t ω).ofLp i = (U 0 ω).ofLp i +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σT k s ω').ofLp i) t ω +
      ∫ s in Iic t, (b s ω).ofLp i ∂nnvolume := by
    intro i
    have hcongr (k : Fin m) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ (σT k s ω').ofLp i) := by
      have heq : (fun s (ω' : Ω) ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) =
          fun s ω' ↦ (σT k s ω').ofLp i := by
        ext s ω'; dsimp only [σT]; split_ifs <;> simp
      rw [heq]
    filter_upwards [hU.ae_forall_le_eq hcW, hU.zero_ae_eq hcW,
      ae_all_iff.mpr hcongr] with ω hω h0 hc t ht
    rw [hω t ht i, h0, integral_Iic_eq_Ioc_aux]
    have hsum : multiLocalItoIntegral hB
        (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω =
        multiLocalItoIntegral hB (fun k s ω' ↦ (σT k s ω').ofLp i) t ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hc k t
    rw [hsum]; ring
  have hito := hB.ito_formula_contDiff_vector_predictable hcW hV hU.isStronglyPredictable
    hU.ae_continuous hσT hU.ae_integrableOn_drift hU_eq
  filter_upwards [hito] with ω hω t ht
  rw [hω t ht, integral_Iic_eq_Ioc_aux]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hsT : s ≤ T := hs.2.trans ht
  simp [σT, hsT]

private def augTimeSpaceProj (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.proj (0 : Fin (d + 1))).prod
    (∑ i : Fin d, (EuclideanSpace.proj (Fin.succ i)).smulRight (EuclideanSpace.single i (1 : ℝ)))

private def augSpaceEmbed (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ i : Fin d, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single (Fin.succ i) (1 : ℝ))

private lemma augTimeSpaceProj_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    augTimeSpaceProj d z =
      (z.ofLp 0, WithLp.toLp 2 fun i : Fin d ↦ z.ofLp (Fin.succ i)) := by
  ext
  · simp [augTimeSpaceProj]
  · simp only [augTimeSpaceProj, ContinuousLinearMap.prod_apply, FunLike.coe_sum,
      Finset.sum_apply]
    have h : (∑ x : Fin d,
        (EuclideanSpace.proj (Fin.succ x)).smulRight (EuclideanSpace.single x (1 : ℝ)) z) =
        WithLp.toLp 2 fun j : Fin d ↦ z.ofLp (Fin.succ j) := by
      refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
      simp [Pi.single_apply]
    rw [h]

private lemma augSpaceEmbed_ofLp_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (augSpaceEmbed d x).ofLp 0 = 0 := by
  simp [augSpaceEmbed]

private lemma augSpaceEmbed_ofLp_succ {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (augSpaceEmbed d x).ofLp (Fin.succ i) = x.ofLp i := by
  simp [augSpaceEmbed, Pi.single_apply]

private lemma augTimeSpaceProj_comp_augSpaceEmbed {d : ℕ} (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    augTimeSpaceProj d (r • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d x) = (r, x) := by
  rw [augTimeSpaceProj_apply]
  ext
  · simp [augSpaceEmbed_ofLp_zero]
  · have h : (WithLp.toLp 2 fun j : Fin d ↦
        (r • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) +
          augSpaceEmbed d x).ofLp (Fin.succ j)) = x := by
      refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
      simp [augSpaceEmbed_ofLp_succ]
    rw [h]

private lemma fderiv_comp_augTimeSpaceProj_space {d : ℕ}
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (r : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (V ∘ augTimeSpaceProj d)
        (r • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d x) (augSpaceEmbed d v) =
      fderiv ℝ (fun y ↦ V (r, y)) x v := by
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y ↦ r • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d y
  have hι : HasFDerivAt ι (augSpaceEmbed d) x :=
    (augSpaceEmbed d).hasFDerivAt.const_add (r • EuclideanSpace.single 0 (1 : ℝ))
  have hV_diff : DifferentiableAt ℝ (V ∘ augTimeSpaceProj d) (ι x) :=
    (hV.comp (augTimeSpaceProj d).contDiff).differentiable (by norm_num) _
  have hcomp := (hV_diff.hasFDerivAt.comp x hι).fderiv
  have heq : (V ∘ augTimeSpaceProj d) ∘ ι = fun y ↦ V (r, y) := by
    ext y; exact congrArg V (augTimeSpaceProj_comp_augSpaceEmbed r y)
  rw [← heq, hcomp, ContinuousLinearMap.comp_apply]

private lemma fderiv_fderiv_comp_augTimeSpaceProj_space {d : ℕ}
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (r : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (V ∘ augTimeSpaceProj d))
        (r • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d x)
        (augSpaceEmbed d v) (augSpaceEmbed d v) =
      fderiv ℝ (fderiv ℝ (fun y ↦ V (r, y))) x v v := by
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y ↦ r • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d y
  have hι : HasFDerivAt ι (augSpaceEmbed d) x :=
    (augSpaceEmbed d).hasFDerivAt.const_add (r • EuclideanSpace.single 0 (1 : ℝ))
  have hVZ : ContDiff ℝ 2 (V ∘ augTimeSpaceProj d) := hV.comp (augTimeSpaceProj d).contDiff
  have hVr : ContDiff ℝ 2 (fun y ↦ V (r, y)) := by
    have heq : (fun y ↦ V (r, y)) = (V ∘ augTimeSpaceProj d) ∘ ι := by
      ext y; exact (congrArg V (augTimeSpaceProj_comp_augSpaceEmbed r y)).symm
    rw [heq]
    exact hVZ.comp (contDiff_const.add (augSpaceEmbed d).contDiff)
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ fderiv ℝ (V ∘ augTimeSpaceProj d) (ι y) (augSpaceEmbed d v)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ (fun z ↦ V (r, z)) y v
  have hg_eq : g₁ = g₂ := funext fun y ↦ fderiv_comp_augTimeSpaceProj_space hV r y v
  have hd₁ : HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ (augSpaceEmbed d v)).comp
        ((fderiv ℝ (fderiv ℝ (V ∘ augTimeSpaceProj d)) (ι x)).comp (augSpaceEmbed d))) x := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (V ∘ augTimeSpaceProj d)) (ι x) :=
      (hVZ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (ι x)
    exact (ContinuousLinearMap.apply ℝ ℝ (augSpaceEmbed d v)).hasFDerivAt.comp x
      (hf1.hasFDerivAt.comp x hι)
  have hd₂ : HasFDerivAt g₂
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ V (r, z))) x)) x := by
    have hf2 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ V (r, z))) x :=
      (hVr.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hf2.hasFDerivAt
  rw [hg_eq] at hd₁
  have huniq := hd₁.unique hd₂
  simpa using congrArg (fun L ↦ L v) huniq

private lemma fderiv_comp_augTimeSpaceProj_time {d : ℕ}
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (V ∘ augTimeSpaceProj d)
        (r • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d x)
        (EuclideanSpace.single 0 (1 : ℝ)) =
      deriv (fun u : ℝ ↦ V (u, x)) r := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun u ↦ u • EuclideanSpace.single 0 (1 : ℝ) + augSpaceEmbed d x
  have hγ : HasDerivAt γ (EuclideanSpace.single 0 (1 : ℝ)) r := by
    have h1 := ((hasDerivAt_id' r).smul_const
      (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))).add_const (augSpaceEmbed d x)
    rwa [one_smul] at h1
  have hVZ_diff : DifferentiableAt ℝ (V ∘ augTimeSpaceProj d) (γ r) :=
    (hV.comp (augTimeSpaceProj d).contDiff).differentiable (by norm_num) (γ r)
  have hcomp := (hVZ_diff.hasFDerivAt.comp_hasDerivAt r hγ).deriv
  have heq : (V ∘ augTimeSpaceProj d) ∘ γ = fun u : ℝ ↦ V (u, x) := by
    ext u; exact congrArg V (augTimeSpaceProj_comp_augSpaceEmbed u x)
  rw [← heq, ← hcomp]

/-- **Time-space `C²` Itô formula for matrix-dispersion SDEs**: for any
`V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` of class `ContDiff ℝ 2` and matrix dispersion `g`,
$$V(t, U_t) - V(0, U_0) = \int_0^t LV(s, U_s)\,\mathrm{d}s
  + \sum_{k=1}^m \int_0^t \mathrm{fderiv}_x V(s, U_s)(g(s, U_s)_{\cdot, k})\,\mathrm{d}W^{(k)}_s$$
simultaneously for all `t ≤ T` `P`-almost surely. -/
theorem IsStrongItoSDESolutionOn.ito_formula_timeSpace_contDiff
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolutionOn hB T f (fun k s x ↦ matrixColVec (g s x) k) U₀ U)
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, V ((t : ℝ), U t ω) - V (0, U 0 ω) =
      (∫ s in Ioc 0 t, itoGeneratorMatrix f g V s (U s ω) ∂nnvolume) +
      multiLocalItoIntegral hB
        (fun k s ω' ↦
          fderiv ℝ (fun y ↦ V ((s : ℝ), y)) (U s ω')
            (if s ≤ T then matrixColVec (g s (U s ω')) k else 0)) t ω := by
  have := hB.isProbabilityMeasure
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun t ω ↦ (t : ℝ) • e₀ + augSpaceEmbed d (U t ω)
  let σZ : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun k s ω ↦ if s ≤ T then augSpaceEmbed d (matrixColVec (g s (U s ω)) k) else 0
  let bZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun s ω ↦ e₀ + augSpaceEmbed d (f s (U s ω))
  let VZ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := V ∘ augTimeSpaceProj d
  have hVZ : ContDiff ℝ 2 VZ := hV.comp (augTimeSpaceProj d).contDiff
  have hZ_pred : IsStronglyPredictable ℱ Z := by
    rw [isStronglyPredictable_euclidean_iff]; intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have ht : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) :=
        StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ NNReal.continuous_coe)
      have heq : (fun (t : ℝ≥0) (ω : Ω) ↦ (t : ℝ)) = fun t ω ↦ (Z t ω).ofLp 0 := by
        ext t ω; simp [Z, e₀, augSpaceEmbed_ofLp_zero]
      rwa [heq] at ht
    · have hi := (isStronglyPredictable_euclidean_iff.mp hU.isStronglyPredictable) i
      have heq : (fun t (ω : Ω) ↦ (U t ω).ofLp i) = fun t ω ↦ (Z t ω).ofLp (Fin.succ i) := by
        ext t ω; simp [Z, e₀, augSpaceEmbed_ofLp_succ]
      rwa [heq] at hi
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := by
    filter_upwards [hU.ae_continuous] with ω hc
    exact (NNReal.continuous_coe.smul continuous_const).add ((augSpaceEmbed d).continuous.comp hc)
  have hσZ : ∀ (k : Fin m) (j : Fin (d + 1)),
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σZ k s ω).ofLp j) := by
    intro k j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have heq : (fun s (ω : Ω) ↦ (σZ k s ω).ofLp 0) = fun _ _ ↦ (0 : ℝ) := by
        ext s ω; dsimp only [σZ]; split_ifs <;> simp [augSpaceEmbed_ofLp_zero]
      rw [heq]
      exact (locallyBrownianIntegrable_const_iff (ξ := fun _ : Ω ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
    · have h := hU.locallyBrownianIntegrable_diff k i
      have heq :
          (fun s (ω : Ω) ↦ if s ≤ T then (matrixColVec (g s (U s ω)) k).ofLp i else 0) =
          fun s ω ↦ (σZ k s ω).ofLp (Fin.succ i) := by
        ext s ω; dsimp only [σZ]; split_ifs <;> simp [augSpaceEmbed_ofLp_succ]
      rwa [heq] at h
  have hbZ : ∀ j : Fin (d + 1), ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (bZ s ω).ofLp j) (Iic T) nnvolume := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · refine .of_forall fun ω ↦ ?_
      have heq : (fun s : ℝ≥0 ↦ (bZ s ω).ofLp 0) = fun _ ↦ (1 : ℝ) := by
        ext s; simp [bZ, e₀, augSpaceEmbed_ofLp_zero]
      rw [heq]
      have hfin : nnvolume (Iic T) < ∞ := by
        rw [← Set.Icc_bot, nnvolume_Icc]; exact ENNReal.coe_lt_top
      exact integrableOn_const hfin.ne
    · refine (hU.ae_integrableOn_drift i).mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ ?_)
        measurableSet_Iic
      simp [bZ, e₀, augSpaceEmbed_ofLp_succ]
  have hZ_eq : ∀ j : Fin (d + 1), ∀ᵐ ω ∂P, ∀ t ≤ T, (Z t ω).ofLp j = (Z 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σZ k s ω').ofLp j) t ω +
      ∫ s in Iic t, (bZ s ω).ofLp j ∂nnvolume := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have hz (k : Fin m) :
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ (σZ k s ω').ofLp 0) ≡ᵐ[P] 0 := by
        have heq : (fun s (ω' : Ω) ↦ (σZ k s ω').ofLp 0) = 0 := by
          ext s ω'; dsimp only [σZ]; split_ifs <;> simp [augSpaceEmbed_ofLp_zero]
        rw [heq]
        exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hcW k)
      filter_upwards [ae_all_iff.mpr hz] with ω hzω t _
      have hsum : multiLocalItoIntegral hB (fun k s ω' ↦ (σZ k s ω').ofLp 0) t ω = 0 := by
        simp only [multiLocalItoIntegral_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simpa using hzω k t
      have hint : ∫ s in Iic t, (bZ s ω).ofLp 0 ∂nnvolume = (t : ℝ) := by
        have heq : (fun s : ℝ≥0 ↦ (bZ s ω).ofLp 0) = fun _ ↦ (1 : ℝ) := by
          ext s; simp [bZ, e₀, augSpaceEmbed_ofLp_zero]
        rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, ← Set.Icc_bot,
          nnvolume_Icc]
        simp
      have hZt : (Z t ω).ofLp 0 = (t : ℝ) := by
        simp [Z, e₀, augSpaceEmbed_ofLp_zero]
      have hZ0 : (Z 0 ω).ofLp 0 = 0 := by
        simp [Z, e₀, augSpaceEmbed_ofLp_zero]
      rw [hZt, hZ0, hsum, hint]; ring
    · have hcongr (k : Fin m) :
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ if s ≤ T then (matrixColVec (g s (U s ω')) k).ofLp i else 0) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ (σZ k s ω').ofLp (Fin.succ i)) := by
        have heq :
            (fun s (ω' : Ω) ↦ if s ≤ T then (matrixColVec (g s (U s ω')) k).ofLp i else 0) =
            fun s ω' ↦ (σZ k s ω').ofLp (Fin.succ i) := by
          ext s ω'; dsimp only [σZ]; split_ifs <;> simp [augSpaceEmbed_ofLp_succ]
        rw [heq]
      filter_upwards [hU.ae_forall_le_eq hcW, hU.zero_ae_eq hcW,
        ae_all_iff.mpr hcongr] with ω hω h0 hc t ht
      have hZi : (Z t ω).ofLp (Fin.succ i) = (U t ω).ofLp i := by
        simp [Z, e₀, augSpaceEmbed_ofLp_succ]
      have hZ0i : (Z 0 ω).ofLp (Fin.succ i) = (U 0 ω).ofLp i := by
        simp [Z, e₀, augSpaceEmbed_ofLp_succ]
      have hb_eq : ∫ s in Iic t, (bZ s ω).ofLp (Fin.succ i) ∂nnvolume =
          ∫ s in Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume := by
        rw [integral_Iic_eq_Ioc_aux]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        simp [bZ, e₀, augSpaceEmbed_ofLp_succ]
      have hsum : multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (matrixColVec (g s (U s ω')) k).ofLp i else 0) t ω =
          multiLocalItoIntegral hB (fun k s ω' ↦ (σZ k s ω').ofLp (Fin.succ i)) t ω := by
        simp only [multiLocalItoIntegral_apply]
        exact Finset.sum_congr rfl fun k _ ↦ hc k t
      rw [hZi, hZ0i, hb_eq, ← hsum, hω t ht i, h0]; ring
  have hito := hB.ito_formula_contDiff_vector_predictable hcW hVZ hZ_pred hZ_cont hσZ hbZ hZ_eq
  have hmart_eq :
      multiLocalItoIntegral hB (fun k s ω' ↦ fderiv ℝ VZ (Z s ω') (σZ k s ω')) ≡ᵐ[P]
      multiLocalItoIntegral hB (fun k s ω' ↦
        fderiv ℝ (fun y ↦ V ((s : ℝ), y)) (U s ω')
          (if s ≤ T then matrixColVec (g s (U s ω')) k else 0)) := by
    have heq : (fun (k : Fin m) (s : ℝ≥0) (ω' : Ω) ↦ fderiv ℝ VZ (Z s ω') (σZ k s ω')) =
        fun (k : Fin m) (s : ℝ≥0) (ω' : Ω) ↦ fderiv ℝ (fun y ↦ V ((s : ℝ), y)) (U s ω')
          (if s ≤ T then matrixColVec (g s (U s ω')) k else 0) := by
      ext k s ω'; dsimp only [VZ, Z, σZ, e₀]
      split_ifs
      · exact fderiv_comp_augTimeSpaceProj_space hV (s : ℝ) (U s ω') _
      · simp
    rw [heq]
  filter_upwards [hito, hmart_eq] with ω hω hm t ht
  have hVt : VZ (Z t ω) = V ((t : ℝ), U t ω) :=
    congrArg V (augTimeSpaceProj_comp_augSpaceEmbed (t : ℝ) (U t ω))
  have hV0 : VZ (Z 0 ω) = V (0, U 0 ω) :=
    congrArg V (augTimeSpaceProj_comp_augSpaceEmbed (0 : ℝ) (U 0 ω))
  rw [← hVt, ← hV0, hω t ht, hm t, integral_Iic_eq_Ioc_aux, add_comm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hsT : s ≤ T := hs.2.trans ht
  have hd_bZ : fderiv ℝ VZ (Z s ω) (bZ s ω) =
      deriv (fun r : ℝ ↦ V (r, U s ω)) (s : ℝ) +
        fderiv ℝ (fun y ↦ V ((s : ℝ), y)) (U s ω) (f s (U s ω)) := by
    dsimp only [bZ, Z, VZ, e₀]
    rw [map_add, fderiv_comp_augTimeSpaceProj_time hV (s : ℝ) (U s ω),
      fderiv_comp_augTimeSpaceProj_space hV (s : ℝ) (U s ω) (f s (U s ω))]
  have hd_hess : (∑ k : Fin m, fderiv ℝ (fderiv ℝ VZ) (Z s ω) (σZ k s ω) (σZ k s ω)) =
      ((g s (U s ω))ᵀ * itoHessianMatrix (fun y ↦ V ((s : ℝ), y)) (U s ω) *
        (g s (U s ω))).trace := by
    rw [trace_mul_itoHessianMatrix_eq_sum_fderiv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [σZ, Z, VZ, e₀]
    rw [ite_eq_left hsT]
    exact fderiv_fderiv_comp_augTimeSpaceProj_space hV (s : ℝ) (U s ω)
      (matrixColVec (g s (U s ω)) k)
  rw [hd_bZ, hd_hess, itoGeneratorMatrix_apply]

end SolutionIto

end ItoFormulaAndGenerator

/-! ### 4. Localized Nonnegative $C^2$ Lyapunov Expectation and Cesàro $\limsup$ Bounds -/

section LocalizedLyapunov

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma exists_localizing_seq_multi [IsFiniteMeasure P]
    {H : Fin m → ℝ≥0 → Ω → ℝ} (hH : ∀ k, LocallyBrownianIntegrable ℱ P (H k)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime ℱ (ν n)) ∧ Monotone ν ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < ν n ω) ∧
      ∀ n k, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν n ω then H k s ω else 0) := by
  classical
  choose τ hτ_loc hτ_mono _ hτ_bi using fun k ↦
    (hH k).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ Finset.univ.inf fun k ↦ τ k n ω
  have hν_mono : Monotone ν := fun n₁ n₂ hn ω ↦
    Finset.le_inf fun k _ ↦ (Finset.inf_le (Finset.mem_univ k)).trans (hτ_mono k hn ω)
  have hν_st (n : ℕ) : IsStoppingTime ℱ (ν n) := by
    intro t
    have heq : {ω | ν n ω ≤ (t : WithTop ℝ≥0)} =
        ⋃ k : Fin m, {ω | τ k n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ (Finset.inf_le (Finset.mem_univ k)).trans hk⟩
      by_contra hno; push Not at hno
      by_cases hne : (Finset.univ : Finset (Fin m)).Nonempty
      · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ τ k n ω) hne
        have hinf : ν n ω = τ k₀ n ω :=
          le_antisymm (Finset.inf_le (Finset.mem_univ k₀))
            (Finset.le_inf fun k _ ↦ hk₀ k (Finset.mem_univ k))
        exact not_le_of_gt (hno k₀) (hinf ▸ h)
      · have hempty : (Finset.univ : Finset (Fin m)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        dsimp only [ν] at h; rw [hempty, Finset.inf_empty] at h
        exact (WithTop.coe_lt_top t).not_ge h
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ (hτ_loc k).isStoppingTime n t
  have hν_ev (T : ℝ≥0) : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < ν n ω := by
    have hall : ∀ k : Fin m, ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ k n ω := fun k ↦
      (hτ_loc k).tendsto_top.mono fun ω htop ↦
        (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).exists
    filter_upwards [ae_all_iff.mpr hall] with ω hex
    choose n_k hn_k using hex
    let N := Finset.univ.sup n_k
    refine ⟨N, ?_⟩
    dsimp only [ν]
    rw [Finset.lt_inf_iff]
    · intro k _
      exact (hn_k k).trans_le (hτ_mono k (Finset.le_sup (Finset.mem_univ k)) ω)
    · exact WithTop.coe_lt_top T
  have hν_bi (n : ℕ) (k : Fin m) : BrownianIntegrable ℱ P
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν n ω then H k s ω else 0) := by
    have hpred := ((hH k).ite_le (hν_st n)).isStronglyPredictable
    refine ⟨hpred, fun S ↦ ?_⟩
    have haesm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (S : ℝ)))).prod P)
    refine ((hτ_bi k n).memLp S).norm.mono' haesm (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hs : (s : WithTop ℝ≥0) ≤ ν n ω
    · have hs' : (s : WithTop ℝ≥0) ≤ τ k n ω := hs.trans (Finset.inf_le (Finset.mem_univ k))
      rw [ite_eq_left hs, ite_eq_left hs']
    · rw [ite_eq_right hs, norm_zero]
      exact norm_nonneg _
  exact ⟨ν, hν_st, hν_mono, hν_ev, hν_bi⟩

/-- **Localized nonnegative $C^2$ Lyapunov expectation bound on `[0, T]`**: if `U` is a strong
$L^2$ SDE solution on `[0, T]` remaining `P`-almost surely in `S`, `V ∈ C²(ℝ^d)` is nonnegative
with `V(U₀) ∈ L¹(P)` (guaranteed by `V x ≤ C_V (1 + ‖x‖²)`), `ψ` is continuous and quadratically
bounded (`0 ≤ ψ x ≤ C_ψ (1 + ‖x‖²)`), and the Itô generator of `V` satisfies
$$LV(s, x) \le C_1 - c\,\psi(x) \qquad (\forall s \le T,\ \forall x \in S)$$
with `C₁ ≥ 0` and `c > 0`, then
$$\mathbb{E}\!\left[\int_0^T \psi(U_s)\,\mathrm{d}s\right]
  \le \frac{\mathbb{E}[V(U_0)]}{c} + \frac{C_1}{c}\,T.$$ -/
theorem IsStrongItoSDESolutionOn.integral_setIntegral_le_of_lyapunov
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ᵐ ω ∂P, ∀ t ≤ T, U t ω ∈ S)
    {V ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    {C_V : ℝ} (hV_quad : ∀ x, V x ≤ C_V * (1 + ‖x‖ ^ 2))
    (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    {C_ψ : ℝ} (hψ_quad : ∀ x, ψ x ≤ C_ψ * (1 + ‖x‖ ^ 2))
    {C₁ c : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hLV : ∀ s ≤ T, ∀ x ∈ S,
      fderiv ℝ V x (f s x) +
        (1 / 2) * ∑ k : Fin m, fderiv ℝ (fderiv ℝ V) x (σ k s x) (σ k s x) ≤
        C₁ - c * ψ x) :
    Integrable (fun ω ↦ V (U₀ ω)) P ∧
      Integrable (fun ω ↦ ∫ s in Ioc 0 T, ψ (U s ω) ∂nnvolume) P ∧
      (∫ ω, (∫ s in Ioc 0 T, ψ (U s ω) ∂nnvolume) ∂P) ≤
        (∫ ω, V (U₀ ω) ∂P) / c + (C₁ / c) * (T : ℝ) := by
  have := hB.isProbabilityMeasure
  have hCV_nn : 0 ≤ C_V := by
    simpa using (hV_nonneg 0).trans (hV_quad 0)
  have hCψ_nn : 0 ≤ C_ψ := by
    simpa using (hψ_nonneg 0).trans (hψ_quad 0)
  have hVU₀_int : Integrable (fun ω ↦ V (U₀ ω)) P := by
    have hbd : Integrable (fun ω ↦ C_V * (1 + ‖U₀ ω‖ ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add hU.memLp_init.integrable_norm_pow').const_mul C_V
    refine hbd.mono' (hV.continuous.measurable.comp_aemeasurable
      (hU.stronglyMeasurable_init.mono (ℱ.le 0)).aemeasurable).aestronglyMeasurable ?_
    exact .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hV_nonneg _)]
      exact hV_quad _
  have hψ_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ψ (U p.1 p.2)) ((timeMeasure T).prod P) := by
    have hfin : IsFiniteMeasure ((timeMeasure T).prod P) := inferInstance
    have hbd : Integrable (fun p : ℝ≥0 × Ω ↦ C_ψ * (1 + ‖U p.1 p.2‖ ^ 2))
        ((timeMeasure T).prod P) :=
      ((integrable_const (1 : ℝ)).add hU.memLp_timeMeasure.integrable_norm_pow').const_mul C_ψ
    have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ψ (U p.1 p.2))
        ((timeMeasure T).prod P) := by
      have hp := hU.isStronglyPredictable.mono ℱ.predictable_le_prod
      have hle : MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) mΩ ≤
          MeasurableSpace.prod inferInstance mΩ := le_rfl
      exact (hψ_cont.comp_stronglyMeasurable hp).aestronglyMeasurable
    refine hbd.mono' hm (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hψ_nonneg _)]
    exact hψ_quad _
  have hψ_iter_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T, ψ (U s ω) ∂nnvolume) P := by
    have h := hψ_prod_int.integral_prod_right
    rwa [timeMeasure_eq_restrict_Ioc] at h
  let H : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k s ω ↦ fderiv ℝ V (U s ω) (if s ≤ T then σ k s (U s ω) else 0)
  have hH_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P (H k) := by
    intro k
    have hraw := locallyBrownianIntegrable_fderiv_comp hV hU.adapted hU.ae_continuous
      (σ := fun s ω ↦ if s ≤ T then σ k s (U s ω) else 0)
      fun i ↦ by
        have heq : (fun s (ω : Ω) ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0) =
            fun s ω ↦ (if s ≤ T then σ k s (U s ω) else 0).ofLp i := by
          ext s ω; split_ifs <;> simp
        have h := hU.locallyBrownianIntegrable_diff k i
        rwa [heq] at h
    have hsm : IsStronglyPredictable ℱ (H k) := by
      have heq : H k = fun s ω ↦ ∑ i : Fin d,
          fderiv ℝ V (U s ω) (EuclideanSpace.single i 1) *
            (if s ≤ T then (σ k s (U s ω)).ofLp i else 0) := by
        ext s ω; dsimp only [H]
        rw [euclidean_eq_sum_single (if s ≤ T then σ k s (U s ω) else 0), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        congr 1; split_ifs <;> simp
      rw [heq]
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ V z (EuclideanSpace.single i 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
          (hV.fderiv_right (m := 1) (by norm_num)).continuous
      exact (hc.stronglyMeasurable.comp_measurable hU.isStronglyPredictable.measurable).mul
        (hU.locallyBrownianIntegrable_diff k i).isStronglyPredictable
    refine hraw.congr hsm ?_
    filter_upwards [hU.ae_continuous] with ω hcX R
    refine .of_forall fun s ↦ ?_
    dsimp only [H]
    rw [predictableLeftSample_eq_of_continuous hcX s]
  obtain ⟨ν, hν_st, hν_mono, hν_ev, hν_bi⟩ := exists_localizing_seq_multi hH_loc
  let Hν (n : ℕ) : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ ν n ω then H k s ω else 0
  have hstop_mart (n : ℕ) :
      stoppedProcess (multiLocalItoIntegral hB H) (ν n) ≡ᵐ[P] indepMultiIto hB (Hν n) := by
    exact (hB.stoppedProcess_multiLocalItoIntegral_indist hcW hH_loc (hν_st n)).trans
      (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcW (hν_bi n))
  let F_seq (n : ℕ) (ω : Ω) : ℝ :=
    ∫ s in Ioc 0 T, (if (s : WithTop ℝ≥0) ≤ ν n ω then ψ (U s ω) else 0) ∂nnvolume
  have hF_seq_eq (n : ℕ) (ω : Ω) :
      F_seq n ω = ∫ s in Ioc 0 (min T ((ν n ω).untopD T)), ψ (U s ω) ∂nnvolume := by
    dsimp only [F_seq]
    cases hνω : ν n ω with
    | top =>
      rw [WithTop.untopD_top, min_self]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      exact ite_eq_left le_top
    | coe r =>
      simp only [WithTop.coe_le_coe, WithTop.untopD_coe]
      have hind : (fun s : ℝ≥0 ↦ if s ≤ r then ψ (U s ω) else 0) =
          (Iic r).indicator (fun s ↦ ψ (U s ω)) := by
        ext s; simp [Set.indicator_apply]
      rw [hind, setIntegral_indicator measurableSet_Iic]
      have hset : Ioc 0 T ∩ Iic r = Ioc 0 (min T r) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff, and_assoc]
      rw [hset]
  have hF_seq_int (n : ℕ) : Integrable (F_seq n) P := by
    have hpred : IsStronglyPredictable ℱ
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν n ω then ψ (U s ω) else 0) := by
      have h1 : IsStronglyPredictable ℱ
          (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν n ω then (1 : ℝ) else 0) := by
        have hc1 : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
          (locallyBrownianIntegrable_const_iff (ξ := fun _ : Ω ↦ (1 : ℝ))).mpr
            stronglyMeasurable_const
        exact (hc1.ite_le (hν_st n)).isStronglyPredictable
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hψU : IsStronglyPredictable ℱ (fun s ω ↦ ψ (U s ω)) :=
        hψ_cont.stronglyMeasurable.comp_measurable hU.isStronglyPredictable.measurable
      have hmul := h1.mul hψU
      have heq :
          (fun (s : ℝ≥0) (ω : Ω) ↦
              (if (s : WithTop ℝ≥0) ≤ ν n ω then (1 : ℝ) else 0) * ψ (U s ω)) =
          fun (s : ℝ≥0) (ω : Ω) ↦
              if (s : WithTop ℝ≥0) ≤ ν n ω then ψ (U s ω) else 0 := by
        ext s ω; split_ifs <;> simp
      rwa [heq] at hmul
    have hprod : Integrable
        (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ ν n p.2 then ψ (U p.1 p.2) else 0)
        ((timeMeasure T).prod P) := by
      refine hψ_prod_int.mono'
        (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (hψ_nonneg _)]
      · rw [norm_zero]; exact hψ_nonneg _
    have h := hprod.integral_prod_right
    rwa [timeMeasure_eq_restrict_Ioc] at h
  have hgL_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ fderiv ℝ V (U s ω) (f s (U s ω)) +
      (1 / 2) * ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ V) (U s ω) (σ k s (U s ω)) (σ k s (U s ω))) (Iic T) nnvolume := by
    have hσ_sq : ∀ (k : Fin m) (j : Fin d), ∀ᵐ ω ∂P,
        MemLp (fun s ↦ (if s ≤ T then σ k s (U s ω) else 0).ofLp j) 2
          (nnvolume.restrict (Ioc 0 T)) := by
      intro k j
      filter_upwards [(hU.locallyBrownianIntegrable_diff k j).ae_integrableOn_sq] with ω hsq
      have hsm : AEStronglyMeasurable
          (fun s : ℝ≥0 ↦ (if s ≤ T then σ k s (U s ω) else 0).ofLp j)
          (nnvolume.restrict (Ioc 0 T)) := by
        have hp := (hU.locallyBrownianIntegrable_diff k j).isStronglyPredictable.mono
          ℱ.predictable_le_prod
        have hm : StronglyMeasurable
            (fun s : ℝ≥0 ↦ if s ≤ T then (σ k s (U s ω)).ofLp j else 0) :=
          hp.comp_measurable (measurable_id.prodMk measurable_const)
        refine hm.aestronglyMeasurable.congr (.of_forall fun s ↦ ?_)
        dsimp only; split_ifs <;> simp
      refine (memLp_two_iff_integrable_sq hsm).mpr ?_
      refine (hsq T).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      dsimp only; split_ifs <;> simp
    filter_upwards [hU.ae_continuous, ae_all_iff.mpr hU.ae_integrableOn_drift,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hσ_sq k j] with ω hcU hbω hσlp
    have hraw := integrableOn_vector_ito_drift hV hcU hbω hσlp
    refine hraw.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    have hsT : s ≤ T := hs
    simp [hsT]
  have hstep (n : ℕ) :
      c * (∫ ω, F_seq n ω ∂P) ≤ (∫ ω, V (U₀ ω) ∂P) + C₁ * (T : ℝ) := by
    let t_n (ω : Ω) : ℝ≥0 := min T ((ν n ω).untopD T)
    have htn_le (ω : Ω) : t_n ω ≤ T := min_le_left _ _
    have hstop_eq (ω : Ω) :
        stoppedProcess (multiLocalItoIntegral hB H) (ν n) T ω =
          multiLocalItoIntegral hB H (t_n ω) ω := by
      dsimp only [stoppedProcess, t_n]
      congr 2
      cases hνω : ν n ω with
      | top => rw [min_eq_left le_top, WithTop.untopD_top, min_self]; rfl
      | coe r =>
        rcases le_total T r with hTr | hrT
        · rw [min_eq_left (WithTop.coe_le_coe.mpr hTr), WithTop.untopD_coe, min_eq_left hTr]; rfl
        · rw [min_eq_right (WithTop.coe_le_coe.mpr hrT), WithTop.untopD_coe, min_eq_right hrT]; rfl
    have hpw : ∀ᵐ ω ∂P,
        c * F_seq n ω ≤ V (U₀ ω) + C₁ * (T : ℝ) + indepMultiIto hB (Hν n) T ω := by
      filter_upwards [hU.ito_formula_contDiff hcW hV, hU.zero_ae_eq hcW, hS,
        hU.ae_continuous, hgL_ae_int, (hstop_mart n).ae_eq_eval T]
        with ω hito h0 hSω hcU hgLω hmω
      have h1 := hito (t_n ω) (htn_le ω)
      rw [h0] at h1
      have hM : multiLocalItoIntegral hB H (t_n ω) ω = indepMultiIto hB (Hν n) T ω := by
        rw [← hstop_eq ω]; exact hmω
      rw [hM] at h1
      have hV_nn : 0 ≤ V (U (t_n ω) ω) := hV_nonneg _
      let gL (s : ℝ≥0) : ℝ := fderiv ℝ V (U s ω) (f s (U s ω)) +
        (1 / 2) * ∑ k : Fin m, fderiv ℝ (fderiv ℝ V) (U s ω) (σ k s (U s ω)) (σ k s (U s ω))
      have hgL_sub : IntegrableOn gL (Ioc 0 (t_n ω)) nnvolume :=
        ((integrableOn_Iic_iff_Ioc_aux gL T).mp hgLω).mono_set
          (Ioc_subset_Ioc_right (htn_le ω))
      have hψ_sub : IntegrableOn (fun s ↦ C₁ - c * ψ (U s ω)) (Ioc 0 (t_n ω)) nnvolume := by
        have hfin : nnvolume (Ioc 0 (t_n ω)) < ∞ := by
          rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
        refine (integrableOn_const hfin.ne).sub ?_
        exact ((hψ_cont.comp hcU).continuousOn.integrableOn_compact isCompact_Icc
          |>.mono_set Ioc_subset_Icc_self).const_mul c
      have hmono : ∫ s in Ioc 0 (t_n ω), gL s ∂nnvolume ≤
          ∫ s in Ioc 0 (t_n ω), (C₁ - c * ψ (U s ω)) ∂nnvolume :=
        setIntegral_mono_on hgL_sub hψ_sub measurableSet_Ioc fun s hs ↦
          hLV s (hs.2.trans (htn_le ω)) (U s ω) (hSω s (hs.2.trans (htn_le ω)))
      have hrhs_split : ∫ s in Ioc 0 (t_n ω), (C₁ - c * ψ (U s ω)) ∂nnvolume =
          C₁ * (t_n ω : ℝ) - c * F_seq n ω := by
        have hfin : nnvolume (Ioc 0 (t_n ω)) < ∞ := by
          rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
        have hψ_i : IntegrableOn (fun s ↦ ψ (U s ω)) (Ioc 0 (t_n ω)) nnvolume :=
          (hψ_cont.comp hcU).continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
        rw [integral_sub (integrableOn_const hfin.ne) (hψ_i.const_mul c),
          setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, mul_comm (t_n ω : ℝ) C₁, integral_const_mul, hF_seq_eq]
      have hC₁_le : C₁ * (t_n ω : ℝ) ≤ C₁ * (T : ℝ) :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (htn_le ω)) hC₁
      linarith
    have hmart_int : Integrable (indepMultiIto hB (Hν n) T) P :=
      (hB.martingale_indepMultiIto hcW (hν_bi n)).integrable T
    have hmart_zero : ∫ ω, indepMultiIto hB (Hν n) T ω ∂P = 0 :=
      hB.integral_indepMultiIto_eq_zero hcW (hν_bi n) T
    have hrhs_int : Integrable (fun ω ↦ (V (U₀ ω) + C₁ * (T : ℝ)) +
        indepMultiIto hB (Hν n) T ω) P :=
      (hVU₀_int.add (integrable_const (C₁ * (T : ℝ)))).add hmart_int
    have hint_le : ∫ ω, c * F_seq n ω ∂P ≤
        ∫ ω, ((V (U₀ ω) + C₁ * (T : ℝ)) + indepMultiIto hB (Hν n) T ω) ∂P :=
      integral_mono_ae ((hF_seq_int n).const_mul c) hrhs_int hpw
    have hrhs_eval : ∫ ω, ((V (U₀ ω) + C₁ * (T : ℝ)) + indepMultiIto hB (Hν n) T ω) ∂P =
        (∫ ω, V (U₀ ω) ∂P) + C₁ * (T : ℝ) := by
      rw [integral_add (f := fun ω ↦ V (U₀ ω) + C₁ * (T : ℝ))
          (g := indepMultiIto hB (Hν n) T)
          (hVU₀_int.add (integrable_const (C₁ * (T : ℝ)))) hmart_int,
        integral_add (f := fun ω ↦ V (U₀ ω)) (g := fun _ ↦ C₁ * (T : ℝ))
          hVU₀_int (integrable_const (C₁ * (T : ℝ))),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        hmart_zero, add_zero]
    rw [integral_const_mul, hrhs_eval] at hint_le
    exact hint_le
  have hlim : Tendsto (fun n ↦ ∫ ω, F_seq n ω ∂P) atTop
      (𝓝 (∫ ω, (∫ s in Ioc 0 T, ψ (U s ω) ∂nnvolume) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ∫ s in Ioc 0 T, ψ (U s ω) ∂nnvolume)
      (fun n ↦ (hF_seq_int n).aestronglyMeasurable) hψ_iter_int ?_ ?_
    · intro n
      filter_upwards [hU.ae_continuous] with ω hcU
      have hnn : 0 ≤ F_seq n ω :=
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by
          split_ifs
          · exact hψ_nonneg _
          · exact le_rfl
      rw [Real.norm_of_nonneg hnn]
      have hψ_i : IntegrableOn (fun s ↦ ψ (U s ω)) (Ioc 0 T) nnvolume :=
        (hψ_cont.comp hcU).continuousOn.integrableOn_compact isCompact_Icc
          |>.mono_set Ioc_subset_Icc_self
      rw [hF_seq_eq]
      exact setIntegral_mono_set hψ_i (.of_forall fun _ ↦ hψ_nonneg _)
        (.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
    · filter_upwards [hν_ev T] with ω ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hlt : (T : WithTop ℝ≥0) < ν n ω := hN.trans_le (hν_mono hn ω)
      dsimp only
      rw [hF_seq_eq]
      have hmin : min T ((ν n ω).untopD T) = T := by
        cases hνω : ν n ω with
        | top => simp
        | coe r =>
          rw [hνω] at hlt
          exact min_eq_left (WithTop.coe_lt_coe.mp hlt).le
      rw [hmin]
  have hc_lim := hlim.const_mul c
  have hle_lim := le_of_tendsto_of_tendsto hc_lim tendsto_const_nhds (.of_forall hstep)
  refine ⟨hVU₀_int, hψ_iter_int, ?_⟩
  rw [← mul_le_mul_iff_right₀ hc]
  have hrew : ((∫ ω, V (U₀ ω) ∂P) / c + C₁ / c * (T : ℝ)) * c =
      (∫ ω, V (U₀ ω) ∂P) + C₁ * (T : ℝ) := by
    field_simp [hc.ne']
  linarith

/-- **Global Cesàro $\limsup$ Lyapunov bound on $[0, \infty)$**: for any global strong $L^2$ SDE
solution `U` remaining `P`-almost surely in `S` whose generator satisfies
$LV(s, x) \le C_1 - c\,\psi(x)$ (`C₁ ≥ 0`, `c > 0`), the Cesàro time-average
$$q(t) \coloneqq \frac{1}{t}\,\mathbb{E}\!\left[\int_0^t \psi(U_s)\,\mathrm{d}s\right]$$
is bounded and cobounded at `atTop` in `ℝ` and satisfies
$$\limsup_{t \to \infty} q(t) \le \frac{C_1}{c}.$$ -/
theorem IsStrongItoSDESolution.limsup_cesaro_le_of_lyapunov
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolution hB f σ U₀ U)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T, U t ω ∈ S)
    {V ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    {C_V : ℝ} (hV_quad : ∀ x, V x ≤ C_V * (1 + ‖x‖ ^ 2))
    (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    {C_ψ : ℝ} (hψ_quad : ∀ x, ψ x ≤ C_ψ * (1 + ‖x‖ ^ 2))
    {C₁ c : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hLV : ∀ s : ℝ≥0, ∀ x ∈ S,
      fderiv ℝ V x (f s x) +
        (1 / 2) * ∑ k : Fin m, fderiv ℝ (fderiv ℝ V) x (σ k s x) (σ k s x) ≤
        C₁ - c * ψ x) :
    let q : ℝ → ℝ := fun t ↦
      (1 / t) * ∫ ω, (∫ s in Ioc 0 t.toNNReal, ψ (U s ω) ∂nnvolume) ∂P
    IsBoundedUnder (· ≤ ·) atTop q ∧
      IsCoboundedUnder (· ≤ ·) atTop q ∧
      Filter.limsup q atTop ≤ C₁ / c := by
  intro q
  let A : ℝ := (∫ ω, V (U₀ ω) ∂P) / c
  have hA_nn : 0 ≤ A := div_nonneg (integral_nonneg fun _ ↦ hV_nonneg _) hc.le
  have hq_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ q t := fun t ht ↦
    mul_nonneg (one_div_nonneg.mpr ht)
      (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hψ_nonneg _)
  have hq_le : ∀ t : ℝ, 0 < t → q t ≤ A / t + C₁ / c := by
    intro t ht
    have hT := (hU t.toNNReal).integral_setIntegral_le_of_lyapunov hcW (hS t.toNNReal)
      hV hV_nonneg hV_quad hψ_cont hψ_nonneg hψ_quad hC₁ hc (fun s _ x hx ↦ hLV s x hx)
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    rw [hcoe] at hT
    have hmul := mul_le_mul_of_nonneg_left hT.2.2 (one_div_nonneg.mpr ht.le)
    have hrhs : (1 / t) * (A + C₁ / c * t) = A / t + C₁ / c := by
      field_simp [ht.ne']
    exact hmul.trans_eq hrhs
  have hbdd : IsBoundedUnder (· ≤ ·) atTop q := by
    refine ⟨A + C₁ / c, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ht_pos : 0 < t := by linarith
    have hdiv : A / t ≤ A := div_le_self hA_nn ht
    exact (hq_le t ht_pos).trans (add_le_add hdiv le_rfl)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop q :=
    isCoboundedUnder_le_of_eventually_le atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ hq_nn t ht⟩)
  have hlim_upper : Tendsto (fun t : ℝ ↦ A / t + C₁ / c) atTop (𝓝 (C₁ / c)) := by
    simpa [zero_add] using (tendsto_const_nhds.div_atTop tendsto_id).add
      (tendsto_const_nhds (x := C₁ / c))
  have hreal_limsup : Filter.limsup q atTop ≤ C₁ / c := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ t : ℝ in atTop, A / t + C₁ / c < C₁ / c + ε / 2 :=
      hlim_upper.eventually (gt_mem_nhds (by linarith))
    have hle_ev : ∀ᶠ t : ℝ in atTop, q t ≤ C₁ / c + ε / 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with t ht hlt
      exact (hq_le t ht).trans hlt.le
    exact (limsup_le_of_le hcobdd hle_ev).trans_lt (by linarith)
  exact ⟨hbdd, hcobdd, hreal_limsup⟩

end LocalizedLyapunov

/-! ### 5. Globally Lipschitz Positive Base Case and Quadratic Blow-Up Sharpness Witness -/

section BaseAndSharpnessWitnesses

/-- Every autonomous globally Lipschitz solution `IsMultidimItoSDESolution` is a global strong
$L^2$ SDE solution `IsStrongItoSDESolution`. -/
theorem IsMultidimItoSDESolution.isStrongItoSDESolution
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultidimItoSDESolution ℱ W P
      (fun k ↦ hB.coord_isFilteredPreBrownianReal k) b σ X X₀) :
    IsStrongItoSDESolution hB (fun _ ↦ b) (fun k _ ↦ σ k) X₀ X := by
  have := hB.isProbabilityMeasure
  intro T
  refine ⟨hX.stronglyMeasurable_init, hX.memLp_init, hX.isStronglyPredictable, hX.ae_continuous,
    fun t _ ↦ hX.memLp t, hX.isVectorMultiItoProcess.memLp_timeMeasure hcW T, ?_, ?_, ?_⟩
  · intro k i
    exact (hX.brownianIntegrable_diff k i).locallyBrownianIntegrable.ite_le_const T
  · intro i
    filter_upwards [(hX.brownianIntegrable_drift i).locallyBrownianIntegrable.ae_integrableOn]
      with ω hω
    exact (integrableOn_Iic_iff_Ioc_aux _ T).mpr (hω T)
  · intro t ht
    have hdiff_eq (k : Fin m) (i : Fin d) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ if s ≤ T then (σ k (X s ω')).ofLp i else 0) t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ (σ k (X s ω')).ofLp i) t := by
      let H := fun s (ω' : Ω) ↦ (σ k (X s ω')).ofLp i
      let HT := fun s (ω' : Ω) ↦ if s ≤ T then (σ k (X s ω')).ofLp i else 0
      have hH_bi : BrownianIntegrable ℱ P H := hX.brownianIntegrable_diff k i
      have hHT_loc : LocallyBrownianIntegrable ℱ P HT :=
        hH_bi.locallyBrownianIntegrable.ite_le_const T
      have hloc_ito :=
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_indist (hcW k) hH_bi
      have hsub :=
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hcW k)
          hHT_loc hH_bi.locallyBrownianIntegrable
      have hz :=
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_zero_on_event_ae (hcW k)
          (hHT_loc.sub hH_bi.locallyBrownianIntegrable) t
      filter_upwards [hloc_ito.ae_eq_eval t, hsub.ae_eq_eval t, hz] with ω hli hsω hzω
      have h0 : (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (HT - H) t ω = 0 :=
        hzω fun s hs ↦ by
          have hsT : s ≤ T := hs.2.trans ht
          simp [Pi.sub_apply, HT, H, hsT]
      linarith [show (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (HT - H) t ω =
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral HT t ω -
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral H t ω from hsω]
    filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hX.isVectorMultiItoProcess.coord i).ae_eq t,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hdiff_eq k i] with ω hω hd i
    rw [hω i]; congr 1
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (hd k i).symm

end BaseAndSharpnessWitnesses

end ProbabilityTheory

end

end


