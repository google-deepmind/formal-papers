module

public import PaperLib.Analysis.Calculus.CubicTaylor
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSemilinear
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralGalerkin
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Space

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Invariance
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Dissipative Mild Semilinear Evolutions and Wasserstein Ergodicity

General $W_2$-contracting Markov kernels and semigroups, moment-free invariant measure existence
and uniqueness, moment inheritance, $C^1_q$ exponential ergodicity, Galerkin ODE dissipation,
finite-mode Galerkin invariance, Duhamel energy bounds, synchronous pathwise contraction, and
dissipative pathwise a priori bounds for spectral semilinear mild evolutions.

## Main declarations

- `ProbabilityTheory.IsW2ContractingKernel`, `ProbabilityTheory.IsW2ContractingSemigroup`,
  `ProbabilityTheory.IsW2ContractingKernel.invariantMeasure`,
  `ProbabilityTheory.IsW2ContractingKernel.unique_invariant_probabilityMeasure`,
  `ProbabilityTheory.IsW2ContractingSemigroup.invariantMeasure`,
  `ProbabilityTheory.IsW2ContractingSemigroup.unique_invariant_probabilityMeasure`,
  `ProbabilityTheory.IsW2ContractingSemigroup.integrable_norm_rpow_invariantMeasure`,
  `ProbabilityTheory.IsW2ContractingSemigroup.abs_integral_sub_invariant_le`: $W_2$-contracting
  Markov evolutions, moment-free uniqueness, moment inheritance, and $C^1_q$ ergodicity.
- `ProbabilityTheory.norm_sub_le_exp_of_galerkin`,
  `ProbabilityTheory.mem_galerkinSubspace_of_isMildSemilinearSolution`,
  `ProbabilityTheory.spectral_duhamel_energy_bound`,
  `ProbabilityTheory.norm_sub_le_exp_of_isMildSemilinearSolution`,
  `ProbabilityTheory.norm_sub_le_exp_dissipative_of_isMildSemilinearSolution`: Galerkin ODE
  dissipation, Galerkin invariance, Duhamel energy inequality, synchronous contraction, and
  dissipative a priori bounds.
- Witnesses: `ProbabilityTheory.witness_isW2ContractingKernel_real`,
  `ProbabilityTheory.witness_dissipative_mild_l2`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti TauCeti.Semigroups
open scoped InnerProductSpace NNReal ENNReal lp ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. General $W_2$-Contracting Markov Kernels and Semigroups -/

section WassersteinErgodicity

private instance instFactOneLeTwo : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Discrete-time Markov kernel `K : Kernel H H` contracting in $W_2$ with factor `r ∈ [0, 1)`. -/
class IsW2ContractingKernel {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (K : Kernel H H) (r : ℝ) : Prop where
  isMarkov : IsMarkovKernel K
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1
  contract : ∀ x y : H, wassersteinEDist 2 (K x) (K y) ≤ ENNReal.ofReal r * edist x y
  finiteMoment_zero : HasFiniteMoment 2 (K 0)

/-- Characterization of `IsW2ContractingKernel`. -/
theorem isW2ContractingKernel_iff {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (K : Kernel H H) (r : ℝ) :
    IsW2ContractingKernel K r ↔ IsMarkovKernel K ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ x y : H, wassersteinEDist 2 (K x) (K y) ≤ ENNReal.ofReal r * edist x y) ∧
      HasFiniteMoment 2 (K 0) :=
  ⟨fun h ↦ ⟨h.isMarkov, h.r_nonneg, h.r_lt_one, h.contract, h.finiteMoment_zero⟩, fun ⟨h1, h2, h3,
      h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Continuous-time Markov semigroup `P : ℝ≥0 → Kernel H H` contracting in $W_2$ at rate `γ > 0`. -/
class IsW2ContractingSemigroup {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (P : ℝ≥0 → Kernel H H) (γ : ℝ) : Prop where
  isMarkov : ∀ t : ℝ≥0, IsMarkovKernel (P t)
  id_zero : P 0 = Kernel.id
  chapmanKolmogorov : ∀ s t : ℝ≥0, P (s + t) = (P s) ∘ₖ (P t)
  gamma_pos : 0 < γ
  contract : ∀ (t : ℝ≥0) (x y : H),
    wassersteinEDist 2 (P t x) (P t y) ≤ ENNReal.ofReal (Real.exp (-γ * (t : ℝ))) * edist x y
  finiteMoment_zero : ∀ t : ℝ≥0, HasFiniteMoment 2 (P t 0)

/-- Characterization of `IsW2ContractingSemigroup`. -/
theorem isW2ContractingSemigroup_iff {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (P : ℝ≥0 → Kernel H H) (γ : ℝ) :
    IsW2ContractingSemigroup P γ ↔ (∀ t : ℝ≥0, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
      (∀ s t : ℝ≥0, P (s + t) = (P s) ∘ₖ (P t)) ∧ 0 < γ ∧
      (∀ (t : ℝ≥0) (x y : H), wassersteinEDist 2 (P t x) (P t y) ≤
        ENNReal.ofReal (Real.exp (-γ * (t : ℝ))) * edist x y) ∧
      (∀ t : ℝ≥0, HasFiniteMoment 2 (P t 0)) :=
  ⟨fun h ↦ ⟨h.isMarkov, h.id_zero, h.chapmanKolmogorov, h.gamma_pos, h.contract,
      h.finiteMoment_zero⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

section DiscreteAndContinuous

variable {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [BorelSpace H] in
/-- Contraction bound for `K` expressed with `r.toNNReal`. -/
lemma wasserstein_contract_nnreal {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) (x y : H) :
    wassersteinEDist 2 (K x) (K y) ≤ (r.toNNReal : ℝ≥0∞) * edist x y := by
  have h := hK.contract x y
  rwa [← Real.coe_toNNReal r hK.r_nonneg, ENNReal.ofReal_coe_nnreal] at h

/-- Dirac probability measure at `x : H` inside `WassersteinSpace 2 H`. -/
noncomputable def diracW2 (x : H) : WassersteinSpace 2 H :=
  WassersteinSpace.mk (diracProba x) (hasFiniteMoment_dirac 2 x)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
@[simp] theorem toProbabilityMeasure_diracW2 (x : H) :
    (diracW2 x : ProbabilityMeasure H) = diracProba x := WassersteinSpace.coe_mk _ _

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma coe_diracW2 (x : H) :
    ((diracW2 x : ProbabilityMeasure H) : Measure H) = Measure.dirac x := by
  rw [toProbabilityMeasure_diracW2]
  exact congrArg ProbabilityMeasure.toMeasure
    (rfl : diracProba x = ⟨Measure.dirac x, inferInstance⟩)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [BorelSpace H]
  [NormedAddCommGroup H] in
private lemma comp_dirac_eq_apply {K : Kernel H H} (x : H) :
    K ∘ₘ Measure.dirac x = K x := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply,
    Measure.dirac_bind (Kernel.measurable _)]

/-- Action of a $W_2$-contracting Markov kernel `K` on `WassersteinSpace 2 H` is contracting. -/
theorem contractingWith_wassersteinComp {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) :
    let _ := hK.isMarkov
    ContractingWith r.toNNReal (fun μ : WassersteinSpace 2 H ↦
      μ.comp K (L := r.toNNReal) (wasserstein_contract_nnreal hK) ⟨0, hK.finiteMoment_zero⟩) :=
  let _ := hK.isMarkov
  ⟨(Real.toNNReal_lt_iff_lt_coe hK.r_nonneg).2 hK.r_lt_one,
    WassersteinSpace.lipschitzWith_comp ENNReal.ofNat_ne_top _ _⟩

/-- Unique finite-second-moment invariant measure for a $W_2$-contracting Markov kernel `K`. -/
def IsW2ContractingKernel.invariantMeasure {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) : WassersteinSpace 2 H :=
  let _ := hK.isMarkov; let _ : Nonempty (WassersteinSpace 2 H) := ⟨diracW2 0⟩
  (contractingWith_wassersteinComp hK).fixedPoint _

/-- Invariance of `IsW2ContractingKernel.invariantMeasure`: `K ∘ₘ π = π`. -/
@[simp] theorem IsW2ContractingKernel.invariantMeasure_comp_eq {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) :
    K ∘ₘ ((hK.invariantMeasure : ProbabilityMeasure H) : Measure H) =
      ((hK.invariantMeasure : ProbabilityMeasure H) : Measure H) := by
  let _ := hK.isMarkov; let _ : Nonempty (WassersteinSpace 2 H) := ⟨diracW2 0⟩
  have hfix : (contractingWith_wassersteinComp hK).fixedPoint _ = hK.invariantMeasure := rfl
  have h := congrArg (fun μ : WassersteinSpace 2 H ↦ ((μ : ProbabilityMeasure H) : Measure H))
    (contractingWith_wassersteinComp hK).fixedPoint_isFixedPt
  rwa [WassersteinSpace.toMeasure_comp, hfix] at h

/-- Finite second moment of `K x` for any `x : H` when `K` is $W_2$-contracting. -/
theorem IsW2ContractingKernel.hasFiniteMoment_apply {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) (x : H) : HasFiniteMoment 2 (K x) := by
  let _ := hK.isMarkov
  simpa [comp_dirac_eq_apply (K := K)] using (hasFiniteMoment_dirac (2 : ℝ≥0∞) x).comp_kernel
    (L := r.toNNReal) (x₀ := 0) (by norm_num)
    (.of_forall fun y ↦ wasserstein_contract_nnreal hK 0 y) hK.finiteMoment_zero

private lemma iterate_comp_eq_pow_apply {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) (n : ℕ) (x : H) :
    let _ := hK.isMarkov
    (((fun μ : WassersteinSpace 2 H ↦ μ.comp K (L := r.toNNReal) (wasserstein_contract_nnreal hK)
      ⟨0, hK.finiteMoment_zero⟩)^[n] (diracW2 x) : ProbabilityMeasure H) : Measure H) =
      (K ^ n) x := by
  let _ := hK.isMarkov; induction n with
  | zero => dsimp only; rw [Function.iterate_zero_apply, coe_diracW2, pow_zero, Kernel.one_def,
      Kernel.id_apply]
  | succ n ih => dsimp only; rw [Function.iterate_succ_apply', WassersteinSpace.toMeasure_comp, ih,
      show K ^ (n + 1) = K ∘ₖ (K ^ n) from pow_succ' K n, Kernel.comp_apply]

/-- Finite second moment of `(K ^ n) x` for any `n : ℕ` and `x : H`. -/
theorem IsW2ContractingKernel.hasFiniteMoment_pow {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) (n : ℕ) (x : H) : HasFiniteMoment 2 ((K ^ n) x) := by
  let _ := hK.isMarkov; rw [← iterate_comp_eq_pow_apply hK n x]
  exact WassersteinSpace.hasFiniteMoment _

/-- Iterated power contraction $W_2(K^n x, K^n y) \le r^n \, d(x, y)$. -/
theorem IsW2ContractingKernel.wassersteinEDist_pow_le {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) (n : ℕ) (x y : H) :
    wassersteinEDist 2 ((K ^ n) x) ((K ^ n) y) ≤ ENNReal.ofReal (r ^ n) * edist x y := by
  let _ := hK.isMarkov
  have hdist := ((contractingWith_wassersteinComp hK).toLipschitzWith.iterate n)
    (diracW2 x) (diracW2 y)
  simp only [WassersteinSpace.edist_def, iterate_comp_eq_pow_apply, coe_diracW2,
    wassersteinEDist_dirac_dirac two_ne_zero] at hdist
  rwa [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, Real.coe_toNNReal r hK.r_nonneg] at hdist

/-- Geometric $W_2$-convergence $W_2(K^n x, \pi_K) \le r^n \, W_2(\delta_x, \pi_K)$. -/
theorem IsW2ContractingKernel.dist_pow_dirac_invariantMeasure_le {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) (n : ℕ) (x : H) :
    (wassersteinEDist 2 ((K ^ n) x)
      ((hK.invariantMeasure : ProbabilityMeasure H) : Measure H)).toReal ≤
      r ^ n * (wassersteinEDist 2 (Measure.dirac x)
        ((hK.invariantMeasure : ProbabilityMeasure H) : Measure H)).toReal := by
  let _ := hK.isMarkov; let _ : Nonempty (WassersteinSpace 2 H) := ⟨diracW2 0⟩
  have hfp : Function.IsFixedPt (fun μ : WassersteinSpace 2 H ↦ μ.comp K (L := r.toNNReal)
      (wasserstein_contract_nnreal hK) ⟨0, hK.finiteMoment_zero⟩) hK.invariantMeasure :=
    (contractingWith_wassersteinComp hK).fixedPoint_isFixedPt
  have hdist := ((contractingWith_wassersteinComp hK).toLipschitzWith.iterate n).dist_le_mul
    (diracW2 x) hK.invariantMeasure
  rw [hfp.iterate n, WassersteinSpace.dist_def, WassersteinSpace.dist_def,
    iterate_comp_eq_pow_apply hK n x, coe_diracW2] at hdist
  simpa [NNReal.coe_pow, Real.coe_toNNReal r hK.r_nonneg] using hdist

/-- **Moment-free uniqueness** for `K`: any invariant `ProbabilityMeasure H` equals `π_K`. -/
theorem IsW2ContractingKernel.unique_invariant_probabilityMeasure {K : Kernel H H} {r : ℝ}
    (hK : IsW2ContractingKernel K r) {nu : ProbabilityMeasure H}
    (hinv : K ∘ₘ (nu : Measure H) = (nu : Measure H)) :
    nu = (hK.invariantMeasure : ProbabilityMeasure H) := by
  let _ := hK.isMarkov; let _ : IsProbabilityMeasure (nu : Measure H) := inferInstance
  have hKinv : Kernel.Invariant K (nu : Measure H) := hinv
  have h_test (f : H → ℝ) (hf : LipschitzWith 1 f) (hfb : ∀ x, ‖f x‖ ≤ 1) :
      ∫ x, f x ∂(nu : Measure H) =
        ∫ x, f x ∂((hK.invariantMeasure : ProbabilityMeasure H) : Measure H) := by
    let πm : Measure H := ((hK.invariantMeasure : ProbabilityMeasure H) : Measure H)
    have hint_f (μ : Measure H) [IsFiniteMeasure μ] : Integrable f μ :=
      .of_bound hf.continuous.aestronglyMeasurable 1 (ae_of_all _ hfb)
    have hpow_eq (n : ℕ) :
        ∫ x, f x ∂(nu : Measure H) = ∫ x, ∫ y, f y ∂((K ^ n) x) ∂(nu : Measure H) := by
      conv_lhs => rw [← hKinv.pow_comp n]
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (hint_f _)]; simp
    have hW1_le (n : ℕ) (x : H) (s : ℝ)
        (h : ENNReal.ofReal s ≤ wassersteinEDist 2 ((K ^ n) x) πm) :
        s ≤ r ^ n * (wassersteinEDist 2 (Measure.dirac x) πm).toReal := by
      have hfin : wassersteinEDist 2 ((K ^ n) x) πm ≠ ∞ := by
        rw [← iterate_comp_eq_pow_apply hK n x, ← WassersteinSpace.edist_def]
        exact edist_ne_top _ _
      have hr := (ENNReal.toReal_mono hfin h).trans (hK.dist_pow_dirac_invariantMeasure_le n x)
      by_cases hs : 0 ≤ s
      · rwa [ENNReal.toReal_ofReal hs] at hr
      · exact (not_le.1 hs).le.trans (mul_nonneg (pow_nonneg hK.r_nonneg _) ENNReal.toReal_nonneg)
    have htend_pt (x : H) : Tendsto (fun n : ℕ ↦ ∫ y, f y ∂((K ^ n) x)) atTop
        (𝓝 (∫ y, f y ∂πm)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK.r_nonneg hK.r_lt_one).mul_const
          (wassersteinEDist 2 (Measure.dirac x) πm).toReal)
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      exact ⟨hW1_le n x _ ((ofReal_integral_sub_integral_le_wassersteinEDist_one hf (hint_f _)
          (hint_f _)).trans (wassersteinEDist_mono_exponent (by norm_num) _ _)),
        hW1_le n x _ (wassersteinEDist_comm (p := 2) measurable_edist ((K ^ n) x) πm ▸
          (ofReal_integral_sub_integral_le_wassersteinEDist_one hf (hint_f _)
            (hint_f _)).trans (wassersteinEDist_mono_exponent (by norm_num) _ _))⟩
    have hdom := tendsto_integral_of_dominated_convergence (μ := (nu : Measure H)) (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hf.continuous.stronglyMeasurable.integral_kernel (κ := K ^ n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_integral_abs.trans ((integral_mono (hint_f ((K ^ n) x)).abs
          (integrable_const (1 : ℝ)) fun y ↦ by simpa [Real.norm_eq_abs] using hfb y).trans_eq
            (by simp))) (ae_of_all _ htend_pt)
    rw [show ∫ _ : H, (∫ y, f y ∂πm) ∂(nu : Measure H) = ∫ y, f y ∂πm by simp] at hdom
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hpow_eq) hdom
  refine tendsto_nhds_unique (f := fun _ : ℕ ↦ nu) (l := atTop) tendsto_const_nhds
    ((tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
      zero_lt_one).mpr (tendsto_const_nhds.congr fun _ ↦ (le_antisymm
        (iSup₂_le fun f hf ↦ iSup_le fun hfb ↦ ?_) zero_le).symm))
  rw [h_test f hf (fun x ↦ by simpa using hfb x), sub_self, abs_zero, ENNReal.ofReal_zero]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [BorelSpace H] in
/-- Evaluating `P` at `t > 0` yields a $W_2$-contracting kernel with factor `exp (-γ * t)`. -/
theorem IsW2ContractingSemigroup.toKernel {P : ℝ≥0 → Kernel H H} {γ : ℝ}
    (hP : IsW2ContractingSemigroup P γ) {t : ℝ≥0} (ht : 0 < t) :
    IsW2ContractingKernel (P t) (Real.exp (-γ * (t : ℝ))) :=
  { isMarkov := hP.isMarkov t, r_nonneg := (Real.exp_pos _).le, contract := hP.contract t,
    r_lt_one := Real.exp_lt_one_iff.mpr (by nlinarith [hP.gamma_pos, NNReal.coe_pos.mpr ht]),
    finiteMoment_zero := hP.finiteMoment_zero t }

/-- Unique finite-second-moment invariant measure for `P`, constructed via `P 1`. -/
def IsW2ContractingSemigroup.invariantMeasure {P : ℝ≥0 → Kernel H H} {γ : ℝ}
    (hP : IsW2ContractingSemigroup P γ) : WassersteinSpace 2 H :=
  (hP.toKernel zero_lt_one).invariantMeasure

/-- Semigroup invariance `(P t) ∘ₘ π = π` for all `t : ℝ≥0`. -/
@[simp] theorem IsW2ContractingSemigroup.invariantMeasure_comp_eq {P : ℝ≥0 → Kernel H H} {γ : ℝ}
    (hP : IsW2ContractingSemigroup P γ) (t : ℝ≥0) :
    P t ∘ₘ ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) =
      ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) := by
  let _ := hP.isMarkov; let h1 := hP.toKernel zero_lt_one
  let ν : ProbabilityMeasure H :=
    ⟨P t ∘ₘ ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H), inferInstance⟩
  have hν_inv : P 1 ∘ₘ (ν : Measure H) = (ν : Measure H) := by
    change P 1 ∘ₘ (P t ∘ₘ ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)) = _
    rw [Measure.comp_assoc, ← hP.chapmanKolmogorov 1 t, add_comm (1 : ℝ≥0) t,
      hP.chapmanKolmogorov t 1, ← Measure.comp_assoc]
    change P t ∘ₘ (P 1 ∘ₘ ((h1.invariantMeasure : ProbabilityMeasure H) : Measure H)) = _
    rw [h1.invariantMeasure_comp_eq]; rfl
  exact congrArg (fun μ : ProbabilityMeasure H ↦ (μ : Measure H))
    (h1.unique_invariant_probabilityMeasure hν_inv)

/-- Finite second moment of `P t x` for all `t : ℝ≥0` and `x : H`. -/
theorem IsW2ContractingSemigroup.hasFiniteMoment_apply {P : ℝ≥0 → Kernel H H} {γ : ℝ}
    (hP : IsW2ContractingSemigroup P γ) (t : ℝ≥0) (x : H) : HasFiniteMoment 2 (P t x) := by
  let _ := hP.isMarkov
  simpa [comp_dirac_eq_apply (K := P t)] using (hasFiniteMoment_dirac (2 : ℝ≥0∞) x).comp_kernel
    (L := (Real.exp (-γ * (t : ℝ))).toNNReal) (x₀ := 0) (by norm_num)
    (.of_forall fun y ↦ by
      have h := hP.contract t 0 y
      rwa [← Real.coe_toNNReal _ (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal] at h)
    (hP.finiteMoment_zero t)

/-- Exponential $W_2$-convergence $W_2(P_t x, \pi) \le e^{-\gamma t} W_2(\delta_x, \pi)$. -/
theorem IsW2ContractingSemigroup.dist_dirac_invariantMeasure_le
    {P : ℝ≥0 → Kernel H H} {γ : ℝ} (hP : IsW2ContractingSemigroup P γ) (t : ℝ≥0) (x : H) :
    (wassersteinEDist 2 (P t x)
      ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)).toReal ≤
      Real.exp (-γ * (t : ℝ)) * (wassersteinEDist 2 (Measure.dirac x)
        ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)).toReal := by
  let _ := hP.isMarkov; have hinv := hP.invariantMeasure_comp_eq t
  have hμ : HasFiniteMoment 2 (P t ∘ₘ Measure.dirac x) := by
    rw [comp_dirac_eq_apply (K := P t)]; exact hP.hasFiniteMoment_apply t x
  have hν : HasFiniteMoment 2
      (P t ∘ₘ ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)) := by
    simpa [hinv] using hP.invariantMeasure.hasFiniteMoment
  have hW := wassersteinEDist_comp_le_mul (by norm_num) ENNReal.ofNat_ne_top hμ hν
    (L := (Real.exp (-γ * (t : ℝ))).toNNReal) fun a b ↦ by
      have h := hP.contract t a b
      rwa [← Real.coe_toNNReal _ (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal] at h
  rw [comp_dirac_eq_apply (K := P t), hinv] at hW
  have hfin : wassersteinEDist 2 (Measure.dirac x)
      ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) ≠ ∞ := by
    rw [← coe_diracW2 x, ← WassersteinSpace.edist_def]; exact edist_ne_top _ _
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hW
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_pos _).le] at hreal

/-- **Moment-free uniqueness** for `P`: any probability measure invariant under `P` equals `π`. -/
theorem IsW2ContractingSemigroup.unique_invariant_probabilityMeasure {P : ℝ≥0 → Kernel H H}
    {γ : ℝ} (hP : IsW2ContractingSemigroup P γ) {nu : ProbabilityMeasure H}
    (hinv : ∀ t : ℝ≥0, P t ∘ₘ (nu : Measure H) = (nu : Measure H)) :
    nu = (hP.invariantMeasure : ProbabilityMeasure H) :=
  (hP.toKernel zero_lt_one).unique_invariant_probabilityMeasure (hinv 1)

/-- **Moment inheritance**: uniform `p`-moment bounds along `P t 0` pass to `invariantMeasure`. -/
theorem IsW2ContractingSemigroup.integrable_norm_rpow_invariantMeasure
    {P : ℝ≥0 → Kernel H H} {γ : ℝ} (hP : IsW2ContractingSemigroup P γ)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hmom : ∀ t : ℝ≥0, ∫ y, ‖y‖ ^ p ∂(P t 0) ≤ C)
    (hint : ∀ t : ℝ≥0, Integrable (fun y ↦ ‖y‖ ^ p) (P t 0)) :
    Integrable (fun y ↦ ‖y‖ ^ p) ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) ∧
      ∫ y, ‖y‖ ^ p ∂((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) ≤ C := by
  let _ := hP.isMarkov
  let μs : ℕ → WassersteinSpace 2 H := fun n ↦
    WassersteinSpace.mk ⟨P n 0, inferInstance⟩ (hP.hasFiniteMoment_apply n 0)
  have hμs (n : ℕ) : ((μs n : ProbabilityMeasure H) : Measure H) = P n 0 :=
    congrArg (fun μ : ProbabilityMeasure H ↦ (μ : Measure H))
      (WassersteinSpace.coe_mk ⟨P n 0, inferInstance⟩ (hP.hasFiniteMoment_apply n 0))
  have htendW2 : Tendsto μs atTop (𝓝 hP.invariantMeasure) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ)) *
        (wassersteinEDist 2 (Measure.dirac (0 : H))
          ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)).toReal) atTop (𝓝 0) by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hP.gamma_pos))).mul_const _) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩; have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      ENNReal.toReal_nonneg)] at hNn
    change dist (μs n) hP.invariantMeasure < ε; rw [WassersteinSpace.dist_def, hμs]
    exact (hP.dist_dirac_invariantMeasure_le n 0).trans_lt hNn
  have hlin_fin : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p)
      ∂((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) ≤ ENNReal.ofReal C :=
    (le_liminf_lintegral_of_tendsto_probabilityMeasure
      (ENNReal.continuous_ofReal.comp
        (continuous_norm.rpow_const fun _ ↦ Or.inr hp)).lowerSemicontinuous
      ((WassersteinSpace.continuous_toProbabilityMeasure.tendsto _).comp htendW2)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [hμs, ← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal (hmom n)).frequently)
  have hint_pi : Integrable (fun y ↦ ‖y‖ ^ p)
      ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H) :=
    ⟨(continuous_norm.rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin_fin).lt_top⟩
  exact ⟨hint_pi, (ENNReal.ofReal_le_ofReal_iff hC).mp
    ((ofReal_integral_eq_lintegral_ofReal hint_pi (ae_of_all _ fun _ ↦ by positivity)).trans_le
      hlin_fin)⟩

private lemma integrable_of_poly_growth_2q [NormedSpace ℝ H] {q : ℕ} {φ : H → ℝ}
    (hφ_diff : Differentiable ℝ φ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L * (1 + ‖x‖ ^ q)) {μ : Measure H} [IsProbabilityMeasure μ]
    (hμ2 : HasFiniteMoment 2 μ) (hμ2q : Integrable (fun y ↦ ‖y‖ ^ (2 * q)) μ) :
    Integrable φ μ := by
  have hμ_mom2 : Integrable (fun y : H ↦ ‖y‖ ^ 2) μ := by
    simpa [Real.rpow_two] using hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hμ_q1 : Integrable (fun y : H ↦ ‖y‖ ^ (q + 1)) μ := by
    refine ((integrable_const 1).add hμ2q |>.add hμ_mom2).mono'
      (continuous_norm.pow (q + 1)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · linarith [pow_le_one₀ (norm_nonneg y) hy (n := q + 1),
        pow_nonneg (norm_nonneg y) (2 * q), sq_nonneg ‖y‖]
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp; nlinarith [sq_nonneg (‖y‖ - 1)]
      · linarith [pow_le_pow_right₀ hy.le (by omega : q + 1 ≤ 2 * q), sq_nonneg ‖y‖]
  refine ((integrable_const (|φ 0| + L)).add (hμ_q1.const_mul (2 * L))).mono'
    hφ_diff.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  have hbd := ContDiff.norm_le_of_norm_fderiv_poly_growth hφ_diff hL0 hL y
  simp only [Real.norm_eq_abs] at hbd ⊢
  have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ (q + 1) := by
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · linarith [pow_nonneg (norm_nonneg y) (q + 1)]
    · linarith [show ‖y‖ ≤ ‖y‖ ^ (q + 1) by
        simpa using pow_le_pow_right₀ hy.le (Nat.le_add_left 1 q)]
  nlinarith [show (1 + ‖y‖ ^ q) * ‖y‖ = ‖y‖ + ‖y‖ ^ (q + 1) by rw [add_mul, one_mul, ← pow_succ]]

private lemma abs_integral_sub_invariant_of_w2_bound [NormedSpace ℝ H] (π : WassersteinSpace 2 H)
    {q : ℕ} {φ : H → ℝ} (hφ : ContDiff.IsContDiffPolyGrowth q φ) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hmom_pi : Integrable (fun y ↦ ‖y‖ ^ (2 * q)) ((π : ProbabilityMeasure H) : Measure H)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (μ : Measure H) [IsProbabilityMeasure μ],
      HasFiniteMoment 2 μ → Integrable (fun y ↦ ‖y‖ ^ (2 * q)) μ →
      ∀ x : H, ∫ y, ‖y‖ ^ (2 * q) ∂μ ≤ Cm * (1 + ‖x‖ ^ (2 * q)) → ∀ r : ℝ, 0 ≤ r →
      (wassersteinEDist 2 μ ((π : ProbabilityMeasure H) : Measure H)).toReal ≤
        r * (wassersteinEDist 2 (Measure.dirac x) ((π : ProbabilityMeasure H) : Measure H)).toReal →
      |∫ y, φ y ∂μ - ∫ y, φ y ∂((π : ProbabilityMeasure H) : Measure H)| ≤
        C' * r * (1 + ‖x‖ ^ (q + 1)) := by
  rw [ContDiff.isContDiffPolyGrowth_iff] at hφ; obtain ⟨hφ_c1, L, hL0, hL⟩ := hφ
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  let πm : Measure H := ((π : ProbabilityMeasure H) : Measure H)
  have hpi_mom2 : HasFiniteMoment 2 πm := π.hasFiniteMoment
  have hmom_πm : Integrable (fun y ↦ ‖y‖ ^ (2 * q)) πm := hmom_pi
  have hint_φ_pi : Integrable φ πm := integrable_of_poly_growth_2q hφ_diff hL0 hL hpi_mom2 hmom_πm
  let Mpi2q : ℝ := ∫ y, ‖y‖ ^ (2 * q) ∂πm
  have hMpi2q_nn : 0 ≤ Mpi2q := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  let Mpi2 : ℝ := (wassersteinEDist 2 (Measure.dirac (0 : H)) πm).toReal
  let A : ℝ := Real.sqrt (3 + 3 * (2 ^ q) ^ 2 * (Cm + Mpi2q))
  refine ⟨2 * L * max 1 A * max 1 (1 + Mpi2), by positivity,
    fun μ _ hμ2 hμ_int x hμ_bd r hr_nn hr_w2 ↦ ?_⟩
  have hint_φ_μ : Integrable φ μ := integrable_of_poly_growth_2q hφ_diff hL0 hL hμ2 hμ_int
  obtain ⟨γc, hγc, hγc_eq⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero
    ENNReal.ofNat_ne_top μ πm ⟨μ.prod πm, ⟨Measure.fst_prod, Measure.snd_prod⟩⟩
  have _ : IsProbabilityMeasure γc := hγc.isProbabilityMeasure
  have hfst : Measure.map Prod.fst γc = μ := hγc.fst_eq
  have hsnd : Measure.map Prod.snd γc = πm := hγc.snd_eq
  have hφ1 : Integrable (fun z : H × H ↦ φ z.1) γc :=
    (hfst.symm ▸ hint_φ_μ).comp_measurable measurable_fst
  have hφ2 : Integrable (fun z : H × H ↦ φ z.2) γc :=
    (hsnd.symm ▸ hint_φ_pi).comp_measurable measurable_snd
  have hq1 : Integrable (fun z : H × H ↦ ‖z.1‖ ^ (2 * q)) γc :=
    (hfst.symm ▸ hμ_int).comp_measurable measurable_fst
  have hq2 : Integrable (fun z : H × H ↦ ‖z.2‖ ^ (2 * q)) γc :=
    (hsnd.symm ▸ hmom_πm).comp_measurable measurable_snd
  have hd_sq : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) γc := by
    have h1 : HasFiniteMoment 2 γc.fst := by rw [Measure.fst, hfst]; exact hμ2
    have h2 : HasFiniteMoment 2 γc.snd := by rw [Measure.snd, hsnd]; exact hpi_mom2
    exact integrable_norm_sub_sq_of_hasFiniteMoment h1 h2
  have heLp_sq : ∫ z : H × H, ‖z.1 - z.2‖ ^ 2 ∂γc = (wassersteinEDist 2 μ πm).toReal ^ 2 := by
    have hpow := congrArg (fun u : ℝ≥0∞ ↦ (u ^ (2 : ℝ)).toReal) hγc_eq
    have heLp : (eLpNorm (fun z : H × H ↦ edist z.1 z.2) 2 γc) ^ (2 : ℝ) =
        ∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ) ∂γc := by
      simpa using eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable (μ := γc) (f := fun z : H × H ↦ edist z.1 z.2)
    have hle_eq : ∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ) ∂γc =
        ENNReal.ofReal (∫ z : H × H, ‖z.1 - z.2‖ ^ 2 ∂γc) := by
      rw [lintegral_congr (fun z ↦ by
          rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]),
        ← ofReal_integral_eq_lintegral_ofReal hd_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    rwa [heLp, hle_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.rpow_two, ENNReal.toReal_pow] at hpow
  let g : H × H → ℝ := fun z ↦ L * (1 + 2 ^ q * (‖z.1‖ ^ q + ‖z.2‖ ^ q))
  let G : H × H → ℝ := fun z ↦
    L ^ 2 * (3 + 3 * (2 ^ q) ^ 2 * ‖z.1‖ ^ (2 * q) + 3 * (2 ^ q) ^ 2 * ‖z.2‖ ^ (2 * q))
  have hg_point (z : H × H) : (g z) ^ 2 ≤ G z := by
    have h1 : ‖z.1‖ ^ (2 * q) = (‖z.1‖ ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    have h2 : ‖z.2‖ ^ (2 * q) = (‖z.2‖ ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    dsimp [g, G]; rw [h1, h2]
    nlinarith [sq_nonneg (L - L * 2 ^ q * ‖z.1‖ ^ q),
      sq_nonneg (L * 2 ^ q * ‖z.1‖ ^ q - L * 2 ^ q * ‖z.2‖ ^ q),
      sq_nonneg (L * 2 ^ q * ‖z.2‖ ^ q - L)]
  have hg_cont : Continuous g :=
    (continuous_const.add ((continuous_norm.comp continuous_fst).pow q |>.add
      ((continuous_norm.comp continuous_snd).pow q) |>.const_mul (2 ^ q))).const_mul L
  have hg_rhs : Integrable G γc :=
    (((integrable_const 3).add (hq1.const_mul _)).add (hq2.const_mul _)).const_mul _
  have hg_sq : Integrable (fun z : H × H ↦ (g z) ^ 2) γc :=
    hg_rhs.mono' (hg_cont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_point z)
  have hprod_int : Integrable (fun z : H × H ↦ g z * ‖z.1 - z.2‖) γc :=
    ((hg_sq.add hd_sq).const_mul (1 / 2 : ℝ)).mono'
      (hg_cont.mul (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
        nlinarith [sq_nonneg (|g z| - ‖z.1 - z.2‖), sq_abs (g z)])
  have hmem_g : MemLp g 2 γc := (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr
    (by simpa [Real.norm_eq_abs] using hg_sq)
  have hmem_d : MemLp (fun z : H × H ↦ ‖z.1 - z.2‖) 2 γc :=
    (memLp_two_iff_integrable_sq (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs] using hd_sq)
  have h_cs : ∫ z : H × H, g z * ‖z.1 - z.2‖ ∂γc ≤
      Real.sqrt (∫ z : H × H, (g z) ^ 2 ∂γc) * Real.sqrt (∫ z : H × H, ‖z.1 - z.2‖ ^ 2 ∂γc) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := γc) (f := g) (g := fun z : H × H ↦ ‖z.1 - z.2‖)
        Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ mul_nonneg hL0 (by positivity))
        (ae_of_all _ fun _ ↦ norm_nonneg _) (by rwa [ENNReal.ofReal_ofNat])
        (by rwa [ENNReal.ofReal_ofNat])
  have hg_sq_le : ∫ z : H × H, (g z) ^ 2 ∂γc ≤
      L ^ 2 * (3 + 3 * (2 ^ q) ^ 2 * (Cm * (1 + ‖x‖ ^ (2 * q)) + Mpi2q)) := by
    have h1 : ∫ z : H × H, ‖z.1‖ ^ (2 * q) ∂γc = ∫ y, ‖y‖ ^ (2 * q) ∂μ := by
      simpa [hfst] using (integral_map (f := fun y : H ↦ ‖y‖ ^ (2 * q)) measurable_fst.aemeasurable
        (continuous_norm.pow (2 * q)).aestronglyMeasurable (μ := γc)).symm
    have h2 : ∫ z : H × H, ‖z.2‖ ^ (2 * q) ∂γc = Mpi2q := by
      simpa [hsnd] using (integral_map (f := fun y : H ↦ ‖y‖ ^ (2 * q)) measurable_snd.aemeasurable
        (continuous_norm.pow (2 * q)).aestronglyMeasurable (μ := γc)).symm
    calc ∫ z : H × H, (g z) ^ 2 ∂γc ≤ ∫ z : H × H, G z ∂γc := integral_mono hg_sq hg_rhs hg_point
      _ = L ^ 2 * (3 + 3 * (2 ^ q) ^ 2 * (∫ z, ‖z.1‖ ^ (2 * q) ∂γc +
            ∫ z, ‖z.2‖ ^ (2 * q) ∂γc)) := by
          dsimp [G]
          have h12 : Integrable (fun a : H × H ↦ 3 + 3 * (2 ^ q) ^ 2 * ‖a.1‖ ^ (2 * q)) γc :=
            (integrable_const 3).add (hq1.const_mul _)
          rw [integral_const_mul, integral_add h12 (hq2.const_mul _),
            integral_add (integrable_const 3) (hq1.const_mul _), integral_const, probReal_univ,
            one_smul, integral_const_mul, integral_const_mul]; ring
      _ ≤ _ := by rw [h1, h2]; gcongr
  have hsqrt_g : Real.sqrt (∫ z : H × H, (g z) ^ 2 ∂γc) ≤ L * max 1 A * (1 + ‖x‖ ^ q) := by
    have hsq : 1 + ‖x‖ ^ (2 * q) ≤ (1 + ‖x‖ ^ q) ^ 2 := by
      rw [show ‖x‖ ^ (2 * q) = (‖x‖ ^ q) ^ 2 by rw [← pow_mul, mul_comm]]
      nlinarith [pow_nonneg (norm_nonneg x) q]
    have hinner : 3 + 3 * (2 ^ q) ^ 2 * (Cm * (1 + ‖x‖ ^ (2 * q)) + Mpi2q) ≤
        A ^ 2 * (1 + ‖x‖ ^ q) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1_le : 1 ≤ (1 + ‖x‖ ^ q) ^ 2 := by nlinarith [pow_nonneg (norm_nonneg x) q]
      have hCm_le := mul_le_mul_of_nonneg_left hsq hCm
      have hM_le : Mpi2q ≤ Mpi2q * (1 + ‖x‖ ^ q) ^ 2 := by
        nlinarith [mul_nonneg hMpi2q_nn (sub_nonneg.mpr h1_le)]
      nlinarith [mul_nonneg (show 0 ≤ 3 * (2 ^ q : ℝ) ^ 2 by positivity)
        (show 0 ≤ (Cm + Mpi2q) * (1 + ‖x‖ ^ q) ^ 2 -
          (Cm * (1 + ‖x‖ ^ (2 * q)) + Mpi2q) by linarith)]
    calc Real.sqrt (∫ z : H × H, (g z) ^ 2 ∂γc)
        ≤ Real.sqrt (L ^ 2 * (A ^ 2 * (1 + ‖x‖ ^ q) ^ 2)) :=
          Real.sqrt_le_sqrt (hg_sq_le.trans (mul_le_mul_of_nonneg_left hinner (sq_nonneg L)))
      _ = L * A * (1 + ‖x‖ ^ q) := by
          rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hL0,
            Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hsqrt_d : Real.sqrt (∫ z : H × H, ‖z.1 - z.2‖ ^ 2 ∂γc) ≤ r * (‖x‖ + Mpi2) := by
    rw [heLp_sq, Real.sqrt_sq ENNReal.toReal_nonneg]
    have htr := wassersteinEDist_triangle measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Measure.dirac x) (Measure.dirac (0 : H)) πm
    rw [wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, dist_zero_right] at htr
    have hfin0 : wassersteinEDist 2 (Measure.dirac (0 : H)) πm ≠ ∞ := by
      rw [← coe_diracW2 0, ← WassersteinSpace.edist_def]; exact edist_ne_top _ _
    have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin0⟩) htr
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin0,
      ENNReal.toReal_ofReal (norm_nonneg _)] at htri
    exact hr_w2.trans (mul_le_mul_of_nonneg_left htri hr_nn)
  have hprod_x : (1 + ‖x‖ ^ q) * (‖x‖ + Mpi2) ≤ 2 * max 1 (1 + Mpi2) * (1 + ‖x‖ ^ (q + 1)) := by
    have h1 : ‖x‖ + Mpi2 ≤ max 1 (1 + Mpi2) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg x, le_max_left (1 : ℝ) (1 + Mpi2), le_max_right (1 : ℝ) (1 + Mpi2)]
    have h2 : (1 + ‖x‖ ^ q) * (1 + ‖x‖) ≤ 2 * (1 + ‖x‖ ^ (q + 1)) := by
      rw [show (1 + ‖x‖ ^ q) * (1 + ‖x‖) = 1 + ‖x‖ ^ q + ‖x‖ + ‖x‖ ^ (q + 1) by
        rw [pow_succ]; ring]
      rcases le_or_gt ‖x‖ 1 with hx | hx
      · nlinarith [mul_nonneg (sub_nonneg.mpr hx)
          (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hx (n := q))), pow_succ ‖x‖ q]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hx.le (n := q))) (sub_nonneg.mpr hx.le),
          pow_succ ‖x‖ q]
    calc (1 + ‖x‖ ^ q) * (‖x‖ + Mpi2) ≤ (1 + ‖x‖ ^ q) * (max 1 (1 + Mpi2) * (1 + ‖x‖)) := by gcongr
      _ ≤ max 1 (1 + Mpi2) * (2 * (1 + ‖x‖ ^ (q + 1))) := by
          nlinarith [le_max_left (1 : ℝ) (1 + Mpi2)]
      _ = _ := by ring
  have h_diff_eq : ∫ y, φ y ∂μ - ∫ y, φ y ∂πm = ∫ z : H × H, (φ z.1 - φ z.2) ∂γc := by
    rw [integral_sub hφ1 hφ2]; congr 1
    · rw [← integral_map measurable_fst.aemeasurable hφ_diff.continuous.aestronglyMeasurable, hfst]
    · rw [← integral_map measurable_snd.aemeasurable hφ_diff.continuous.aestronglyMeasurable, hsnd]
  calc |∫ y, φ y ∂μ - ∫ y, φ y ∂πm| = |∫ z : H × H, (φ z.1 - φ z.2) ∂γc| := by rw [h_diff_eq]
    _ ≤ ∫ z : H × H, |φ z.1 - φ z.2| ∂γc := abs_integral_le_integral_abs
    _ ≤ ∫ z : H × H, g z * ‖z.1 - z.2‖ ∂γc := integral_mono (hφ1.sub hφ2).abs hprod_int fun z ↦
        ContDiff.norm_sub_le_two_pow_of_norm_fderiv_poly_growth hφ_diff hL0 hL z.1 z.2
    _ ≤ _ := h_cs
    _ ≤ (L * max 1 A * (1 + ‖x‖ ^ q)) * (r * (‖x‖ + Mpi2)) :=
        mul_le_mul hsqrt_g hsqrt_d (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 2 * L * max 1 A * max 1 (1 + Mpi2) * r * (1 + ‖x‖ ^ (q + 1)) := by
        have hmul : L * max 1 A * r * ((1 + ‖x‖ ^ q) * (‖x‖ + Mpi2)) ≤
            L * max 1 A * r * (2 * max 1 (1 + Mpi2) * (1 + ‖x‖ ^ (q + 1))) := by gcongr
        linarith

/-- **Geometric ergodicity for $C^1_q$ observables under a $W_2$-contracting kernel**. -/
theorem IsW2ContractingKernel.abs_integral_sub_invariant_le [NormedSpace ℝ H]
    {K : Kernel H H} {r : ℝ} (hK : IsW2ContractingKernel K r) {q : ℕ} {φ : H → ℝ}
    (hφ : ContDiff.IsContDiffPolyGrowth q φ) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hmom_kn : ∀ n x, Integrable (fun y ↦ ‖y‖ ^ (2 * q)) ((K ^ n) x) ∧
      ∫ y, ‖y‖ ^ (2 * q) ∂((K ^ n) x) ≤ Cm * (1 + ‖x‖ ^ (2 * q)))
    (hmom_pi : Integrable (fun y ↦ ‖y‖ ^ (2 * q))
      ((hK.invariantMeasure : ProbabilityMeasure H) : Measure H)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (n : ℕ) (x : H),
      |∫ y, φ y ∂((K ^ n) x) -
        ∫ y, φ y ∂((hK.invariantMeasure : ProbabilityMeasure H) : Measure H)| ≤
        C' * r ^ n * (1 + ‖x‖ ^ (q + 1)) := by
  let _ := hK.isMarkov
  obtain ⟨C', hC', hbd⟩ := abs_integral_sub_invariant_of_w2_bound hK.invariantMeasure hφ hCm hmom_pi
  exact ⟨C', hC', fun n x ↦ hbd ((K ^ n) x) (hK.hasFiniteMoment_pow n x) (hmom_kn n x).1 x
    (hmom_kn n x).2 (r ^ n) (pow_nonneg hK.r_nonneg n) (hK.dist_pow_dirac_invariantMeasure_le n x)⟩

/-- **Exponential ergodicity for $C^1_q$ observables under a $W_2$-contracting semigroup**. -/
theorem IsW2ContractingSemigroup.abs_integral_sub_invariant_le [NormedSpace ℝ H]
    {P : ℝ≥0 → Kernel H H} {γ : ℝ} (hP : IsW2ContractingSemigroup P γ) {q : ℕ} {φ : H → ℝ}
    (hφ : ContDiff.IsContDiffPolyGrowth q φ) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hmom_pt : ∀ t x, Integrable (fun y ↦ ‖y‖ ^ (2 * q)) (P t x) ∧
      ∫ y, ‖y‖ ^ (2 * q) ∂(P t x) ≤ Cm * (1 + ‖x‖ ^ (2 * q)))
    (hmom_pi : Integrable (fun y ↦ ‖y‖ ^ (2 * q))
      ((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (t : ℝ≥0) (x : H),
      |∫ y, φ y ∂(P t x) -
        ∫ y, φ y ∂((hP.invariantMeasure : ProbabilityMeasure H) : Measure H)| ≤
        C' * Real.exp (-γ * (t : ℝ)) * (1 + ‖x‖ ^ (q + 1)) := by
  let _ := hP.isMarkov
  obtain ⟨C', hC', hbd⟩ := abs_integral_sub_invariant_of_w2_bound hP.invariantMeasure hφ hCm hmom_pi
  exact ⟨C', hC', fun t x ↦ hbd (P t x) (hP.hasFiniteMoment_apply t x) (hmom_pt t x).1 x
    (hmom_pt t x).2 (Real.exp (-γ * (t : ℝ))) (Real.exp_pos _).le
    (hP.dist_dirac_invariantMeasure_le t x)⟩

end DiscreteAndContinuous

end WassersteinErgodicity

/-! ### 2. Galerkin ODE Dissipation and Synchronous Pathwise Contraction -/

section DissipativePathwise

/-- **Galerkin ODE dissipation**: if `u v : ℝ → H` satisfy
`HasDerivAt u (A (u t) + F t (u t) + g t) t` and `HasDerivAt v (A (v t) + F t (v t) + g t) t`
on `[s, T]` with linear `A` satisfying `⟪A w, w⟫_ℝ ≤ -lam * ‖w‖ ^ 2` and
`⟪x - y, F t x - F t y⟫_ℝ ≤ K * ‖x - y‖ ^ 2`, then
`‖u t - v t‖ ≤ exp (-(lam - K) * (t - s)) * ‖u s - v s‖` for all `t ∈ [s, T]`. -/
theorem norm_sub_le_exp_of_galerkin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ[ℝ] H} {F : ℝ → H → H} {g : ℝ → H} {lam K s T : ℝ} (hsT : s ≤ T)
    (hA : ∀ w : H, ⟪A w, w⟫_ℝ ≤ -lam * ‖w‖ ^ 2)
    (hF : ∀ (t : ℝ) (x y : H), ⟪x - y, F t x - F t y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {u v : ℝ → H}
    (hu : ∀ t ∈ Set.Icc s T, HasDerivAt u (A (u t) + F t (u t) + g t) t)
    (hv : ∀ t ∈ Set.Icc s T, HasDerivAt v (A (v t) + F t (v t) + g t) t)
    {t : ℝ} (ht : t ∈ Set.Icc s T) :
    ‖u t - v t‖ ≤ Real.exp (-(lam - K) * (t - s)) * ‖u s - v s‖ := by
  let α : ℝ := 2 * (lam - K)
  let φ : ℝ → ℝ := fun r ↦ Real.exp (α * r) * ‖u r - v r‖ ^ 2
  have hderiv : ∀ r ∈ Set.Icc s T, HasDerivAt φ (Real.exp (α * r) *
      (α * ‖u r - v r‖ ^ 2 + 2 * ⟪u r - v r, A (u r - v r) + (F r (u r) - F r (v r))⟫_ℝ)) r := by
    intro r hr
    have hsub : HasDerivAt (fun τ ↦ u τ - v τ) (A (u r - v r) + (F r (u r) - F r (v r))) r := by
      convert (hu r hr).sub (hv r hr) using 1; simp only [map_sub]; abel
    have hexp : HasDerivAt (fun τ ↦ Real.exp (α * τ)) (α * Real.exp (α * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul α).exp
    convert hexp.mul hsub.norm_sq using 1; ring
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T)
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hderiv r (interior_subset hr)).hasDerivWithinAt) (fun r _ ↦ by
      rw [inner_add_right]; refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hA' := hA (u r - v r); rw [real_inner_comm] at hA'
      dsimp [α]; linarith [hF r (u r) (v r)]) ⟨le_rfl, hsT⟩ ht ht.1
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖u t - v t‖ ^ 2 = Real.exp (-(α * t)) * φ t := by
        dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(α * t)) * φ s := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (Real.exp (-(lam - K) * (t - s)) * ‖u s - v s‖) ^ 2 := by
        dsimp [φ, α]; rw [mul_pow, ← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add]; congr 2;
            ring

section SpectralDissipative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H)

private noncomputable def galerkinGen (ev : ℕ → ℝ) (N : ℕ) : H →L[ℝ] H :=
  b.spectralMultiplier (fun k ↦ if k < N then -ev k else 0)
    ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k ↦ |ev k|),
      fun k ↦ by
        split_ifs with hk
        · rw [abs_neg]
          exact Finset.le_sup' (fun j ↦ |ev j|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
        · rw [abs_zero]; exact (abs_nonneg (ev 0)).trans
            (Finset.le_sup' (fun j ↦ |ev j|) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))⟩

omit [CompleteSpace H] in
private lemma inner_galerkinGen_le {ev : ℕ → ℝ} {lam : ℝ} (hge : ∀ k, lam ≤ ev k)
    (N : ℕ) (w : H) : ⟪galerkinGen b ev N w, w⟫_ℝ ≤ -lam * ‖b.galerkinProj N w‖ ^ 2 := by
  have h1 : ⟪galerkinGen b ev N w, w⟫_ℝ = ∑ k ∈ Finset.range N, (-ev k) * (b.repr w k) ^ 2 := by
    rw [galerkinGen, b.inner_spectralMultiplier]
    refine (hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_).tsum_eq.trans
      (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]; ring)
    simp [Finset.mem_range.not.mp hk]
  have h2 : ‖b.galerkinProj N w‖ ^ 2 = ∑ k ∈ Finset.range N, (b.repr w k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, b.galerkinProj_def, b.inner_spectralMultiplier]
    refine (hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_).tsum_eq.trans
      (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]; ring)
    simp [Finset.mem_range.not.mp hk]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ by nlinarith [hge k, sq_nonneg (b.repr w k)]

omit [CompleteSpace H] in
private lemma hasDerivAt_galerkinProj_spectralSemigroup (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (N : ℕ) (x : H) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ b.galerkinProj N (b.spectralSemigroupOp ev hev τ x))
      (galerkinGen b ev N (b.spectralSemigroupOp ev hev t x)) t := by
  have hcongr : (fun τ : ℝ ↦ b.galerkinProj N (b.spectralSemigroupOp ev hev τ x)) =ᶠ[𝓝 t]
      fun τ ↦ ∑ k ∈ Finset.range N, (Real.exp (-ev k * τ) * b.repr x k) • b k := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    rw [b.galerkinProj_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [b.repr_spectralSemigroupOp, max_eq_left hτ.le]
  have hsum : HasDerivAt (fun τ : ℝ ↦
      ∑ k ∈ Finset.range N, (Real.exp (-ev k * τ) * b.repr x k) • b k)
      (∑ k ∈ Finset.range N, ((-ev k * Real.exp (-ev k * t)) * b.repr x k) • b k) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-ev k * τ) * b.repr x k)
          ((-ev k * Real.exp (-ev k * t)) * b.repr x k) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-ev k)).exp).mul_const (b.repr x k)
      simpa [mul_assoc] using hd.smul_const (b k)
  refine (hsum.congr_of_eventuallyEq hcongr).congr_deriv ?_
  apply b.repr.injective; ext j
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, b.repr_self, lp.single_apply, Pi.single_apply]
  rw [galerkinGen, b.repr_spectralMultiplier, b.repr_spectralSemigroupOp, max_eq_left ht.le]
  by_cases hj : j < N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j]
    · simp; ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul, Finset.sum_eq_zero]
    intro k hk; simp [show j ≠ k from fun h ↦ hj (h ▸ Finset.mem_range.mp hk)]

/-- Continuity of the Duhamel integrand `s ↦ S(τ - s)(f s)` along a continuous function `f`. -/
lemma continuous_spectral_duhamel (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    {f : ℝ → H} (hf : Continuous f) (τ : ℝ) :
    Continuous (fun s : ℝ ↦ b.spectralSemigroupOp ev hev (τ - s) (f s)) :=
  (continuousOn_univ.mp ((b.spectralSemigroup ev hev).continuousOn_realOperator_apply
    (f := fun s : ℝ ↦ τ - s) (g := f) (s := Set.univ)
    (continuous_sub_left τ).continuousOn hf.continuousOn)).congr fun s ↦ by
    rw [b.spectralSemigroup_realOperator]

omit [CompleteSpace H] in
private lemma continuous_repr_apply {f : ℝ → H} (hf : Continuous f) (k : ℕ) :
    Continuous (fun s : ℝ ↦ b.repr (f s) k) :=
  ((innerSL ℝ (b k)).continuous.comp hf).congr fun s ↦ (b.repr_apply_apply (f s) k).symm

private lemma galerkinProj_duhamel_eq_sum (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (N : ℕ) {f : ℝ → H} (hf : Continuous f) (τ : ℝ) (hτ : 0 ≤ τ) :
    b.galerkinProj N (∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (f s)) =
      ∑ k ∈ Finset.range N,
        (Real.exp (-ev k * τ) * ∫ s in (0 : ℝ)..τ, Real.exp (ev k * s) * b.repr (f s) k) •
          b k := by
  rw [← (b.galerkinProj N).intervalIntegral_comp_comm
    ((continuous_spectral_duhamel b ev hev hf τ).intervalIntegrable 0 τ)]
  have hcongr : ∫ s in (0 : ℝ)..τ,
        b.galerkinProj N (b.spectralSemigroupOp ev hev (τ - s) (f s)) =
      ∫ s in (0 : ℝ)..τ, ∑ k ∈ Finset.range N,
        (Real.exp (-ev k * τ) * (Real.exp (ev k * s) * b.repr (f s) k)) • b k := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hτ] at hs; rw [b.galerkinProj_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [b.repr_spectralSemigroupOp, max_eq_left (sub_nonneg.mpr hs.2),
        show -ev k * (τ - s) = -ev k * τ + ev k * s by ring, Real.exp_add, mul_assoc]
  rw [hcongr, intervalIntegral.integral_finsetSum (f := fun k s ↦
      (Real.exp (-ev k * τ) * (Real.exp (ev k * s) * b.repr (f s) k)) • b k) fun k _ ↦
      ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_repr_apply b hf k))).smul continuous_const).intervalIntegrable 0 τ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]

private lemma hasDerivAt_galerkinProj_duhamel (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (N : ℕ) {f : ℝ → H} (hf : Continuous f) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦
        b.galerkinProj N (∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (f s)))
      (b.galerkinProj N (f t) +
        galerkinGen b ev N (∫ s in (0 : ℝ)..t, b.spectralSemigroupOp ev hev (t - s) (f s))) t := by
  let g_k : ℕ → ℝ → H := fun k τ ↦
    (Real.exp (-ev k * τ) * ∫ s in (0 : ℝ)..τ, Real.exp (ev k * s) * b.repr (f s) k) • b k
  let g_k' : ℕ → H := fun k ↦
    ((-ev k * Real.exp (-ev k * t)) *
        (∫ s in (0 : ℝ)..t, Real.exp (ev k * s) * b.repr (f s) k) +
      Real.exp (-ev k * t) * (Real.exp (ev k * t) * b.repr (f t) k)) • b k
  have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ k ∈ Finset.range N, g_k k τ)
      (∑ k ∈ Finset.range N, g_k' k) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      have hd1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-ev k * τ))
          (-ev k * Real.exp (-ev k * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ev k)).exp
      have hc_k : Continuous (fun s : ℝ ↦ Real.exp (ev k * s) * b.repr (f s) k) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_repr_apply b hf k)
      exact (hd1.mul (intervalIntegral.integral_hasDerivAt_right (hc_k.intervalIntegrable 0 t)
        (hc_k.stronglyMeasurableAtFilter _ _) hc_k.continuousAt)).smul_const (b k)
  have hcongr : (fun τ : ℝ ↦
      b.galerkinProj N (∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (f s))) =ᶠ[𝓝 t]
      fun τ ↦ ∑ k ∈ Finset.range N, g_k k τ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact galerkinProj_duhamel_eq_sum b ev hev N hf τ hτ.le
  refine (hsum.congr_of_eventuallyEq hcongr).congr_deriv ?_
  apply b.repr.injective; ext j
  let L : H →L[ℝ] ℝ := innerSL ℝ (b j)
  have hL : ∀ x : H, L x = b.repr x j := fun x ↦ by
    simp [L, innerSL_apply_apply, b.repr_apply_apply]
  have hrepr_int : b.repr (∫ s in (0 : ℝ)..t, b.spectralSemigroupOp ev hev (t - s) (f s)) j =
      Real.exp (-ev j * t) * ∫ s in (0 : ℝ)..t, Real.exp (ev j * s) * b.repr (f s) j := by
    rw [← hL, ← L.intervalIntegral_comp_comm
      ((continuous_spectral_duhamel b ev hev hf t).intervalIntegrable 0 t),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs; rw [hL, b.repr_spectralSemigroupOp,
      max_eq_left (sub_nonneg.mpr hs.2), show -ev j * (t - s) = -ev j * t + ev j * s by ring,
      Real.exp_add, mul_assoc]
  dsimp [g_k']
  simp only [map_sum, map_add, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply, Pi.single_apply, FunLike.coe_add,
    Pi.add_apply]
  rw [b.repr_galerkinProj, galerkinGen, b.repr_spectralMultiplier, hrepr_int]
  by_cases hj : j < N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul, mul_one]
      rw [← mul_assoc, ← Real.exp_add, show -ev j * t + ev j * t = 0 by ring, Real.exp_zero,
        one_mul]; ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul, zero_mul, add_zero,
      Finset.sum_eq_zero]
    intro k hk; simp [show j ≠ k from fun h ↦ hj (h ▸ Finset.mem_range.mp hk)]

/-- **Finite-mode Galerkin invariance of spectral mild solutions**: if `x₀`, `z t`, and `F t x`
lie in `b.galerkinSubspace N`, then any mild solution `u` with continuous `Function.uncurry F`
satisfies `u t ∈ b.galerkinSubspace N` for all `t : ℝ≥0`. -/
theorem mem_galerkinSubspace_of_isMildSemilinearSolution {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (N : ℕ) {F : ℝ≥0 → H → H} (hF_cont : Continuous (Function.uncurry F))
    {x₀ : H} {z u : ℝ≥0 → H} (hx₀ : x₀ ∈ b.galerkinSubspace N)
    (hz : ∀ t, z t ∈ b.galerkinSubspace N) (hF_mem : ∀ t x, F t x ∈ b.galerkinSubspace N)
    (hu : IsMildSemilinearSolution (b.spectralSemigroup ev hev) F x₀ z u) (t : ℝ≥0) :
    u t ∈ b.galerkinSubspace N := by
  have hcomm (s : ℝ) (x : H) :
      b.galerkinProj N (b.spectralSemigroupOp ev hev s x) =
        b.spectralSemigroupOp ev hev s (b.galerkinProj N x) :=
    congrArg (fun T : H →L[ℝ] H ↦ T x) (b.galerkinProj_commute_spectralMultiplier N _)
  rw [b.mem_galerkinSubspace_iff, hu.eq_at t, mildSemilinearPicard_apply]
  simp only [b.spectralSemigroup_apply, b.spectralSemigroup_realOperator, map_add, map_sub]
  have hf_int : IntervalIntegrable
      (fun s : ℝ ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal)))
      volume 0 t :=
    (continuous_spectral_duhamel b ev hev (hF_cont.comp
      (continuous_real_toNNReal.prodMk (hu.continuous.comp continuous_real_toNNReal)))
      t).intervalIntegrable 0 t
  rw [hcomm, (b.mem_galerkinSubspace_iff N x₀).mp hx₀, (b.mem_galerkinSubspace_iff N (z t)).mp
    (hz t), hcomm, (b.mem_galerkinSubspace_iff N (z 0)).mp (hz 0),
    ← (b.galerkinProj N).intervalIntegral_comp_comm hf_int]
  congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hcomm, (b.mem_galerkinSubspace_iff N _).mp (hF_mem s.toNNReal (u s.toNNReal))]

/-- Galerkin energy inequality for Duhamel solutions of `b.spectralSemigroup ev hev` (exposed for
use across variational mild evolution modules). -/
lemma spectral_duhamel_energy_bound (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    {lam α : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    {w f : ℝ → H} (hw_cont : Continuous w) (hf_cont : Continuous f)
    (hw_eq : ∀ τ : ℝ, 0 ≤ τ → w τ = b.spectralSemigroupOp ev hev τ (w 0) +
      ∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (f s))
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (h_ineq : ∀ τ : ℝ, 0 ≤ τ →
      α * ‖w τ‖ ^ 2 + 2 * (-lam * ‖w τ‖ ^ 2 + ⟪w τ, f τ⟫_ℝ) ≤ g τ)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (α * t) * ‖w t‖ ^ 2 ≤ ‖w 0‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, Real.exp (α * s) * g s := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  let R (N : ℕ) (s : ℝ) : ℝ := Real.exp (α * s) *
    (g s + α * (‖b.galerkinProj N (w s)‖ ^ 2 - ‖w s‖ ^ 2) +
      2 * lam * (‖w s‖ ^ 2 - ‖b.galerkinProj N (w s)‖ ^ 2) +
      2 * ⟪b.galerkinProj N (w s) - w s, f s⟫_ℝ)
  have hN_le : ∀ N : ℕ, Real.exp (α * t) * ‖b.galerkinProj N (w t)‖ ^ 2 ≤
      ‖b.galerkinProj N (w 0)‖ ^ 2 + ∫ s in (0 : ℝ)..t, R N s := fun N ↦ by
    let φN : ℝ → ℝ := fun τ ↦ Real.exp (α * τ) * ‖b.galerkinProj N (w τ)‖ ^ 2
    let φN' : ℝ → ℝ := fun τ ↦ Real.exp (α * τ) *
      (α * ‖b.galerkinProj N (w τ)‖ ^ 2 +
        2 * ⟪b.galerkinProj N (w τ), galerkinGen b ev N (w τ) + b.galerkinProj N (f τ)⟫_ℝ)
    have hderiv_φN : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt φN (φN' τ) τ := fun τ hτ ↦ by
      have hdw : HasDerivAt (fun r ↦ b.galerkinProj N (w r))
          (galerkinGen b ev N (w τ) + b.galerkinProj N (f τ)) τ := by
        have hsum := (hasDerivAt_galerkinProj_spectralSemigroup b ev hev N (w 0) τ hτ.1).add
          (hasDerivAt_galerkinProj_duhamel b ev hev N hf_cont τ hτ.1)
        have hev_eq : (fun r ↦ b.galerkinProj N (w r)) =ᶠ[𝓝 τ] fun r ↦
            b.galerkinProj N (b.spectralSemigroupOp ev hev r (w 0)) +
              b.galerkinProj N (∫ s in (0 : ℝ)..r, b.spectralSemigroupOp ev hev (r - s) (f s)) := by
          filter_upwards [eventually_gt_nhds hτ.1] with r hr
          exact (congrArg (b.galerkinProj N) (hw_eq r hr.le)).trans (map_add _ _ _)
        refine (hsum.congr_of_eventuallyEq hev_eq).congr_deriv ?_
        rw [hw_eq τ hτ.1.le, map_add]; abel
      have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (α * Real.exp (α * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul α).exp
      convert hexp.mul hdw.norm_sq using 1; dsimp [φN']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (by fun_prop : Continuous φN).continuousOn hderiv_φN
      ((by fun_prop : Continuous φN').intervalIntegrable 0 t)
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t, φN' s ≤ R N s := fun s hs ↦ by
      have hself : ⟪b.galerkinProj N (w s), galerkinGen b ev N (w s)⟫_ℝ =
          ⟪galerkinGen b ev N (w s), w s⟫_ℝ := by
        have hL : ⟪b.galerkinProj N (w s), galerkinGen b ev N (w s)⟫_ℝ =
            ∑' k, (if k < N then 1 else 0) * b.repr (w s) k *
              b.repr (galerkinGen b ev N (w s)) k := by
          rw [b.galerkinProj_def, b.inner_spectralMultiplier]
        have hR : ⟪galerkinGen b ev N (w s), w s⟫_ℝ =
            ∑' k, (if k < N then -ev k else 0) * b.repr (w s) k * b.repr (w s) k := by
          rw [galerkinGen, b.inner_spectralMultiplier]
        rw [hL, hR]; refine tsum_congr fun k ↦ ?_
        rw [galerkinGen, b.repr_spectralMultiplier]; split_ifs <;> ring
      have hproj_f : ⟪b.galerkinProj N (w s), b.galerkinProj N (f s)⟫_ℝ =
          ⟪b.galerkinProj N (w s), f s⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          (b.isSelfAdjoint_galerkinProj N).adjoint_eq,
          ← ContinuousLinearMap.comp_apply, b.galerkinProj_idem]
      have hgen := hself ▸ inner_galerkinGen_le b hge N (w s)
      have hsplit : ⟪b.galerkinProj N (w s), f s⟫_ℝ =
          ⟪w s, f s⟫_ℝ + ⟪b.galerkinProj N (w s) - w s, f s⟫_ℝ := by
        rw [← inner_add_left]; congr 1; abel
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [inner_add_right, hproj_f, hsplit]; linarith [hgen, h_ineq s hs.1]
    have hint_le := intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous φN').intervalIntegrable (μ := volume) 0 t)
      ((by fun_prop : Continuous (R N)).intervalIntegrable (μ := volume) 0 t) hpt
    have hφ0 : φN 0 = ‖b.galerkinProj N (w 0)‖ ^ 2 := by simp [φN]
    calc Real.exp (α * t) * ‖b.galerkinProj N (w t)‖ ^ 2 = φN t := rfl
      _ = φN 0 + (φN t - φN 0) := by ring
      _ = ‖b.galerkinProj N (w 0)‖ ^ 2 + ∫ s in (0 : ℝ)..t, φN' s := by rw [hftc, hφ0]
      _ ≤ ‖b.galerkinProj N (w 0)‖ ^ 2 + ∫ s in (0 : ℝ)..t, R N s :=
          add_le_add le_rfl hint_le
  let bound : ℝ → ℝ := fun s ↦ Real.exp (α * s) *
    (|g s| + (2 * |α| + 4 * lam) * ‖w s‖ ^ 2 + 4 * ‖w s‖ * ‖f s‖)
  have hRHS_int : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t, R N s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (α * s) * g s)) := by
    simp only [intervalIntegral.integral_of_le ht]
    refine tendsto_integral_of_dominated_convergence bound
      (fun N ↦ (by fun_prop : Continuous (R N)).aestronglyMeasurable)
      ((by fun_prop : Continuous bound).integrableOn_Ioc)
      (fun N ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
    · have hPN : ‖b.galerkinProj N (w s)‖ ≤ ‖w s‖ := by
        simpa using (b.galerkinProj N).le_opNorm (w s) |>.trans
          (mul_le_of_le_one_left (norm_nonneg _) (b.norm_galerkinProj_le_one N))
      have hcs : |⟪b.galerkinProj N (w s) - w s, f s⟫_ℝ| ≤ 2 * ‖w s‖ * ‖f s‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _))
      have hsq : |‖b.galerkinProj N (w s)‖ ^ 2 - ‖w s‖ ^ 2| ≤ 2 * ‖w s‖ ^ 2 :=
        abs_le.mpr ⟨by nlinarith [norm_nonneg (b.galerkinProj N (w s)), norm_nonneg (w s)],
          by nlinarith [norm_nonneg (b.galerkinProj N (w s)), norm_nonneg (w s)]⟩
      dsimp only [R, bound]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      let x1 := g s; let x2 := α * (‖b.galerkinProj N (w s)‖ ^ 2 - ‖w s‖ ^ 2)
      let x3 := 2 * lam * (‖w s‖ ^ 2 - ‖b.galerkinProj N (w s)‖ ^ 2)
      let x4 := 2 * ⟪b.galerkinProj N (w s) - w s, f s⟫_ℝ
      have hx2 : |x2| ≤ 2 * |α| * ‖w s‖ ^ 2 := by
        dsimp [x2]; rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans_eq (by ring)
      have hx3 : |x3| ≤ 4 * lam * ‖w s‖ ^ 2 := by
        dsimp [x3]; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * lam), abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left hsq (by linarith)).trans_eq (by ring)
      have hx4 : |x4| ≤ 4 * ‖w s‖ * ‖f s‖ := by
        dsimp [x4]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (mul_le_mul_of_nonneg_left hcs (by norm_num)).trans_eq (by ring)
      linarith [abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
    · have h1 := b.tendsto_galerkinProj (w s)
      simpa using (show Tendsto (fun N : ℕ ↦ R N s) atTop
          (𝓝 (Real.exp (α * s) * (g s + α * (‖w s‖ ^ 2 - ‖w s‖ ^ 2) +
            2 * lam * (‖w s‖ ^ 2 - ‖w s‖ ^ 2) + 2 * ⟪w s - w s, f s⟫_ℝ))) from
        tendsto_const_nhds.mul (((tendsto_const_nhds.add (tendsto_const_nhds.mul
          ((h1.norm.pow 2).sub_const _))).add (tendsto_const_nhds.mul
          (tendsto_const_nhds.sub (h1.norm.pow 2)))).add (tendsto_const_nhds.mul
          ((h1.sub_const _).inner tendsto_const_nhds))))
  exact le_of_tendsto_of_tendsto (((b.tendsto_galerkinProj (w t)).norm.pow 2).const_mul _)
    (((b.tendsto_galerkinProj (w 0)).norm.pow 2).add hRHS_int) (Eventually.of_forall hN_le)

/-- **Synchronous pathwise contraction for spectral mild semilinear solutions**: if `u, v` solve
`IsMildSemilinearSolution (b.spectralSemigroup ev hev) F x₀ z u` and `... y₀ z v` with the same
continuous perturbation `z`, where `ev k ≥ lam ≥ 0` and
`⟪x - y, F t x - F t y⟫_ℝ ≤ K * ‖x - y‖ ^ 2`, then
`‖u t - v t‖ ≤ exp (-(lam - K) * t) * ‖x₀ - y₀‖` for all `t : ℝ≥0`. -/
theorem norm_sub_le_exp_of_isMildSemilinearSolution {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam)
    {F : ℝ≥0 → H → H} (hF_cont : Continuous (Function.uncurry F))
    (hF_diss : ∀ (t : ℝ≥0) (x y : H), ⟪x - y, F t x - F t y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    {x₀ y₀ : H} {z u v : ℝ≥0 → H}
    (hu : IsMildSemilinearSolution (b.spectralSemigroup ev hev) F x₀ z u)
    (hv : IsMildSemilinearSolution (b.spectralSemigroup ev hev) F y₀ z v) (t : ℝ≥0) :
    ‖u t - v t‖ ≤ Real.exp (-(lam - K) * (t : ℝ)) * ‖x₀ - y₀‖ := by
  let w : ℝ → H := fun s ↦ u s.toNNReal - v s.toNNReal
  let f : ℝ → H := fun s ↦ F s.toNNReal (u s.toNNReal) - F s.toNNReal (v s.toNNReal)
  have hcf (y : ℝ≥0 → H) (hy : Continuous y) :
      Continuous (fun s : ℝ ↦ F s.toNNReal (y s.toNNReal)) :=
    hF_cont.comp (continuous_real_toNNReal.prodMk (hy.comp continuous_real_toNNReal))
  have hw_eq : ∀ τ : ℝ, 0 ≤ τ → w τ = b.spectralSemigroupOp ev hev τ (w 0) +
      ∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (f s) := fun τ hτ ↦ by
    have h1 := hu.eq_at τ.toNNReal; have h2 := hv.eq_at τ.toNNReal
    rw [mildSemilinearPicard_apply] at h1 h2
    have hi (y : ℝ≥0 → H) (hy : Continuous y) :=
      (continuous_spectral_duhamel b ev hev (hcf y hy) τ).intervalIntegrable (μ := volume) 0 τ
    dsimp [w, f]; rw [Real.toNNReal_zero, hu.apply_zero, hv.apply_zero, h1, h2]
    simp only [b.spectralSemigroup_apply, b.spectralSemigroup_realOperator,
      Real.coe_toNNReal τ hτ, map_sub]
    rw [intervalIntegral.integral_sub (hi u hu.continuous) (hi v hv.continuous)]; abel
  have hbound : Real.exp (2 * (lam - K) * (t : ℝ)) * ‖w (t : ℝ)‖ ^ 2 ≤
      ‖w 0‖ ^ 2 + ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (lam - K) * s) * (0 : ℝ) :=
    spectral_duhamel_energy_bound b ev hev hge hlam (α := 2 * (lam - K))
      ((hu.continuous.sub hv.continuous).comp continuous_real_toNNReal)
      ((hcf u hu.continuous).sub (hcf v hv.continuous)) hw_eq continuous_const
      (fun τ _ ↦ by dsimp [w, f]; linarith [hF_diss τ.toNNReal (u τ.toNNReal) (v τ.toNNReal)])
      t.coe_nonneg
  simp only [w, Real.toNNReal_coe, Real.toNNReal_zero, hu.apply_zero, hv.apply_zero, mul_zero,
    intervalIntegral.integral_zero, add_zero] at hbound
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖u t - v t‖ ^ 2
      = Real.exp (-(2 * (lam - K) * (t : ℝ))) *
          (Real.exp (2 * (lam - K) * (t : ℝ)) * ‖u t - v t‖ ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(2 * (lam - K) * (t : ℝ))) * ‖x₀ - y₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = (Real.exp (-(lam - K) * (t : ℝ)) * ‖x₀ - y₀‖) ^ 2 := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring

/-- **Dissipative pathwise a priori bound for spectral mild semilinear solutions**: for
`w t = u t - (z t - S(t) z(0))` where `u` solves
`IsMildSemilinearSolution (b.spectralSemigroup ev hev) F x₀ z u` with `ev k ≥ lam ≥ 0`,
`⟪x - y, F t x - F t y⟫_ℝ ≤ K * ‖x - y‖ ^ 2`, and `‖F t x - F t y‖ ≤ L * ‖x - y‖`,
for any `ε > 0`, `‖w t‖ ^ 2 ≤ exp (-2(lam - K - ε)t) ‖x₀‖ ^ 2 + ∫_0^t ...`. -/
theorem norm_sub_le_exp_dissipative_of_isMildSemilinearSolution {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {lam K L ε : ℝ} (hge : ∀ k, lam ≤ ev k) (hlam : 0 ≤ lam) (hε : 0 < ε)
    {F : ℝ≥0 → H → H} (hF_cont : Continuous (Function.uncurry F))
    (hF_diss : ∀ (t : ℝ≥0) (x y : H), ⟪x - y, F t x - F t y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    (hF_lip : ∀ (t : ℝ≥0) (x y : H), ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    {x₀ : H} {z u : ℝ≥0 → H} (hz : Continuous z)
    (hu : IsMildSemilinearSolution (b.spectralSemigroup ev hev) F x₀ z u) (t : ℝ≥0) :
    let zt : ℝ≥0 → H := fun s ↦ z s - b.spectralSemigroupOp ev hev (s : ℝ) (z 0)
    ‖u t - zt t‖ ^ 2 ≤ Real.exp (-2 * (lam - K - ε) * (t : ℝ)) * ‖x₀‖ ^ 2 +
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * (lam - K - ε) * ((t : ℝ) - s)) *
        ((1 / (2 * ε)) * (‖F s.toNNReal 0‖ + L * ‖zt s.toNNReal‖) ^ 2) := by
  dsimp only
  let zt : ℝ → H := fun s ↦ z s.toNNReal - b.spectralSemigroupOp ev hev s (z 0)
  let w : ℝ → H := fun s ↦ u s.toNNReal - zt s
  let f : ℝ → H := fun s ↦ F s.toNNReal (u s.toNNReal)
  let g : ℝ → ℝ := fun s ↦ (1 / (2 * ε)) * (‖F s.toNNReal 0‖ + L * ‖zt s‖) ^ 2
  have hzt_cont : Continuous zt :=
    (hz.comp continuous_real_toNNReal).sub
      (b.continuous_spectralSemigroupOp_real_apply ev hev (z 0))
  have hw_eq : ∀ τ : ℝ, 0 ≤ τ → w τ = b.spectralSemigroupOp ev hev τ (w 0) +
      ∫ s in (0 : ℝ)..τ, b.spectralSemigroupOp ev hev (τ - s) (f s) := fun τ hτ ↦ by
    have h1 := hu.eq_at τ.toNNReal; rw [mildSemilinearPicard_apply] at h1
    dsimp [w, zt, f]; rw [Real.toNNReal_zero, hu.apply_zero]
    simp only [b.spectralSemigroupOp_zero, ContinuousLinearMap.id_apply, sub_self, sub_zero, h1,
      b.spectralSemigroup_apply, b.spectralSemigroup_realOperator, Real.coe_toNNReal τ hτ]; abel
  let α : ℝ := 2 * (lam - K - ε)
  have hineq : ∀ τ : ℝ, 0 ≤ τ →
      α * ‖w τ‖ ^ 2 + 2 * (-lam * ‖w τ‖ ^ 2 + ⟪w τ, f τ⟫_ℝ) ≤ g τ := fun τ _ ↦ by
    let B : ℝ := ‖F τ.toNNReal 0‖ + L * ‖zt τ‖
    have hFzt : ‖F τ.toNNReal (zt τ)‖ ≤ B := by
      have h1 := hF_lip τ.toNNReal (zt τ) 0; rw [sub_zero] at h1
      have htri := norm_add_le (F τ.toNNReal 0) (F τ.toNNReal (zt τ) - F τ.toNNReal 0)
      rw [add_sub_cancel] at htri; linarith
    have hcs : ⟪w τ, F τ.toNNReal (zt τ)⟫_ℝ ≤ ‖w τ‖ * B :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hFzt (norm_nonneg _))
    have hyoung : 2 * (‖w τ‖ * B) ≤ 2 * ε * ‖w τ‖ ^ 2 + (1 / (2 * ε)) * B ^ 2 := by
      have h2ε : 0 < 2 * ε := by positivity
      refine (mul_le_mul_iff_right₀ h2ε).mp ?_
      have hsq : 0 ≤ (2 * ε * ‖w τ‖ - B) ^ 2 := sq_nonneg _
      have hrhs : (2 * ε * ‖w τ‖ ^ 2 + 1 / (2 * ε) * B ^ 2) * (2 * ε) =
          (2 * ε) ^ 2 * ‖w τ‖ ^ 2 + B ^ 2 := by field_simp [h2ε.ne']
      rw [mul_comm (2 * ε) (_ + _), hrhs]; nlinarith
    have hsplit : ⟪w τ, f τ⟫_ℝ =
        ⟪w τ, F τ.toNNReal (u τ.toNNReal) - F τ.toNNReal (zt τ)⟫_ℝ +
          ⟪w τ, F τ.toNNReal (zt τ)⟫_ℝ := by
      rw [← inner_add_right]; congr 1; dsimp [f]; abel
    dsimp [α, g, B] at hyoung ⊢
    linarith [hF_diss τ.toNNReal (u τ.toNNReal) (zt τ), hcs, hyoung, hsplit]
  have hbound : Real.exp (α * (t : ℝ)) * ‖w (t : ℝ)‖ ^ 2 ≤
      ‖w 0‖ ^ 2 + ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (α * s) * g s :=
    spectral_duhamel_energy_bound b ev hev hge hlam
      ((hu.continuous.comp continuous_real_toNNReal).sub hzt_cont)
      (hF_cont.comp (continuous_real_toNNReal.prodMk (hu.continuous.comp continuous_real_toNNReal)))
      hw_eq (continuous_const.mul ((by fun_prop : Continuous fun s : ℝ ↦
        ‖F s.toNNReal 0‖ + L * ‖zt s‖).pow 2)) hineq t.coe_nonneg
  have hwt : ‖w (t : ℝ)‖ ^ 2 = ‖u t - (z t - b.spectralSemigroupOp ev hev (t : ℝ) (z 0))‖ ^ 2 := by
    simp [w, zt]
  have hw0 : w 0 = x₀ := by simp [w, zt, hu.apply_zero]
  rw [hwt, hw0] at hbound
  have hrhs : Real.exp (α * (t : ℝ)) * (Real.exp (-2 * (lam - K - ε) * (t : ℝ)) * ‖x₀‖ ^ 2 +
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * (lam - K - ε) * ((t : ℝ) - s)) * ((1 / (2 * ε)) *
        (‖F s.toNNReal 0‖ + L * ‖z s.toNNReal -
          b.spectralSemigroupOp ev hev (s.toNNReal : ℝ) (z 0)‖) ^ 2)) =
      ‖x₀‖ ^ 2 + ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (α * s) * g s := by
    rw [mul_add, ← mul_assoc, ← Real.exp_add,
      show α * (t : ℝ) + -2 * (lam - K - ε) * (t : ℝ) = 0 by dsimp [α]; ring,
      Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    rw [← mul_assoc, ← Real.exp_add,
      show α * (t : ℝ) + -2 * (lam - K - ε) * ((t : ℝ) - s) = α * s by dsimp [α]; ring,
      Real.coe_toNNReal s hs.1]
  exact le_of_mul_le_mul_left (hbound.trans_eq hrhs.symm) (Real.exp_pos (α * (t : ℝ)))

end SpectralDissipative

end DissipativePathwise

/-! ### 3. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses for `IsW2ContractingKernel` on `ℝ`:
the linear-Gaussian AR(1) kernel `x ↦ gaussianReal ((1 / 2) * x) 1` satisfies
`IsW2ContractingKernel K (1 / 2)`, whereas `Kernel.id` is not $W_2$-contracting for any `r`. -/
theorem witness_isW2ContractingKernel_real :
    (∃ (K : Kernel ℝ ℝ), IsW2ContractingKernel K (1 / 2 : ℝ)) ∧
      ¬ ∃ r : ℝ, IsW2ContractingKernel (Kernel.id : Kernel ℝ ℝ) r := by
  let K : Kernel ℝ ℝ :=
    { toFun := fun x ↦ gaussianReal ((1 / 2 : ℝ) * x) 1
      measurable' := measurable_gaussianReal.comp
        ((measurable_const.mul measurable_id).prodMk measurable_const) }
  have hprob (x : ℝ) : IsProbabilityMeasure (K x) := by
    change IsProbabilityMeasure (gaussianReal ((1 / 2 : ℝ) * x) 1); infer_instance
  refine ⟨⟨K, ⟨hprob⟩, by norm_num, by norm_num, fun x y ↦ ?_, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  · let c : ℝ := (1 / 2 : ℝ) * y - (1 / 2 : ℝ) * x
    let μx : Measure ℝ := K x
    have _ : IsProbabilityMeasure μx := hprob x
    have hmap : K y = μx.map (· + c) := by
      change gaussianReal ((1 / 2 : ℝ) * y) 1 = (gaussianReal ((1 / 2 : ℝ) * x) 1).map (· + c)
      rw [gaussianReal_map_add_const]; congr 1; dsimp [c]; ring
    rw [hmap]
    refine (wassersteinEDist_map_le measurable_edist
      (measurable_id.add_const c).aemeasurable 2).trans ?_
    change eLpNorm (fun z : ℝ ↦ edist z (z + c)) 2 μx ≤ ENNReal.ofReal (1 / 2 : ℝ) * edist x y
    rw [show (fun z : ℝ ↦ edist z (z + c)) = fun _ ↦ edist (0 : ℝ) c from
        funext fun _ ↦ by simp [edist_dist, dist_eq_norm],
      eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μx), measure_univ,
      ENNReal.one_rpow, mul_one, eNorm_eq_self, edist_dist, Real.dist_eq, edist_dist,
      Real.dist_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show c = -(1 / 2 : ℝ) * (x - y) by dsimp [c]; ring, zero_sub, abs_neg, abs_mul,
        abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  · change HasFiniteMoment 2 (gaussianReal ((1 / 2 : ℝ) * 0) 1); simp only [mul_zero]
    have hmem : MemLp (fun y : ℝ ↦ dist y 0) 2 (gaussianReal 0 1) := by
      simpa [dist_zero_right] using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).norm
    exact (hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable).mpr
      (by simpa [edist_comm] using memLp_dist_iff_memLp_edist.mp hmem)
  · have h1 := hr.contract 0 1
    simp only [Kernel.id_apply, wassersteinEDist_dirac_dirac two_ne_zero, edist_dist,
      dist_zero_left, norm_one, ENNReal.ofReal_one, mul_one] at h1
    exact ((ENNReal.ofReal_lt_one.mpr hr.r_lt_one).trans_le h1).false

/-- Concrete `[Nontrivial]` witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with Dirichlet eigenvalues
$\lambda_k = (k + 1)^2$ and dissipative linear drift $F(x) = -\frac{1}{2} x$: synchronous pathwise
contraction holds at rate $\gamma = \frac{3}{2}$ and the deterministic solution semigroup forms an
`IsW2ContractingSemigroup` with rate $\frac{3}{2}$. -/
theorem witness_dissipative_mild_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
      (P : ℝ≥0 → Kernel H H),
      IsW2ContractingSemigroup P (3 / 2 : ℝ) ∧
      (∀ x y : H, ∀ t : ℝ≥0,
        ‖mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ x ↦ -(1 / 2 : ℝ) • x) x 0 t -
          mildSemilinearSolution (b.spectralSemigroup ev hev) (fun _ x ↦ -(1 / 2 : ℝ) • x) y 0 t‖ ≤
          Real.exp (-(3 / 2 : ℝ) * (t : ℝ)) * ‖x - y‖) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  have hnt : Nontrivial H := ⟨b 0, 0, fun h ↦ by
    simpa [b.orthonormal.1 0] using congrArg norm h⟩
  let ev : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
  have hev : ∀ k, 0 ≤ ev k := fun _ ↦ sq_nonneg _
  let F : ℝ≥0 → H → H := fun _ x ↦ -(1 / 2 : ℝ) • x
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ≥0 × H ↦ -(1 / 2 : ℝ) • p.2); fun_prop
  have hF_lip (t : ℝ≥0) (x y : H) : ‖F t x - F t y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    dsimp [F]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  have hF_diss (t : ℝ≥0) (x y : H) : ⟪x - y, F t x - F t y⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
    dsimp [F]; rw [← smul_sub, inner_smul_right, real_inner_self_eq_norm_sq, neg_mul]
  let S := b.spectralSemigroup ev hev
  let sol : ℝ≥0 → H → H := fun t x ↦ mildSemilinearSolution S F x (0 : ℝ≥0 → H) t
  have hsol_lip (t : ℝ≥0) (x y : H) :
      ‖sol t x - sol t y‖ ≤ Real.exp (-(3 / 2 : ℝ) * (t : ℝ)) * ‖x - y‖ := by
    have hbd := norm_sub_le_exp_of_isMildSemilinearSolution b hev
      (fun k ↦ one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) zero_le_one hF_cont hF_diss
      (isMildSemilinearSolution_mildSemilinearSolution S hF_cont (by norm_num) hF_lip x
        (z := (0 : ℝ≥0 → H)) continuous_const)
      (isMildSemilinearSolution_mildSemilinearSolution S hF_cont (by norm_num) hF_lip y
        (z := (0 : ℝ≥0 → H)) continuous_const) t
    rwa [show -(1 - -(1 / 2 : ℝ)) * (t : ℝ) = -(3 / 2 : ℝ) * (t : ℝ) by ring] at hbd
  have hsol_meas (t : ℝ≥0) : Measurable (sol t) :=
    (LipschitzWith.continuous (K := (Real.exp (-(3 / 2 : ℝ) * (t : ℝ))).toNNReal) fun x y ↦ by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hsol_lip t x y)).measurable
  let P : ℝ≥0 → Kernel H H := fun t ↦ Kernel.deterministic (sol t) (hsol_meas t)
  have hsol0 (t : ℝ≥0) : sol t 0 = 0 :=
    congrFun (eq_mildSemilinearSolution_of_isMildSemilinearSolution hF_cont (by norm_num) hF_lip
      (z := (0 : ℝ≥0 → H)) continuous_const
      ⟨continuous_const, fun _ ↦ by simp [F, mildSemilinearPicard_apply]⟩).symm t
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    _root_.lp.separableSpace ENNReal.ofNat_ne_top, borel H, ⟨rfl⟩, hnt, b, ev, hev, P,
    ⟨fun t ↦ by dsimp [P]; infer_instance, ?_, fun s t ↦ ?_, by norm_num, fun t x y ↦ ?_,
      fun t ↦ by simp [P, Kernel.deterministic_apply, hsol0 t, hasFiniteMoment_dirac]⟩,
    fun x y t ↦ hsol_lip t x y⟩
  · ext x A hA; change Kernel.deterministic (sol 0) (hsol_meas 0) x A = Kernel.id x A
    rw [Kernel.deterministic_apply, Kernel.id_apply, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ hA]; simp [sol]
  · rw [Kernel.deterministic_comp_deterministic (hsol_meas t) (hsol_meas s)]
    ext x A _; simp only [P, Kernel.deterministic_apply, Function.comp_apply]
    have ha := mildSemilinearSolution_add S hF_cont (by norm_num) hF_lip x
      (z := (0 : ℝ≥0 → H)) continuous_const t s
    have hzero : (fun u : ℝ≥0 ↦ (0 : ℝ≥0 → H) (t + u) - S u ((0 : ℝ≥0 → H) t)) =
        (0 : ℝ≥0 → H) := by ext u; simp
    rw [add_comm t s, hzero] at ha; exact congrArg (fun y ↦ Measure.dirac y A) ha
  · simp only [P, Kernel.deterministic_apply, wassersteinEDist_dirac_dirac two_ne_zero,
      edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (hsol_lip t x y)

end Witnesses

end ProbabilityTheory
