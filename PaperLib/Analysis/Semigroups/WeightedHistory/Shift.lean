module

public import PaperLib.Analysis.Semigroups.WeightedHistory.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.Interval.Jumps
import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# Shift-Dissipation Operator, Volterra Resolvent, and Periodic Modes on $L^2_\kappa((0, \infty); H)$

This module constructs and analyzes the unbounded history shift-dissipation operator
$T \eta = -\eta_s$ on the weighted past-history Hilbert space $L^2_\kappa((0, \infty); H)$ under
standard Lean axioms:

1. **Weak-derivative domain and uniqueness**: `historyShiftDomain H hκ` consists of all
   $\eta \in L^2_\kappa((0, \infty); H)$ admitting a weak line derivative
   $\eta' \in L^2_\kappa((0, \infty); H)$ on $(0, \infty)$ whose continuous representative vanishes
   at $s = 0$, equivalently $\eta(s) = \int_0^s \eta'(\tau) \, d\tau$ a.e. on $(0, \infty)$
   (`mem_historyShiftDomain_iff_hasWeakLineDerivOn`). Uniqueness of weak derivatives defines the
   canonical linear operator `historyShiftOp H hκ : Lp H 2 _ →ₗ.[ℝ] Lp H 2 _` acting by
   $T \eta = -\eta'$.
2. **Dissipation identity, coercivity, and integration by parts**: for exponential damping kernels
   (`IsExponentialDampingKernel κ κ' δ`), every $\eta \in D(T)$ satisfies the exact dissipation
   identity
   \[
     \langle T \eta, \eta \rangle_{L^2_\kappa}
     = \frac{1}{2} \int_0^\infty \kappa'(s) \|\eta(s)\|^2 \, ds \le 0
   \]
   (`inner_historyShiftOp_self`), the coercivity bound
   $\delta \|\eta\|_{L^2_\kappa}^2 \le -\int_0^\infty \kappa'(s) \|\eta(s)\|^2 \, ds$
   (`historyShiftOp_dissipative_bound`), `IsDissipative (historyShiftOp H hκ.kernel)`, the
   Bochner Cauchy–Schwarz bound
   $\|\int_0^\infty \kappa'(s) \eta(s) \, ds\|^2 \le \kappa(0) \int_0^\infty (-\kappa'(s))
   \|\eta(s)\|^2 \, ds$ (`norm_integral_κ'_smul_sq_le`), and integration by parts
   $\int_0^\infty \kappa(s) (T \eta)(s) \, ds = \int_0^\infty \kappa'(s) \eta(s) \, ds$
   (`weightedHistoryIntegralL_historyShiftOp`).
3. **Volterra resolvent and imaginary-axis periodic modes**: `historyShiftResolventElem` solves
   $\eta - T \eta = \theta + f$ via $(1 - e^{-s}) \theta + \int_0^s e^{y - s} f(y) \, dy$, and
   `periodicHistoryRe` / `periodicHistoryIm` realize the real and imaginary parts of the periodic
   history mode $(i \omega)^{-1} (1 - e^{-i \omega s}) z \in D(T)$ for $\omega \neq 0$.
4. **Concrete positive and sharpness witnesses**: on $H = \mathbb{R}$ with $\kappa(s) = e^{-s}$,
   $\eta(s) = 1 - e^{-s} \in D(T)$ satisfies $\langle T \eta, \eta \rangle = -1/6 < 0$, whereas the
   nonzero constant history $\eta(s) = 1$ lies outside $D(T)$ due to the boundary trace
   $\eta(0) = 0$.

## Main declarations

* `WeightedHistory.HasHistoryShiftDeriv`, `WeightedHistory.historyShiftDomain`,
  `WeightedHistory.mem_historyShiftDomain_iff_hasWeakLineDerivOn`,
  `WeightedHistory.historyShiftDeriv`, `WeightedHistory.historyShiftOp`.
* `WeightedHistory.inner_historyShiftOp_self`,
  `WeightedHistory.historyShiftOp_dissipative_bound`,
  `WeightedHistory.isDissipative_historyShiftOp`.
* `WeightedHistory.integrableOn_κ'_smul_of_mem_historyShiftDomain`,
  `WeightedHistory.norm_integral_κ'_smul_sq_le`,
  `WeightedHistory.weightedHistoryIntegralL_historyShiftOp`.
* `WeightedHistory.historyShiftResolventElem`, `WeightedHistory.historyShiftOp_resolvent`.
* `WeightedHistory.periodicHistoryRe`, `WeightedHistory.periodicHistoryIm`,
  `WeightedHistory.periodicHistory_mem_and_shift`.
* `WeightedHistory.oneSubExp_mem_historyShiftDomain_exp`,
  `WeightedHistory.inner_historyShiftOp_oneSubExp_exp`,
  `WeightedHistory.const_one_notMem_historyShiftDomain_exp`.

## References

* Afaf Ahmima, Abdelfeteh Fareh, *On the time behavior of a porous thermoelastic system with
  only thermal dissipation given by Gurtin–Pipkin law*, arXiv:2307.04697 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.Semigroups
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace WeightedHistory

private lemma continuousOn_primitive_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ∀ R ≥ (0 : ℝ), IntegrableOn g (Ioc 0 R) volume) :
    ContinuousOn (fun s ↦ ∫ y in (0 : ℝ)..s, g y) (Ici 0) := by
  intro x hx
  have hR : (0 : ℝ) < x + 1 := by linarith [mem_Ici.mp hx]
  have hint : IntervalIntegrable g volume 0 (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 (hg (x + 1) hR.le)
  have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hR.le] at hc
  have hmem_nhds : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one x)))
      fun t ht ↦ ⟨ht.1, ht.2.le⟩
  exact (hc x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds

private lemma tendsto_right_endpoint_integral {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Ioc 0 b) volume) :
    Tendsto (fun a ↦ ∫ s in a..b, f s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..b, f s)) := by
  have hint : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 hf
  have hc := intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc
  rw [uIcc_of_le hb.le] at hc
  have hmem_nhds : Icc 0 b ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hb))
      fun a ha ↦ ⟨ha.1.le, ha.2.le⟩
  have ht : Tendsto (fun a ↦ -(∫ s in b..a, f s)) (𝓝[>] 0) (𝓝 (-(∫ s in b..(0 : ℝ), f s))) :=
    ((hc 0 (left_mem_Icc.2 hb.le)).mono_of_mem_nhdsWithin hmem_nhds).tendsto.neg
  simpa only [intervalIntegral.integral_symm b] using ht

/-! ### Section 1: Weak-derivative domain and shift-dissipation operator -/

section HasDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Relation asserting that `η' ∈ L²_κ((0, ∞); H)` is the weak `s`-derivative of
`η ∈ L²_κ((0, ∞); H)` with vanishing trace at `s = 0`, expressed via the primitive identity
`η(s) = ∫₀^s η'(y) dy` for a.e. `s ∈ (0, ∞)`. -/
def HasHistoryShiftDeriv {κ : ℝ → ℝ} (_hκ : IsWeightedHistoryKernel κ)
    (η η' : Lp H 2 (weightedHistoryMeasure κ)) : Prop :=
  (η : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y

/-- Definitional unfolding of `HasHistoryShiftDeriv`. -/
theorem hasHistoryShiftDeriv_def {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η η' : Lp H 2 (weightedHistoryMeasure κ)) :
    HasHistoryShiftDeriv hκ η η' =
      ((η : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y) := by
  rw [HasHistoryShiftDeriv]

/-- Logical unfolding of `HasHistoryShiftDeriv`. -/
@[simp, grind =]
theorem hasHistoryShiftDeriv_iff {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η η' : Lp H 2 (weightedHistoryMeasure κ)) :
    HasHistoryShiftDeriv hκ η η' ↔
      (η : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y := by
  rw [hasHistoryShiftDeriv_def]

/-- Equivalence between `HasHistoryShiftDeriv hκ η η'` and the distributional weak derivative
`HasWeakLineDerivOn` on `(0, ∞)` with a continuous representative on `[0, ∞)` vanishing at `0`. -/
theorem hasHistoryShiftDeriv_iff_hasWeakLineDerivOn [CompleteSpace H] {κ : ℝ → ℝ}
    (hκ : IsWeightedHistoryKernel κ) (η η' : Lp H 2 (weightedHistoryMeasure κ)) :
    HasHistoryShiftDeriv hκ η η' ↔
      HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ (η : ℝ → H) (η' : ℝ → H) 1 ∧
        ∃ v : ℝ → H, ContinuousOn v (Ici 0) ∧ v 0 = 0 ∧
          (η : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] v := by
  rw [hasHistoryShiftDeriv_iff]
  constructor
  · intro hprim
    let v : ℝ → H := fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y
    have hv_cont : ContinuousOn v (Ici 0) :=
      continuousOn_primitive_Ici fun R hR ↦ integrableOn_Ioc_of_mem_weightedHistory hκ η' hR
    have hweak : HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ (η : ℝ → H) (η' : ℝ → H) 1 := by
      refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
        locallyIntegrableOn_Ioi_of_mem_weightedHistory hκ η,
        locallyIntegrableOn_Ioi_of_mem_weightedHistory hκ η', fun φ ↦ ?_⟩
      obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
      have hR : 0 < max M 0 + 1 := by positivity
      have hsupp_sub : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 (max M 0 + 1) := fun t ht ↦
        ⟨φ.tsupport_subset ht, (hM ht).trans_lt (by linarith [le_max_left M 0])⟩
      let ψ : 𝓓((⟨Ioo 0 (max M 0 + 1), isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
        ⟨φ, φ.contDiff, φ.hasCompactSupport, hsupp_sub⟩
      have hweakR : HasWeakLineDerivOn volume ⟨Ioo 0 (max M 0 + 1), isOpen_Ioo⟩
          (η : ℝ → H) (η' : ℝ → H) 1 :=
        (hasWeakLineDerivOn_intervalIntegral_left
          ((integrableOn_Ioc_of_mem_weightedHistory hκ η' hR.le).mono_set Ioo_subset_Ioc_self))
          |>.congr_ae (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hprim.symm)
      exact hweakR.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    exact ⟨hweak, v, hv_cont, intervalIntegral.integral_same, hprim⟩
  · rintro ⟨hweak, v, hv_cont, hv0, hae⟩
    have hcover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℝ) := by
      ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt s; ⟨n, hs, hn.trans (lt_add_one _)⟩,
        fun ⟨_, hs, _⟩ ↦ hs⟩
    rw [hcover]
    refine (ae_restrict_iUnion_iff (fun n : ℕ ↦ Ioo (0 : ℝ) (n + 1 : ℝ)) _).2 fun n ↦ ?_
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hweakR : HasWeakLineDerivOn volume ⟨Ioo 0 (n + 1 : ℝ), isOpen_Ioo⟩
        (η : ℝ → H) (η' : ℝ → H) 1 := hweak.mono Ioo_subset_Ioi_self
    have hintR : IntegrableOn (η' : ℝ → H) (Ioo 0 (n + 1 : ℝ)) volume :=
      (integrableOn_Ioc_of_mem_weightedHistory hκ η' hR.le).mono_set Ioo_subset_Ioc_self
    have haeR : (η : ℝ → H) =ᵐ[volume.restrict (Ioo 0 (n + 1 : ℝ))] v :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae
    filter_upwards [haeR, ae_restrict_mem measurableSet_Ioo] with s hs hmem
    have hftc := hweakR.integral_eq_sub hintR (hv_cont.mono Icc_subset_Ici_self) haeR
      (left_mem_Icc.2 hR.le) (Ioo_subset_Icc_self hmem)
    rw [hs]
    rw [hv0, sub_zero] at hftc
    exact hftc.symm

/-- Uniqueness of the history weak derivative in `L²_κ((0, ∞); H)`. -/
theorem HasHistoryShiftDeriv.unique [CompleteSpace H] {κ : ℝ → ℝ} {hκ : IsWeightedHistoryKernel κ}
    {η η₁' η₂' : Lp H 2 (weightedHistoryMeasure κ)}
    (h₁ : HasHistoryShiftDeriv hκ η η₁') (h₂ : HasHistoryShiftDeriv hκ η η₂') :
    η₁' = η₂' := by
  have hw₁ := ((hasHistoryShiftDeriv_iff_hasWeakLineDerivOn hκ η η₁').mp h₁).1
  have hw₂ := ((hasHistoryShiftDeriv_iff_hasWeakLineDerivOn hκ η η₂').mp h₂).1
  apply Lp.ext
  exact hκ.ae_iff.mpr (hw₁.ae_eq hw₂)

/-- Linearity of `HasHistoryShiftDeriv` under addition. -/
theorem HasHistoryShiftDeriv.add {κ : ℝ → ℝ} {hκ : IsWeightedHistoryKernel κ}
    {η₁ η₁' η₂ η₂' : Lp H 2 (weightedHistoryMeasure κ)}
    (h₁ : HasHistoryShiftDeriv hκ η₁ η₁') (h₂ : HasHistoryShiftDeriv hκ η₂ η₂') :
    HasHistoryShiftDeriv hκ (η₁ + η₂) (η₁' + η₂') := by
  rw [hasHistoryShiftDeriv_iff] at h₁ h₂ ⊢
  have hadd : (⇑(η₁ + η₂) : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ η₁ s + η₂ s :=
    hκ.ae_iff.mp (Lp.coeFn_add η₁ η₂)
  have hadd' : (⇑(η₁' + η₂') : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ η₁' s + η₂' s :=
    hκ.ae_iff.mp (Lp.coeFn_add η₁' η₂')
  filter_upwards [hadd, h₁, h₂, ae_restrict_mem measurableSet_Ioi] with s hs h1s h2s hs0
  have hcongr : ∫ y in (0 : ℝ)..s, (⇑(η₁' + η₂') : ℝ → H) y =
      ∫ y in (0 : ℝ)..s, ((η₁' : ℝ → H) y + (η₂' : ℝ → H) y) := by
    rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hadd')
  rw [hs, h1s, h2s, hcongr, intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).2
      (integrableOn_Ioc_of_mem_weightedHistory hκ η₁' hs0.le))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).2
      (integrableOn_Ioc_of_mem_weightedHistory hκ η₂' hs0.le))]

/-- Linearity of `HasHistoryShiftDeriv` under scalar multiplication. -/
theorem HasHistoryShiftDeriv.smul {κ : ℝ → ℝ} {hκ : IsWeightedHistoryKernel κ}
    (c : ℝ) {η η' : Lp H 2 (weightedHistoryMeasure κ)}
    (h : HasHistoryShiftDeriv hκ η η') :
    HasHistoryShiftDeriv hκ (c • η) (c • η') := by
  rw [hasHistoryShiftDeriv_iff] at h ⊢
  have hsmul : (⇑(c • η) : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ c • η s :=
    hκ.ae_iff.mp (Lp.coeFn_smul c η)
  have hsmul' : (⇑(c • η') : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ c • η' s :=
    hκ.ae_iff.mp (Lp.coeFn_smul c η')
  filter_upwards [hsmul, h, ae_restrict_mem measurableSet_Ioi] with s hs h1s hs0
  have hcongr : ∫ y in (0 : ℝ)..s, (⇑(c • η') : ℝ → H) y =
      ∫ y in (0 : ℝ)..s, c • (η' : ℝ → H) y := by
    rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hsmul')
  rw [hs, h1s, hcongr, intervalIntegral.integral_smul]

end HasDeriv

/-- The domain submodule `D(T) ⊆ L²_κ((0, ∞); H)` of the history shift operator `T η = -η_s`. -/
@[expose] def historyShiftDomain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    Submodule ℝ (Lp H 2 (weightedHistoryMeasure κ)) where
  carrier := {η | ∃ η', HasHistoryShiftDeriv hκ η η'}
  zero_mem' := ⟨0, by
    rw [hasHistoryShiftDeriv_iff]
    have h0 : ((0 : Lp H 2 (weightedHistoryMeasure κ)) : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] 0 :=
      hκ.ae_iff.mp (Lp.coeFn_zero H 2 (weightedHistoryMeasure κ))
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have hc : ∫ y in (0 : ℝ)..s, ((0 : Lp H 2 (weightedHistoryMeasure κ)) : ℝ → H) y =
        ∫ _ in (0 : ℝ)..s, (0 : H) := by
      rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h0)
    rw [hs, Pi.zero_apply, hc, intervalIntegral.integral_zero]⟩
  add_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ ⟨_, h₁.add h₂⟩
  smul_mem' := fun c _ ⟨_, h⟩ ↦ ⟨_, h.smul c⟩

section HistoryShiftOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Membership in `historyShiftDomain` via `HasHistoryShiftDeriv`. -/
theorem mem_historyShiftDomain_iff {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : Lp H 2 (weightedHistoryMeasure κ)) :
    η ∈ historyShiftDomain H hκ ↔ ∃ η', HasHistoryShiftDeriv hκ η η' := Iff.rfl

/-- Characterization of `historyShiftDomain` via `HasWeakLineDerivOn` on `(0, ∞)` and vanishing
boundary trace at `0`. -/
theorem mem_historyShiftDomain_iff_hasWeakLineDerivOn [CompleteSpace H] {κ : ℝ → ℝ}
    (hκ : IsWeightedHistoryKernel κ) (η : Lp H 2 (weightedHistoryMeasure κ)) :
    η ∈ historyShiftDomain H hκ ↔
      ∃ η' : Lp H 2 (weightedHistoryMeasure κ),
        HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ (η : ℝ → H) (η' : ℝ → H) 1 ∧
        ∃ v : ℝ → H, ContinuousOn v (Ici 0) ∧ v 0 = 0 ∧
          (η : ℝ → H) =ᵐ[volume.restrict (Ioi 0)] v :=
  exists_congr (hasHistoryShiftDeriv_iff_hasWeakLineDerivOn hκ η)

/-- The canonical weak `s`-derivative `η_s ∈ L²_κ((0, ∞); H)` of `η ∈ historyShiftDomain H hκ`. -/
def historyShiftDeriv {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : historyShiftDomain H hκ) : Lp H 2 (weightedHistoryMeasure κ) :=
  η.property.choose

/-- Specification of `historyShiftDeriv`: `HasHistoryShiftDeriv hκ η (historyShiftDeriv hκ η)`. -/
theorem historyShiftDeriv_spec {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : historyShiftDomain H hκ) :
    HasHistoryShiftDeriv hκ η.val (historyShiftDeriv hκ η) :=
  η.property.choose_spec

/-- Uniqueness characterization of `historyShiftDeriv`. -/
theorem historyShiftDeriv_eq_of_hasHistoryShiftDeriv [CompleteSpace H] {κ : ℝ → ℝ}
    (hκ : IsWeightedHistoryKernel κ) (η : historyShiftDomain H hκ)
    {η' : Lp H 2 (weightedHistoryMeasure κ)} (h : HasHistoryShiftDeriv hκ η.val η') :
    historyShiftDeriv hκ η = η' :=
  (historyShiftDeriv_spec hκ η).unique h

end HistoryShiftOps

/-- The unbounded linear shift-dissipation operator `T η = -η_s` on `L²_κ((0, ∞); H)` with domain
`historyShiftDomain H hκ`. -/
@[expose] def historyShiftOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    Lp H 2 (weightedHistoryMeasure κ) →ₗ.[ℝ] Lp H 2 (weightedHistoryMeasure κ) where
  domain := historyShiftDomain H hκ
  toFun :=
    { toFun := fun η ↦ -historyShiftDeriv hκ η
      map_add' := fun η₁ η₂ ↦ by
        have h := (historyShiftDeriv_spec hκ η₁).add (historyShiftDeriv_spec hκ η₂)
        rw [historyShiftDeriv_eq_of_hasHistoryShiftDeriv hκ (η₁ + η₂) h, neg_add]
      map_smul' := fun c η ↦ by
        have h := (historyShiftDeriv_spec hκ η).smul c
        rw [RingHom.id_apply, historyShiftDeriv_eq_of_hasHistoryShiftDeriv hκ (c • η) h,
          smul_neg] }

section HistoryShiftApply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Domain of `historyShiftOp` is `historyShiftDomain`. -/
@[simp, grind =]
theorem historyShiftOp_domain {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ) :
    (historyShiftOp H hκ).domain = historyShiftDomain H hκ := rfl

/-- Evaluation of `historyShiftOp` on its domain: `T η = -η_s`. -/
@[simp, grind =]
theorem historyShiftOp_apply {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (η : (historyShiftOp H hκ).domain) :
    historyShiftOp H hκ η = -historyShiftDeriv hκ η := rfl

/-- Evaluation of `historyShiftOp` from an explicit `HasHistoryShiftDeriv` witness. -/
theorem historyShiftOp_apply_of_hasHistoryShiftDeriv {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    {η η' : Lp H 2 (weightedHistoryMeasure κ)} (h : HasHistoryShiftDeriv hκ η η') :
    historyShiftOp H hκ ⟨η, ⟨η', h⟩⟩ = -η' := by
  let x : (historyShiftOp H hκ).domain := ⟨η, ⟨η', h⟩⟩
  change historyShiftOp H hκ x = -η'
  rw [historyShiftOp_apply]
  exact neg_inj.mpr (historyShiftDeriv_eq_of_hasHistoryShiftDeriv hκ x h)

end HistoryShiftApply

/-! ### Section 2: Dissipation identity, coercivity, and integration by parts -/

section DissipationAndIBP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma ac_κ_on_interval {κ κ' : ℝ → ℝ} {δ : ℝ} (hκ : IsExponentialDampingKernel κ κ' δ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval κ a b := by
  have hint_κ' : IntervalIntegrable κ' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hκ.integrableOn_κ'.mono_set fun x hx ↦ ha.trans hx.1)
  have hac := (LipschitzWith.const (κ a)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := a) (b := b) |>.add
    (hint_κ'.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  refine hac.congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp only [Pi.add_apply, hκ.integral_κ'_interval ha.le ht.1, add_sub_cancel]

private lemma ftc_product_ac {f f' g g' : ℝ → ℝ} {a b : ℝ}
    (hf_ac : AbsolutelyContinuousOnInterval f a b)
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hf_d : ∀ᵐ s, s ∈ uIoc a b → HasDerivAt f (f' s) s)
    (hg_d : ∀ᵐ s, s ∈ uIoc a b → HasDerivAt g (g' s) s)
    (h1 : IntervalIntegrable (fun s ↦ f' s * g s) volume a b)
    (h2 : IntervalIntegrable (fun s ↦ f s * g' s) volume a b) :
    f b * g b - f a * g a =
      (∫ s in a..b, f' s * g s) + ∫ s in a..b, f s * g' s := by
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b := hf_ac.mul hg_ac
  have hcongr : ∫ s in a..b, deriv (fun t ↦ f t * g t) s =
      ∫ s in a..b, (f' s * g s + f s * g' s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf_d, hg_d] with s hfs hgs hmem
    exact ((hfs hmem).mul (hgs hmem)).deriv
  rw [← hprod_ac.integral_deriv_eq_sub, hcongr, intervalIntegral.integral_add h1 h2]

private lemma sqrt_neg_κ'_memLp {κ κ' : ℝ → ℝ} {δ : ℝ} (hκ : IsExponentialDampingKernel κ κ' δ) :
    MemLp (fun s ↦ Real.sqrt (-κ' s)) 2 (volume.restrict (Ioi 0)) := by
  have hm : AEMeasurable κ' (volume.restrict (Ioi 0)) :=
    hκ.integrableOn_κ'.aestronglyMeasurable.aemeasurable
  have hmeas : AEStronglyMeasurable (fun s ↦ Real.sqrt (-κ' s)) (volume.restrict (Ioi 0)) :=
    hm.neg.sqrt.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hκ.integrableOn_κ'.neg.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (neg_nonneg.2 (hκ.κ'_nonpos hs.le))]
  rfl

/-- For an exponential damping kernel `(κ, κ', δ)` and `η ∈ D(T)`, `s ↦ κ'(s) ‖η(s)‖²` is
integrable on `(0, ∞)` and the exact dissipation identity
`⟪T η, η⟫_{L²_κ} = (1 / 2) ∫₀^∞ κ'(s) ‖η(s)‖² ds` holds. -/
theorem inner_historyShiftOp_self {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ)
    (η : (historyShiftOp H hκ.kernel).domain) :
    IntegrableOn (fun s ↦ κ' s * ‖(η.val : ℝ → H) s‖ ^ 2) (Ioi 0) volume ∧
      ⟪historyShiftOp H hκ.kernel η, η.val⟫_ℝ =
        (1 / 2 : ℝ) * ∫ s in Ioi 0, κ' s * ‖(η.val : ℝ → H) s‖ ^ 2 := by
  let η' := historyShiftDeriv hκ.kernel η
  have hprim : (η.val : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y :=
    (hasHistoryShiftDeriv_iff hκ.kernel η.val η').mp (historyShiftDeriv_spec hκ.kernel η)
  let v : ℝ → H := fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y
  have hv_cont : ContinuousOn v (Ici 0) :=
    continuousOn_primitive_Ici fun R hR ↦
      integrableOn_Ioc_of_mem_weightedHistory hκ.kernel η' hR
  -- Vanishing at s → 0⁺: κ(s) ‖v(s)‖² → 0
  have hlim0 : Tendsto (fun a : ℝ ↦ κ a * ‖v a‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        |κ a * ‖v a‖ ^ 2| ≤ a * ∫ y in Ioi 0, κ y * ‖(η' : ℝ → H) y‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      rw [abs_of_nonneg (mul_nonneg (hκ.kernel.nonneg ha.le) (sq_nonneg _))]
      have hf_lp := memLp_Ioc_of_mem_weightedHistory hκ.kernel η' ha.le
      have : IsFiniteMeasure (volume.restrict (Ioc 0 a)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_const (1 : ℝ)) hf_lp.norm
      have hv_le : ‖v a‖ ≤ ∫ y in Ioc 0 a, (1 : ℝ) * ‖(η' : ℝ → H) y‖ := by
        dsimp [v]
        rw [intervalIntegral.integral_of_le ha.le]
        simpa [one_mul] using norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 a))
          (η' : ℝ → H)
      have hsq_le : ‖v a‖ ^ 2 ≤ a * ∫ y in Ioc 0 a, ‖(η' : ℝ → H) y‖ ^ 2 := by
        calc ‖v a‖ ^ 2 ≤ (∫ y in Ioc 0 a, (1 : ℝ) * ‖(η' : ℝ → H) y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hv_le 2
          _ ≤ (∫ _ in Ioc 0 a, (1 : ℝ) ^ 2) * (∫ y in Ioc 0 a, ‖(η' : ℝ → H) y‖ ^ 2) := hcs
          _ = a * ∫ y in Ioc 0 a, ‖(η' : ℝ → H) y‖ ^ 2 := by
              simp [Measure.real, Real.volume_Ioc, ha.le]
      calc κ a * ‖v a‖ ^ 2
          ≤ κ a * (a * ∫ y in Ioc 0 a, ‖(η' : ℝ → H) y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (hκ.kernel.nonneg ha.le)
        _ = a * ∫ y in Ioc 0 a, κ a * ‖(η' : ℝ → H) y‖ ^ 2 := by
            rw [← mul_assoc, mul_comm (κ a) a, mul_assoc, ← integral_const_mul]
        _ ≤ a * ∫ y in Ioc 0 a, κ y * ‖(η' : ℝ → H) y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on (hf_lp.norm.integrable_sq.const_mul (κ a))
                ((integrableOn_κ_mul_norm_sq hκ.kernel η').mono_set Ioc_subset_Ioi_self)
                measurableSet_Ioc fun y hy ↦
                  mul_le_mul_of_nonneg_right (hκ.kernel.antitoneOn hy.1.le ha.le hy.2)
                    (sq_nonneg _)) ha.le
        _ ≤ a * ∫ y in Ioi 0, κ y * ‖(η' : ℝ → H) y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (integrableOn_κ_mul_norm_sq hκ.kernel η')
                (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
                  mul_nonneg (hκ.kernel.nonneg hy.le) (sq_nonneg _))
                Ioc_subset_Ioi_self.eventuallySubset) ha.le
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _ ▸ abs_nonneg _) hbound ?_)
    simpa using ((continuous_id.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).mul_const
      (∫ y in Ioi 0, κ y * ‖(η' : ℝ → H) y‖ ^ 2)).tendsto
  -- Integration by parts on [0, b] for every b ≥ 0
  have hint_κ'_Ioc : ∀ b : ℝ, 0 ≤ b →
      IntegrableOn (fun s ↦ κ' s * ‖v s‖ ^ 2) (Ioc 0 b) volume ∧
        κ b * ‖v b‖ ^ 2 =
          (∫ s in (0 : ℝ)..b, κ' s * ‖v s‖ ^ 2) +
            ∫ s in (0 : ℝ)..b, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ) := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact ⟨by simp, by simp [v]⟩
    · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        ((hv_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) b ⊆ Ici 0)).norm.pow 2)
      have hint_b : IntegrableOn (fun s ↦ κ' s * ‖v s‖ ^ 2) (Ioc 0 b) volume := by
        have hκ'_b : Integrable κ' (volume.restrict (Ioc 0 b)) :=
          hκ.integrableOn_κ'.mono_set Ioc_subset_Ioi_self
        have hm : AEStronglyMeasurable (fun s ↦ κ' s * ‖v s‖ ^ 2) (volume.restrict (Ioc 0 b)) :=
          hκ'_b.aestronglyMeasurable.mul
            (((hv_cont.mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)).norm.pow 2)
              |>.aestronglyMeasurable measurableSet_Ioc)
        refine (hκ'_b.norm.const_mul (max M 0)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖v s‖)), Real.norm_eq_abs]
        have hvM : ‖v s‖ ^ 2 ≤ max M 0 := le_max_of_le_left (hM ⟨s, Ioc_subset_Icc_self hs, rfl⟩)
        calc |κ' s| * ‖v s‖ ^ 2 ≤ |κ' s| * max M 0 :=
              mul_le_mul_of_nonneg_left hvM (abs_nonneg _)
          _ = max M 0 * |κ' s| := mul_comm _ _
      have hint_inner_b : IntegrableOn (fun s ↦ 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ))
          (Ioc 0 b) volume :=
        ((integrableOn_κ_mul_inner hκ.kernel η' η.val).mono_set Ioc_subset_Ioi_self).const_mul 2
      refine ⟨hint_b, ?_⟩
      have hibp_ab : ∀ {a : ℝ}, 0 < a → a ≤ b →
          κ b * ‖v b‖ ^ 2 - κ a * ‖v a‖ ^ 2 =
            (∫ s in a..b, κ' s * ‖v s‖ ^ 2) +
              ∫ s in a..b, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ) := by
        intro a ha hab
        have hint_v : IntervalIntegrable (η' : ℝ → H) volume 0 b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
            (integrableOn_Ioc_of_mem_weightedHistory hκ.kernel η' hb)
        have hv_ac : AbsolutelyContinuousOnInterval v a b :=
          (hint_v.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono
            (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact fun x hx ↦ ⟨ha.le.trans hx.1, hx.2⟩)
        have hsq_ac : AbsolutelyContinuousOnInterval (fun t ↦ ‖v t‖ ^ 2) a b :=
          AbsolutelyContinuousOnInterval.comp_of_contDiffAt hv_ac
            (fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt)
        have hae_v : ∀ᵐ s, s ∈ uIoc a b →
            HasDerivAt (fun t ↦ ‖v t‖ ^ 2) (2 * ⟪v s, (η' : ℝ → H) s⟫_ℝ) s := by
          filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hint_v] with s hs hmem
          rw [uIoc_of_le hab] at hmem
          have hmem0 : s ∈ uIoc 0 b := by rw [uIoc_of_le hb]; exact ⟨ha.trans hmem.1, hmem.2⟩
          exact (hs (uIoc_subset_uIcc hmem0) 0 left_mem_uIcc).norm_sq
        have hint1 : IntervalIntegrable (fun s ↦ κ' s * ‖v s‖ ^ 2) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
            (hint_b.mono_set fun x (hx : x ∈ Ioc a b) ↦ (⟨ha.trans hx.1, hx.2⟩ : x ∈ Ioc 0 b))
        have heq2 : (fun s ↦ κ s * (2 * ⟪v s, (η' : ℝ → H) s⟫_ℝ))
            =ᵐ[volume.restrict (Ioc a b)]
            fun s ↦ 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (fun x (hx : x ∈ Ioc a b) ↦ ha.trans hx.1) hprim] with s hs
          have hs' : (η.val : ℝ → H) s = v s := hs
          rw [hs', real_inner_comm]
          ring
        have hint2 : IntervalIntegrable (fun s ↦ κ s * (2 * ⟪v s, (η' : ℝ → H) s⟫_ℝ))
            volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
            ((hint_inner_b.mono_set
              (fun x (hx : x ∈ Ioc a b) ↦ (⟨ha.trans hx.1, hx.2⟩ : x ∈ Ioc 0 b))).congr heq2.symm)
        rw [ftc_product_ac (ac_κ_on_interval hκ ha hab) hsq_ac
          (Eventually.of_forall fun s hs ↦ hκ.hasDerivAt (ha.trans ((uIoc_of_le hab ▸ hs).1)))
          hae_v hint1 hint2]
        congr 1
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        exact integral_congr_ae heq2
      have ht_lhs : Tendsto (fun a ↦ κ b * ‖v b‖ ^ 2 - κ a * ‖v a‖ ^ 2) (𝓝[>] 0)
          (𝓝 (κ b * ‖v b‖ ^ 2)) := by simpa using tendsto_const_nhds.sub hlim0
      have hev : (fun a ↦ κ b * ‖v b‖ ^ 2 - κ a * ‖v a‖ ^ 2) =ᶠ[𝓝[>] 0]
          fun a ↦ (∫ s in a..b, κ' s * ‖v s‖ ^ 2) +
            ∫ s in a..b, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ) := by
        filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hb_pos)] with a ha
        exact hibp_ab ha.1 ha.2.le
      exact tendsto_nhds_unique ht_lhs
        (((tendsto_right_endpoint_integral hb_pos hint_b).add
          (tendsto_right_endpoint_integral hb_pos hint_inner_b)).congr' hev.symm)
  have hbound_b : ∀ b : ℝ, 0 ≤ b →
      ∫ s in (0 : ℝ)..b, ‖κ' s * ‖v s‖ ^ 2‖ ≤
        ∫ s in Ioi 0, ‖2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)‖ := by
    intro b hb
    have h1 := (hint_κ'_Ioc b hb).2
    have hnn_lhs : 0 ≤ κ b * ‖v b‖ ^ 2 := mul_nonneg (hκ.kernel.nonneg hb) (sq_nonneg _)
    have hnorm_eq : ∫ s in (0 : ℝ)..b, ‖κ' s * ‖v s‖ ^ 2‖ =
        -∫ s in (0 : ℝ)..b, κ' s * ‖v s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (hκ.κ'_nonpos hs.1.le) (sq_nonneg _))]
    rw [hnorm_eq]
    have hle1 : -∫ s in (0 : ℝ)..b, κ' s * ‖v s‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..b, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ) := by linarith
    refine hle1.trans ?_
    rw [intervalIntegral.integral_of_le hb]
    calc ∫ s in Ioc 0 b, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)
        ≤ ‖∫ s in Ioc 0 b, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)‖ := le_abs_self _
      _ ≤ ∫ s in Ioc 0 b, ‖2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi 0, ‖2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)‖ :=
          setIntegral_mono_set (((integrableOn_κ_mul_inner hκ.kernel η' η.val).const_mul 2).norm)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) Ioc_subset_Ioi_self.eventuallySubset
  have hint_κ'_v : IntegrableOn (fun s ↦ κ' s * ‖v s‖ ^ 2) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (∫ s in Ioi 0, ‖2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)‖) 0
      (fun n : ℕ ↦ (hint_κ'_Ioc n n.cast_nonneg).1) tendsto_natCast_atTop_atTop ?_
    filter_upwards with n
    exact hbound_b n n.cast_nonneg
  have hint_κ'_η : IntegrableOn (fun s ↦ κ' s * ‖(η.val : ℝ → H) s‖ ^ 2) (Ioi 0) volume :=
    hint_κ'_v.congr (by filter_upwards [hprim] with s hs; rw [hs])
  let L_inf : ℝ := (∫ s in Ioi 0, κ' s * ‖v s‖ ^ 2) +
    ∫ s in Ioi 0, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ)
  have htend_kv : Tendsto (fun b : ℝ ↦ κ b * ‖v b‖ ^ 2) atTop (𝓝 L_inf) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hint_κ'_v tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_κ_mul_inner hκ.kernel η' η.val).const_mul 2) tendsto_id)).congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with b hb
    exact ((hint_κ'_Ioc b hb).2).symm
  have hL_zero : L_inf = 0 := by
    have hL_nn : 0 ≤ L_inf := ge_of_tendsto htend_kv (by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with b hb
      exact mul_nonneg (hκ.kernel.nonneg hb) (sq_nonneg _))
    by_contra hne
    have hL_pos : 0 < L_inf := lt_of_le_of_ne hL_nn (Ne.symm hne)
    have hev : ∀ᶠ b in atTop, L_inf / 2 ≤ κ b * ‖v b‖ ^ 2 :=
      htend_kv.eventually (Ici_mem_nhds (half_lt_self hL_pos))
    obtain ⟨B, hB⟩ := mem_atTop_sets.mp (hev.and (Ici_mem_atTop (0 : ℝ)))
    have hint_kv : IntegrableOn (fun b ↦ κ b * ‖v b‖ ^ 2) (Ioi B) volume := by
      refine ((integrableOn_κ_mul_norm_sq hκ.kernel η.val).congr_fun_ae ?_).mono_set
        (fun x (hx : x ∈ Ioi B) ↦ (hB B le_rfl).2.trans_lt hx)
      filter_upwards [hprim] with s hs; rw [hs]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L_inf / 2) (Ioi B) volume := by
      refine hint_kv.mono' continuous_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hB b hb.le).1
    rcases (integrableOn_const_iff).mp hconst_int with h0 | hlt
    · simp [hL_pos.ne'] at h0
    · simp at hlt
  refine ⟨hint_κ'_η, ?_⟩
  have hint_v_eq : ∫ s in Ioi 0, κ' s * ‖v s‖ ^ 2 =
      ∫ s in Ioi 0, κ' s * ‖(η.val : ℝ → H) s‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [hprim] with s hs; rw [hs])
  have hinner_eq : ∫ s in Ioi 0, 2 * (κ s * ⟪(η' : ℝ → H) s, (η.val : ℝ → H) s⟫_ℝ) =
      2 * ⟪η', η.val⟫_ℝ := by
    rw [MeasureTheory.integral_const_mul, inner_lp_weightedHistoryMeasure hκ.kernel]
  dsimp [L_inf] at hL_zero
  rw [hint_v_eq, hinner_eq] at hL_zero
  rw [historyShiftOp_apply, inner_neg_left]
  linarith

/-- Coercivity inequality `δ ‖η‖² ≤ -∫₀^∞ κ'(s) ‖η(s)‖² ds` for `η ∈ D(T)`. -/
theorem historyShiftOp_dissipative_bound {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ)
    (η : (historyShiftOp H hκ.kernel).domain) :
    δ * ‖η.val‖ ^ 2 ≤ -∫ s in Ioi 0, κ' s * ‖(η.val : ℝ → H) s‖ ^ 2 := by
  have hint := (inner_historyShiftOp_self hκ η).1
  rw [norm_sq_lp_weightedHistoryMeasure hκ.kernel, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_neg]
  refine setIntegral_mono_on ((integrableOn_κ_mul_norm_sq hκ.kernel η.val).const_mul δ)
    hint.neg measurableSet_Ioi fun s hs ↦ ?_
  have hm := mul_le_mul_of_nonneg_right (hκ.deriv_le hs.le) (sq_nonneg ‖(η.val : ℝ → H) s‖)
  linarith

/-- Dissipativity of `historyShiftOp H hκ.kernel` on `L²_κ((0, ∞); H)` under exponential kernel
damping. -/
theorem isDissipative_historyShiftOp {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ) :
    IsDissipative (historyShiftOp H hκ.kernel) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro η
  rw [(inner_historyShiftOp_self hκ η).2]
  have hle := historyShiftOp_dissipative_bound hκ η
  have hnn : 0 ≤ δ * ‖η.val‖ ^ 2 := mul_nonneg hκ.delta_pos.le (sq_nonneg _)
  linarith

private lemma sqrt_neg_κ'_mul_norm_memLp {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ)
    (η : (historyShiftOp H hκ.kernel).domain) :
    MemLp (fun s ↦ Real.sqrt (-κ' s) * ‖(η.val : ℝ → H) s‖) 2 (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun s ↦ Real.sqrt (-κ' s) * ‖(η.val : ℝ → H) s‖)
      (volume.restrict (Ioi 0)) :=
    (sqrt_neg_κ'_memLp hκ).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable η.val).mono_ac hκ.kernel.restrict_Ioi_absolutelyContinuous).norm
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (inner_historyShiftOp_self hκ η).1.neg.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (neg_nonneg.2 (hκ.κ'_nonpos hs.le)), neg_mul]
  rfl

/-- Bochner integrability of `s ↦ κ'(s) • η(s)` on `(0, ∞)` for `η ∈ D(T)`. -/
theorem integrableOn_κ'_smul_of_mem_historyShiftDomain {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ)
    (η : (historyShiftOp H hκ.kernel).domain) :
    IntegrableOn (fun s ↦ κ' s • (η.val : ℝ → H) s) (Ioi 0) volume := by
  have hprod := (sqrt_neg_κ'_memLp hκ).integrable_mul (sqrt_neg_κ'_mul_norm_memLp hκ η)
  have hm : AEStronglyMeasurable (fun s ↦ κ' s • (η.val : ℝ → H) s) (volume.restrict (Ioi 0)) :=
    hκ.integrableOn_κ'.aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable η.val).mono_ac hκ.kernel.restrict_Ioi_absolutelyContinuous)
  refine hprod.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (hκ.κ'_nonpos hs.le), Pi.mul_apply, ← mul_assoc,
    Real.mul_self_sqrt (neg_nonneg.2 (hκ.κ'_nonpos hs.le))]

/-- Cauchy–Schwarz bound `‖∫₀^∞ κ'(s) η(s) ds‖² ≤ κ(0) ∫₀^∞ (-κ'(s)) ‖η(s)‖² ds` for `η ∈ D(T)`. -/
theorem norm_integral_κ'_smul_sq_le {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ)
    (η : (historyShiftOp H hκ.kernel).domain) :
    ‖∫ s in Ioi 0, κ' s • (η.val : ℝ → H) s‖ ^ 2 ≤
      κ 0 * ∫ s in Ioi 0, (-κ' s) * ‖(η.val : ℝ → H) s‖ ^ 2 := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (sqrt_neg_κ'_memLp hκ) (sqrt_neg_κ'_mul_norm_memLp hκ η)
  have hL : ∫ s in Ioi 0, Real.sqrt (-κ' s) * (Real.sqrt (-κ' s) * ‖(η.val : ℝ → H) s‖) =
      ∫ s in Ioi 0, ‖κ' s • (η.val : ℝ → H) s‖ :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (hκ.κ'_nonpos hs.le), ← mul_assoc,
        Real.mul_self_sqrt (neg_nonneg.2 (hκ.κ'_nonpos hs.le))]
  have hR1 : ∫ s in Ioi 0, Real.sqrt (-κ' s) ^ 2 = κ 0 := by
    rw [← hκ.integral_neg_κ'_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      Real.sq_sqrt (neg_nonneg.2 (hκ.κ'_nonpos hs.le))
  have hR2 : ∫ s in Ioi 0, (Real.sqrt (-κ' s) * ‖(η.val : ℝ → H) s‖) ^ 2 =
      ∫ s in Ioi 0, (-κ' s) * ‖(η.val : ℝ → H) s‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [mul_pow, Real.sq_sqrt (neg_nonneg.2 (hκ.κ'_nonpos hs.le))]
  rw [hL, hR1, hR2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) _) 2).trans hcs

/-- Vector-valued integration by parts for `weightedHistoryIntegralL` on `D(T)`:
`∫₀^∞ κ(s) (T η)(s) ds = ∫₀^∞ κ'(s) η(s) ds`. -/
theorem weightedHistoryIntegralL_historyShiftOp {κ κ' : ℝ → ℝ} {δ : ℝ}
    (hκ : IsExponentialDampingKernel κ κ' δ)
    (η : (historyShiftOp H hκ.kernel).domain) :
    weightedHistoryIntegralL H hκ.kernel (historyShiftOp H hκ.kernel η) =
      ∫ s in Ioi 0, κ' s • (η.val : ℝ → H) s := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_weightedHistoryIntegralL hκ.kernel]
  let η' := historyShiftDeriv hκ.kernel η
  have hprim : (η.val : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y :=
    (hasHistoryShiftDeriv_iff hκ.kernel η.val η').mp (historyShiftDeriv_spec hκ.kernel η)
  have hLHS : ⟪historyShiftOp H hκ.kernel η, weightedHistoryConstL H hκ.kernel x⟫_ℝ =
      -∫ s in Ioi 0, κ s * ⟪(η' : ℝ → H) s, x⟫_ℝ := by
    rw [historyShiftOp_apply, inner_neg_left, real_inner_comm (weightedHistoryConstL H hκ.kernel x),
      inner_weightedHistoryConstL hκ.kernel, neg_inj]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ congrArg (κ s * ·) (real_inner_comm _ _)
  have hRHS : ⟪∫ s in Ioi 0, κ' s • (η.val : ℝ → H) s, x⟫_ℝ =
      ∫ s in Ioi 0, κ' s * ⟪(η.val : ℝ → H) s, x⟫_ℝ := by
    have hc := ((innerSL ℝ x).integral_comp_comm
      (integrableOn_κ'_smul_of_mem_historyShiftDomain hκ η)).symm
    rw [innerSL_apply_apply] at hc
    rw [real_inner_comm, hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    change innerSL ℝ x (κ' s • (η.val : ℝ → H) s) = κ' s * ⟪(η.val : ℝ → H) s, x⟫_ℝ
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]
  rw [hLHS, hRHS]
  let g' : ℝ → ℝ := fun y ↦ ⟪(η' : ℝ → H) y, x⟫_ℝ
  let g : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..s, g' y
  have hg'_R : ∀ R ≥ (0 : ℝ), IntegrableOn g' (Ioc 0 R) volume := fun R hR ↦ by
    have hc : IntegrableOn (fun y ↦ ((innerSL ℝ x) ((η' : ℝ → H) y))) (Ioc 0 R) volume :=
      (innerSL ℝ x).integrable_comp (integrableOn_Ioc_of_mem_weightedHistory hκ.kernel η' hR)
    exact hc.congr_fun
      (fun y _ ↦ (innerSL_apply_apply ℝ x ((η' : ℝ → H) y)).trans (real_inner_comm _ _))
      measurableSet_Ioc
  have hg_ae : (fun s ↦ ⟪(η.val : ℝ → H) s, x⟫_ℝ) =ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [hprim, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have hint : IntervalIntegrable (η' : ℝ → H) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).2
        (integrableOn_Ioc_of_mem_weightedHistory hκ.kernel η' hs0.le)
    have hc := (innerSL ℝ x).intervalIntegral_comp_comm hint
    rw [innerSL_apply_apply] at hc
    rw [real_inner_comm, hs, ← hc]
    exact intervalIntegral.integral_congr fun y _ ↦
      (innerSL_apply_apply ℝ x ((η' : ℝ → H) y)).trans (real_inner_comm _ _)
  have hRHS_g : ∫ s in Ioi 0, κ' s * ⟪(η.val : ℝ → H) s, x⟫_ℝ = ∫ s in Ioi 0, κ' s * g s :=
    integral_congr_ae (by filter_upwards [hg_ae] with s hs; rw [hs])
  rw [hRHS_g]
  have hg_cont : ContinuousOn g (Ici 0) := continuousOn_primitive_Ici hg'_R
  have hg0 : g 0 = 0 := intervalIntegral.integral_same
  have hint1_all : IntegrableOn (fun s ↦ κ' s * g s) (Ioi 0) volume := by
    have hc := (innerSL ℝ x).integrable_comp
      (integrableOn_κ'_smul_of_mem_historyShiftDomain hκ η)
    refine hc.congr ?_
    filter_upwards [hg_ae] with s hs
    change innerSL ℝ x (κ' s • (η.val : ℝ → H) s) = κ' s * g s
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, hs]
  have hint2_all : IntegrableOn (fun s ↦ κ s * g' s) (Ioi 0) volume := by
    have hc := integrableOn_κ_mul_inner hκ.kernel η' (weightedHistoryConstL H hκ.kernel x)
    refine hc.congr ?_
    filter_upwards [coeFn_weightedHistoryConstL_Ioi hκ.kernel x] with s hs
    dsimp [g']; rw [hs]
  have hibp_R : ∀ R ≥ (0 : ℝ),
      κ R * g R = (∫ s in (0 : ℝ)..R, κ' s * g s) + ∫ s in (0 : ℝ)..R, κ s * g' s := by
    intro R hR
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · simp [hg0]
    · have hibp_aR : ∀ {a : ℝ}, 0 < a → a ≤ R →
          κ R * g R - κ a * g a = (∫ s in a..R, κ' s * g s) + ∫ s in a..R, κ s * g' s := by
        intro a ha haR
        have hint_g' : IntervalIntegrable g' volume 0 R :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hg'_R R hR)
        have hg_ac : AbsolutelyContinuousOnInterval g a R :=
          (hint_g'.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono
            (by rw [uIcc_of_le haR, uIcc_of_le hR]; exact fun t ht ↦ ⟨ha.le.trans ht.1, ht.2⟩)
        have hae_g : ∀ᵐ s, s ∈ uIoc a R → HasDerivAt g (g' s) s := by
          filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hint_g'] with s hs hmem
          rw [uIoc_of_le haR] at hmem
          have hmem0 : s ∈ uIoc 0 R := by rw [uIoc_of_le hR]; exact ⟨ha.trans hmem.1, hmem.2⟩
          exact hs (uIoc_subset_uIcc hmem0) 0 left_mem_uIcc
        exact ftc_product_ac (ac_κ_on_interval hκ ha haR) hg_ac
          (Eventually.of_forall fun s hs ↦ hκ.hasDerivAt (ha.trans ((uIoc_of_le haR ▸ hs).1)))
          hae_g
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le haR).2
            (hint1_all.mono_set fun t ht ↦ ha.trans ht.1))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le haR).2
            (hint2_all.mono_set fun t ht ↦ ha.trans ht.1))
      have ht_lhs : Tendsto (fun a ↦ κ R * g R - κ a * g a) (𝓝[>] 0) (𝓝 (κ R * g R)) := by
        have ht0 : Tendsto (fun a ↦ κ a * g a) (𝓝[>] 0) (𝓝 0) := by
          have hcw : ContinuousWithinAt (fun a ↦ κ a * g a) (Ioi 0) 0 :=
            ((hκ.kernel.continuousOn 0 self_mem_Ici).mul (hg_cont 0 self_mem_Ici)).mono
              Ioi_subset_Ici_self
          simpa [hg0] using hcw.tendsto
        simpa using tendsto_const_nhds.sub ht0
      have hev : (fun a ↦ κ R * g R - κ a * g a) =ᶠ[𝓝[>] 0]
          fun a ↦ (∫ s in a..R, κ' s * g s) + ∫ s in a..R, κ s * g' s := by
        filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hR_pos)] with a ha
        exact hibp_aR ha.1 ha.2.le
      exact tendsto_nhds_unique ht_lhs
        (((tendsto_right_endpoint_integral hR_pos (hint1_all.mono_set Ioc_subset_Ioi_self)).add
          (tendsto_right_endpoint_integral hR_pos (hint2_all.mono_set Ioc_subset_Ioi_self))).congr'
            hev.symm)
  let M_inf := (∫ s in Ioi 0, κ' s * g s) + ∫ s in Ioi 0, κ s * g' s
  have ht_kg : Tendsto (fun R : ℝ ↦ κ R * g R) atTop (𝓝 M_inf) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hint1_all tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi 0 hint2_all tendsto_id)).congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    exact (hibp_R R hR).symm
  have hM_zero : M_inf = 0 := by
    by_contra hne
    have hpos : 0 < |M_inf| / 2 := half_pos (abs_pos.2 hne)
    have hev : ∀ᶠ R in atTop, |M_inf| / 2 ≤ |κ R * g R| :=
      ht_kg.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.2 hne)))
    obtain ⟨B, hB⟩ := mem_atTop_sets.mp (hev.and (Ici_mem_atTop (0 : ℝ)))
    have hint_kg : IntegrableOn (fun R ↦ κ R * g R) (Ioi B) volume := by
      have hc : IntegrableOn (fun s ↦ κ s * ⟪(η.val : ℝ → H) s,
          (weightedHistoryConstL H hκ.kernel x : ℝ → H) s⟫_ℝ) (Ioi 0) volume :=
        integrableOn_κ_mul_inner hκ.kernel η.val (weightedHistoryConstL H hκ.kernel x)
      refine (hc.congr_fun_ae ?_).mono_set
        (fun t (ht : t ∈ Ioi B) ↦ (hB B le_rfl).2.trans_lt ht)
      filter_upwards [coeFn_weightedHistoryConstL_Ioi hκ.kernel x, hg_ae] with s hs1 hs2
      rw [hs1, hs2]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ |M_inf| / 2) (Ioi B) volume := by
      refine hint_kg.norm.mono' continuous_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
      rw [Real.norm_of_nonneg hpos.le, Real.norm_eq_abs]
      exact (hB R hR.le).1
    rcases (integrableOn_const_iff).mp hconst_int with h0 | hlt
    · simp [hpos.ne'] at h0
    · simp at hlt
  dsimp [M_inf, g'] at hM_zero
  linarith

end DissipationAndIBP

/-! ### Section 3: Volterra resolvent and imaginary-axis periodic modes -/

section ResolventAndPeriodic

section ResolventElem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The candidate solution `η(s) = (1 - e^{-s}) θ + ∫₀^s e^{y - s} f(y) dy` of the resolvent
equation `η - T η = θ + f` in `L²_κ((0, ∞); H)`. -/
def historyShiftResolventElem {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (θ : H) (f : Lp H 2 (weightedHistoryMeasure κ)) : Lp H 2 (weightedHistoryMeasure κ) :=
  weightedHistoryOneSubExpL H hκ θ + weightedHistoryVolterraL H hκ f

/-- Definitional formula for `historyShiftResolventElem`. -/
theorem historyShiftResolventElem_def {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (θ : H) (f : Lp H 2 (weightedHistoryMeasure κ)) :
    historyShiftResolventElem hκ θ f =
      weightedHistoryOneSubExpL H hκ θ + weightedHistoryVolterraL H hκ f := by
  rw [historyShiftResolventElem]

private lemma memLp_bounded_cont_smul {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ s ≥ 0, |φ s| ≤ B) (x : H) :
    MemLp (fun s ↦ φ s • x) 2 (weightedHistoryMeasure κ) := by
  refine memLp_weightedHistoryMeasure_of_integrableOn hκ
    (hφ.smul continuous_const).aestronglyMeasurable ?_
  refine (hκ.integrableOn.mul_const (B ^ 2 * ‖x‖ ^ 2)).mono'
    (hκ.aemeasurable.aestronglyMeasurable.mul
      ((hφ.smul continuous_const).norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hκ0 : 0 ≤ κ s := hκ.nonneg hs.le
  rw [Real.norm_of_nonneg (mul_nonneg hκ0 (sq_nonneg _)), norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB s hs.le) 2) (sq_nonneg _))
    hκ0

/-- Real part `s ↦ (sin(ω s) / ω) • z` of the periodic history mode
`(i ω)⁻¹ (1 - e^{-i ω s}) z` in `L²_κ((0, ∞); H)` for `ω ≠ 0`. -/
def periodicHistoryRe {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (ω : ℝ) (hω : ω ≠ 0) (z : H) : Lp H 2 (weightedHistoryMeasure κ) :=
  (memLp_bounded_cont_smul hκ (by fun_prop)
    (B := 1 / |ω|) (fun _ _ ↦ by
      rw [abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_pos.2 hω).le) z).toLp
    (fun s ↦ (Real.sin (ω * s) / ω) • z)

/-- Imaginary part `s ↦ ((cos(ω s) - 1) / ω) • z` of the periodic history mode
`(i ω)⁻¹ (1 - e^{-i ω s}) z` in `L²_κ((0, ∞); H)` for `ω ≠ 0`. -/
def periodicHistoryIm {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (ω : ℝ) (hω : ω ≠ 0) (z : H) : Lp H 2 (weightedHistoryMeasure κ) :=
  (memLp_bounded_cont_smul hκ (by fun_prop)
    (B := 2 / |ω|) (fun s _ ↦ by
      rw [abs_div]
      refine div_le_div_of_nonneg_right ?_ (abs_pos.2 hω).le
      have h1 : |Real.cos (ω * s) - 1| ≤ |Real.cos (ω * s)| + |(1 : ℝ)| := abs_sub _ _
      have h2 := Real.abs_cos_le_one (ω * s)
      rw [abs_one] at h1
      linarith) z).toLp
    (fun s ↦ ((Real.cos (ω * s) - 1) / ω) • z)

/-- Almost-everywhere formula for `periodicHistoryRe` on `(0, ∞)`. -/
theorem coeFn_periodicHistoryRe_Ioi {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (ω : ℝ) (hω : ω ≠ 0) (z : H) :
    (periodicHistoryRe hκ ω hω z : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (Real.sin (ω * s) / ω) • z := by
  rw [periodicHistoryRe]
  exact hκ.ae_iff.mp (MemLp.coeFn_toLp _)

/-- Almost-everywhere formula for `periodicHistoryIm` on `(0, ∞)`. -/
theorem coeFn_periodicHistoryIm_Ioi {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (ω : ℝ) (hω : ω ≠ 0) (z : H) :
    (periodicHistoryIm hκ ω hω z : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ ((Real.cos (ω * s) - 1) / ω) • z := by
  rw [periodicHistoryIm]
  exact hκ.ae_iff.mp (MemLp.coeFn_toLp _)

end ResolventElem

section ResolventComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma volterra_integral_ident {f : ℝ → H} {s : ℝ} (hs : 0 ≤ s)
    (hf : IntegrableOn f (Ioc 0 s) volume) :
    ∫ y in (0 : ℝ)..s, (f y - weightedHistoryVolterraFun f y) =
      weightedHistoryVolterraFun f s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [weightedHistoryVolterraFun_def]
  · let μs := volume.restrict (Ioc 0 s)
    have hcont_V : ContinuousOn (weightedHistoryVolterraFun f) (Icc 0 s) := by
      have hint_exp : IntervalIntegrable (fun y ↦ Real.exp y • f y) volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
        refine (hf.norm.const_mul (Real.exp s)).mono'
          (Real.continuous_exp.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy.2) (norm_nonneg _)
      have hc := intervalIntegral.continuousOn_primitive_interval' hint_exp left_mem_uIcc
      rw [uIcc_of_le hs] at hc
      exact ((Real.continuous_exp.comp continuous_neg).continuousOn.smul hc).congr
        fun t _ ↦ weightedHistoryVolterraFun_eq_exp_neg_smul f t
    have hint_V : IntervalIntegrable (weightedHistoryVolterraFun f) volume 0 s :=
      (uIcc_of_le hs ▸ hcont_V).intervalIntegrable
    have hint_f : IntervalIntegrable f volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 hf
    rw [intervalIntegral.integral_sub hint_f hint_V]
    suffices hsub_eq : ∫ y in (0 : ℝ)..s, weightedHistoryVolterraFun f y =
        (∫ r in (0 : ℝ)..s, f r) - weightedHistoryVolterraFun f s by
      rw [hsub_eq]; abel
    let G : ℝ × ℝ → H := fun p ↦
      if p.2 ≤ p.1 then Real.exp (p.2 - p.1) • f p.2 else 0
    have hG_meas : AEStronglyMeasurable G (μs.prod μs) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1)) (μs.prod μs) :=
        (Real.continuous_exp.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2) (μs.prod μs) :=
        hf.aestronglyMeasurable.comp_snd
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      exact ((hm1.smul hm2).indicator hset).congr (Eventually.of_forall fun p ↦ by
        by_cases hp : p.2 ≤ p.1 <;> simp [G, hp])
    have : IsFiniteMeasure μs :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hG_int : Integrable G (μs.prod μs) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μs := integrable_const 1
      refine (h1.mul_prod hf.norm).mono' hG_meas ?_
      have hae_prod : ∀ᵐ p ∂(μs.prod μs), p ∈ (Ioc 0 s) ×ˢ (Ioc 0 s) := by
        dsimp [μs]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae_prod] with p hp
      dsimp [G]
      split_ifs with hle
      · rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (sub_nonpos.2 hle))
      · simp
    have hLHS : ∫ y in (0 : ℝ)..s, weightedHistoryVolterraFun f y =
        ∫ y, (∫ r, G (y, r) ∂μs) ∂μs := by
      rw [intervalIntegral.integral_of_le hs]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [weightedHistoryVolterraFun_def, intervalIntegral.integral_of_le hy.1.le]
      have hind : (fun r ↦ G (y, r)) = (Iic y).indicator (fun r ↦ Real.exp (r - y) • f r) := by
        ext r; by_cases hr : r ≤ y <;> simp [G, hr]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hy.2]
    rw [hLHS, integral_integral_swap hG_int]
    have hRHS_col : ∀ r ∈ Ioc 0 s,
        ∫ y, G (y, r) ∂μs = f r - Real.exp (r - s) • f r := by
      intro r hr
      have hind : (fun y ↦ G (y, r)) = (Ici r).indicator (fun y ↦ Real.exp (r - y) • f r) := by
        ext y; by_cases hy : r ≤ y <;> simp [G, hy]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
      have hinter : Ici r ∩ Ioc 0 s = Icc r s := by
        ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans_le h1, h2⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
        intervalIntegral.integral_smul_const]
      have hderiv : ∀ x ∈ uIcc r s, HasDerivAt (fun y ↦ -Real.exp (r - y))
          (Real.exp (r - x)) x := fun x _ ↦ by
        have hd : HasDerivAt (fun y ↦ Real.exp (r - y)) (-Real.exp (r - x)) x := by
          simpa using ((hasDerivAt_const x r).sub (hasDerivAt_id x)).exp
        simpa using hd.fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (r - y)).intervalIntegrable _ _)]
      rw [sub_self, Real.exp_zero, sub_neg_eq_add, add_comm, sub_eq_add_neg, add_smul, neg_smul,
        one_smul, sub_eq_add_neg]
    rw [setIntegral_congr_fun measurableSet_Ioc hRHS_col,
      integral_sub hf (by
        refine hf.norm.mono'
          ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (r - s)).aestronglyMeasurable.smul
            hf.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (sub_nonpos.2 hr.2))),
      ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hs,
      ← weightedHistoryVolterraFun_def]

/-- Exact Volterra resolvent theorem: `η = historyShiftResolventElem hκ θ f` belongs to
`historyShiftDomain H hκ`, solves `η - T η = const θ + f`, and satisfies the weighted integral
identity `∫₀^∞ κ(s) η(s) ds = (∫₀^∞ κ(s)(1 - e^{-s}) ds) θ + ∫₀^∞ κ(s) (V f)(s) ds`. -/
theorem historyShiftOp_resolvent {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (θ : H) (f : Lp H 2 (weightedHistoryMeasure κ)) :
    ∃ hmem : historyShiftResolventElem hκ θ f ∈ (historyShiftOp H hκ).domain,
      historyShiftResolventElem hκ θ f -
          historyShiftOp H hκ ⟨historyShiftResolventElem hκ θ f, hmem⟩ =
        weightedHistoryConstL H hκ θ + f ∧
      weightedHistoryIntegralL H hκ (historyShiftResolventElem hκ θ f) =
        (∫ s in Ioi 0, κ s * (1 - Real.exp (-s))) • θ +
          weightedHistoryIntegralL H hκ (weightedHistoryVolterraL H hκ f) := by
  let η := historyShiftResolventElem hκ θ f
  let η' := weightedHistoryConstL H hκ θ + f - η
  have hderiv : HasHistoryShiftDeriv hκ η η' := by
    rw [hasHistoryShiftDeriv_iff]
    have hη_ae : (η : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
        fun s ↦ (1 - Real.exp (-s)) • θ + weightedHistoryVolterraFun (f : ℝ → H) s := by
      filter_upwards [hκ.ae_iff.mp (Lp.coeFn_add (weightedHistoryOneSubExpL H hκ θ)
          (weightedHistoryVolterraL H hκ f)),
        coeFn_weightedHistoryOneSubExpL_Ioi hκ θ,
        coeFn_weightedHistoryVolterraL_Ioi hκ f] with s h1 h2 h3
      change ((weightedHistoryOneSubExpL H hκ θ + weightedHistoryVolterraL H hκ f :
        Lp H 2 _) : ℝ → H) s = _
      rw [h1, Pi.add_apply, h2, h3]
    have hη'_ae : (η' : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
        fun y ↦ Real.exp (-y) • θ + ((f : ℝ → H) y - weightedHistoryVolterraFun (f : ℝ → H) y) := by
      filter_upwards [hκ.ae_iff.mp (Lp.coeFn_sub (weightedHistoryConstL H hκ θ + f) η),
        hκ.ae_iff.mp (Lp.coeFn_add (weightedHistoryConstL H hκ θ) f),
        coeFn_weightedHistoryConstL_Ioi hκ θ, hη_ae] with y h1 h2 h3 h4
      change ((weightedHistoryConstL H hκ θ + f - η : Lp H 2 _) : ℝ → H) y = _
      rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, sub_smul, one_smul]
      abel
    filter_upwards [hη_ae, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have hcongr : ∫ y in (0 : ℝ)..s, (η' : ℝ → H) y =
        ∫ y in (0 : ℝ)..s,
          (Real.exp (-y) • θ + ((f : ℝ → H) y - weightedHistoryVolterraFun (f : ℝ → H) y)) := by
      rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hη'_ae)
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-y) • θ) volume 0 s :=
      ((Real.continuous_exp.comp continuous_neg).smul continuous_const).intervalIntegrable 0 s
    have hint2 : IntervalIntegrable
        (fun y ↦ (f : ℝ → H) y - weightedHistoryVolterraFun (f : ℝ → H) y) volume 0 s := by
      have hf_int : IntervalIntegrable (f : ℝ → H) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).2
          (integrableOn_Ioc_of_mem_weightedHistory hκ f hs0.le)
      have hV_int : IntervalIntegrable (weightedHistoryVolterraFun (f : ℝ → H)) volume 0 s :=
        ((continuousOn_weightedHistoryVolterraFun hκ f).mono
          (by rw [uIcc_of_le hs0.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      exact hf_int.sub hV_int
    have hexp_int : ∫ y in (0 : ℝ)..s, Real.exp (-y) • θ = (1 - Real.exp (-s)) • θ := by
      rw [intervalIntegral.integral_smul_const]
      have hd : ∀ x ∈ uIcc (0 : ℝ) s, HasDerivAt (fun y ↦ -Real.exp (-y)) (Real.exp (-x)) x :=
        fun x _ ↦ by simpa using (hasDerivAt_neg x).exp.fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 s)]
      simp [sub_eq_add_neg, add_comm]
    rw [hs, hcongr, intervalIntegral.integral_add hint1 hint2, hexp_int,
      volterra_integral_ident hs0.le (integrableOn_Ioc_of_mem_weightedHistory hκ f hs0.le)]
  refine ⟨⟨η', hderiv⟩, ?_, ?_⟩
  · rw [historyShiftOp_apply_of_hasHistoryShiftDeriv hκ hderiv, sub_neg_eq_add]
    dsimp [η']; abel
  · rw [historyShiftResolventElem_def, ContinuousLinearMap.map_add,
      weightedHistoryIntegralL_oneSubExp]

/-- Exact domain membership, shift equations, and weighted integral formulas for
`periodicHistoryRe` and `periodicHistoryIm` (`ω ≠ 0`):
- `-ω η_im - T η_re = const z` and `ω η_re - T η_im = 0`,
- `∫₀^∞ κ(s) η_re(s) ds = (ω⁻¹ ∫₀^∞ κ(s) sin(ω s) ds) • z` and
  `∫₀^∞ κ(s) η_im(s) ds = (ω⁻¹ ∫₀^∞ κ(s) (cos(ω s) - 1) ds) • z`. -/
theorem periodicHistory_mem_and_shift {κ : ℝ → ℝ} (hκ : IsWeightedHistoryKernel κ)
    (ω : ℝ) (hω : ω ≠ 0) (z : H) :
    ∃ (hre : periodicHistoryRe hκ ω hω z ∈ (historyShiftOp H hκ).domain)
      (him : periodicHistoryIm hκ ω hω z ∈ (historyShiftOp H hκ).domain),
      -(ω • periodicHistoryIm hκ ω hω z) -
          historyShiftOp H hκ ⟨periodicHistoryRe hκ ω hω z, hre⟩ =
        weightedHistoryConstL H hκ z ∧
      ω • periodicHistoryRe hκ ω hω z -
          historyShiftOp H hκ ⟨periodicHistoryIm hκ ω hω z, him⟩ = 0 ∧
      weightedHistoryIntegralL H hκ (periodicHistoryRe hκ ω hω z) =
        ((∫ s in Ioi 0, κ s * Real.sin (ω * s)) / ω) • z ∧
      weightedHistoryIntegralL H hκ (periodicHistoryIm hκ ω hω z) =
        ((∫ s in Ioi 0, κ s * (Real.cos (ω * s) - 1)) / ω) • z := by
  let ηre := periodicHistoryRe hκ ω hω z
  let ηim := periodicHistoryIm hκ ω hω z
  let dre := ω • ηim + weightedHistoryConstL H hκ z
  let dim := -(ω • ηre)
  have hdre : HasHistoryShiftDeriv hκ ηre dre := by
    rw [hasHistoryShiftDeriv_iff]
    have hdre_ae : (dre : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
        fun y ↦ Real.cos (ω * y) • z := by
      filter_upwards [hκ.ae_iff.mp (Lp.coeFn_add (ω • ηim) (weightedHistoryConstL H hκ z)),
        hκ.ae_iff.mp (Lp.coeFn_smul ω ηim),
        coeFn_periodicHistoryIm_Ioi hκ ω hω z,
        coeFn_weightedHistoryConstL_Ioi hκ z] with y h1 h2 h3 h4
      change ((ω • ηim + weightedHistoryConstL H hκ z : Lp H 2 _) : ℝ → H) y = _
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_smul, mul_div_cancel₀ _ hω,
        sub_smul, one_smul, sub_add_cancel]
    filter_upwards [coeFn_periodicHistoryRe_Ioi hκ ω hω z,
      ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have hcongr : ∫ y in (0 : ℝ)..s, (dre : ℝ → H) y =
        ∫ y in (0 : ℝ)..s, Real.cos (ω * y) • z := by
      rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hdre_ae)
    rw [hs, hcongr, intervalIntegral.integral_smul_const]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun y ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := fun x _ ↦ by
      have hd : HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x := by
        simpa using ((hasDerivAt_id x).const_mul ω).sin
      simpa [mul_div_cancel_right₀ _ hω] using hd.div_const ω
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.cos (ω * y)).intervalIntegrable 0 s)]
    simp
  have hdim : HasHistoryShiftDeriv hκ ηim dim := by
    rw [hasHistoryShiftDeriv_iff]
    have hdim_ae : (dim : ℝ → H) =ᵐ[volume.restrict (Ioi 0)]
        fun y ↦ (-Real.sin (ω * y)) • z := by
      filter_upwards [hκ.ae_iff.mp (Lp.coeFn_neg (ω • ηre)),
        hκ.ae_iff.mp (Lp.coeFn_smul ω ηre),
        coeFn_periodicHistoryRe_Ioi hκ ω hω z] with y h1 h2 h3
      change ((-(ω • ηre) : Lp H 2 _) : ℝ → H) y = _
      rw [h1, Pi.neg_apply, h2, Pi.smul_apply, h3, smul_smul, mul_div_cancel₀ _ hω, neg_smul]
    filter_upwards [coeFn_periodicHistoryIm_Ioi hκ ω hω z,
      ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have hcongr : ∫ y in (0 : ℝ)..s, (dim : ℝ → H) y =
        ∫ y in (0 : ℝ)..s, (-Real.sin (ω * y)) • z := by
      rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hdim_ae)
    rw [hs, hcongr, intervalIntegral.integral_smul_const]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun y ↦ (Real.cos (ω * y) - 1) / ω) (-Real.sin (ω * x)) x := fun x _ ↦ by
      have hd : HasDerivAt (fun y ↦ Real.cos (ω * y) - 1) (-Real.sin (ω * x) * ω) x := by
        simpa [neg_mul] using (((hasDerivAt_id x).const_mul ω).cos).sub_const 1
      have hd' := hd.div_const ω
      rwa [neg_mul, neg_div, mul_div_cancel_right₀ _ hω] at hd'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦ -Real.sin (ω * y)).intervalIntegrable 0 s)]
    simp
  refine ⟨⟨dre, hdre⟩, ⟨dim, hdim⟩, ?_, ?_, ?_, ?_⟩
  · rw [historyShiftOp_apply_of_hasHistoryShiftDeriv hκ hdre, sub_neg_eq_add]
    dsimp [dre]; abel
  · rw [historyShiftOp_apply_of_hasHistoryShiftDeriv hκ hdim, sub_neg_eq_add]
    dsimp [dim]; abel
  · rw [weightedHistoryIntegralL_apply]
    have hcongr : ∫ s in Ioi 0, κ s • (ηre : ℝ → H) s =
        ∫ s in Ioi 0, ((κ s * Real.sin (ω * s)) / ω) • z := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_periodicHistoryRe_Ioi hκ ω hω z] with s hs
      rw [hs, smul_smul, mul_div_assoc]
    rw [hcongr, integral_smul_const, integral_div]
  · rw [weightedHistoryIntegralL_apply]
    have hcongr : ∫ s in Ioi 0, κ s • (ηim : ℝ → H) s =
        ∫ s in Ioi 0, ((κ s * (Real.cos (ω * s) - 1)) / ω) • z := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_periodicHistoryIm_Ioi hκ ω hω z] with s hs
      rw [hs, smul_smul, mul_div_assoc]
    rw [hcongr, integral_smul_const, integral_div]

end ResolventComplete

end ResolventAndPeriodic

/-! ### Section 4: Concrete positive and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: for the exponential kernel `κ(s) = e^{-s}` on `H = ℝ`,
`η(s) = 1 - e^{-s}` belongs to `historyShiftDomain ℝ isExponentialDampingKernel_exp.kernel`. -/
theorem oneSubExp_mem_historyShiftDomain_exp :
    weightedHistoryOneSubExpL ℝ isExponentialDampingKernel_exp.kernel 1 ∈
      (historyShiftOp ℝ isExponentialDampingKernel_exp.kernel).domain := by
  let hκ := isExponentialDampingKernel_exp.kernel
  have hres := (historyShiftOp_resolvent hκ (1 : ℝ) 0).1
  simpa [historyShiftResolventElem_def] using hres

/-- Strict dissipation witness: for `κ(s) = e^{-s}` and `η(s) = 1 - e^{-s}`,
`⟪T η, η⟫_{L²_κ} = -1 / 6 < 0`. -/
theorem inner_historyShiftOp_oneSubExp_exp :
    ⟪historyShiftOp ℝ isExponentialDampingKernel_exp.kernel
      ⟨weightedHistoryOneSubExpL ℝ isExponentialDampingKernel_exp.kernel 1,
        oneSubExp_mem_historyShiftDomain_exp⟩,
      weightedHistoryOneSubExpL ℝ isExponentialDampingKernel_exp.kernel 1⟫_ℝ = -1 / 6 := by
  have h := (inner_historyShiftOp_self isExponentialDampingKernel_exp
    ⟨weightedHistoryOneSubExpL ℝ isExponentialDampingKernel_exp.kernel 1,
      oneSubExp_mem_historyShiftDomain_exp⟩).2
  rw [h]
  have hcongr : ∫ s in Ioi 0, (-Real.exp (-s)) *
      ‖(weightedHistoryOneSubExpL ℝ isExponentialDampingKernel_exp.kernel (1 : ℝ) : ℝ → ℝ) s‖ ^ 2 =
      ∫ s in Ioi 0, (-Real.exp (-s) * (1 - Real.exp (-s)) ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards
      [coeFn_weightedHistoryOneSubExpL_Ioi isExponentialDampingKernel_exp.kernel (1 : ℝ)]
      with s hs
    rw [hs, smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hcongr]
  have hd : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ -(1 - Real.exp (-t)) ^ 3 / 3)
        (-Real.exp (-s) * (1 - Real.exp (-s)) ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
      have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 s := hasDerivAt_const s (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      simpa using h0.fun_sub h2
    convert ((h1.pow 3).fun_neg).div_const 3 using 1
    ring
  have hlim : Tendsto (fun t : ℝ ↦ -(1 - Real.exp (-t)) ^ 3 / 3) atTop (𝓝 (-1 / 3)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have ht1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have ht2 : Tendsto (fun t : ℝ ↦ -(1 - Real.exp (-t)) ^ 3 / 3) atTop
        (𝓝 (-(1 - 0) ^ 3 / 3)) := ((ht1.pow 3).neg).div_const 3
    simpa using ht2
  have hcont0 : ContinuousWithinAt (fun t : ℝ ↦ -(1 - Real.exp (-t)) ^ 3 / 3) (Ici 0) 0 := by
    fun_prop
  have hnonpos : ∀ s ∈ Ioi (0 : ℝ), -Real.exp (-s) * (1 - Real.exp (-s)) ^ 2 ≤ 0 := fun s _ ↦
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos _).le) (sq_nonneg _)
  have hi := integral_Ioi_of_hasDerivAt_of_nonpos hcont0 hd hnonpos hlim
  simp only [neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, sub_zero] at hi
  rw [hi]
  ring

/-- Sharpness witness for the boundary trace `η(0) = 0`: the nonzero constant function `η(s) = 1`
belongs to `L²_κ((0, ∞); ℝ)` for `κ(s) = e^{-s}` yet does **not** belong to
`historyShiftDomain ℝ isExponentialDampingKernel_exp.kernel`. -/
theorem const_one_notMem_historyShiftDomain_exp :
    weightedHistoryConstL ℝ isExponentialDampingKernel_exp.kernel 1 ∉
      historyShiftDomain ℝ isExponentialDampingKernel_exp.kernel := by
  rw [mem_historyShiftDomain_iff_hasWeakLineDerivOn]
  rintro ⟨_, _, v, hv_cont, hv0, hae⟩
  have hc1 : (weightedHistoryConstL ℝ isExponentialDampingKernel_exp.kernel 1 : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ (1 : ℝ) :=
    coeFn_weightedHistoryConstL_Ioi isExponentialDampingKernel_exp.kernel 1
  have hae_Ioo : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioo 0 1)] v :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (hc1.symm.trans hae)
  rw [restrict_Ioo_eq_restrict_Icc] at hae_Ioo
  have heq0 := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_Ioo
    continuousOn_const (hv_cont.mono Icc_subset_Ici_self) ⟨le_rfl, zero_le_one⟩
  dsimp at heq0
  linarith [hv0]

end Witnesses

end WeightedHistory
