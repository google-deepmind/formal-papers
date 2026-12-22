module

public import PaperLib.Analysis.PDE.WaveKirchhoff.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Integral, Supremum, and Light-Cone Grönwall Inequalities

This module provides reusable integral, supremum, $p$-th-power, and light-cone Grönwall
inequalities tailored to stochastic partial differential equations and hyperbolic evolution
problems on bounded time horizons $[0, T]$.

Building on `TauCeti.le_mul_exp_of_le_add_mul_integral` (from
`TauCeti.Analysis.ODE.Gronwall.Integrable`), we derive:

1. **Continuous and bounded-measurable integral Grönwall inequalities**:
   - `PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall`: sharp exponential
     bound $f(t) \le A e^{B t}$ for continuous $f$ on $[0, T]$ satisfying
     $f(t) \le A + B \int_0^t f(s)\,ds$ with $B \ge 0$.
   - `PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall`: bounded-measurable /
     interval-integrable version assuming only `IntervalIntegrable f volume 0 T`.
   - `PaperLib.ProbabilityTheory.le_mul_exp_of_forcing_le_integral_gronwall`,
     `PaperLib.ProbabilityTheory.le_mul_exp_of_monotoneOn_forcing_integral_gronwall`, and
     `PaperLib.ProbabilityTheory.sSup_le_exp_mul_sSup_of_integral_gronwall`: non-constant forcing
     $f(t) \le g(t) + B \int_0^t f(s)\,ds$ with bounded or monotone forcing $g$, yielding both
     pointwise and supremum bounds $\sup_{t \in [0, T]} f(t) \le e^{B T} \sup_{t \in [0, T]} g(t)$.
2. **Spatial-slice and past-light-cone supremum Grönwall inequalities**:
   - `PaperLib.ProbabilityTheory.sliceSup`: slice supremum $\sup_{x \in K(t)} \varphi(t, x)$ for an
     arbitrary time-indexed family of spatial sets $K \colon \mathbb{R} \to \mathcal{P}(X)$,
     with complete `_def` / `_apply` / `le_sliceSup` / `sliceSup_le` API.
   - `PaperLib.ProbabilityTheory.sliceSup_le_exp_mul_of_integral_gronwall` and
     `PaperLib.ProbabilityTheory.sSup_sliceSup_le_exp_mul_of_integral_gronwall`: abstract light-cone
     supremum Grönwall inequalities for any family $K \colon \mathbb{R} \to \mathcal{P}(X)$.
   - `PaperLib.ProbabilityTheory.pastLightCone_sliceSup_le_exp_mul_of_integral_gronwall` and
     `PaperLib.ProbabilityTheory.pastLightCone_sSup_le_exp_mul_of_integral_gronwall`:
     specializations to the past light cone $K_a^D(t) = \mathrm{pastLightCone}\,D\,a\,T\,t$ from
     `PaperLib.Analysis.PDE.WaveKirchhoff.Kernel`.
3. **$p$-th-power Grönwall corollaries** ($p \ge 1$):
   - `PaperLib.ProbabilityTheory.le_rpow_gronwall_of_rpow_le`,
     `PaperLib.ProbabilityTheory.le_rpow_gronwall_of_forcing_rpow_le`, and
     `PaperLib.ProbabilityTheory.pastLightCone_rpow_gronwall`: if
     $F(t)^p \le C (A^p + \int_0^t F(s)^p\,ds)$ (or with bounded forcing $g(t)^p$), then
     $F(t) \le C^{1/p} e^{C T / p} A$ (and similarly for light-cone suprema), directly covering
     the $L^p$ and Malliavin-derivative $L^p(\Omega; \mathcal{H}_T)$ Grönwall loops in
     hyperbolic SPDE regularity proofs.
4. **Sharpness and necessity witnesses**:
   - `PaperLib.ProbabilityTheory.exp_eq_one_add_mul_integral_exp`: exact attainment of equality in
     the integral Grönwall inequality by $f(t) = A e^{B t}$ for all $A, B \in \mathbb{R}$.
   - `PaperLib.ProbabilityTheory.exists_counterexample_integral_gronwall_neg_rate`: sharpness
     witness showing the hypothesis $B \ge 0$ cannot be dropped.

## Main declarations

* `PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall`
* `PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall`
* `PaperLib.ProbabilityTheory.le_mul_exp_of_forcing_le_integral_gronwall`
* `PaperLib.ProbabilityTheory.le_mul_exp_of_monotoneOn_forcing_integral_gronwall`
* `PaperLib.ProbabilityTheory.sSup_le_exp_mul_sSup_of_integral_gronwall`
* `PaperLib.ProbabilityTheory.sliceSup`,
  `PaperLib.ProbabilityTheory.sliceSup_le_exp_mul_of_integral_gronwall`,
  `PaperLib.ProbabilityTheory.sSup_sliceSup_le_exp_mul_of_integral_gronwall`
* `PaperLib.ProbabilityTheory.pastLightCone_sliceSup_le_exp_mul_of_integral_gronwall`,
  `PaperLib.ProbabilityTheory.pastLightCone_sSup_le_exp_mul_of_integral_gronwall`
* `PaperLib.ProbabilityTheory.le_rpow_gronwall_of_rpow_le`,
  `PaperLib.ProbabilityTheory.le_rpow_gronwall_of_forcing_rpow_le`,
  `PaperLib.ProbabilityTheory.pastLightCone_rpow_gronwall`
* `PaperLib.ProbabilityTheory.exp_eq_one_add_mul_integral_exp`,
  `PaperLib.ProbabilityTheory.exists_counterexample_integral_gronwall_neg_rate`

## References

* T. H. Gronwall, *Note on the Derivatives with Respect to a Parameter of the Solutions of a System
  of Differential Equations*, Ann. of Math. 20 (1919), 292–296, DOI `10.2307/1967124`.
* R. Bellman, *The stability of solutions of linear differential equations*, Duke Math. J. 10
  (1943), 643–647, DOI `10.1215/s0012-7094-43-01059-2`.
* B. G. Pachpatte, *Inequalities for Differential and Integral Equations*, Elsevier, 1998,
  DOI `10.1016/s0076-5392(98)x8001-x`.
* R. C. Dalang and M. Sanz-Solé, *Hölder-Sobolev regularity of the solution to the stochastic wave
  equation in dimension three*, Mem. Amer. Math. Soc. 199 (2009), DOI `10.1090/memo/0931`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics, Vol. 19,
  American Mathematical Society, 2010, DOI `10.1090/gsm/019`.
* R. Dalang, D. Khoshnevisan, C. Mueller, D. Nualart, and Y. Xiao, *A Minicourse on Stochastic
  Partial Differential Equations*, Springer, 2008, DOI `10.1007/978-3-540-85994-9`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real

namespace PaperLib.ProbabilityTheory

/-! ### 1. Continuous and Interval-Integrable Integral Grönwall Inequalities -/

/-- **Continuous integral Grönwall inequality on `[0, T]`**: if `f` is continuous on `[0, T]`,
`0 ≤ B`, and `f t ≤ A + B * ∫ s in 0..t, f s` for all `t ∈ [0, T]`, then
`f t ≤ A * Real.exp (B * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_of_continuousOn_integral_gronwall {f : ℝ → ℝ} {T A B : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hB : 0 ≤ B)
    (hgron : ∀ t ∈ Icc 0 T, f t ≤ A + B * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ A * Real.exp (B * t) := by
  intro t ht
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
    hf.integrableOn_Icc hB (ae_restrict_of_forall_mem measurableSet_Icc hgron) ht (hgron t ht)

/-- **Interval-integrable integral Grönwall inequality on `[0, T]`**: if `f` is interval integrable
on `[0, T]` with `0 ≤ T`, `0 ≤ B`, and `f t ≤ A + B * ∫ s in 0..t, f s` for every `t ∈ [0, T]`,
then `f t ≤ A * Real.exp (B * t)` for every `t ∈ [0, T]`. -/
theorem le_mul_exp_of_integrable_integral_gronwall {f : ℝ → ℝ} {T A B : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hB : 0 ≤ B)
    (hgron : ∀ t ∈ Icc 0 T, f t ≤ A + B * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ A * Real.exp (B * t) := by
  intro t ht
  have hIcc : IntegrableOn f (Icc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mp hf
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
    hIcc hB (ae_restrict_of_forall_mem measurableSet_Icc hgron) ht (hgron t ht)

/-- **Non-constant bounded forcing integral Grönwall inequality**: if `f` is interval integrable
on `[0, T]`, `0 ≤ B`, `g s ≤ M` on `[0, T]`, and `f t ≤ g t + B * ∫ s in 0..t, f s` for all
`t ∈ [0, T]`, then `f t ≤ M * Real.exp (B * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_of_forcing_le_integral_gronwall {f g : ℝ → ℝ} {T M B : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hB : 0 ≤ B)
    (hg : ∀ t ∈ Icc 0 T, g t ≤ M)
    (hgron : ∀ t ∈ Icc 0 T, f t ≤ g t + B * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ M * Real.exp (B * t) :=
  le_mul_exp_of_integrable_integral_gronwall hf hB fun t ht ↦
    (hgron t ht).trans (add_le_add_left (hg t ht) _)

/-- **Monotone-forcing integral Grönwall inequality**: if `f` is interval integrable on `[0, T]`,
`0 ≤ B`, `g` is monotone nondecreasing on `[0, T]`, and `f t ≤ g t + B * ∫ s in 0..t, f s` for all
`t ∈ [0, T]`, then `f t ≤ g t * Real.exp (B * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_of_monotoneOn_forcing_integral_gronwall {f g : ℝ → ℝ} {T B : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hB : 0 ≤ B)
    (hg : MonotoneOn g (Icc 0 T))
    (hgron : ∀ t ∈ Icc 0 T, f t ≤ g t + B * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ g t * Real.exp (B * t) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  exact le_mul_exp_of_forcing_le_integral_gronwall (hf.mono_set hsub) hB
    (fun s hs ↦ hg ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
    (fun s hs ↦ hgron s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩

/-- **Supremum integral Grönwall inequality**: if `f` is interval integrable on `[0, T]` (`0 ≤ T`),
`0 ≤ B`, `g` is bounded above on `[0, T]` with `0 ≤ sSup (g '' Icc 0 T)` (for instance when `g`
takes a nonnegative value on `[0, T]`), and `f t ≤ g t + B * ∫ s in 0..t, f s` for all
`t ∈ [0, T]`, then
`sSup (f '' Icc 0 T) ≤ Real.exp (B * T) * sSup (g '' Icc 0 T)`. -/
theorem sSup_le_exp_mul_sSup_of_integral_gronwall {f g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) (hB : 0 ≤ B)
    (hg_bdd : BddAbove (g '' Icc 0 T)) (hg_nn : 0 ≤ sSup (g '' Icc 0 T))
    (hgron : ∀ t ∈ Icc 0 T, f t ≤ g t + B * ∫ s in (0 : ℝ)..t, f s) :
    sSup (f '' Icc 0 T) ≤ Real.exp (B * T) * sSup (g '' Icc 0 T) := by
  have hne : (f '' Icc 0 T).Nonempty := ⟨f 0, 0, ⟨le_rfl, hT⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  have hpt : f t ≤ sSup (g '' Icc 0 T) * Real.exp (B * t) :=
    le_mul_exp_of_forcing_le_integral_gronwall hf hB
      (fun s hs ↦ le_csSup hg_bdd ⟨s, hs, rfl⟩) hgron t ht
  have hexp : Real.exp (B * t) ≤ Real.exp (B * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hB)
  calc
    f t ≤ sSup (g '' Icc 0 T) * Real.exp (B * t) := hpt
    _ ≤ sSup (g '' Icc 0 T) * Real.exp (B * T) :=
      mul_le_mul_of_nonneg_left hexp hg_nn
    _ = Real.exp (B * T) * sSup (g '' Icc 0 T) := mul_comm _ _

/-! ### 2. Spatial-Slice and Past-Light-Cone Supremum Grönwall Inequalities -/

/-- Spatial slice supremum `sup_{x ∈ K t} φ t x` at time `t` for an arbitrary family of spatial
sets `K : ℝ → Set X` and space-time function `φ : ℝ → X → ℝ`. -/
def sliceSup {X : Type*} (K : ℝ → Set X) (φ : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  sSup (φ t '' K t)

/-- Definitional formula for `PaperLib.ProbabilityTheory.sliceSup`. -/
theorem sliceSup_def {X : Type*} (K : ℝ → Set X) (φ : ℝ → X → ℝ) (t : ℝ) :
    sliceSup K φ t = sSup (φ t '' K t) := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.sliceSup`. -/
@[grind =]
theorem sliceSup_apply {X : Type*} (K : ℝ → Set X) (φ : ℝ → X → ℝ) (t : ℝ) :
    sliceSup K φ t = sSup (φ t '' K t) := by rfl

/-- On an empty slice `K t = ∅`, `sliceSup K φ t = 0`. -/
@[simp, grind =]
theorem sliceSup_empty {X : Type*} (φ : ℝ → X → ℝ) (t : ℝ) :
    sliceSup (fun _ : ℝ ↦ (∅ : Set X)) φ t = 0 := by
  simp [sliceSup_def]

/-- Pointwise evaluation at `x ∈ K t` is bounded above by `sliceSup K φ t` whenever `φ t '' K t`
is bounded above. -/
theorem le_sliceSup {X : Type*} {K : ℝ → Set X} {φ : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hbdd : BddAbove (φ t '' K t)) (hx : x ∈ K t) :
    φ t x ≤ sliceSup K φ t :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound for `sliceSup K φ t` from a uniform bound on a nonempty slice `K t`. -/
theorem sliceSup_le {X : Type*} {K : ℝ → Set X} {φ : ℝ → X → ℝ} {t M : ℝ}
    (hne : (K t).Nonempty) (hM : ∀ x ∈ K t, φ t x ≤ M) :
    sliceSup K φ t ≤ M := by
  refine csSup_le (hne.image (φ t)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- Nonnegativity of `sliceSup K φ t` when `φ t` is nonnegative on a nonempty bounded-above slice
`K t`. -/
theorem sliceSup_nonneg {X : Type*} {K : ℝ → Set X} {φ : ℝ → X → ℝ} {t : ℝ}
    (hne : (K t).Nonempty) (hbdd : BddAbove (φ t '' K t)) (hnn : ∀ x ∈ K t, 0 ≤ φ t x) :
    0 ≤ sliceSup K φ t := by
  obtain ⟨x, hx⟩ := hne
  exact (hnn x hx).trans (le_sliceSup hbdd hx)

/-- **Abstract slice-supremum Grönwall inequality (pointwise in time)**: for an arbitrary family
of spatial sets `K : ℝ → Set X` and space-time function `φ : ℝ → X → ℝ`, if `sliceSup K φ` is
interval integrable on `[0, T]`, `0 ≤ B`, each `K t` is nonempty on `[0, T]`, `A` is bounded above
by `M` on `[0, T]`, and
`∀ t ∈ [0, T], ∀ x ∈ K t, φ t x ≤ A t + B * ∫ s in 0..t, sliceSup K φ s`,
then `sliceSup K φ t ≤ M * Real.exp (B * t)` for all `t ∈ [0, T]`. -/
theorem sliceSup_le_exp_mul_of_integral_gronwall {X : Type*} {K : ℝ → Set X}
    {φ : ℝ → X → ℝ} {A : ℝ → ℝ} {T M B : ℝ}
    (hK : ∀ t ∈ Icc 0 T, (K t).Nonempty)
    (hint : IntervalIntegrable (sliceSup K φ) volume 0 T) (hB : 0 ≤ B)
    (hA : ∀ t ∈ Icc 0 T, A t ≤ M)
    (hgron : ∀ t ∈ Icc 0 T, ∀ x ∈ K t,
      φ t x ≤ A t + B * ∫ s in (0 : ℝ)..t, sliceSup K φ s) :
    ∀ t ∈ Icc 0 T, sliceSup K φ t ≤ M * Real.exp (B * t) := by
  refine le_mul_exp_of_forcing_le_integral_gronwall hint hB hA fun t ht ↦ ?_
  exact sliceSup_le (hK t ht) fun x hx ↦ hgron t ht x hx

/-- **Abstract slice-supremum Grönwall inequality (uniform over `[0, T]`)**: under the hypotheses
of `sliceSup_le_exp_mul_of_integral_gronwall` with `0 ≤ T`, `BddAbove (A '' Icc 0 T)`, and
`0 ≤ sSup (A '' Icc 0 T)`,
`sSup (sliceSup K φ '' Icc 0 T) ≤ Real.exp (B * T) * sSup (A '' Icc 0 T)`. -/
theorem sSup_sliceSup_le_exp_mul_of_integral_gronwall {X : Type*} {K : ℝ → Set X}
    {φ : ℝ → X → ℝ} {A : ℝ → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (hK : ∀ t ∈ Icc 0 T, (K t).Nonempty)
    (hint : IntervalIntegrable (sliceSup K φ) volume 0 T) (hB : 0 ≤ B)
    (hA_bdd : BddAbove (A '' Icc 0 T)) (hA_nn : 0 ≤ sSup (A '' Icc 0 T))
    (hgron : ∀ t ∈ Icc 0 T, ∀ x ∈ K t,
      φ t x ≤ A t + B * ∫ s in (0 : ℝ)..t, sliceSup K φ s) :
    sSup (sliceSup K φ '' Icc 0 T) ≤ Real.exp (B * T) * sSup (A '' Icc 0 T) :=
  sSup_le_exp_mul_sSup_of_integral_gronwall hT hint hB hA_bdd hA_nn fun t ht ↦
    sliceSup_le (hK t ht) fun x hx ↦ hgron t ht x hx

/-- **Past-light-cone Grönwall inequality (pointwise in time)**: specialization of
`sliceSup_le_exp_mul_of_integral_gronwall` to the past light cone
`K(t) = PaperLib.Metric.pastLightCone D a T t` in any pseudometric space `X` with nonempty base
set `D`, nonnegative speed `0 ≤ a`, and horizon `T`. -/
theorem pastLightCone_sliceSup_le_exp_mul_of_integral_gronwall {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : D.Nonempty) {a T M B : ℝ} (ha : 0 ≤ a)
    {φ : ℝ → X → ℝ} {A : ℝ → ℝ}
    (hint : IntervalIntegrable (sliceSup (PaperLib.Metric.pastLightCone D a T) φ) volume 0 T)
    (hB : 0 ≤ B) (hA : ∀ t ∈ Icc 0 T, A t ≤ M)
    (hgron : ∀ t ∈ Icc 0 T, ∀ x ∈ PaperLib.Metric.pastLightCone D a T t,
      φ t x ≤ A t + B * ∫ s in (0 : ℝ)..t, sliceSup (PaperLib.Metric.pastLightCone D a T) φ s) :
    ∀ t ∈ Icc 0 T, sliceSup (PaperLib.Metric.pastLightCone D a T) φ t ≤ M * Real.exp (B * t) :=
  sliceSup_le_exp_mul_of_integral_gronwall
    (fun _ ht ↦ hD.mono (PaperLib.Metric.subset_pastLightCone D ha ht.2)) hint hB hA hgron

/-- **Past-light-cone Grönwall inequality (uniform over `[0, T]`)**: for nonempty `D`, `0 ≤ a`,
`0 ≤ T`, `0 ≤ B`, and bounded-above forcing `A` with `0 ≤ sSup (A '' Icc 0 T)`,
`sSup (sliceSup (pastLightCone D a T) φ '' Icc 0 T) ≤ Real.exp (B * T) * sSup (A '' Icc 0 T)`. -/
theorem pastLightCone_sSup_le_exp_mul_of_integral_gronwall {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : D.Nonempty) {a T B : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {φ : ℝ → X → ℝ} {A : ℝ → ℝ}
    (hint : IntervalIntegrable (sliceSup (PaperLib.Metric.pastLightCone D a T) φ) volume 0 T)
    (hB : 0 ≤ B) (hA_bdd : BddAbove (A '' Icc 0 T)) (hA_nn : 0 ≤ sSup (A '' Icc 0 T))
    (hgron : ∀ t ∈ Icc 0 T, ∀ x ∈ PaperLib.Metric.pastLightCone D a T t,
      φ t x ≤ A t + B * ∫ s in (0 : ℝ)..t, sliceSup (PaperLib.Metric.pastLightCone D a T) φ s) :
    sSup (sliceSup (PaperLib.Metric.pastLightCone D a T) φ '' Icc 0 T) ≤
      Real.exp (B * T) * sSup (A '' Icc 0 T) :=
  sSup_sliceSup_le_exp_mul_of_integral_gronwall hT
    (fun _ ht ↦ hD.mono (PaperLib.Metric.subset_pastLightCone D ha ht.2))
    hint hB hA_bdd hA_nn hgron

/-! ### 3. $p$-th-Power Grönwall Corollaries -/

/-- **$p$-th-power integral Grönwall inequality (`p ≥ 1`)**: if `F : ℝ → ℝ` is nonnegative on
`[0, T]` with `t ↦ F t ^ p` interval integrable on `[0, T]`, `0 ≤ C`, `0 ≤ A`, and
`F t ^ p ≤ C * (A ^ p + ∫ s in 0..t, F s ^ p)` for all `t ∈ [0, T]`, then
`F t ≤ C ^ p⁻¹ * Real.exp (C * t / p) * A` for all `t ∈ [0, T]`. -/
theorem le_rpow_gronwall_of_rpow_le {F : ℝ → ℝ} {T C A p : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hF_nn : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hF_int : IntervalIntegrable (fun s ↦ F s ^ p) volume 0 T)
    (hgron : ∀ t ∈ Icc 0 T, F t ^ p ≤ C * (A ^ p + ∫ s in (0 : ℝ)..t, F s ^ p)) :
    ∀ t ∈ Icc 0 T, F t ≤ C ^ p⁻¹ * Real.exp (C * t / p) * A := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  intro t ht
  have hpow : F t ^ p ≤ (C * A ^ p) * Real.exp (C * t) :=
    le_mul_exp_of_integrable_integral_gronwall hF_int hC
      (fun r hr ↦ by simpa only [mul_add] using hgron r hr) t ht
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hF_nn t ht) p) hpow hinv_nn
  rw [← Real.rpow_mul (hF_nn t ht), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hroot
  have hAp_nn : 0 ≤ A ^ p := Real.rpow_nonneg hA p
  have hCA_nn : 0 ≤ C * A ^ p := mul_nonneg hC hAp_nn
  have hrhs : ((C * A ^ p) * Real.exp (C * t)) ^ p⁻¹ =
      C ^ p⁻¹ * Real.exp (C * t / p) * A := by
    rw [Real.mul_rpow hCA_nn (Real.exp_pos _).le, Real.mul_rpow hC hAp_nn,
      ← Real.rpow_mul hA, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
      ← Real.exp_mul, div_eq_mul_inv]
    ring
  linarith [hroot, hrhs]

/-- **$p$-th-power integral Grönwall inequality with time-varying forcing (`p ≥ 1`)**: if
`F, g : ℝ → ℝ` are nonnegative on `[0, T]` with `g t ≤ M` on `[0, T]` (`0 ≤ M`),
`t ↦ F t ^ p` interval integrable on `[0, T]`, `0 ≤ C`, and
`F t ^ p ≤ C * (g t ^ p + ∫ s in 0..t, F s ^ p)` for all `t ∈ [0, T]`, then
`F t ≤ C ^ p⁻¹ * Real.exp (C * t / p) * M` for all `t ∈ [0, T]`. -/
theorem le_rpow_gronwall_of_forcing_rpow_le {F g : ℝ → ℝ} {T C M p : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hF_nn : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hg_nn : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hg_le : ∀ t ∈ Icc 0 T, g t ≤ M)
    (hF_int : IntervalIntegrable (fun s ↦ F s ^ p) volume 0 T)
    (hgron : ∀ t ∈ Icc 0 T, F t ^ p ≤ C * (g t ^ p + ∫ s in (0 : ℝ)..t, F s ^ p)) :
    ∀ t ∈ Icc 0 T, F t ≤ C ^ p⁻¹ * Real.exp (C * t / p) * M := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine le_rpow_gronwall_of_rpow_le hp hC hM hF_nn hF_int fun t ht ↦ ?_
  exact (hgron t ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (Real.rpow_le_rpow (hg_nn t ht) (hg_le t ht) hp_pos.le) _) hC)

/-- **Past-light-cone $p$-th-power Grönwall inequality (`p ≥ 1`)**: if `φ : ℝ → X → ℝ` is
nonnegative on `K_a^D(t)` (`0 ≤ a`, `D` nonempty, `0 ≤ T`),
`F t = sliceSup (pastLightCone D a T) φ t` has `t ↦ F t ^ p` interval integrable on `[0, T]`,
`0 ≤ C`, `0 ≤ M`, and `φ t x ^ p ≤ C * (M ^ p + ∫ s in 0..t, F s ^ p)` for all `t ∈ [0, T]` and
`x ∈ pastLightCone D a T t`, then for every `t ∈ [0, T]` and `x ∈ pastLightCone D a T t`,
`φ t x ≤ C ^ p⁻¹ * Real.exp (C * T / p) * M` and
`sliceSup (pastLightCone D a T) φ t ≤ C ^ p⁻¹ * Real.exp (C * T / p) * M`. -/
theorem pastLightCone_rpow_gronwall {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : D.Nonempty) {a T C M p : ℝ} (ha : 0 ≤ a)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {φ : ℝ → X → ℝ}
    (hφ_nn : ∀ t ∈ Icc 0 T, ∀ x ∈ PaperLib.Metric.pastLightCone D a T t, 0 ≤ φ t x)
    (hF_int : IntervalIntegrable
      (fun s ↦ sliceSup (PaperLib.Metric.pastLightCone D a T) φ s ^ p) volume 0 T)
    (hgron : ∀ t ∈ Icc 0 T, ∀ x ∈ PaperLib.Metric.pastLightCone D a T t,
      φ t x ^ p ≤ C * (M ^ p +
        ∫ s in (0 : ℝ)..t, sliceSup (PaperLib.Metric.pastLightCone D a T) φ s ^ p)) :
    ∀ t ∈ Icc 0 T,
      sliceSup (PaperLib.Metric.pastLightCone D a T) φ t ≤ C ^ p⁻¹ * Real.exp (C * T / p) * M ∧
      ∀ x ∈ PaperLib.Metric.pastLightCone D a T t,
        φ t x ≤ C ^ p⁻¹ * Real.exp (C * T / p) * M := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  let F : ℝ → ℝ := sliceSup (PaperLib.Metric.pastLightCone D a T) φ
  have hK_ne : ∀ t ∈ Icc 0 T, (PaperLib.Metric.pastLightCone D a T t).Nonempty := fun _ ht ↦
    hD.mono (PaperLib.Metric.subset_pastLightCone D ha ht.2)
  have hbdd : ∀ t ∈ Icc 0 T, BddAbove (φ t '' PaperLib.Metric.pastLightCone D a T t) := by
    intro t ht
    refine ⟨(C * (M ^ p + ∫ s in (0 : ℝ)..t, F s ^ p)) ^ p⁻¹, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg (hφ_nn t ht y hy) p)
      (hgron t ht y hy) hinv_nn
    rwa [← Real.rpow_mul (hφ_nn t ht y hy), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hle
  have hF_nn : ∀ t ∈ Icc 0 T, 0 ≤ F t := fun t ht ↦
    sliceSup_nonneg (hK_ne t ht) (hbdd t ht) (hφ_nn t ht)
  have hF_rpow_le : ∀ t ∈ Icc 0 T,
      F t ^ p ≤ C * (M ^ p + ∫ s in (0 : ℝ)..t, F s ^ p) := by
    intro t ht
    set R := C * (M ^ p + ∫ s in (0 : ℝ)..t, F s ^ p)
    have hR_nn : 0 ≤ R := by
      have hMp : 0 ≤ M ^ p := Real.rpow_nonneg hM p
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, F s ^ p :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          Real.rpow_nonneg (hF_nn s ⟨hs.1, hs.2.trans ht.2⟩) p
      exact mul_nonneg hC (add_nonneg hMp hint_nn)
    have hF_le : F t ≤ R ^ p⁻¹ := by
      refine sliceSup_le (hK_ne t ht) fun x hx ↦ ?_
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg (hφ_nn t ht x hx) p)
        (hgron t ht x hx) hinv_nn
      rwa [← Real.rpow_mul (hφ_nn t ht x hx), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hle
    have hpow := Real.rpow_le_rpow (hF_nn t ht) hF_le hp_pos.le
    rwa [← Real.rpow_mul hR_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hpow
  intro t ht
  have hFt : F t ≤ C ^ p⁻¹ * Real.exp (C * T / p) * M := by
    have h1 := le_rpow_gronwall_of_rpow_le hp hC hM hF_nn hF_int hF_rpow_le t ht
    have hexp : Real.exp (C * t / p) ≤ Real.exp (C * T / p) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hC) hp_pos.le)
    calc
      F t ≤ C ^ p⁻¹ * Real.exp (C * t / p) * M := h1
      _ ≤ C ^ p⁻¹ * Real.exp (C * T / p) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hC p⁻¹)
  exact ⟨hFt, fun x hx ↦ (le_sliceSup (hbdd t ht) hx).trans hFt⟩

/-! ### 4. Sharpness and Necessity Witnesses -/

/-- **Positive sharpness witness**: for every `A, B, t : ℝ`, the exponential function
`s ↦ A * Real.exp (B * s)` satisfies the exact integral identity
`A * Real.exp (B * t) = A + B * ∫ s in 0..t, A * Real.exp (B * s)`, attaining equality in
`le_mul_exp_of_continuousOn_integral_gronwall` and `le_mul_exp_of_integrable_integral_gronwall`. -/
theorem exp_eq_one_add_mul_integral_exp (A B t : ℝ) :
    A * Real.exp (B * t) = A + B * ∫ s in (0 : ℝ)..t, A * Real.exp (B * s) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ A * Real.exp (B * r)) (B * (A * Real.exp (B * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ B * r) B s := by simpa using (hasDerivAt_id s).const_mul B
    convert (h1.exp).const_mul A using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ B * (A * Real.exp (B * s))) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦ B * (A * Real.exp (B * s))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [mul_zero, Real.exp_zero, mul_one] at hftc
  linarith

/-- **Negative sharpness witness (necessity of `0 ≤ B`)**: when `B = -1 < 0`, `A = 1`, and `T = 1`,
the affine continuous function `f t = 3 * t - 2` satisfies `f t ≤ 1 + (-1) * ∫ s in 0..t, f s`
for every `t ∈ [0, 1]`, yet violates `f 1 ≤ 1 * Real.exp ((-1) * 1)` because `f 1 = 1 > e⁻¹`. -/
theorem exists_counterexample_integral_gronwall_neg_rate :
    ∃ (f : ℝ → ℝ), Continuous f ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 1 + (-1 : ℝ) * ∫ s in (0 : ℝ)..t, f s) ∧
      ¬ (f 1 ≤ 1 * Real.exp ((-1 : ℝ) * 1)) := by
  refine ⟨fun t ↦ 3 * t - 2, by fun_prop, fun t ht ↦ ?_, ?_⟩
  · have hint : ∫ s in (0 : ℝ)..t, (3 * s - 2) = (3 / 2 : ℝ) * t ^ 2 - 2 * t := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ 2 - 2 * r) (3 * s - 2) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ 2) (3 * s) s := by
          convert (hasDerivAt_pow 2 s).const_mul (3 / 2 : ℝ) using 1
          ring
        have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        exact h1.sub h2
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun s : ℝ ↦ 3 * s - 2).intervalIntegrable 0 t)
      simpa using hsub
    rw [hint]
    have ht_sq : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    nlinarith [ht.1, ht.2, ht_sq]
  · simp only [mul_one, one_mul, not_le]
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end PaperLib.ProbabilityTheory
