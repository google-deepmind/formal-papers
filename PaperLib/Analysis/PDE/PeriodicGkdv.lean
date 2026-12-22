module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Periodic Generalized Korteweg–de Vries Equation and Unconditional Well-Posedness

Canonical definitions for the periodic $k$-generalized Korteweg–de Vries ($k$-gKdV) Cauchy problem
$$\partial_t u + \partial_x^3 u + \sigma \partial_x (u^k) = 0$$
on the unit circle $\mathbb{T} = \mathrm{AddCircle}\ 1$, including the $L^k$ Sobolev threshold
$s_{\mathrm{L}}(k) = \frac{1}{2} - \frac{1}{k}$, real-valued periodic Sobolev elements built on
`TauCeti.CircleSobolev`, smooth compactly supported test functions on $[0, T) \times \mathbb{T}$,
classical distributional weak solutions, and the canonical open unconditional local well-posedness
conjecture of Gismondi, Ma, Pathak, and Radu (2026) for $k \ge 3$ and
$s \ge \frac{1}{2} - \frac{1}{k}$.

## Main declarations

* `PeriodicGKdV.gkdvSobolevThreshold`: the $L^k$ Sobolev threshold `1 / 2 - 1 / (k : ℝ)`.
* `PeriodicGKdV.RealCircleSobolev`: subtype of `TauCeti.CircleSobolev s ℂ` with Hermitian-symmetric
  Fourier coefficients.
* `PeriodicGKdV.SmoothPeriodicTimeTestFun`: smooth `1`-periodic spacetime test functions vanishing
  identically near `t = T`.
* `PeriodicGKdV.IsClassicalGKdVWeakSol`: classical distributional weak solution of periodic
  $k$-gKdV in $C([0, T]; L^k(\mathbb{T}))$.
* `PeriodicGKdV.IsClassicalGKdVWeakSolInHs`: classical weak solution predicate for curves in
  $C([0, T]; H^s(\mathbb{T}))$ ($s \ge 0$) admitting a continuous $L^k(\mathbb{T})$-representative.
* `PeriodicGKdV.IsGKdVLocalWellPosedIn`, `PeriodicGKdV.GKdVUnconditionalLWPConjecture`:
  unconditional local well-posedness predicate and canonical open conjecture for $k \ge 3$.
* `PeriodicGKdV.isClassicalGKdVWeakSol_const`: verification that constant profiles are classical
  weak solutions for all $k \ge 1$, $\sigma \in \mathbb{R}$, and $T > 0$.

## References

* Nicholas Gismondi, Kunyi, Ma, Mandon Pathak, Alexandru F. Radu, *Non-unique solutions to the
  periodic gKdV equation*, arXiv:2606.06916 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti
open scoped ContDiff ENNReal

namespace PeriodicGKdV

/-! ### 1. Sobolev Embedding Threshold for Periodic $k$-gKdV -/

section Threshold

/-- The $L^k$ Sobolev embedding threshold $s_{\mathrm{L}}(k) = \frac{1}{2} - \frac{1}{k}$ in
one spatial dimension. -/
def gkdvSobolevThreshold (k : ℕ) : ℝ :=
  1 / 2 - 1 / (k : ℝ)

/-- Definitional unfolding of `PeriodicGKdV.gkdvSobolevThreshold`. -/
theorem gkdvSobolevThreshold_def (k : ℕ) :
    gkdvSobolevThreshold k = 1 / 2 - 1 / (k : ℝ) := by
  rfl

/-- At `k = 2`, the $L^2$ Sobolev threshold is `0`. -/
@[simp, grind =]
theorem gkdvSobolevThreshold_two : gkdvSobolevThreshold 2 = 0 := by
  simp [gkdvSobolevThreshold_def]

/-- At `k = 3`, the $L^3$ Sobolev threshold is `1 / 6`. -/
@[simp, grind =]
theorem gkdvSobolevThreshold_three : gkdvSobolevThreshold 3 = 1 / 6 := by
  simp [gkdvSobolevThreshold_def]
  norm_num

/-- For `k ≥ 2`, the Sobolev threshold is nonnegative. -/
theorem gkdvSobolevThreshold_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ gkdvSobolevThreshold k := by
  rw [gkdvSobolevThreshold_def]
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_real
  linarith

/-- For every `k ≥ 1`, the Sobolev threshold is strictly less than `1 / 2`. -/
theorem gkdvSobolevThreshold_lt_half {k : ℕ} (hk : 1 ≤ k) :
    gkdvSobolevThreshold k < 1 / 2 := by
  rw [gkdvSobolevThreshold_def]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  linarith [one_div_pos.mpr hk_pos]

/-- For `k ≥ 3`, the Sobolev threshold is at least `1 / 6`. -/
theorem one_sixth_le_gkdvSobolevThreshold {k : ℕ} (hk : 3 ≤ k) :
    1 / 6 ≤ gkdvSobolevThreshold k := by
  rw [gkdvSobolevThreshold_def]
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_real
  linarith

/-- On `1 ≤ k`, `gkdvSobolevThreshold` is strictly increasing. -/
theorem gkdvSobolevThreshold_strictMono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (h : k₁ < k₂) :
    gkdvSobolevThreshold k₁ < gkdvSobolevThreshold k₂ := by
  rw [gkdvSobolevThreshold_def, gkdvSobolevThreshold_def]
  have hk₁' : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have hlt : (k₁ : ℝ) < k₂ := by exact_mod_cast h
  have : 1 / (k₂ : ℝ) < 1 / (k₁ : ℝ) := one_div_lt_one_div_of_lt hk₁' hlt
  linarith

end Threshold

/-! ### 2. Real-Valued Circle Sobolev Spaces and Smooth Test Functions -/

section Spaces

/-- Real-valued elements of `TauCeti.CircleSobolev s ℂ`, characterized by Hermitian symmetry
of Fourier coefficients $\hat{u}(-\xi) = \overline{\hat{u}(\xi)}$. -/
@[ext]
structure RealCircleSobolev (s : ℝ) where
  /-- The underlying complex circle Sobolev element on `AddCircle 1`. -/
  toCircleSobolev : CircleSobolev s ℂ
  /-- Hermitian symmetry ensuring real-valuedness on the circle. -/
  hermitian : ∀ n : ℤ, toCircleSobolev.coeff (-n) = starRingEnd ℂ (toCircleSobolev.coeff n)

namespace RealCircleSobolev

/-- Coercion of `RealCircleSobolev s` to `CircleSobolev s ℂ`. -/
instance instCoeOut (s : ℝ) : CoeOut (RealCircleSobolev s) (CircleSobolev s ℂ) :=
  ⟨RealCircleSobolev.toCircleSobolev⟩

/-- Norm inherited from `CircleSobolev s ℂ`. -/
instance instNorm (s : ℝ) : Norm (RealCircleSobolev s) where
  norm u := ‖u.toCircleSobolev‖

/-- Distance inherited from `CircleSobolev s ℂ`. -/
instance instDist (s : ℝ) : Dist (RealCircleSobolev s) where
  dist u v := dist u.toCircleSobolev v.toCircleSobolev

/-- Metric space structure on `RealCircleSobolev s` induced by `toCircleSobolev`. -/
instance instMetricSpace (s : ℝ) : MetricSpace (RealCircleSobolev s) :=
  MetricSpace.induced RealCircleSobolev.toCircleSobolev
    (fun _ _ h ↦ RealCircleSobolev.ext h) inferInstance

@[simp]
theorem norm_def {s : ℝ} (u : RealCircleSobolev s) : ‖u‖ = ‖u.toCircleSobolev‖ := by rfl

@[simp]
theorem dist_def {s : ℝ} (u v : RealCircleSobolev s) :
    dist u v = dist u.toCircleSobolev v.toCircleSobolev := by rfl

/-- Constant real function `c` as an element of `RealCircleSobolev s` for any `s : ℝ`. -/
def const (s : ℝ) (c : ℝ) : RealCircleSobolev s where
  toCircleSobolev := CircleSobolev.single 0 (c : ℂ)
  hermitian n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, neg_ne_zero.mpr hn]

@[simp]
theorem const_toCircleSobolev (s : ℝ) (c : ℝ) :
    (const s c).toCircleSobolev = CircleSobolev.single 0 (c : ℂ) := by rfl

/-- Inclusion `H^{s'} → H^s` for `s ≤ s'` preserving real-valuedness. -/
def inclusion {s s' : ℝ} (h : s ≤ s') (u : RealCircleSobolev s') : RealCircleSobolev s where
  toCircleSobolev := CircleSobolev.inclusion h u.toCircleSobolev
  hermitian n := by simp [CircleSobolev.coeff_inclusion, u.hermitian n]

@[simp]
theorem inclusion_toCircleSobolev {s s' : ℝ} (h : s ≤ s') (u : RealCircleSobolev s') :
    (inclusion h u).toCircleSobolev = CircleSobolev.inclusion h u.toCircleSobolev := by rfl

/-- Continuity of the inclusion `H^{s'} → H^s` on `RealCircleSobolev`. -/
theorem continuous_inclusion {s s' : ℝ} (h : s ≤ s') :
    Continuous (inclusion h : RealCircleSobolev s' → RealCircleSobolev s) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hind :=
    Topology.IsInducing.induced
      (RealCircleSobolev.toCircleSobolev : RealCircleSobolev s → CircleSobolev s ℂ)
  exact hind.continuousAt_iff.2
    (((CircleSobolev.inclusion h (E := ℂ)).continuous.comp
      (continuous_induced_dom (f := RealCircleSobolev.toCircleSobolev))).continuousAt)

/-- Embedding a real Sobolev element of order `s ≥ 0` into `Lp ℝ 2 haarAddCircle`
via its real part in `L²`. -/
def toLpTwo {s : ℝ} (hs : 0 ≤ s) (u : RealCircleSobolev s) :
    Lp ℝ 2 (haarAddCircle (T := (1 : ℝ))) :=
  Complex.reCLM.compLp (CircleSobolev.toLpₗᵢ 1 (CircleSobolev.inclusion hs u.toCircleSobolev))

/-- Definitional unfolding of `RealCircleSobolev.toLpTwo`. -/
theorem toLpTwo_def {s : ℝ} (hs : 0 ≤ s) (u : RealCircleSobolev s) :
    toLpTwo hs u =
      Complex.reCLM.compLp
        (CircleSobolev.toLpₗᵢ 1 (CircleSobolev.inclusion hs u.toCircleSobolev)) := by
  rfl

/-- Embedding a real Sobolev element of order `s ≥ 0` into `Lp ℝ 1 haarAddCircle`. -/
def toLpOne {s : ℝ} (hs : 0 ≤ s) (u : RealCircleSobolev s) :
    Lp ℝ 1 (haarAddCircle (T := (1 : ℝ))) :=
  ((Lp.memLp (toLpTwo hs u)).mono_exponent (by norm_num)).toLp _

/-- Definitional unfolding of `RealCircleSobolev.toLpOne`. -/
theorem toLpOne_def {s : ℝ} (hs : 0 ≤ s) (u : RealCircleSobolev s) :
    toLpOne hs u = ((Lp.memLp (toLpTwo hs u)).mono_exponent (by norm_num)).toLp _ := by
  rfl

@[simp]
theorem toLpTwo_const {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    toLpTwo hs (const s c) =
      ContinuousMap.toLp 2 (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c) := by
  apply Lp.ext
  have h0 : (CircleSobolev.toLpₗᵢ (1 : ℝ) (CircleSobolev.inclusion hs
      (const s c).toCircleSobolev) : Lp ℂ 2 (haarAddCircle (T := (1 : ℝ)))) =
      ContinuousMap.toLp 2 (haarAddCircle (T := (1 : ℝ))) ℂ
        (ContinuousMap.const (AddCircle (1 : ℝ)) (c : ℂ)) := by
    rw [const_toCircleSobolev, CircleSobolev.inclusion_single, CircleSobolev.toLpₗᵢ_single]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (c : ℂ) (AddCircle.fourierLp (T := (1 : ℝ)) 2 0),
      AddCircle.coeFn_fourierLp (T := (1 : ℝ)) 2 0,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarAddCircle (T := (1 : ℝ)))
        (ContinuousMap.const (AddCircle (1 : ℝ)) (c : ℂ))]
      with x hx hf hcmap
    rw [hx, Pi.smul_apply, hf, hcmap]
    simp
  have h1 : (Complex.reCLM.compLp
      (CircleSobolev.toLpₗᵢ (1 : ℝ) (CircleSobolev.inclusion hs
        (const s c).toCircleSobolev)) : AddCircle (1 : ℝ) → ℝ) =ᵐ[haarAddCircle]
      fun x ↦ Complex.reCLM
        ((ContinuousMap.toLp 2 (haarAddCircle (T := (1 : ℝ))) ℂ
          (ContinuousMap.const (AddCircle (1 : ℝ)) (c : ℂ)) :
          AddCircle (1 : ℝ) → ℂ) x) := by
    filter_upwards [Complex.reCLM.coeFn_compLp
        (CircleSobolev.toLpₗᵢ (1 : ℝ) (CircleSobolev.inclusion hs
          (const s c).toCircleSobolev)),
      Filter.EventuallyEq.fun_comp (Lp.ext_iff.mp h0) Complex.reCLM] with x hre heq
    exact hre.trans heq
  filter_upwards [h1,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarAddCircle (T := (1 : ℝ)))
      (ContinuousMap.const (AddCircle (1 : ℝ)) (c : ℂ)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (haarAddCircle (T := (1 : ℝ)))
      (ContinuousMap.const (AddCircle (1 : ℝ)) c)]
    with x hx hc1 hr1
  rw [toLpTwo_def, hx, hc1, hr1]
  simp

@[simp]
theorem toLpOne_const {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    toLpOne hs (const s c) =
      ContinuousMap.toLp 1 (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c) := by
  apply Lp.ext
  have hmem := (Lp.memLp (toLpTwo hs (const s c))).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  filter_upwards [hmem.coeFn_toLp, Lp.ext_iff.mp (toLpTwo_const hs c),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (haarAddCircle (T := (1 : ℝ)))
      (ContinuousMap.const (AddCircle (1 : ℝ)) c),
    ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (haarAddCircle (T := (1 : ℝ)))
      (ContinuousMap.const (AddCircle (1 : ℝ)) c)]
    with x h1 h2 h3 h4
  rw [toLpOne_def, h1, h2, h3, h4]

end RealCircleSobolev

/-- Smooth periodic spacetime test function on `[0, T) × AddCircle 1`, realized via a smooth
lift `liftFun : ℝ → ℝ → ℝ` that is `1`-periodic in `x` and vanishes identically on `[T', ∞)`
for some `T' < T` (compact support inside `[0, T)` on `[0, T]`). -/
@[ext]
structure SmoothPeriodicTimeTestFun (T : ℝ) where
  /-- Underlying function `φ(t, x)` lifted to `ℝ × ℝ`. -/
  liftFun : ℝ → ℝ → ℝ
  /-- Joint smoothness in `(t, x)`. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry liftFun)
  /-- `1`-periodicity in space. -/
  periodic_x : ∀ t x : ℝ, liftFun t (x + 1) = liftFun t x
  /-- Compact support in `(-∞, T)`: vanishes for all `t ≥ T'` for some `T' < T`. -/
  vanish_near_top : ∃ T' < T, ∀ t x : ℝ, T' ≤ t → liftFun t x = 0

namespace SmoothPeriodicTimeTestFun

/-- Vanishing of `φ` for all `t ≥ T`. -/
theorem vanish_top {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t x : ℝ) (ht : T ≤ t) :
    φ.liftFun t x = 0 := by
  obtain ⟨T', hT', hvan⟩ := φ.vanish_near_top
  exact hvan t x (hT'.le.trans ht)

/-- Evaluation of `φ` on `ℝ × AddCircle 1`. -/
def eval {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  fun z ↦ Function.Periodic.lift (φ.periodic_x t) z

@[simp]
theorem eval_coe {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t x : ℝ) :
    φ.eval t (x : AddCircle (1 : ℝ)) = φ.liftFun t x := by
  exact Function.Periodic.lift_coe (φ.periodic_x t) x

private theorem periodic_dt {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t : ℝ) :
    Function.Periodic (fun x ↦ deriv (fun s ↦ φ.liftFun s x) t) 1 := fun x ↦ by
  dsimp only
  have heq : (fun s ↦ φ.liftFun s (x + 1)) = (fun s ↦ φ.liftFun s x) :=
    funext fun s ↦ φ.periodic_x s x
  rw [heq]

/-- Time derivative `∂_t φ(t, x)` evaluated on `ℝ × AddCircle 1`. -/
def dt {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  fun z ↦ Function.Periodic.lift (φ.periodic_dt t) z

/-- Spatial derivative `∂_x^n φ(t, x)` evaluated on `ℝ × AddCircle 1`. -/
def dx {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (n : ℕ) (t : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  fun z ↦ Function.Periodic.lift (Function.Periodic.iteratedDeriv (φ.periodic_x t) n) z

@[simp]
theorem dx_coe {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (n : ℕ) (t x : ℝ) :
    φ.dx n t (x : AddCircle (1 : ℝ)) = iteratedDeriv n (φ.liftFun t) x := by
  exact Function.Periodic.lift_coe (Function.Periodic.iteratedDeriv (φ.periodic_x t) n) x

@[simp]
theorem dt_coe {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t x : ℝ) :
    φ.dt t (x : AddCircle (1 : ℝ)) = deriv (fun s ↦ φ.liftFun s x) t := by
  exact Function.Periodic.lift_coe (φ.periodic_dt t) x

/-- Joint continuity of the smooth lift `φ.liftFun`. -/
theorem continuous_liftFun {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) :
    Continuous (Function.uncurry φ.liftFun) :=
  φ.smooth.continuous

/-- Differentiability of `φ.liftFun · x` in time at every `(t, x)`. -/
theorem differentiable_time {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ φ.liftFun s x) t := by
  have h1 : ContDiff ℝ ∞ (fun s ↦ Function.uncurry φ.liftFun (s, x)) :=
    φ.smooth.comp (contDiff_id.prodMk contDiff_const)
  exact h1.differentiable (by simp) t

/-- Time derivative relation `HasDerivAt` for `φ.liftFun · x`. -/
theorem hasDerivAt_time {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t x : ℝ) :
    HasDerivAt (fun s ↦ φ.liftFun s x) (φ.dt t (x : AddCircle (1 : ℝ))) t := by
  rw [φ.dt_coe]
  exact (φ.differentiable_time t x).hasDerivAt

/-- Joint continuity of the lifted time derivative `∂_t φ`. -/
theorem continuous_dt_lift {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ.liftFun s p.2) p.1) := by
  have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ.liftFun) p (1, 0)) :=
    (contDiff_infty_iff_fderiv.1 φ.smooth).2.clm_apply contDiff_const
  refine hf.continuous.congr fun p ↦ ?_
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := by
    simpa using
      ((hasDerivAt_id p.1).hasFDerivAt.prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
  have hd : HasDerivAt (fun s ↦ φ.liftFun s p.2)
      (fderiv ℝ (Function.uncurry φ.liftFun) p (1, 0)) p.1 := by
    simpa [Function.comp_def] using
      (φ.smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpair
  exact hd.deriv.symm

/-- Joint continuity of the lifted `n`-th spatial derivative `∂_x^n φ`. -/
theorem continuous_dx_lift {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv n (φ.liftFun p.1) p.2) := by
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      iteratedFDeriv ℝ n (Function.uncurry φ.liftFun) p (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) := by
    have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ n (Function.uncurry φ.liftFun)) :=
      φ.smooth.iteratedFDeriv_right (by simp)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).contDiff.comp hd
  have hEq : ∀ (m : ℕ) (p : ℝ × ℝ),
      iteratedDeriv m (φ.liftFun p.1) p.2 =
        iteratedFDeriv ℝ m (Function.uncurry φ.liftFun) p (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
    intro m
    induction m with
    | zero => intro p; simp [Function.uncurry]
    | succ k ih =>
      intro p
      have hex : iteratedDeriv k (φ.liftFun p.1) =
          fun y : ℝ ↦
            iteratedFDeriv ℝ k (Function.uncurry φ.liftFun) (p.1, y) (fun _ ↦ (0, 1)) :=
        funext fun y ↦ ih (p.1, y)
      rw [iteratedDeriv_succ, hex]
      have hfd := (φ.smooth.iteratedFDeriv_right (i := k) (m := ∞) (by simp)).differentiable
        (by simp) p
      have hpair : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
        simpa using
          ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
            (hasDerivAt_id p.2).hasFDerivAt).hasDerivAt
      have hcomp := hfd.hasFDerivAt.comp_hasDerivAt p.2 hpair
      have heval : HasDerivAt (fun y : ℝ ↦
          iteratedFDeriv ℝ k (Function.uncurry φ.liftFun) (p.1, y) (fun _ ↦ (0, 1)))
          (fderiv ℝ (iteratedFDeriv ℝ k (Function.uncurry φ.liftFun)) p (0, 1)
            (fun _ ↦ (0, 1))) p.2 := by
        have happly := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).hasFDerivAt
          (x := iteratedFDeriv ℝ k (Function.uncurry φ.liftFun) p)
        simpa [Function.comp_def] using happly.comp_hasDerivAt p.2 hcomp
      rw [heval.deriv, iteratedFDeriv_succ_eq_comp_left]
      rfl
  exact hcd.continuous.congr fun p ↦ (hEq n p).symm

/-- Continuity of `eval` as a map `AddCircle 1 → ℝ` at fixed time `t`. -/
theorem continuous_eval {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t : ℝ) :
    Continuous (φ.eval t) := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have hcomp : φ.eval t ∘ QuotientAddGroup.mk = fun x : ℝ ↦ φ.liftFun t x :=
    funext fun x ↦ φ.eval_coe t x
  rw [hcomp]
  exact φ.continuous_liftFun.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `∂_t φ(t, ·)` on `AddCircle 1` at fixed time `t`. -/
theorem continuous_dt {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (t : ℝ) :
    Continuous (φ.dt t) := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have hcomp : φ.dt t ∘ QuotientAddGroup.mk = fun x : ℝ ↦ deriv (fun s ↦ φ.liftFun s x) t :=
    funext fun x ↦ φ.dt_coe t x
  rw [hcomp]
  exact φ.continuous_dt_lift.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `∂_x^n φ(t, ·)` on `AddCircle 1` at fixed time `t`. -/
theorem continuous_dx {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (n : ℕ) (t : ℝ) :
    Continuous (φ.dx n t) := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have hcomp : φ.dx n t ∘ QuotientAddGroup.mk = fun x : ℝ ↦ iteratedDeriv n (φ.liftFun t) x :=
    funext fun x ↦ φ.dx_coe n t x
  rw [hcomp]
  exact (φ.continuous_dx_lift n).comp (continuous_const.prodMk continuous_id)

/-- Spatial mean of any spatial derivative `∂_x^{n+1} φ(t, ·)` vanishes by periodicity. -/
theorem integral_dx_succ_eq_zero {T : ℝ} (φ : SmoothPeriodicTimeTestFun T) (n : ℕ) (t : ℝ) :
    ∫ x : AddCircle (1 : ℝ), φ.dx (n + 1) t x ∂haarAddCircle = 0 := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have heq : ∫ x : AddCircle (1 : ℝ), φ.dx (n + 1) t x =
      ∫ x in (0 : ℝ)..1, iteratedDeriv (n + 1) (φ.liftFun t) x := by
    have hq := AddCircle.integral_preimage (T := (1 : ℝ)) 0 (φ.dx (n + 1) t)
    rw [zero_add] at hq
    rw [← hq, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    exact (φ.dx_coe (n + 1) t x).symm
  rw [heq, iteratedDeriv_succ]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (iteratedDeriv n (φ.liftFun t))
      (deriv (iteratedDeriv n (φ.liftFun t)) x) x := fun x _ ↦ by
    have hcd : ContDiff ℝ ∞ (φ.liftFun t) := φ.smooth.comp (contDiff_const.prodMk contDiff_id)
    exact (hcd.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n))).differentiableAt.hasDerivAt
  have hi : IntervalIntegrable (deriv (iteratedDeriv n (φ.liftFun t))) volume 0 1 := by
    have hc : Continuous (fun x ↦ iteratedDeriv (n + 1) (φ.liftFun t) x) :=
      (φ.continuous_dx_lift (n + 1)).comp (continuous_const.prodMk continuous_id)
    simpa [iteratedDeriv_succ] using hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hper := Function.Periodic.iteratedDeriv (φ.periodic_x t) n 0
  rw [zero_add] at hper
  rw [hper, sub_self]

end SmoothPeriodicTimeTestFun

end Spaces

/-! ### 3. Classical Weak Distributional Formulation of Periodic $k$-gKdV -/

section ClassicalWeakSol

/-- The periodic $k$-gKdV classical weak solution predicate for $u \in C([0, T]; L^k(\mathbb{T}))$
with initial datum $u_0 \in L^1(\mathbb{T})$: for every
$\phi \in C_c^\infty([0, T) \times \mathbb{T})$,
$$\int_0^T \int_{\mathbb{T}}
  \bigl(u\,\partial_t\phi + u\,\partial_x^3\phi + \sigma u^k\,\partial_x\phi\bigr)\,dx\,dt
  = -\int_{\mathbb{T}} u_0\,\phi(0, x)\,dx.$$ -/
def IsClassicalGKdVWeakSol (k : ℕ) [Fact (1 ≤ (k : ℝ≥0∞))] (σ : ℝ) (T : ℝ)
    (u₀ : Lp ℝ 1 (haarAddCircle (T := (1 : ℝ))))
    (u : C(Set.Icc (0 : ℝ) T, Lp ℝ (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))))) : Prop :=
  ∀ φ : SmoothPeriodicTimeTestFun T,
    (∫ t in (0 : ℝ)..T,
      ∫ x : AddCircle (1 : ℝ),
        (if ht : t ∈ Set.Icc (0 : ℝ) T then
            (u ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dt t x +
          (if ht : t ∈ Set.Icc (0 : ℝ) T then
            (u ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dx 3 t x +
          σ *
            ((if ht : t ∈ Set.Icc (0 : ℝ) T then
                (u ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) ^ k) *
            φ.dx 1 t x
      ∂haarAddCircle) =
    - ∫ x : AddCircle (1 : ℝ), (u₀ : AddCircle (1 : ℝ) → ℝ) x * φ.eval 0 x ∂haarAddCircle

/-- Definitional unfolding of `PeriodicGKdV.IsClassicalGKdVWeakSol`. -/
theorem isClassicalGKdVWeakSol_def (k : ℕ) [Fact (1 ≤ (k : ℝ≥0∞))] (σ T : ℝ)
    (u₀ : Lp ℝ 1 (haarAddCircle (T := (1 : ℝ))))
    (u : C(Set.Icc (0 : ℝ) T, Lp ℝ (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))))) :
    IsClassicalGKdVWeakSol k σ T u₀ u ↔
      ∀ φ : SmoothPeriodicTimeTestFun T,
        (∫ t in (0 : ℝ)..T,
          ∫ x : AddCircle (1 : ℝ),
            (if ht : t ∈ Set.Icc (0 : ℝ) T then
                (u ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dt t x +
              (if ht : t ∈ Set.Icc (0 : ℝ) T then
                (u ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dx 3 t x +
              σ *
                ((if ht : t ∈ Set.Icc (0 : ℝ) T then
                    (u ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) ^ k) *
                φ.dx 1 t x
          ∂haarAddCircle) =
        - ∫ x : AddCircle (1 : ℝ), (u₀ : AddCircle (1 : ℝ) → ℝ) x * φ.eval 0 x
            ∂haarAddCircle := by
  rfl

/-- Constant spacetime profiles $u(t, x) \equiv c$ are classical weak solutions of periodic
$k$-gKdV for every `k ≥ 1`, `σ : ℝ`, and `T > 0`. -/
theorem isClassicalGKdVWeakSol_const (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) {T : ℝ} (hT : 0 < T) (c : ℝ) :
    let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
    IsClassicalGKdVWeakSol k σ T
      (ContinuousMap.toLp 1 (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c))
      (ContinuousMap.const (Set.Icc (0 : ℝ) T)
        (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
          (ContinuousMap.const (AddCircle (1 : ℝ)) c))) := by
  intro _ φ
  have hconst_k :
      (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c) :
        AddCircle (1 : ℝ) → ℝ) =ᵐ[haarAddCircle] fun _ ↦ c := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := (k : ℝ≥0∞)) (𝕜 := ℝ)
      (haarAddCircle (T := (1 : ℝ)))
      (ContinuousMap.const (AddCircle (1 : ℝ)) c)] with x hx
    exact hx
  have hconst_1 :
      (ContinuousMap.toLp 1 (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c) :
        AddCircle (1 : ℝ) → ℝ) =ᵐ[haarAddCircle] fun _ ↦ c := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ)
      (haarAddCircle (T := (1 : ℝ)))
      (ContinuousMap.const (AddCircle (1 : ℝ)) c)] with x hx
    exact hx
  have hrhs : ∫ x : AddCircle (1 : ℝ),
      (ContinuousMap.toLp 1 (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c) : AddCircle (1 : ℝ) → ℝ) x *
        φ.eval 0 x ∂haarAddCircle =
      c * ∫ x : AddCircle (1 : ℝ), φ.eval 0 x ∂haarAddCircle := by
    rw [← integral_const_mul c]
    refine integral_congr_ae ?_
    filter_upwards [hconst_1] with x hx
    rw [hx]
  have hlhs_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫ x : AddCircle (1 : ℝ),
        ((if ht : t ∈ Set.Icc (0 : ℝ) T then
            (ContinuousMap.const (Set.Icc (0 : ℝ) T)
              (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                (ContinuousMap.const (AddCircle (1 : ℝ)) c))
              ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dt t x +
          (if ht : t ∈ Set.Icc (0 : ℝ) T then
            (ContinuousMap.const (Set.Icc (0 : ℝ) T)
              (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                (ContinuousMap.const (AddCircle (1 : ℝ)) c))
              ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dx 3 t x +
          σ *
            ((if ht : t ∈ Set.Icc (0 : ℝ) T then
              (ContinuousMap.const (Set.Icc (0 : ℝ) T)
                (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                  (ContinuousMap.const (AddCircle (1 : ℝ)) c))
                ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) ^ k) * φ.dx 1 t x)
        ∂haarAddCircle =
        c * ∫ x : AddCircle (1 : ℝ), φ.dt t x ∂haarAddCircle := by
    intro t ht
    have hdt_int : Integrable (fun x : AddCircle (1 : ℝ) ↦ c * φ.dt t x) haarAddCircle :=
      (continuous_const.mul (φ.continuous_dt t)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hdx3_int : Integrable (fun x : AddCircle (1 : ℝ) ↦ c * φ.dx 3 t x) haarAddCircle :=
      (continuous_const.mul (φ.continuous_dx 3 t)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hdx1_int :
        Integrable (fun x : AddCircle (1 : ℝ) ↦ σ * c ^ k * φ.dx 1 t x) haarAddCircle :=
      (continuous_const.mul (φ.continuous_dx 1 t)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hae : (fun x : AddCircle (1 : ℝ) ↦
        ((if ht : t ∈ Set.Icc (0 : ℝ) T then
            (ContinuousMap.const (Set.Icc (0 : ℝ) T)
              (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                (ContinuousMap.const (AddCircle (1 : ℝ)) c))
              ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dt t x +
          (if ht : t ∈ Set.Icc (0 : ℝ) T then
            (ContinuousMap.const (Set.Icc (0 : ℝ) T)
              (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                (ContinuousMap.const (AddCircle (1 : ℝ)) c))
              ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dx 3 t x +
          σ *
            ((if ht : t ∈ Set.Icc (0 : ℝ) T then
              (ContinuousMap.const (Set.Icc (0 : ℝ) T)
                (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                  (ContinuousMap.const (AddCircle (1 : ℝ)) c))
                ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) ^ k) * φ.dx 1 t x)) =ᵐ[haarAddCircle]
        (fun x : AddCircle (1 : ℝ) ↦
          c * φ.dt t x + c * φ.dx 3 t x + σ * c ^ k * φ.dx 1 t x) := by
      filter_upwards [hconst_k] with x hx
      simp only [dite_eq_left, ContinuousMap.const_apply, ht]
      rw [hx]
    have h12 : Integrable (fun x : AddCircle (1 : ℝ) ↦ c * φ.dt t x + c * φ.dx 3 t x)
        haarAddCircle := hdt_int.add hdx3_int
    rw [integral_congr_ae hae, integral_add h12 hdx1_int,
      integral_add hdt_int hdx3_int, integral_const_mul, integral_const_mul, integral_const_mul,
      φ.integral_dx_succ_eq_zero 2 t, φ.integral_dx_succ_eq_zero 0 t]
    ring
  have hlhs_congr :
      (∫ t in (0 : ℝ)..T,
        ∫ x : AddCircle (1 : ℝ),
          (if ht : t ∈ Set.Icc (0 : ℝ) T then
              (ContinuousMap.const (Set.Icc (0 : ℝ) T)
                (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                  (ContinuousMap.const (AddCircle (1 : ℝ)) c))
                ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dt t x +
            (if ht : t ∈ Set.Icc (0 : ℝ) T then
              (ContinuousMap.const (Set.Icc (0 : ℝ) T)
                (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                  (ContinuousMap.const (AddCircle (1 : ℝ)) c))
                ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) * φ.dx 3 t x +
            σ *
              ((if ht : t ∈ Set.Icc (0 : ℝ) T then
                (ContinuousMap.const (Set.Icc (0 : ℝ) T)
                  (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
                    (ContinuousMap.const (AddCircle (1 : ℝ)) c))
                  ⟨t, ht⟩ : AddCircle (1 : ℝ) → ℝ) x else 0) ^ k) * φ.dx 1 t x
        ∂haarAddCircle) =
      c * ∫ t in (0 : ℝ)..T, (∫ x : AddCircle (1 : ℝ), φ.dt t x ∂haarAddCircle) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    exact hlhs_slice t ht
  rw [hlhs_congr, hrhs]
  have hswap : (∫ t in (0 : ℝ)..T, ∫ x : AddCircle (1 : ℝ), φ.dt t x ∂haarAddCircle) =
      - ∫ x : AddCircle (1 : ℝ), φ.eval 0 x ∂haarAddCircle := by
    let G : ℝ → ℝ := fun t ↦ ∫ x : AddCircle (1 : ℝ), φ.eval t x ∂haarAddCircle
    have hq : Topology.IsQuotientMap
        (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) :=
      (IsOpenMap.id.prodMap
        (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))).isQuotientMap
        (continuous_id.prodMap QuotientAddGroup.continuous_mk)
        (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)
    have hcont_eval : Continuous (Function.uncurry fun t (x : AddCircle (1 : ℝ)) ↦ φ.eval t x) :=
      hq.continuous_iff.2 (φ.continuous_liftFun.congr fun p ↦ (φ.eval_coe p.1 p.2).symm)
    have hcont_dt : Continuous (Function.uncurry fun t (x : AddCircle (1 : ℝ)) ↦ φ.dt t x) :=
      hq.continuous_iff.2 (φ.continuous_dt_lift.congr fun p ↦ (φ.dt_coe p.1 p.2).symm)
    have hG_deriv : ∀ t₀ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt G (∫ x : AddCircle (1 : ℝ), φ.dt t₀ x ∂haarAddCircle) t₀ := by
      intro t₀ _
      have hs : Metric.closedBall t₀ 1 ∈ nhds t₀ := Metric.closedBall_mem_nhds t₀ zero_lt_one
      have hcomp :
          IsCompact (Metric.closedBall t₀ 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
        (isCompact_closedBall t₀ 1).prod isCompact_univ
      obtain ⟨B, hB⟩ := hcomp.bddAbove_image hcont_dt.norm.continuousOn
      have hd := _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := haarAddCircle (T := (1 : ℝ)))
        (F := fun s y ↦ φ.eval s y)
        (F' := fun s y ↦ φ.dt s y)
        (bound := fun _ ↦ B) hs
        (Eventually.of_forall fun s ↦ (φ.continuous_eval s).aestronglyMeasurable)
        ((φ.continuous_eval t₀).integrable_of_hasCompactSupport (.of_compactSpace _))
        (φ.continuous_dt t₀).aestronglyMeasurable
        (Eventually.of_forall fun y s hs' ↦ hB ⟨(s, y), ⟨hs', Set.mem_univ y⟩, rfl⟩)
        (integrable_const B)
        (Eventually.of_forall fun y s _ ↦ by
          obtain ⟨xr, rfl⟩ := QuotientAddGroup.mk_surjective y
          exact φ.hasDerivAt_time s xr)
      exact hd.2
    have hdt_cont : Continuous (fun t ↦ ∫ x : AddCircle (1 : ℝ), φ.dt t x ∂haarAddCircle) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      have hcomp :
          IsCompact (Metric.closedBall t₀ 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
        (isCompact_closedBall t₀ 1).prod isCompact_univ
      obtain ⟨B, hB⟩ := hcomp.bddAbove_image hcont_dt.norm.continuousOn
      refine continuousAt_of_dominated
        (Eventually.of_forall fun s ↦ (φ.continuous_dt s).aestronglyMeasurable)
        ?_ (integrable_const B) (Eventually.of_forall fun y ↦ ?_)
      · filter_upwards [Metric.closedBall_mem_nhds t₀ zero_lt_one] with s hs'
        exact Eventually.of_forall fun y ↦ hB ⟨(s, y), ⟨hs', Set.mem_univ y⟩, rfl⟩
      · exact (hcont_dt.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hdt_cont.intervalIntegrable 0 T)
    have hGT : G T = 0 := by
      have h0 : (fun x : AddCircle (1 : ℝ) ↦ φ.eval T x) = 0 := funext fun y ↦ by
        obtain ⟨xr, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [φ.eval_coe, φ.vanish_top T xr le_rfl, Pi.zero_apply]
      simp [G, h0]
    rw [hftc, hGT, zero_sub]
  rw [hswap]
  ring

/-- A continuous curve `u ∈ C([0, T]; RealCircleSobolev s)` (for `s ≥ 0`) is a classical
$H^s$-weak solution of periodic $k$-gKdV with initial datum `u₀` if it admits a continuous
$L^k(\mathbb{T})$ representative coinciding almost everywhere with its $L^2(\mathbb{T})$
embedding at every time `t ∈ [0, T]` and solving the classical weak formulation. -/
def IsClassicalGKdVWeakSolInHs (k : ℕ) [Fact (1 ≤ (k : ℝ≥0∞))] (σ : ℝ) (T : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (u₀ : RealCircleSobolev s)
    (u : C(Set.Icc (0 : ℝ) T, RealCircleSobolev s)) : Prop :=
  ∃ uLk : C(Set.Icc (0 : ℝ) T, Lp ℝ (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ)))),
    (∀ t : Set.Icc (0 : ℝ) T,
      (uLk t : AddCircle (1 : ℝ) → ℝ) =ᵐ[haarAddCircle] (u t).toLpTwo hs) ∧
    IsClassicalGKdVWeakSol k σ T (u₀.toLpOne hs) uLk

/-- Definitional unfolding of `PeriodicGKdV.IsClassicalGKdVWeakSolInHs`. -/
theorem isClassicalGKdVWeakSolInHs_iff (k : ℕ) [Fact (1 ≤ (k : ℝ≥0∞))] (σ T : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (u₀ : RealCircleSobolev s)
    (u : C(Set.Icc (0 : ℝ) T, RealCircleSobolev s)) :
    IsClassicalGKdVWeakSolInHs k σ T hs u₀ u ↔
      ∃ uLk : C(Set.Icc (0 : ℝ) T, Lp ℝ (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ)))),
        (∀ t : Set.Icc (0 : ℝ) T,
          (uLk t : AddCircle (1 : ℝ) → ℝ) =ᵐ[haarAddCircle] (u t).toLpTwo hs) ∧
        IsClassicalGKdVWeakSol k σ T (u₀.toLpOne hs) uLk := by
  rfl

/-- Constant curves in `RealCircleSobolev s` (`s ≥ 0`) are classical $H^s$-weak solutions. -/
theorem isClassicalGKdVWeakSolInHs_const (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) {T : ℝ} (hT : 0 < T)
    {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
    IsClassicalGKdVWeakSolInHs k σ T hs (RealCircleSobolev.const s c)
      (ContinuousMap.const (Set.Icc (0 : ℝ) T) (RealCircleSobolev.const s c)) := by
  intro _
  refine ⟨ContinuousMap.const (Set.Icc (0 : ℝ) T)
      (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
        (ContinuousMap.const (AddCircle (1 : ℝ)) c)), ?_, ?_⟩
  · intro t
    filter_upwards [ContinuousMap.coeFn_toLp (p := (k : ℝ≥0∞)) (𝕜 := ℝ)
        (haarAddCircle (T := (1 : ℝ)))
        (ContinuousMap.const (AddCircle (1 : ℝ)) c),
      Lp.ext_iff.mp (RealCircleSobolev.toLpTwo_const hs c),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (haarAddCircle (T := (1 : ℝ)))
        (ContinuousMap.const (AddCircle (1 : ℝ)) c)]
      with x hxk h2 hx2
    change (ContinuousMap.toLp (k : ℝ≥0∞) (haarAddCircle (T := (1 : ℝ))) ℝ
      (ContinuousMap.const (AddCircle (1 : ℝ)) c) : AddCircle (1 : ℝ) → ℝ) x =
      (RealCircleSobolev.toLpTwo hs (RealCircleSobolev.const s c) :
        AddCircle (1 : ℝ) → ℝ) x
    rw [hxk, h2, hx2]
  · rw [RealCircleSobolev.toLpOne_const]
    exact isClassicalGKdVWeakSol_const k hk σ hT c

end ClassicalWeakSol

/-! ### 4. Unconditional Local Well-Posedness Conjecture for $k \ge 3$ -/

section Conjecture

/-- Unconditional local well-posedness of periodic $k$-gKdV in $H^s(\mathbb{T})$: for `k ≥ 1`
and `s ≥ 0`, for every radius `R > 0`, there exist a lifespan `T > 0` and a continuous flow map
`S : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R} → C([0, T], RealCircleSobolev s)` such that `S u₀`
starts at `u₀`, is a classical $H^s$-weak solution of periodic $k$-gKdV, and is the unique
classical $H^s$-weak solution with initial datum `u₀` in the full natural class
`C([0, T], RealCircleSobolev s)`. -/
def IsGKdVLocalWellPosedIn (k : ℕ) (σ : ℝ) (s : ℝ) : Prop :=
  ∃ (hk : 1 ≤ k) (hs : 0 ≤ s),
    let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
    ∀ R : ℝ, 0 < R → ∃ T : ℝ, ∃ hT : 0 < T,
      ∃ S : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R} →
          C(Set.Icc (0 : ℝ) T, RealCircleSobolev s),
        Continuous S ∧
        (∀ u₀ : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R},
          S u₀ ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀.val) ∧
        (∀ u₀ : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R},
          IsClassicalGKdVWeakSolInHs k σ T hs u₀.val (S u₀)) ∧
        (∀ (u₀ : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R})
           (v : C(Set.Icc (0 : ℝ) T, RealCircleSobolev s)),
          v ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀.val →
          IsClassicalGKdVWeakSolInHs k σ T hs u₀.val v →
          v = S u₀)

/-- Definitional unfolding of `PeriodicGKdV.IsGKdVLocalWellPosedIn`. -/
theorem isGKdVLocalWellPosedIn_def (k : ℕ) (σ : ℝ) (s : ℝ) :
    IsGKdVLocalWellPosedIn k σ s ↔
      ∃ (hk : 1 ≤ k) (hs : 0 ≤ s),
        let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
        ∀ R : ℝ, 0 < R → ∃ T : ℝ, ∃ hT : 0 < T,
          ∃ S : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R} →
              C(Set.Icc (0 : ℝ) T, RealCircleSobolev s),
            Continuous S ∧
            (∀ u₀ : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R},
              S u₀ ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀.val) ∧
            (∀ u₀ : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R},
              IsClassicalGKdVWeakSolInHs k σ T hs u₀.val (S u₀)) ∧
            (∀ (u₀ : {u₀ : RealCircleSobolev s // ‖u₀‖ ≤ R})
               (v : C(Set.Icc (0 : ℝ) T, RealCircleSobolev s)),
              v ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀.val →
              IsClassicalGKdVWeakSolInHs k σ T hs u₀.val v →
              v = S u₀) := by
  rfl

/-- Open conjecture of Gismondi, Ma, Pathak, and Radu (2026): for every integer `k ≥ 3` and
sign `σ ∈ {1, -1}`, the periodic $k$-generalized Korteweg–de Vries equation is unconditionally
locally well-posed in $H^s(\mathbb{T})$ for all $s \ge \frac{1}{2} - \frac{1}{k}$. -/
def GKdVUnconditionalLWPConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ s : ℝ,
    gkdvSobolevThreshold k ≤ s → IsGKdVLocalWellPosedIn k σ s

/-- Definitional unfolding of `PeriodicGKdV.GKdVUnconditionalLWPConjecture`. -/
theorem gkdvUnconditionalLWPConjecture_def :
    GKdVUnconditionalLWPConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ s : ℝ,
        gkdvSobolevThreshold k ≤ s → IsGKdVLocalWellPosedIn k σ s := by
  rfl

/-- Equivalence characterization of `PeriodicGKdV.GKdVUnconditionalLWPConjecture` in explicit
threshold form $s \ge \frac{1}{2} - \frac{1}{k}$. -/
@[simp]
theorem gkdvUnconditionalLWPConjecture_iff :
    GKdVUnconditionalLWPConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ s : ℝ,
        1 / 2 - 1 / (k : ℝ) ≤ s → IsGKdVLocalWellPosedIn k σ s := by
  rfl

/-- Conditional specialization of the conjecture to the sharp threshold
$s = \frac{1}{2} - \frac{1}{k}$. -/
theorem gkdvUnconditionalLWPConjecture_at_threshold (h : GKdVUnconditionalLWPConjecture)
    {k : ℕ} (hk : 3 ≤ k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsGKdVLocalWellPosedIn k σ (gkdvSobolevThreshold k) :=
  h k hk σ hσ (gkdvSobolevThreshold k) le_rfl

/-- Conditional specialization of the conjecture to periodic modified KdV ($k = 3$) at the
sharp threshold $s = 1 / 6$. -/
theorem gkdvUnconditionalLWPConjecture_mkdv_one_sixth (h : GKdVUnconditionalLWPConjecture)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsGKdVLocalWellPosedIn 3 σ (1 / 6) := by
  simpa [gkdvSobolevThreshold_three] using gkdvUnconditionalLWPConjecture_at_threshold h le_rfl hσ

end Conjecture

end PeriodicGKdV
