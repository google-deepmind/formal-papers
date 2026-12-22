module

public import PaperLib.Analysis.Sobolev.ComplexInterval.Basic
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm

/-!
# Complex One-Dimensional Second-Order Sobolev Space `W^{2,2}` on Bounded Intervals

Develops the complex second-order Hilbert Sobolev space `Sobolev.W22Complex`, its lower-order
projection, complex second weak derivative, `W^{1,2}` first-derivative map `derivW12L`,
continuous first-derivative representative `derivIntervalRepresentative`, interior `C¹`
differentiability, and weak second-derivative / homogeneous Dirichlet constructors on `(a, b) ⊆ ℝ`.

## Main declarations

* `Sobolev.W22Complex`, `Sobolev.W22Complex.re`, `Sobolev.W22Complex.im`,
  `Sobolev.W22Complex.mk`, `Sobolev.W22Complex.conj`, `Sobolev.W22Complex.lowerOrderL`,
  `Sobolev.W22Complex.lowerOrder`.
* `Sobolev.W22Complex.secondDerivL`, `Sobolev.W22Complex.secondDeriv`,
  `Sobolev.W22Complex.hasWeakLineDerivOn_grad`.
* `Sobolev.W22Complex.derivW12L`, `Sobolev.W22Complex.derivIntervalRepresentativeL`,
  `Sobolev.W22Complex.derivIntervalRepresentative`,
  `Sobolev.W22Complex.grad_lowerOrder_ae_eq_derivIntervalRepresentative`,
  `Sobolev.W22Complex.hasDerivAt_intervalRepresentative`.
* `Sobolev.W22Complex.exists_of_grad_hasWeakLineDerivOn`,
  `Sobolev.W22Complex.exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq`.
* `Sobolev.W22Complex.exists_nonzero_w22Complex_w12Zero_unitInterval`: nontrivial
  `W^{2,2} ∩ W^{1,2}_0` witness.

## References

* Fathi Hassine, Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
  damping*, arXiv:1909.09838 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter _root_.MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma coeFn_iMulOfRealLpCLM_w22 {Ω : Opens ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) :
    ⇑(W12Complex.iMulOfRealLpCLM volume Ω g) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ Complex.I * (g x : ℂ) := by
  filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ω : Set ℝ)) g] with x hx
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
    (volume.restrict (Ω : Set ℝ)) g x = _
  rw [hx]; simp [Complex.real_smul, mul_comm]

private lemma complex_smul_expand_w22 (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.im * a + c.re * b : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by
  apply Complex.ext <;> simp; ring

section ComplexW22Space

/-- Complex second-order Hilbert Sobolev space `W^{2,2}(Ω, μ; ℂ)` on `Ω`. -/
abbrev Sobolev.W22Complex {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E)
    [mu.IsAddHaarMeasure] (Omega : Opens E) : Type _ :=
  WithLp 2 (Complexification (Wkp mu Omega 2 2))

namespace Sobolev.W22Complex

section GeneralDim

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Real part of `u ∈ W^{2,2}(Ω; ℂ)`. -/
def re (u : W22Complex mu Omega) : Wkp mu Omega 2 2 := u.ofLp.re

/-- Imaginary part of `u ∈ W^{2,2}(Ω; ℂ)`. -/
def im (u : W22Complex mu Omega) : Wkp mu Omega 2 2 := u.ofLp.im

/-- Construct `u ∈ W^{2,2}(Ω; ℂ)` from real and imaginary parts. -/
def mk (uRe uIm : Wkp mu Omega 2 2) : W22Complex mu Omega := WithLp.toLp 2 ⟨uRe, uIm⟩

theorem re_def (u : W22Complex mu Omega) : u.re = u.ofLp.re := rfl

theorem im_def (u : W22Complex mu Omega) : u.im = u.ofLp.im := rfl

@[simp, grind =] theorem re_mk (uRe uIm : Wkp mu Omega 2 2) : (mk uRe uIm).re = uRe := rfl

@[simp, grind =] theorem im_mk (uRe uIm : Wkp mu Omega 2 2) : (mk uRe uIm).im = uIm := rfl

@[simp, grind =] theorem mk_re_im (u : W22Complex mu Omega) : mk u.re u.im = u := rfl

@[ext]
theorem ext {u v : W22Complex mu Omega} (hre : u.re = v.re) (him : u.im = v.im) : u = v :=
  WithLp.ofLp_injective 2 (Complexification.ext hre him)

@[simp] theorem re_zero : (0 : W22Complex mu Omega).re = 0 := rfl

@[simp] theorem im_zero : (0 : W22Complex mu Omega).im = 0 := rfl

theorem re_add (u v : W22Complex mu Omega) : (u + v).re = u.re + v.re := rfl

theorem im_add (u v : W22Complex mu Omega) : (u + v).im = u.im + v.im := rfl

theorem re_sub (u v : W22Complex mu Omega) : (u - v).re = u.re - v.re := rfl

theorem im_sub (u v : W22Complex mu Omega) : (u - v).im = u.im - v.im := rfl

theorem re_neg (u : W22Complex mu Omega) : (-u).re = -u.re := rfl

theorem im_neg (u : W22Complex mu Omega) : (-u).im = -u.im := rfl

theorem re_smul (c : ℂ) (u : W22Complex mu Omega) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl

theorem im_smul (c : ℂ) (u : W22Complex mu Omega) :
    (c • u).im = c.im • u.re + c.re • u.im := rfl

/-- Real-part projection `W^{2,2}(Ω; ℂ) →L[ℝ] W^{2,2}(Ω; ℝ)`. -/
def reL : W22Complex mu Omega →L[ℝ] Wkp mu Omega 2 2 :=
  (WithLp.fstL 2 ℝ (Wkp mu Omega 2 2) (Wkp mu Omega 2 2)).comp
    (WithLp.complexificationEquivProd (Wkp mu Omega 2 2)).toLinearIsometry.toContinuousLinearMap

/-- Imaginary-part projection `W^{2,2}(Ω; ℂ) →L[ℝ] W^{2,2}(Ω; ℝ)`. -/
def imL : W22Complex mu Omega →L[ℝ] Wkp mu Omega 2 2 :=
  (WithLp.sndL 2 ℝ (Wkp mu Omega 2 2) (Wkp mu Omega 2 2)).comp
    (WithLp.complexificationEquivProd (Wkp mu Omega 2 2)).toLinearIsometry.toContinuousLinearMap

@[grind =] theorem reL_apply (u : W22Complex mu Omega) : reL u = u.re := by
  simp [reL, re_def]

@[grind =] theorem imL_apply (u : W22Complex mu Omega) : imL u = u.im := by
  simp [imL, im_def]

/-- Complex conjugation involution on `W^{2,2}(Ω; ℂ)`. -/
def conj (u : W22Complex mu Omega) : W22Complex mu Omega := mk u.re (-u.im)

@[simp, grind =] theorem re_conj (u : W22Complex mu Omega) : u.conj.re = u.re := rfl

@[simp, grind =] theorem im_conj (u : W22Complex mu Omega) : u.conj.im = -u.im := rfl

end GeneralDim

section LowerOrder

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Lower-order `ℂ`-linear forgetting map `W^{2,2}(Ω; ℂ) →L[ℂ] W^{1,2}(Ω; ℂ)`. -/
def lowerOrderL (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    W22Complex mu Omega →L[ℂ] W12Complex mu Omega where
  toFun u := W12Complex.mk (Wkp.firstOrder 1 u.re) (Wkp.firstOrder 1 u.im)
  map_add' u v := by
    apply W12Complex.ext
    · rw [W12Complex.re_mk, W12Complex.re_add, W12Complex.re_mk, W12Complex.re_mk,
        re_add, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply,
        map_add]
    · rw [W12Complex.im_mk, W12Complex.im_add, W12Complex.im_mk, W12Complex.im_mk,
        im_add, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply,
        map_add]
  map_smul' c u := by
    apply W12Complex.ext
    · rw [W12Complex.re_mk, W12Complex.re_smul, W12Complex.re_mk, W12Complex.im_mk,
        re_smul, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply,
        map_sub, map_smul, map_smul]; rfl
    · rw [W12Complex.im_mk, W12Complex.im_smul, W12Complex.re_mk, W12Complex.im_mk,
        im_smul, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply,
        map_add, map_smul, map_smul]; rfl
  cont := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt, W12Complex.tendsto_iff_re_im]
    have hre : Tendsto (fun i : W22Complex mu Omega ↦ Wkp.firstOrderL 1 (reL i)) (𝓝 u)
        (𝓝 (Wkp.firstOrderL 1 (reL u))) :=
      ((Wkp.firstOrderL (mu := mu) (Omega := Omega) (p := 2) 1).continuous.comp
        (reL (mu := mu) (Omega := Omega)).continuous).tendsto u
    have him : Tendsto (fun i : W22Complex mu Omega ↦ Wkp.firstOrderL 1 (imL i)) (𝓝 u)
        (𝓝 (Wkp.firstOrderL 1 (imL u))) :=
      ((Wkp.firstOrderL (mu := mu) (Omega := Omega) (p := 2) 1).continuous.comp
        (imL (mu := mu) (Omega := Omega)).continuous).tendsto u
    have hre_eq : (fun i : W22Complex mu Omega ↦
        (W12Complex.mk (Wkp.firstOrder 1 i.re) (Wkp.firstOrder 1 i.im)).re) =
        fun i ↦ Wkp.firstOrderL 1 (reL i) :=
      funext fun i ↦ by rw [W12Complex.re_mk, Wkp.firstOrderL_apply, reL_apply]
    have him_eq : (fun i : W22Complex mu Omega ↦
        (W12Complex.mk (Wkp.firstOrder 1 i.re) (Wkp.firstOrder 1 i.im)).im) =
        fun i ↦ Wkp.firstOrderL 1 (imL i) :=
      funext fun i ↦ by rw [W12Complex.im_mk, Wkp.firstOrderL_apply, imL_apply]
    exact ⟨by rw [hre_eq, congrFun hre_eq u]; exact hre,
      by rw [him_eq, congrFun him_eq u]; exact him⟩

/-- First-order `W^{1,2}(Ω; ℂ)` part of `u ∈ W^{2,2}(Ω; ℂ)`. -/
def lowerOrder {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (u : W22Complex mu Omega) : W12Complex mu Omega := lowerOrderL mu Omega u

@[grind =] theorem lowerOrderL_apply {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W22Complex mu Omega) : lowerOrderL mu Omega u = lowerOrder u := rfl

@[simp, grind =] theorem re_lowerOrder {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W22Complex mu Omega) :
    (lowerOrder u).re = Wkp.lowerOrder 1 u.re := by
  rw [← lowerOrderL_apply]
  exact (W12Complex.re_mk _ _).trans (Wkp.firstOrder_one u.re)

@[simp, grind =] theorem im_lowerOrder {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W22Complex mu Omega) :
    (lowerOrder u).im = Wkp.lowerOrder 1 u.im := by
  rw [← lowerOrderL_apply]
  exact (W12Complex.im_mk _ _).trans (Wkp.firstOrder_one u.im)

@[simp] theorem lowerOrder_conj {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (u : W22Complex mu Omega) :
    lowerOrder u.conj = (lowerOrder u).conj := by
  apply W12Complex.ext
  · rw [← lowerOrderL_apply, ← lowerOrderL_apply, W12Complex.re_conj]
    change Wkp.firstOrder 1 u.conj.re = Wkp.firstOrder 1 u.re
    rw [re_conj]
  · rw [← lowerOrderL_apply, ← lowerOrderL_apply, W12Complex.im_conj]
    change Wkp.firstOrder 1 u.conj.im = -Wkp.firstOrder 1 u.im
    rw [im_conj, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, map_neg]

end LowerOrder

section OneDimW22

/-- Continuous `ℝ`-linear real second derivative map `W^{2,2}(Ω; ℝ) →L[ℝ] L²(Ω; ℝ)` on `Ω ⊆ ℝ`. -/
def realSecondDerivL (Ω : Opens ℝ) :
    Wkp volume Ω 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ω : Set ℝ))).comp
    (Wkp.iteratedGradientL 1)

private lemma realSecondDerivL_apply_ae {Ω : Opens ℝ} (u : Wkp volume Ω 2 2) :
    (realSecondDerivL Ω u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  rw [realSecondDerivL, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (p := 2)
    (μ := volume.restrict (Ω : Set ℝ)) (Wkp.iteratedGradient 1 u)

/-- Continuous `ℂ`-linear second derivative `W^{2,2}(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)` on `Ω ⊆ ℝ`. -/
def secondDerivL (Ω : Opens ℝ) :
    W22Complex volume Ω →L[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) where
  toFun u :=
    W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω u.re) +
      W12Complex.iMulOfRealLpCLM volume Ω (realSecondDerivL Ω u.im)
  map_add' u v := by
    rw [re_add, im_add, map_add, map_add, map_add, map_add]
    abel
  map_smul' c u := by
    apply Lp.ext
    have hre1 : realSecondDerivL Ω (c • u).re =ᵐ[volume.restrict (Ω : Set ℝ)]
        fun x ↦ c.re * realSecondDerivL Ω u.re x - c.im * realSecondDerivL Ω u.im x := by
      rw [re_smul, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (c.re • realSecondDerivL Ω u.re)
          (c.im • realSecondDerivL Ω u.im),
        Lp.coeFn_smul c.re (realSecondDerivL Ω u.re),
        Lp.coeFn_smul c.im (realSecondDerivL Ω u.im)] with x hsub hs1 hs2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him1 : realSecondDerivL Ω (c • u).im =ᵐ[volume.restrict (Ω : Set ℝ)]
        fun x ↦ c.im * realSecondDerivL Ω u.re x + c.re * realSecondDerivL Ω u.im x := by
      rw [im_smul, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add (c.im • realSecondDerivL Ω u.re)
          (c.re • realSecondDerivL Ω u.im),
        Lp.coeFn_smul c.im (realSecondDerivL Ω u.re),
        Lp.coeFn_smul c.re (realSecondDerivL Ω u.im)] with x hadd hs3 hs4
      rw [hadd, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    let S (v : W22Complex volume Ω) :=
      W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω v.re) +
        W12Complex.iMulOfRealLpCLM volume Ω (realSecondDerivL Ω v.im)
    have hS (v : W22Complex volume Ω) : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
        S v x = (realSecondDerivL Ω v.re x : ℂ) + Complex.I * (realSecondDerivL Ω v.im x : ℂ) := by
      have h2 : ⇑(W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω v.re)) =ᵐ[
          volume.restrict (Ω : Set ℝ)] fun x ↦ (realSecondDerivL Ω v.re x : ℂ) :=
        Complex.ofRealCLM.coeFn_compLpL _
      filter_upwards [Lp.coeFn_add (W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω v.re))
          (W12Complex.iMulOfRealLpCLM volume Ω (realSecondDerivL Ω v.im)),
        h2, coeFn_iMulOfRealLpCLM_w22 (realSecondDerivL Ω v.im)] with x h1 h2' h3
      rw [h1, Pi.add_apply, h2', h3]
    filter_upwards [hS (c • u), Lp.coeFn_smul c (S u), hS u, hre1, him1] with
      x hcu hsm hu hr hi
    change S (c • u) x = (c • S u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    exact complex_smul_expand_w22 c (realSecondDerivL Ω u.re x) (realSecondDerivL Ω u.im x)
  cont :=
    ((W12Complex.ofRealLpCLM volume Ω).continuous.comp
      ((realSecondDerivL Ω).continuous.comp
        ((reL (mu := volume) (Omega := Ω)).continuous.congr fun u ↦ reL_apply u))).add
      ((W12Complex.iMulOfRealLpCLM volume Ω).continuous.comp
        ((realSecondDerivL Ω).continuous.comp
          ((imL (mu := volume) (Omega := Ω)).continuous.congr fun u ↦ imL_apply u)))

/-- Complex second weak derivative `u_{xx} ∈ L²(Ω; ℂ)` of `u ∈ W^{2,2}(Ω; ℂ)`. -/
def secondDeriv {Ω : Opens ℝ} (u : W22Complex volume Ω) :
    Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  secondDerivL Ω u

@[grind =] theorem secondDerivL_apply {Ω : Opens ℝ} (u : W22Complex volume Ω) :
    secondDerivL Ω u = secondDeriv u := rfl

theorem secondDeriv_apply_ae {Ω : Opens ℝ} (u : W22Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      secondDeriv u x = (Wkp.iteratedGradient 1 u.re x 1 : ℂ) +
        Complex.I * (Wkp.iteratedGradient 1 u.im x 1 : ℂ) := by
  change ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
    (W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω u.re) +
      W12Complex.iMulOfRealLpCLM volume Ω (realSecondDerivL Ω u.im)) x = _
  have h2 : ⇑(W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω u.re)) =ᵐ[
      volume.restrict (Ω : Set ℝ)] fun x ↦ (realSecondDerivL Ω u.re x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL _
  filter_upwards [Lp.coeFn_add (W12Complex.ofRealLpCLM volume Ω (realSecondDerivL Ω u.re))
      (W12Complex.iMulOfRealLpCLM volume Ω (realSecondDerivL Ω u.im)),
    h2, coeFn_iMulOfRealLpCLM_w22 (realSecondDerivL Ω u.im),
    realSecondDerivL_apply_ae u.re, realSecondDerivL_apply_ae u.im] with x hadd hr hi hr2 hi2
  rw [hadd, Pi.add_apply, hr, hi, hr2, hi2]

theorem secondDeriv_conj_ae {Ω : Opens ℝ} (u : W22Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ), secondDeriv u.conj x = star (secondDeriv u x) := by
  have hneg : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      Wkp.iteratedGradient 1 (-u.im) x 1 = -(Wkp.iteratedGradient 1 u.im x 1) := by
    have hL : Wkp.iteratedGradient 1 (-u.im) = -Wkp.iteratedGradient 1 u.im := by
      simp only [← Wkp.iteratedGradientL_apply, map_neg]
    filter_upwards [Lp.coeFn_neg (Wkp.iteratedGradient 1 u.im)] with x hx
    rw [hL, hx]; rfl
  filter_upwards [secondDeriv_apply_ae u.conj, secondDeriv_apply_ae u, hneg] with x h1 h2 hn
  rw [h1, re_conj, im_conj, hn, h2]
  apply Complex.ext <;> simp

/-- `secondDeriv u` is the `1`-directional weak derivative of `W12Complex.grad (lowerOrder u)`. -/
theorem hasWeakLineDerivOn_grad {Ω : Opens ℝ} (u : W22Complex volume Ω) :
    HasWeakLineDerivOn volume Ω (W12Complex.grad (lowerOrder u)) (secondDeriv u) 1 := by
  have hre : HasWeakLineDerivOn volume Ω (fun x ↦ (W1p.gradient (Wkp.lowerOrder 1 u.re) x : ℂ))
      (fun x ↦ (Wkp.iteratedGradient 1 u.re x 1 : ℂ)) 1 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u.re).clm_comp Complex.ofRealCLM
  have him : HasWeakLineDerivOn volume Ω
      (fun x ↦ Complex.I * (W1p.gradient (Wkp.lowerOrder 1 u.im) x : ℂ))
      (fun x ↦ Complex.I * (Wkp.iteratedGradient 1 u.im x 1 : ℂ)) 1 := by
    let T : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
    simpa only [Function.comp_def, T, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, mul_comm] using
      (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u.im).clm_comp T
  have hgrad_eq : (fun x ↦ (W1p.gradient (Wkp.lowerOrder 1 u.re) x : ℂ)) +
      (fun x ↦ Complex.I * (W1p.gradient (Wkp.lowerOrder 1 u.im) x : ℂ)) =ᵐ[
        volume.restrict (Ω : Set ℝ)] W12Complex.grad (lowerOrder u) := by
    filter_upwards [W12Complex.grad_apply_ae (lowerOrder u)] with x hx
    rw [Pi.add_apply, hx, re_lowerOrder, im_lowerOrder]
  have hsd_eq : (fun x ↦ (Wkp.iteratedGradient 1 u.re x 1 : ℂ)) +
      (fun x ↦ Complex.I * (Wkp.iteratedGradient 1 u.im x 1 : ℂ)) =ᵐ[
        volume.restrict (Ω : Set ℝ)] secondDeriv u := by
    filter_upwards [secondDeriv_apply_ae u] with x hx
    rw [Pi.add_apply, hx]
  exact ((hre.add him).congr_ae hgrad_eq).congr_ae_deriv hsd_eq

/-- Continuous `ℂ`-linear first-derivative map `W^{2,2}(a, b; ℂ) →L[ℂ] W^{1,2}(a, b; ℂ)`. -/
def derivW12L (a b : ℝ) :
    W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩ →L[ℂ] W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩ where
  toFun u := W12Complex.mk (Wkp.derivW1pL a b 2 u.re) (Wkp.derivW1pL a b 2 u.im)
  map_add' u v := by
    apply W12Complex.ext
    · rw [W12Complex.re_mk, W12Complex.re_add, W12Complex.re_mk, W12Complex.re_mk,
        re_add, map_add]
    · rw [W12Complex.im_mk, W12Complex.im_add, W12Complex.im_mk, W12Complex.im_mk,
        im_add, map_add]
  map_smul' c u := by
    apply W12Complex.ext_value
    apply Lp.ext
    have hval (w : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
        W12Complex.value (W12Complex.mk (Wkp.derivW1pL a b 2 w.re) (Wkp.derivW1pL a b 2 w.im)) =
          W12Complex.grad (lowerOrder w) := by
      apply Lp.ext
      filter_upwards [W12Complex.value_apply_ae _, W12Complex.grad_apply_ae (lowerOrder w)] with
        x h1 h2
      rw [h1, W12Complex.re_mk, W12Complex.im_mk, Wkp.value_derivW1pL, Wkp.value_derivW1pL,
        re_lowerOrder, im_lowerOrder] at *
      exact h2.symm
    have hsm1 : W12Complex.value (c •
          W12Complex.mk (Wkp.derivW1pL a b 2 u.re) (Wkp.derivW1pL a b 2 u.im)) =
        c • W12Complex.value (W12Complex.mk (Wkp.derivW1pL a b 2 u.re)
          (Wkp.derivW1pL a b 2 u.im)) := by
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    have hval_c := hval (c • u)
    rw [hval_c, RingHom.id_apply, hsm1, hval u, ← W12Complex.gradL_apply, ← W12Complex.gradL_apply,
      ← lowerOrderL_apply, ← lowerOrderL_apply, map_smul, map_smul]
  cont := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt, W12Complex.tendsto_iff_re_im]
    have hre : Tendsto (fun i : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩ ↦
        Wkp.derivW1pL a b 2 (reL i)) (𝓝 u) (𝓝 (Wkp.derivW1pL a b 2 (reL u))) :=
      ((Wkp.derivW1pL a b 2).continuous.comp
        (reL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)).continuous).tendsto u
    have him : Tendsto (fun i : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩ ↦
        Wkp.derivW1pL a b 2 (imL i)) (𝓝 u) (𝓝 (Wkp.derivW1pL a b 2 (imL u))) :=
      ((Wkp.derivW1pL a b 2).continuous.comp
        (imL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)).continuous).tendsto u
    have hre_eq : (fun i : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩ ↦
        (W12Complex.mk (Wkp.derivW1pL a b 2 i.re) (Wkp.derivW1pL a b 2 i.im)).re) =
        fun i ↦ Wkp.derivW1pL a b 2 (reL i) :=
      funext fun i ↦ by rw [W12Complex.re_mk, reL_apply]
    have him_eq : (fun i : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩ ↦
        (W12Complex.mk (Wkp.derivW1pL a b 2 i.re) (Wkp.derivW1pL a b 2 i.im)).im) =
        fun i ↦ Wkp.derivW1pL a b 2 (imL i) :=
      funext fun i ↦ by rw [W12Complex.im_mk, imL_apply]
    exact ⟨by rw [hre_eq, congrFun hre_eq u]; exact hre,
      by rw [him_eq, congrFun him_eq u]; exact him⟩

@[grind =] theorem re_derivW12L (a b : ℝ)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (derivW12L a b u).re = Wkp.derivW1pL a b 2 u.re := rfl

@[grind =] theorem im_derivW12L (a b : ℝ)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (derivW12L a b u).im = Wkp.derivW1pL a b 2 u.im := rfl

/-- The `W^{1,2}` derivative of `u ∈ W^{2,2}(a, b; ℂ)` has value equal to `W12Complex.grad
(lowerOrder u)`. -/
@[grind =]
theorem value_derivW12L (a b : ℝ) (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    W12Complex.value (derivW12L a b u) = W12Complex.grad (lowerOrder u) := by
  apply Lp.ext
  filter_upwards [W12Complex.value_apply_ae (derivW12L a b u),
    W12Complex.grad_apply_ae (lowerOrder u)] with x h1 h2
  rw [h1]
  change (W1p.value (Wkp.derivW1pL a b 2 u.re) x : ℂ) +
      Complex.I * (W1p.value (Wkp.derivW1pL a b 2 u.im) x : ℂ) = _
  rw [Wkp.value_derivW1pL, Wkp.value_derivW1pL, ← re_lowerOrder, ← im_lowerOrder, h2]

/-- The `W^{1,2}` weak derivative of `derivW12L a b u` is `secondDeriv u`. -/
@[grind =]
theorem grad_derivW12L (a b : ℝ) (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    W12Complex.grad (derivW12L a b u) = secondDeriv u := by
  apply Lp.ext
  filter_upwards [W12Complex.grad_apply_ae (derivW12L a b u), secondDeriv_apply_ae u,
    Wkp.gradient_derivW1pL_ae u.re, Wkp.gradient_derivW1pL_ae u.im] with x h1 h2 hr hi
  rw [h1]
  change (W1p.gradient (Wkp.derivW1pL a b 2 u.re) x : ℂ) +
      Complex.I * (W1p.gradient (Wkp.derivW1pL a b 2 u.im) x : ℂ) = _
  rw [hr, hi, h2]

/-- Continuous representative on `[a, b]` of the first derivative of `u ∈ W^{2,2}(a, b; ℂ)`. -/
def derivIntervalRepresentativeL {a b : ℝ} (hab : a < b) :
    W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩ →L[ℂ] C(Icc a b, ℂ) :=
  (W12Complex.intervalRepresentativeL hab).comp (derivW12L a b)

/-- Continuous representative on `[a, b]` of the first derivative of `u ∈ W^{2,2}(a, b; ℂ)`. -/
def derivIntervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) : C(Icc a b, ℂ) :=
  derivIntervalRepresentativeL hab u

@[grind =] theorem derivIntervalRepresentativeL_apply {a b : ℝ} (hab : a < b)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    derivIntervalRepresentativeL hab u = derivIntervalRepresentative hab u := rfl

/-- Almost everywhere on `(a, b)`, `W12Complex.grad (lowerOrder u)` agrees with the continuous
derivative representative `derivIntervalRepresentative hab u`. -/
theorem grad_lowerOrder_ae_eq_derivIntervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    W12Complex.grad (lowerOrder u) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ derivIntervalRepresentative hab u (projIcc a b hab.le t) := by
  rw [← value_derivW12L a b u]
  exact W12Complex.value_ae_eq_intervalRepresentative hab (derivW12L a b u)

/-- Classical differentiability of the canonical continuous representative of `u ∈ W^{2,2}(a, b; ℂ)`
at every interior point `x ∈ (a, b)`. -/
theorem hasDerivAt_intervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt
      (fun t ↦ W12Complex.intervalRepresentative hab (lowerOrder u) (projIcc a b hab.le t))
      (derivIntervalRepresentative hab u ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  have hre := Wkp.hasDerivAt_intervalRepresentativeL hab u.re hx
  have him := Wkp.hasDerivAt_intervalRepresentativeL hab u.im hx
  have hre_c : HasDerivAt
      (fun t ↦ (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u.re)
        (projIcc a b hab.le t) : ℂ))
      (Wkp.derivIntervalRepresentativeL hab u.re ⟨x, Ioo_subset_Icc_self hx⟩ : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hre
  have him_c : HasDerivAt
      (fun t ↦ Complex.I * (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u.im)
        (projIcc a b hab.le t) : ℂ))
      (Complex.I * (Wkp.derivIntervalRepresentativeL hab u.im ⟨x, Ioo_subset_Icc_self hx⟩ : ℂ))
      x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x him).const_mul Complex.I
  refine ((hre_c.add him_c).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · apply Complex.ext
    · simp [W12Complex.re_intervalRepresentative_apply, re_lowerOrder]
    · simp [W12Complex.im_intervalRepresentative_apply, im_lowerOrder]
  · change _ = W12Complex.intervalRepresentative hab (derivW12L a b u) ⟨x, Ioo_subset_Icc_self hx⟩
    apply Complex.ext
    · rw [W12Complex.re_intervalRepresentative_apply, re_derivW12L,
        ← Wkp.derivIntervalRepresentativeL_def]
      simp
    · rw [W12Complex.im_intervalRepresentative_apply, im_derivW12L,
        ← Wkp.derivIntervalRepresentativeL_def]
      simp

/-- Promote `u ∈ W^{1,2}(Ω; ℂ)` to `W^{2,2}(Ω; ℂ)` whenever `W12Complex.grad u` has an `L²` weak
line derivative `g`. -/
theorem exists_of_grad_hasWeakLineDerivOn {Ω : Opens ℝ} (u : W12Complex volume Ω)
    (g : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)))
    (hg : HasWeakLineDerivOn volume Ω (W12Complex.grad u) g 1) :
    ∃ U : W22Complex volume Ω, lowerOrder U = u ∧ secondDeriv U = g := by
  have hreal (w : W1p volume Ω 2) (gw : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)))
      (hgw : HasWeakLineDerivOn volume Ω (W1p.gradient w) gw 1) :
      ∃ W : Wkp volume Ω 2 2, Wkp.lowerOrder 1 W = w ∧
        (fun x ↦ Wkp.iteratedGradient 1 W x 1) =ᵐ[volume.restrict (Ω : Set ℝ)] gw := by
    let b := stdOrthonormalBasis ℝ ℝ
    have hcomp : ∀ i j : Fin (Module.finrank ℝ ℝ), ∃ d : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient w x, b j⟫_ℝ) d (b i) := by
      intro i j
      let α : ℝ := b j
      let β : ℝ := b i
      refine ⟨(α * β) • gw, ?_⟩
      have h1 : (fun x ↦ ⟪W1p.gradient w x, b j⟫_ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)]
          fun x ↦ α * W1p.gradient w x :=
        Eventually.of_forall fun x ↦ by simp [α]
      have h2 : HasWeakLineDerivOn volume Ω (fun x ↦ α * W1p.gradient w x)
          (fun x ↦ α * (β • gw x)) (b i) := by
        rw [show b i = β • (1 : ℝ) by simp [β]]
        exact (hgw.smul_direction β).clm_comp (ContinuousLinearMap.mul ℝ ℝ α)
      refine (h2.congr_ae (by filter_upwards [h1] with x hx; exact hx.symm)).congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_smul (α * β) gw] with x hx
      rw [hx]; simp [α, β, smul_eq_mul]; ring
    obtain ⟨W, hW⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w b hcomp
    have hweak_g : HasWeakLineDerivOn volume Ω (W1p.gradient w)
        (fun x ↦ Wkp.iteratedGradient 1 W x 1) 1 := by
      simpa only [hW] using Wkp.hasWeakLineDerivOn_gradient_lowerOrder W
    exact ⟨W, hW, hweak_g.ae_eq hgw⟩
  let gRe : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    Complex.reCLM.compLpL 2 (volume.restrict (Ω : Set ℝ)) g
  let gIm : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    Complex.imCLM.compLpL 2 (volume.restrict (Ω : Set ℝ)) g
  have hgRe_w : HasWeakLineDerivOn volume Ω (W1p.gradient u.re) gRe 1 := by
    have h1 := (hg.congr_ae (W12Complex.grad_apply_ae u)).clm_comp Complex.reCLM
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards with x; simp
    · filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ω : Set ℝ)) g]
        with x hx
      exact hx.symm
  have hgIm_w : HasWeakLineDerivOn volume Ω (W1p.gradient u.im) gIm 1 := by
    have h1 := (hg.congr_ae (W12Complex.grad_apply_ae u)).clm_comp Complex.imCLM
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards with x; simp
    · filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ω : Set ℝ)) g]
        with x hx
      exact hx.symm
  obtain ⟨URe, hURe_lo, hURe_d⟩ := hreal u.re gRe hgRe_w
  obtain ⟨UIm, hUIm_lo, hUIm_d⟩ := hreal u.im gIm hgIm_w
  refine ⟨mk URe UIm, by ext <;> simp [hURe_lo, hUIm_lo], Lp.ext ?_⟩
  filter_upwards [secondDeriv_apply_ae (mk URe UIm), hURe_d, hUIm_d,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ω : Set ℝ)) g,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ω : Set ℝ)) g]
    with x hx hr hi hgr hgi
  rw [hx, re_mk, im_mk, hr, hi, hgr, hgi, Complex.reCLM_apply, Complex.imCLM_apply,
    mul_comm Complex.I]
  exact Complex.re_add_im (g x)

/-- Every `g ∈ L²(a, b; ℂ)` (`a < b`) is the second weak derivative of some `U ∈ W^{2,2}(a, b; ℂ)`
whose first-order part lies in `W^{1,2}_0(a, b; ℂ)`. -/
theorem exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq {a b : ℝ} (hab : a < b)
    (g : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    ∃ U : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩,
      lowerOrder U ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ ∧ secondDeriv U = g := by
  let gRe : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Complex.reCLM.compLpL 2 (volume.restrict (Ioo a b)) g
  let gIm : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Complex.imCLM.compLpL 2 (volume.restrict (Ioo a b)) g
  obtain ⟨URe, hURe0, hURe_d⟩ :=
    Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
      (a := a) (b := b) (p := 2) ENNReal.ofNat_ne_top hab (Lp.memLp gRe)
  obtain ⟨UIm, hUIm0, hUIm_d⟩ :=
    Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
      (a := a) (b := b) (p := 2) ENNReal.ofNat_ne_top hab (Lp.memLp gIm)
  refine ⟨mk URe UIm, ?_, Lp.ext ?_⟩
  · rw [mem_w12ZeroSubmodule_iff, re_lowerOrder, im_lowerOrder, re_mk, im_mk,
      ← Wkp.firstOrder_one URe, ← Wkp.firstOrder_one UIm]
    exact ⟨hURe0, hUIm0⟩
  · filter_upwards [secondDeriv_apply_ae (mk URe UIm), hURe_d, hUIm_d,
      Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) g,
      Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) g]
      with x hx hr hi hgr hgi
    rw [hx, re_mk, im_mk, hr, hi, hgr, hgi, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I]
    exact Complex.re_add_im (g x)

end OneDimW22

section Witnesses

/-- Positive witness: there exists a nonzero element of `W^{2,2}(0, 1; ℂ) ∩ W^{1,2}_0(0, 1; ℂ)`
with nonzero second weak derivative. -/
theorem exists_nonzero_w22Complex_w12Zero_unitInterval :
    ∃ U : W22Complex volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩,
      W22Complex.lowerOrder U ∈ w12ZeroSubmodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ∧
        W22Complex.secondDeriv U ≠ 0 ∧ W22Complex.lowerOrder U ≠ 0 := by
  let f : ℝ → ℂ := fun _ ↦ (1 : ℂ)
  have hf_mem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isInL2Interval_iff.mp (isInH1Interval_one 0 1).isInL2Interval
  let g : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hf_mem.toLp f
  obtain ⟨U, hU0, hUd⟩ :=
    W22Complex.exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq zero_lt_one g
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hg_val : ⇑g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := MemLp.coeFn_toLp hf_mem
    have h1 : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℂ) :=
      hg_val.symm.trans (hg0 ▸ Lp.coeFn_zero ℂ 2 _)
    have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, _⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact one_ne_zero hx0
  refine ⟨U, hU0, by rwa [hUd], ?_⟩
  intro hlo
  have hd0 : W22Complex.secondDeriv U = 0 := by
    rw [← W22Complex.grad_derivW12L 0 1 U]
    have hderiv0 : W22Complex.derivW12L 0 1 U = 0 := by
      apply W12Complex.ext_value
      rw [W22Complex.value_derivW12L, hlo, ← W12Complex.gradL_apply, ← W12Complex.valueL_apply,
        map_zero, map_zero]
    rw [hderiv0, ← W12Complex.gradL_apply, map_zero]
  exact hg_ne (hUd.symm.trans hd0)

end Witnesses

end Sobolev.W22Complex

end ComplexW22Space

end
