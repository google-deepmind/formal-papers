module

public import PaperLib.Analysis.Fourier.PeriodicHelmholtz.UnitCircleKernel
public import PaperLib.Analysis.TorusSobolev.RealCircleOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Monomial

/-!
# One-Dimensional Periodic Sobolev Calculus on the Unit Circle

This module develops one-dimensional periodic Sobolev calculus on
`UnitAddTorus.PeriodicSobolev 1 1 m` ($H^m_{\mathrm{per}}([0, 1])$):

1. Canonical $C^{m-1}$ $1$-periodic representatives `UnitAddTorus.PeriodicSobolev.evalLift`,
   uniform derivative bounds, classical periodic Rolle and integration-by-parts identities,
   contraction/isometry bounds, `toLower` and `freqTrunc` compatibility for `derivL`,
   `helmholtzL`, and `helmholtzInvL`, and the bridge to `Fourier.unitHelmholtzConv`.
2. Banach algebra multiplication `UnitAddTorus.PeriodicSobolev.mul` on $H^m_{\mathrm{per}}([0, 1])$
   for $m \ge 1$, with pointwise compatibility, submultiplicative norm bound, Leibniz rule,
   constant elements, and powers.
3. Non-vacuity and exact trigonometric mode witnesses in $H^2_{\mathrm{per}}([0, 1])$.

## Main declarations

* `UnitAddTorus.PeriodicSobolev.evalLift`, `UnitAddTorus.PeriodicSobolev.evalLift_def`,
  `UnitAddTorus.PeriodicSobolev.evalLift_apply`,
  `UnitAddTorus.PeriodicSobolev.periodic_evalLift`,
  `UnitAddTorus.PeriodicSobolev.contDiff_evalLift`,
  `UnitAddTorus.PeriodicSobolev.continuous_evalLift`,
  `UnitAddTorus.PeriodicSobolev.unitCircleToL2_evalLift`,
  `UnitAddTorus.PeriodicSobolev.evalLift_ae_eq`,
  `UnitAddTorus.PeriodicSobolev.exists_norm_iteratedDeriv_evalLift_le`,
  `UnitAddTorus.PeriodicSobolev.exists_norm_evalLift_le`:
  smooth $1$-periodic representatives and uniform $C^{m-1}$ derivative bounds.
* `UnitAddTorus.periodic_rolle`, `UnitAddTorus.periodic_integral_deriv_eq_zero`,
  `UnitAddTorus.periodic_integral_mul_deriv_eq_neg`,
  `UnitAddTorus.PeriodicSobolev.norm_derivL_le`,
  `UnitAddTorus.PeriodicSobolev.toLower_derivL`,
  `UnitAddTorus.PeriodicSobolev.inner_toL2_derivL_eq`,
  `UnitAddTorus.PeriodicSobolev.inner_toL2_eq_integral_evalLift`,
  `UnitAddTorus.PeriodicSobolev.integral_evalLift_derivL_eq_zero`,
  `UnitAddTorus.PeriodicSobolev.hasDerivAt_evalLift`,
  `UnitAddTorus.PeriodicSobolev.deriv_evalLift`,
  `UnitAddTorus.PeriodicSobolev.helmholtzL_eq_sub_derivL_comp`,
  `UnitAddTorus.PeriodicSobolev.helmholtzL_helmholtzInvL`,
  `UnitAddTorus.PeriodicSobolev.helmholtzInvL_helmholtzL`,
  `UnitAddTorus.PeriodicSobolev.norm_helmholtzL`,
  `UnitAddTorus.PeriodicSobolev.norm_helmholtzInvL`,
  `UnitAddTorus.PeriodicSobolev.evalLift_helmholtzInvL`,
  `UnitAddTorus.PeriodicSobolev.evalLift_derivL_helmholtzInvL`,
  `UnitAddTorus.PeriodicSobolev.evalLift_helmholtzL`:
  classical periodic calculus, spectral differentiation, and Helmholtz operator bridges.
* `UnitAddTorus.PeriodicSobolev.mul`, `UnitAddTorus.PeriodicSobolev.val_mul`,
  `UnitAddTorus.PeriodicSobolev.evalLift_mul`, `UnitAddTorus.PeriodicSobolev.norm_mul_le`,
  `UnitAddTorus.PeriodicSobolev.derivL_mul`, `UnitAddTorus.PeriodicSobolev.mul_toLower`,
  `UnitAddTorus.PeriodicSobolev.const`, `UnitAddTorus.PeriodicSobolev.mulPow`:
  Banach algebra multiplication, Leibniz rule, constants, and powers on
  $H^m_{\mathrm{per}}([0, 1])$ ($m \ge 1$).
* `UnitAddTorus.PeriodicSobolev.witness_oneDimCalculus_modes`:
  concrete trigonometric mode and multiplication witnesses.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval Real

namespace UnitAddTorus

/-! ### 1. Smooth Periodic Representatives and Spectral Operators -/

section SmoothRepresentatives

private lemma supercrit_one_dim {m : ℕ} (hm : 1 ≤ m) :
    ((m - 1 : ℕ) : ℝ) + (Fintype.card (Fin 1) : ℝ) / 2 < (m : ℝ) := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ) := Nat.cast_sub hm
  simp only [Fintype.card_fin, Nat.cast_one] at hm1 ⊢; linarith

private lemma half_lt_nat {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card (Fin 1) : ℝ) / 2 < (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  simp only [Fintype.card_fin, Nat.cast_one]; linarith

private lemma coe_add_one_unitAddCircle (x : ℝ) :
    ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  simp

private lemma unitAddTorus_finOne_eq_coe_out (z : UnitAddTorus (Fin 1)) :
    z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
  ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm

private lemma iteratedDeriv_comp_pi {j : ℕ} {h : (Fin 1 → ℝ) → ℝ} (hh : ContDiff ℝ j h)
    (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ h (fun _ : Fin 1 ↦ t)) x =
      iteratedFDeriv ℝ j h (fun _ : Fin 1 ↦ x) (fun _ : Fin j ↦ fun _ : Fin 1 ↦ (1 : ℝ)) := by
  induction j generalizing h x with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ j ih =>
    let e₀ : Fin 1 → ℝ := fun _ ↦ 1
    let g : (Fin 1 → ℝ) → ℝ := fun y ↦ iteratedFDeriv ℝ j h y (fun _ : Fin j ↦ e₀)
    have hcd_j : ContDiff ℝ 1 (iteratedFDeriv ℝ j h) :=
      hh.iteratedFDeriv_right (m := 1) (by exact_mod_cast (by omega : 1 + j ≤ j + 1))
    have hcd_g : ContDiff ℝ 1 g :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ (Fin 1 → ℝ)) ℝ
        (fun _ ↦ e₀)).contDiff.comp hcd_j
    have hfun : iteratedDeriv j (fun t : ℝ ↦ h (fun _ : Fin 1 ↦ t)) =
        fun t : ℝ ↦ g (fun _ : Fin 1 ↦ t) :=
      funext fun t ↦ ih (hh.of_le (by exact_mod_cast Nat.le_succ j)) t
    rw [iteratedDeriv_succ, hfun]
    let L : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
    have hlin : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) e₀ x := by
      simpa [L, e₀] using L.hasDerivAt (x := x)
    have hg_at : HasFDerivAt g (fderiv ℝ g (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ x) :=
      (hcd_g.differentiable one_ne_zero _).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (fun _ : Fin 1 ↦ t))
        (fderiv ℝ g (fun _ : Fin 1 ↦ x) e₀) x := by
      change HasDerivAt (g ∘ fun t : ℝ ↦ fun _ : Fin 1 ↦ t)
        (fderiv ℝ g (fun _ : Fin 1 ↦ x) e₀) x
      exact hg_at.comp_hasDerivAt x hlin
    rw [hcomp.deriv]
    have hfd : fderiv ℝ g (fun _ : Fin 1 ↦ x) e₀ =
        (fderiv ℝ (iteratedFDeriv ℝ j h) (fun _ : Fin 1 ↦ x) e₀) (fun _ : Fin j ↦ e₀) := by
      let ev : ((Fin 1 → ℝ) [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ (Fin 1 → ℝ)) ℝ (fun _ ↦ e₀)
      have hev : HasFDerivAt (ev ∘ iteratedFDeriv ℝ j h)
          (ev.comp (fderiv ℝ (iteratedFDeriv ℝ j h) (fun _ : Fin 1 ↦ x)))
          (fun _ : Fin 1 ↦ x) :=
        ev.hasFDerivAt.comp _ ((hcd_j.differentiable one_ne_zero _).hasFDerivAt)
      change fderiv ℝ (ev ∘ iteratedFDeriv ℝ j h) (fun _ : Fin 1 ↦ x) e₀ = _
      rw [hev.fderiv]; rfl
    rw [hfd, iteratedFDeriv_succ_apply_left]; congr 1

namespace PeriodicSobolev

/-- Canonical $C^{m-1}$ $1$-periodic representative on `ℝ` of `u : PeriodicSobolev 1 1 m`
(`1 ≤ m`), defined by evaluating `realSobolevRep u.toRealFracSobolev.val` along the covering map
`x ↦ (fun _ ↦ (x : UnitAddCircle))`. -/
def evalLift {m : ℕ} (_hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (x : ℝ) : ℝ :=
  realSobolevRep u.toRealFracSobolev.val (fun _ : Fin 1 ↦ (x : UnitAddCircle))

/-- Definitional unfolding of `PeriodicSobolev.evalLift`. -/
theorem evalLift_def {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    evalLift hm u = fun x : ℝ ↦
      realSobolevRep u.toRealFracSobolev.val (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by
  rfl

/-- Pointwise evaluation formula for `PeriodicSobolev.evalLift`. -/
@[grind =]
theorem evalLift_apply {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift hm u x =
      realSobolevRep u.toRealFracSobolev.val (fun _ : Fin 1 ↦ (x : UnitAddCircle)) := by
  rfl

/-- `evalLift hm u` is `1`-periodic on `ℝ`. -/
theorem periodic_evalLift {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    Function.Periodic (evalLift hm u) 1 := fun x ↦ by
  simp only [evalLift_apply, coe_add_one_unitAddCircle]

/-- `evalLift hm u` belongs to $C^{m-1}(\mathbb{R})$. -/
theorem contDiff_evalLift {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    ContDiff ℝ (m - 1 : ℕ) (evalLift hm u) := by
  have hrep := contDiff_realSobolevRep_lift (supercrit_one_dim hm) u.toRealFracSobolev.mem
  have hlin : ContDiff ℝ (m - 1 : ℕ) (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ).contDiff.of_le
      (mod_cast le_top)
  exact hrep.comp hlin

/-- `evalLift hm u` is continuous on `ℝ`. -/
theorem continuous_evalLift {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    Continuous (evalLift hm u) :=
  (contDiff_evalLift hm u).continuous

/-- `evalLift hm 0 = 0`. -/
@[simp]
theorem evalLift_zero {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    evalLift hm (0 : PeriodicSobolev 1 1 m) x = 0 := by
  rw [evalLift_apply, map_zero, RealFracSobolev.val_zero]
  simpa only [zero_smul, MulZeroClass.zero_mul] using
    realSobolevRep_smul (0 : ℝ) (0 : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))
      (fun _ : Fin 1 ↦ (x : UnitAddCircle))

/-- Additivity of `evalLift`. -/
theorem evalLift_add {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift hm (u + v) x = evalLift hm u x + evalLift hm v x := by
  have hs := half_lt_nat hm
  simp only [evalLift_apply, map_add, RealFracSobolev.val_add]
  exact realSobolevRep_add hs hs u.toRealFracSobolev.mem v.toRealFracSobolev.mem _

/-- Scalar homogeneity of `evalLift`. -/
theorem evalLift_smul {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (u : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift hm (c • u) x = c * evalLift hm u x := by
  simp only [evalLift_apply, map_smul, RealFracSobolev.val_smul]
  exact realSobolevRep_smul c u.toRealFracSobolev.val _

/-- Negation formula for `evalLift`. -/
theorem evalLift_neg {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift hm (-u) x = -evalLift hm u x := by
  rw [← neg_one_smul ℝ u, evalLift_smul]; ring

/-- Subtraction formula for `evalLift`. -/
theorem evalLift_sub {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift hm (u - v) x = evalLift hm u x - evalLift hm v x := by
  rw [sub_eq_add_neg, evalLift_add, evalLift_neg]; ring

/-- `evalLift` commutes with `PeriodicSobolev.toLower`. -/
@[simp]
theorem evalLift_toLower {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂)
    (u : PeriodicSobolev 1 1 m₂) (x : ℝ) :
    evalLift hm₁ (toLower h u) x = evalLift (hm₁.trans h) u x := by
  simp only [evalLift_apply, PeriodicSobolev.val_toRealFracSobolev, PeriodicSobolev.val_toLower]

private lemma unitCircleLift_periodic_evalLift {m : ℕ} (hm : 1 ≤ m)
    (u : PeriodicSobolev 1 1 m) (z : UnitAddTorus (Fin 1)) :
    Fourier.unitCircleLift (periodic_evalLift hm u) z =
      realSobolevRep u.toRealFracSobolev.val z := by
  rw [unitAddTorus_finOne_eq_coe_out z, Fourier.unitCircleLift_coe, evalLift_apply]

/-- Embedding `evalLift hm u` via `Fourier.unitCircleToL2` recovers `u.val` in
`Lp ℝ 2 (periodicBoxMeasure 1 1)`. -/
theorem unitCircleToL2_evalLift {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    Fourier.unitCircleToL2 (continuous_evalLift hm u) (periodic_evalLift hm u) = u.val := by
  have hae : Fourier.unitCircleLift (periodic_evalLift hm u) =ᵐ[volume]
      (u.toRealFracSobolev.val : UnitAddTorus (Fin 1) → ℝ) := by
    filter_upwards [realSobolevRep_ae_eq (half_lt_nat hm) u.toRealFracSobolev.mem] with z hz
    rw [unitCircleLift_periodic_evalLift, hz]
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [Fourier.torusCosCoeff_unitCircleToL2, torusCosCoeff_congr_ae hae k,
      PeriodicSobolev.val_toRealFracSobolev, torusCosCoeff_periodicL2ToVolCLE]
  · rw [Fourier.torusSinCoeff_unitCircleToL2, torusSinCoeff_congr_ae hae k,
      PeriodicSobolev.val_toRealFracSobolev, torusSinCoeff_periodicL2ToVolCLE]

/-- Almost-everywhere agreement of `evalLift hm u` with `u.val` on `UnitAddTorus (Fin 1)`. -/
theorem evalLift_ae_eq {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    (fun z : UnitAddTorus (Fin 1) ↦ evalLift hm u (Quotient.out (z 0))) =ᵐ[volume]
      u.val := by
  have h1 : (u.toRealFracSobolev.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] u.val := by
    rw [PeriodicSobolev.val_toRealFracSobolev]
    exact coeFn_periodicL2ToVolCLE zero_lt_one u.val
  have h2 := realSobolevRep_ae_eq (half_lt_nat hm) u.toRealFracSobolev.mem
  filter_upwards [h1, h2] with z hz1 hz2
  rw [← hz1, hz2, ← unitCircleLift_periodic_evalLift hm u z]
  conv_rhs => rw [unitAddTorus_finOne_eq_coe_out z, Fourier.unitCircleLift_coe]

private lemma unitCircleToL2_ae_eq {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) :
    ((periodicL2ToVolCLE 1 zero_lt_one (Fourier.unitCircleToL2 hc hper) :
        Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] Fourier.unitCircleLift hper := by
  let g : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨Fourier.unitCircleLift hper, Fourier.continuous_unitCircleLift hc hper⟩
  let G : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ g
  have hG_ae : (G : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] Fourier.unitCircleLift hper :=
    ContinuousMap.coeFn_toAEEqFun volume g
  have heq : periodicL2ToVolCLE 1 zero_lt_one (Fourier.unitCircleToL2 hc hper) = G := by
    refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_periodicL2ToVolCLE, Fourier.torusCosCoeff_unitCircleToL2,
        torusCosCoeff_congr_ae hG_ae k]
    · rw [torusSinCoeff_periodicL2ToVolCLE, Fourier.torusSinCoeff_unitCircleToL2,
        torusSinCoeff_congr_ae hG_ae k]
  have hcoe : ((periodicL2ToVolCLE 1 zero_lt_one (Fourier.unitCircleToL2 hc hper) :
      Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] (G : UnitAddTorus (Fin 1) → ℝ) := by
    rw [heq]
  exact hcoe.trans hG_ae

/-- Any continuous `1`-periodic function `f` whose `unitCircleToL2` class equals `u.val` agrees
everywhere on `ℝ` with `evalLift hm u`. -/
theorem evalLift_eq_of_unitCircleToL2_eq {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hc : Continuous f) (hper : Function.Periodic f 1)
    {u : PeriodicSobolev 1 1 m} (h : Fourier.unitCircleToL2 hc hper = u.val) (x : ℝ) :
    f x = evalLift hm u x := by
  have hg1 : Continuous (Fourier.unitCircleLift hper) := Fourier.continuous_unitCircleLift hc hper
  have hg2 : Continuous (Fourier.unitCircleLift (periodic_evalLift hm u)) :=
    Fourier.continuous_unitCircleLift (continuous_evalLift hm u) (periodic_evalLift hm u)
  have hl2_ae := unitCircleToL2_ae_eq hc hper
  have hev_ae := unitCircleToL2_ae_eq (continuous_evalLift hm u) (periodic_evalLift hm u)
  have heq_lp : periodicL2ToVolCLE 1 zero_lt_one (Fourier.unitCircleToL2 hc hper) =
      periodicL2ToVolCLE 1 zero_lt_one
        (Fourier.unitCircleToL2 (continuous_evalLift hm u) (periodic_evalLift hm u)) := by
    rw [h, unitCircleToL2_evalLift hm u]
  have hae : Fourier.unitCircleLift hper =ᵐ[volume]
      Fourier.unitCircleLift (periodic_evalLift hm u) := by
    have hcoe : ((periodicL2ToVolCLE 1 zero_lt_one (Fourier.unitCircleToL2 hc hper) :
        Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
        UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        ((periodicL2ToVolCLE 1 zero_lt_one
          (Fourier.unitCircleToL2 (continuous_evalLift hm u) (periodic_evalLift hm u)) :
          Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
          UnitAddTorus (Fin 1) → ℝ) := by
      rw [heq_lp]
    exact hl2_ae.symm.trans (hcoe.trans hev_ae)
  have heq := congrFun ((hg1.ae_eq_iff_eq (μ := volume) hg2).mp hae)
    (fun _ : Fin 1 ↦ (x : UnitAddCircle))
  simpa only [Fourier.unitCircleLift_coe] using heq

/-- Injectivity of `evalLift hm` on `PeriodicSobolev 1 1 m` (`1 ≤ m`). -/
theorem evalLift_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (evalLift hm) := by
  intro u v huv; apply PeriodicSobolev.ext
  rw [← unitCircleToL2_evalLift hm u, ← unitCircleToL2_evalLift hm v]; congr 1

/-- Uniform $C^{m-1}$ derivative bounds on `evalLift hm u` in terms of `‖u‖`. -/
theorem exists_norm_iteratedDeriv_evalLift_le {m : ℕ} (hm : 1 ≤ m) :
    ∀ j ≤ m - 1, ∃ C > 0, ∀ (u : PeriodicSobolev 1 1 m) (x : ℝ),
      |iteratedDeriv j (evalLift hm u) x| ≤ C * ‖u‖ := by
  intro j hj
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_iteratedFDeriv_realSobolevRep_le (supercrit_one_dim hm) j hj
  refine ⟨C, hC_pos, fun u x ↦ ?_⟩
  let g : (Fin 1 → ℝ) → ℝ := fun y ↦
    realSobolevRep u.toRealFracSobolev.val (fun i ↦ (y i : UnitAddCircle))
  have hg_cd : ContDiff ℝ j g :=
    (contDiff_realSobolevRep_lift (supercrit_one_dim hm) u.toRealFracSobolev.mem).of_le
      (mod_cast hj)
  have hcomp : evalLift hm u = fun t : ℝ ↦ g (fun _ : Fin 1 ↦ t) := rfl
  let e₀ : Fin 1 → ℝ := fun _ ↦ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hle : ‖e₀‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; simp [e₀]
    exact le_antisymm hle (by simp [e₀])
  rw [hcomp, iteratedDeriv_comp_pi hg_cd x]
  calc
    |iteratedFDeriv ℝ j g (fun _ : Fin 1 ↦ x) (fun _ : Fin j ↦ e₀)|
        = ‖iteratedFDeriv ℝ j g (fun _ : Fin 1 ↦ x) (fun _ : Fin j ↦ e₀)‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ j g (fun _ : Fin 1 ↦ x)‖ * ∏ _ : Fin j, ‖e₀‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ j g (fun _ : Fin 1 ↦ x)‖ := by simp [he₀_norm]
    _ ≤ C * ‖u.toRealFracSobolev‖ := hC u.toRealFracSobolev (fun _ : Fin 1 ↦ x)
    _ ≤ C * ‖u‖ :=
        mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_toRealFracSobolev_le u) hC_pos.le

/-- Uniform $L^\infty$ bound on `evalLift hm u` in terms of `‖u‖`. -/
theorem exists_norm_evalLift_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ (u : PeriodicSobolev 1 1 m) (x : ℝ), |evalLift hm u x| ≤ C * ‖u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedDeriv_evalLift_le hm 0 (Nat.zero_le _)
  refine ⟨C, hC_pos, fun u x ↦ ?_⟩
  simpa only [iteratedDeriv_zero] using hC u x

/-- Continuous pointwise evaluation functional `PeriodicSobolev 1 1 m →L[ℝ] ℝ` at `x`
for `1 ≤ m`. -/
def evalCLM {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : PeriodicSobolev 1 1 m →L[ℝ] ℝ :=
  (RealFracSobolev.evalCLM (half_lt_nat hm) (fun _ : Fin 1 ↦ (x : UnitAddCircle))).comp
    toRealFracSobolev

@[simp, grind =]
theorem evalCLM_apply {m : ℕ} (hm : 1 ≤ m) (x : ℝ) (u : PeriodicSobolev 1 1 m) :
    evalCLM hm x u = evalLift hm u x := by
  simp [evalCLM, evalLift_apply]

end PeriodicSobolev

/-- **Periodic Rolle's theorem**: every differentiable `1`-periodic function `f : ℝ → ℝ` has a
critical point in `(0, 1)`. -/
theorem periodic_rolle {f : ℝ → ℝ} (hper : Function.Periodic f 1) (hd : Differentiable ℝ f) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, deriv f ξ = 0 := by
  have h10 : f 0 = f 1 := by simpa using (hper 0).symm
  exact exists_deriv_eq_zero zero_lt_one hd.continuous.continuousOn h10

/-- The integral over `[0, 1]` of the derivative of a $C^1$ `1`-periodic function vanishes. -/
theorem periodic_integral_deriv_eq_zero {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hcd : ContDiff ℝ 1 f) : ∫ x in (0 : ℝ)..1, deriv f x = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (hcd.differentiable one_ne_zero x))
    ((hcd.continuous_deriv le_rfl).intervalIntegrable 0 1)]
  have h10 : f 1 = f 0 := by simpa using hper 0
  linarith

/-- **Periodic integration by parts** on `[0, 1]` for $C^1$ `1`-periodic functions. -/
theorem periodic_integral_mul_deriv_eq_neg {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hg_per : Function.Periodic g 1)
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..1, f x * deriv g x = -∫ x in (0 : ℝ)..1, deriv f x * g x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hf_cd.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasDerivAt)
    ((hf_cd.continuous_deriv le_rfl).intervalIntegrable 0 1)
    ((hg_cd.continuous_deriv le_rfl).intervalIntegrable 0 1)
  have hf10 : f 1 = f 0 := by simpa using hf_per 0
  have hg10 : g 1 = g 0 := by simpa using hg_per 0
  rw [hf10, hg10, sub_self, zero_sub] at hibp
  exact hibp

namespace PeriodicSobolev

private lemma periodicFreqSq_one_dim (k : Fin 1 → ℤ) :
    periodicFreqSq 1 k = (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by
  rw [periodicFreqSq_def]; simp [Finset.univ_unique, Fin.default_eq_zero]

/-- Contraction norm bound `‖derivL m u‖ ≤ ‖u‖`. -/
theorem norm_derivL_le (m : ℕ) (u : PeriodicSobolev 1 1 (m + 1)) :
    ‖derivL m u‖ ≤ ‖u‖ := by
  have hsq : ‖derivL m u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (derivL m u)) (hasSum_norm_sq u)
    simp only [torusCosCoeff_derivL, torusSinCoeff_derivL, one_pow, one_mul]
    have hfreq : periodicFreqSq 1 k ≤ 1 + periodicFreqSq 1 k := le_add_of_nonneg_left zero_le_one
    have hw : 0 ≤ (1 + periodicFreqSq 1 k) ^ m := (one_add_periodicFreqSq_pow_pos 1 m k).le
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      (1 + periodicFreqSq 1 k) ^ m *
          ((-(2 * Real.pi * (k 0 : ℝ)) * torusSinCoeff u.val k) ^ 2 +
            ((2 * Real.pi * (k 0 : ℝ)) * torusCosCoeff u.val k) ^ 2)
          = (1 + periodicFreqSq 1 k) ^ m * periodicFreqSq 1 k *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
            rw [periodicFreqSq_one_dim]; ring
      _ ≤ (1 + periodicFreqSq 1 k) ^ m * (1 + periodicFreqSq 1 k) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfreq hw) hcs
      _ = (1 + periodicFreqSq 1 k) ^ (m + 1) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
            rw [pow_succ]; ring
  nlinarith [norm_nonneg (derivL m u), norm_nonneg u]

/-- Compatibility of `PeriodicSobolev.derivL` with `PeriodicSobolev.toLower`. -/
theorem toLower_derivL {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev 1 1 (m₂ + 1)) :
    toLower h (derivL m₂ u) = derivL m₁ (toLower (Nat.add_le_add_right h 1) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [val_toLower]
  · simp [val_toLower]

/-- `L²` skew-adjointness of `PeriodicSobolev.derivL`. -/
theorem inner_toL2_derivL_eq {m₁ m₂ : ℕ} (u : PeriodicSobolev 1 1 (m₁ + 1))
    (v : PeriodicSobolev 1 1 (m₂ + 1)) :
    ⟪toL2 (derivL m₁ u), toL2 v⟫_ℝ = -⟪toL2 u, toL2 (derivL m₂ v)⟫_ℝ := by
  simp only [toL2_apply]
  refine ((hasSum_inner_periodicBoxMeasure one_pos (derivL m₁ u).val v.val).congr_fun
    fun k ↦ ?_).unique (hasSum_inner_periodicBoxMeasure one_pos u.val (derivL m₂ v).val).neg
  simp only [pow_one, one_mul, torusCosCoeff_derivL, torusSinCoeff_derivL]; ring

private lemma integral_unitAddTorus_finOne_eq_intervalIntegral (g : UnitAddTorus (Fin 1) → ℝ) :
    ∫ z : UnitAddTorus (Fin 1), g z = ∫ x in (0 : ℝ)..1, g (fun _ ↦ (x : UnitAddCircle)) := by
  have h1 : ∫ z : UnitAddTorus (Fin 1), g z = ∫ b : UnitAddCircle, g (fun _ ↦ b) :=
    ((volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.integral_comp' g).symm
  rw [h1, ← UnitAddCircle.intervalIntegral_preimage 0 (fun b : UnitAddCircle ↦ g (fun _ ↦ b)),
    zero_add]

/-- `L²` inner product equals the interval integral of `evalLift` products. -/
theorem inner_toL2_eq_integral_evalLift {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (u : PeriodicSobolev 1 1 m₁) (v : PeriodicSobolev 1 1 m₂) :
    ⟪toL2 u, toL2 v⟫_ℝ = ∫ x in (0 : ℝ)..1, evalLift hm₁ u x * evalLift hm₂ v x := by
  have hae : (fun z : UnitAddTorus (Fin 1) ↦ evalLift hm₁ u (Quotient.out (z 0)) *
      evalLift hm₂ v (Quotient.out (z 0))) =ᵐ[volume]
      fun z : UnitAddTorus (Fin 1) ↦ u.val z * v.val z :=
    (evalLift_ae_eq hm₁ u).mul (evalLift_ae_eq hm₂ v)
  rw [toL2_apply, toL2_apply, L2.inner_def,
    integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show (∫ z : UnitAddTorus (Fin 1), v.val z * u.val z) =
      ∫ z : UnitAddTorus (Fin 1), u.val z * v.val z from
    integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)]
  rw [← integral_congr_ae hae]
  have hlift : (fun z : UnitAddTorus (Fin 1) ↦
      evalLift hm₁ u (Quotient.out (z 0)) * evalLift hm₂ v (Quotient.out (z 0))) =
      fun z : UnitAddTorus (Fin 1) ↦
        Fourier.unitCircleLift ((periodic_evalLift hm₁ u).mul (periodic_evalLift hm₂ v)) z := by
    ext z
    conv_rhs => rw [unitAddTorus_finOne_eq_coe_out z, Fourier.unitCircleLift_coe]
    rfl
  rw [hlift, integral_unitAddTorus_finOne_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Fourier.unitCircleLift_coe]; rfl

/-- Pointwise differentiability of `evalLift` for `u : PeriodicSobolev 1 1 (m + 1)` (`1 ≤ m`):
`HasDerivAt (evalLift (by omega) u) (evalLift hm (derivL m u) x) x`. -/
theorem hasDerivAt_evalLift {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 (m + 1)) (x : ℝ) :
    HasDerivAt (evalLift (by omega : 1 ≤ m + 1) u) (evalLift hm (derivL m u) x) x := by
  have hs : (1 / 2 : ℝ) < (m : ℝ) := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  have hd := RealFracSobolev.hasDerivAt_realSobolevRep hs
    (RealFracSobolev.toLower (Nat.cast_succ m).ge u.toRealFracSobolev) x
  have heq_lhs : (fun t : ℝ ↦ realSobolevRep
      (RealFracSobolev.toLower (Nat.cast_succ m).ge u.toRealFracSobolev).val
        (fun _ ↦ (t : UnitAddCircle))) =
      evalLift (by omega : 1 ≤ m + 1) u := by
    ext t; simp [evalLift_apply, RealFracSobolev.val_toLower]
  have heq_rhs : realSobolevRep
      (RealFracSobolev.derivL (by linarith : (0 : ℝ) ≤ (m : ℝ))
        (RealFracSobolev.toLower (Nat.cast_succ m).ge u.toRealFracSobolev)).val
        (fun _ ↦ (x : UnitAddCircle)) =
      evalLift hm (derivL m u) x := by
    rw [evalLift_apply, toRealFracSobolev_derivL]
  rw [heq_lhs, heq_rhs] at hd
  exact hd

/-- Pointwise derivative identity `deriv (evalLift (by omega) u) x = evalLift hm (derivL m u) x`. -/
theorem deriv_evalLift {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 (m + 1)) (x : ℝ) :
    deriv (evalLift (by omega : 1 ≤ m + 1) u) x = evalLift hm (derivL m u) x :=
  (hasDerivAt_evalLift hm u x).deriv

/-- Vanishing mean of `evalLift hm (derivL m u)`. -/
theorem integral_evalLift_derivL_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (u : PeriodicSobolev 1 1 (m + 1)) :
    ∫ x in (0 : ℝ)..1, evalLift hm (derivL m u) x = 0 := by
  have hm1 : 1 ≤ m + 1 := by omega
  have hcd : ContDiff ℝ 1 (evalLift hm1 u) :=
    (contDiff_evalLift hm1 u).of_le (by exact_mod_cast (by omega : 1 ≤ m + 1 - 1))
  simp_rw [← deriv_evalLift hm u]
  exact periodic_integral_deriv_eq_zero (periodic_evalLift hm1 u) hcd

/-- Decomposition `helmholtzL m u = toLower _ u - derivL m (derivL (m + 1) u)`. -/
theorem helmholtzL_eq_sub_derivL_comp (m : ℕ) (u : PeriodicSobolev 1 1 (m + 2)) :
    helmholtzL m u =
      toLower (Nat.le_add_right m 2) u - derivL m (derivL (m + 1) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [val_sub, torusCosCoeff_sub_periodic one_pos, val_toLower, torusCosCoeff_derivL,
      torusSinCoeff_derivL, torusCosCoeff_helmholtzL]; ring
  · rw [val_sub, torusSinCoeff_sub_periodic one_pos, val_toLower, torusSinCoeff_derivL,
      torusCosCoeff_derivL, torusSinCoeff_helmholtzL]; ring

/-- Right inverse identity `helmholtzL m (helmholtzInvL m u) = u`. -/
@[simp]
theorem helmholtzL_helmholtzInvL (m : ℕ) (u : PeriodicSobolev 1 1 m) :
    helmholtzL m (helmholtzInvL m u) = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_helmholtzL, torusCosCoeff_helmholtzInvL, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≠ 0), one_mul]
  · simp only [torusSinCoeff_helmholtzL, torusSinCoeff_helmholtzInvL, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≠ 0), one_mul]

/-- Left inverse identity `helmholtzInvL m (helmholtzL m u) = u`. -/
@[simp]
theorem helmholtzInvL_helmholtzL (m : ℕ) (u : PeriodicSobolev 1 1 (m + 2)) :
    helmholtzInvL m (helmholtzL m u) = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_helmholtzInvL, torusCosCoeff_helmholtzL, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≠ 0), one_mul]
  · simp only [torusSinCoeff_helmholtzInvL, torusSinCoeff_helmholtzL, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≠ 0), one_mul]

/-- Exact norm isometry `‖helmholtzL m u‖ = ‖u‖`. -/
theorem norm_helmholtzL (m : ℕ) (u : PeriodicSobolev 1 1 (m + 2)) :
    ‖helmholtzL m u‖ = ‖u‖ := by
  have hsq : ‖helmholtzL m u‖ ^ 2 = ‖u‖ ^ 2 := by
    refine (hasSum_norm_sq (helmholtzL m u)).unique ((hasSum_norm_sq u).congr_fun fun k ↦ ?_)
    simp only [one_pow, one_mul, torusCosCoeff_helmholtzL, torusSinCoeff_helmholtzL,
      periodicFreqSq_one_dim]
    rw [pow_add (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) m 2]; ring
  nlinarith [norm_nonneg (helmholtzL m u), norm_nonneg u]

/-- Exact norm isometry `‖helmholtzInvL m u‖ = ‖u‖`. -/
theorem norm_helmholtzInvL (m : ℕ) (u : PeriodicSobolev 1 1 m) :
    ‖helmholtzInvL m u‖ = ‖u‖ := by
  simpa only [helmholtzL_helmholtzInvL] using (norm_helmholtzL m (helmholtzInvL m u)).symm

/-- Inductive norm-squared decomposition:
`‖u‖ ^ 2 = ‖toLower (Nat.le_succ m) u‖ ^ 2 + ‖derivL m u‖ ^ 2`. -/
theorem norm_sq_succ (m : ℕ) (u : PeriodicSobolev 1 1 (m + 1)) :
    ‖u‖ ^ 2 = ‖toLower (Nat.le_succ m) u‖ ^ 2 + ‖derivL m u‖ ^ 2 := by
  refine (hasSum_norm_sq u).unique
    (((hasSum_norm_sq (toLower (Nat.le_succ m) u)).add (hasSum_norm_sq (derivL m u))).congr_fun
      fun k ↦ ?_)
  simp only [one_pow, one_mul, val_toLower, torusCosCoeff_derivL, torusSinCoeff_derivL,
    periodicFreqSq_one_dim, pow_succ]
  ring

/-- Inductive inner-product decomposition:
`⟪u, v⟫_ℝ = ⟪toLower (Nat.le_succ m) u, toLower (Nat.le_succ m) v⟫_ℝ +
  ⟪derivL m u, derivL m v⟫_ℝ`. -/
theorem inner_succ (m : ℕ) (u v : PeriodicSobolev 1 1 (m + 1)) :
    ⟪u, v⟫_ℝ = ⟪toLower (Nat.le_succ m) u, toLower (Nat.le_succ m) v⟫_ℝ +
      ⟪derivL m u, derivL m v⟫_ℝ := by
  refine (hasSum_inner u v).unique
    (((hasSum_inner (toLower (Nat.le_succ m) u) (toLower (Nat.le_succ m) v)).add
      (hasSum_inner (derivL m u) (derivL m v))).congr_fun fun k ↦ ?_)
  simp only [one_pow, one_mul, val_toLower, torusCosCoeff_derivL, torusSinCoeff_derivL,
    periodicFreqSq_one_dim, pow_succ]
  ring

/-- Duality identity pairing `H¹` and `Λ⁻² : H⁰ → H²`:
`⟪u, toLower (by omega) (helmholtzInvL 0 g)⟫_ℝ = ⟪toL2 u, toL2 g⟫_ℝ`. -/
theorem inner_helmholtzInvL_one_eq_toL2 (u : PeriodicSobolev 1 1 1)
    (g : PeriodicSobolev 1 1 0) :
    ⟪u, toLower (by omega : 1 ≤ 2) (helmholtzInvL 0 g)⟫_ℝ = ⟪toL2 u, toL2 g⟫_ℝ := by
  rw [toL2_apply, toL2_apply]
  refine (hasSum_inner u (toLower (by omega : 1 ≤ 2) (helmholtzInvL 0 g))).unique
    ((hasSum_inner_periodicBoxMeasure one_pos u.val g.val).congr_fun fun k ↦ ?_)
  simp only [pow_one, one_mul, val_toLower, torusCosCoeff_helmholtzInvL,
    torusSinCoeff_helmholtzInvL, periodicFreqSq_one_dim]
  have hpos : (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) ≠ 0 := by positivity
  field_simp [hpos]

/-- Kernel representation of `helmholtzInvL`:
`evalLift _ (helmholtzInvL m u) x = Fourier.unitHelmholtzConv (evalLift hm u) x`. -/
theorem evalLift_helmholtzInvL {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift (by omega : 1 ≤ m + 2) (helmholtzInvL m u) x =
      Fourier.unitHelmholtzConv (evalLift hm u) x := by
  have hm2 : 1 ≤ m + 2 := by omega
  have hc := continuous_evalLift hm u
  have hper := periodic_evalLift hm u
  have hcd := Fourier.contDiff_two_unitHelmholtzConv hc hper
  have hl2 : Fourier.unitCircleToL2 hcd.continuous (Fourier.periodic_unitHelmholtzConv _) =
      (helmholtzInvL m u).val := by
    refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [Fourier.torusCosCoeff_unitCircleToL2, Fourier.torusCosCoeff_unitHelmholtzConv hc hper k,
        ← Fourier.torusCosCoeff_unitCircleToL2 hc hper k, unitCircleToL2_evalLift hm u,
        torusCosCoeff_helmholtzInvL]
    · rw [Fourier.torusSinCoeff_unitCircleToL2, Fourier.torusSinCoeff_unitHelmholtzConv hc hper k,
        ← Fourier.torusSinCoeff_unitCircleToL2 hc hper k, unitCircleToL2_evalLift hm u,
        torusSinCoeff_helmholtzInvL]
  exact (evalLift_eq_of_unitCircleToL2_eq hm2 hcd.continuous
    (Fourier.periodic_unitHelmholtzConv _) hl2 x).symm

/-- Kernel derivative representation of `derivL (m + 1) (helmholtzInvL m u)`. -/
theorem evalLift_derivL_helmholtzInvL {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m)
    (x : ℝ) :
    evalLift (by omega : 1 ≤ m + 1) (derivL (m + 1) (helmholtzInvL m u)) x =
      Fourier.unitHelmholtzDerivConv (evalLift hm u) x := by
  rw [← deriv_evalLift (by omega : 1 ≤ m + 1) (helmholtzInvL m u) x]
  have heq : evalLift (by omega : 1 ≤ m + 2) (helmholtzInvL m u) =
      Fourier.unitHelmholtzConv (evalLift hm u) :=
    funext (evalLift_helmholtzInvL hm u)
  rw [heq]
  exact (Fourier.hasDerivAt_unitHelmholtzConv
    ((continuous_evalLift hm u).intervalIntegrable 0 1) x).deriv

/-- Classical differential identity for `helmholtzL`:
`evalLift hm (helmholtzL m u) x = evalLift _ u x - deriv (deriv (evalLift _ u)) x`. -/
theorem evalLift_helmholtzL {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 (m + 2)) (x : ℝ) :
    evalLift hm (helmholtzL m u) x =
      evalLift (by omega : 1 ≤ m + 2) u x -
        deriv (deriv (evalLift (by omega : 1 ≤ m + 2) u)) x := by
  rw [helmholtzL_eq_sub_derivL_comp m u, evalLift_sub, evalLift_toLower]
  have hd1 : deriv (evalLift (by omega : 1 ≤ m + 2) u) =
      evalLift (by omega : 1 ≤ m + 1) (derivL (m + 1) u) :=
    funext (deriv_evalLift (by omega : 1 ≤ m + 1) u)
  rw [hd1, deriv_evalLift hm (derivL (m + 1) u) x]

/-- Embed a $C^m$ `1`-periodic function `f : ℝ → ℝ` into `PeriodicSobolev 1 1 m`. -/
def ofContDiff {m : ℕ} {f : ℝ → ℝ} (hper : Function.Periodic f 1) (hcd : ContDiff ℝ m f) :
    PeriodicSobolev 1 1 m :=
  ⟨Fourier.unitCircleToL2 hcd.continuous hper, by
    rw [← memRealFracSobolev_iff_memPeriodicSobolev]
    have hg : ContDiff ℝ m fun x : Fin 1 → ℝ ↦
        Fourier.unitCircleLift hper fun i ↦ (x i : UnitAddCircle) := by
      have heq : (fun x : Fin 1 → ℝ ↦
          Fourier.unitCircleLift hper fun i ↦ (x i : UnitAddCircle)) =
          fun x : Fin 1 → ℝ ↦ f (x 0) := funext fun x ↦ by
        have hx : (fun i : Fin 1 ↦ (x i : UnitAddCircle)) =
            fun _ : Fin 1 ↦ (x 0 : UnitAddCircle) := by
          ext i; rw [Subsingleton.elim i 0]
        rw [hx, Fourier.unitCircleLift_coe]
      rw [heq]
      exact hcd.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.of_le
          (mod_cast le_top))
    exact memRealFracSobolev_nat_of_contDiff_ae hg
      (unitCircleToL2_ae_eq hcd.continuous hper)⟩

/-- Pointwise evaluation of `PeriodicSobolev.ofContDiff` recovers `f` (`1 ≤ m`). -/
@[simp]
theorem evalLift_ofContDiff {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hcd : ContDiff ℝ m f) (x : ℝ) :
    evalLift hm (ofContDiff hper hcd) x = f x :=
  (evalLift_eq_of_unitCircleToL2_eq hm hcd.continuous hper rfl x).symm

end PeriodicSobolev

end SmoothRepresentatives

/-! ### 2. Banach Algebra Multiplication on `PeriodicSobolev 1 1 m` (`1 ≤ m`) -/

section BanachAlgebra

private lemma cs_summable_tsum_le {a b : (Fin 1 → ℤ) → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable (fun k ↦ a k * b k) ∧
      ∑' k, a k * b k ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
  have hbound : ∀ S : Finset (Fin 1 → ℤ),
      ∑ k ∈ S, a k * b k ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := fun S ↦ by
    refine (Real.sum_mul_le_sqrt_mul_sqrt S a b).trans ?_
    gcongr
    · exact ha.sum_le_tsum S fun _ _ ↦ sq_nonneg _
    · exact hb.sum_le_tsum S fun _ _ ↦ sq_nonneg _
  exact ⟨summable_of_sum_le (fun k ↦ mul_nonneg (ha0 k) (hb0 k)) hbound,
    Real.tsum_le_of_sum_le (fun k ↦ mul_nonneg (ha0 k) (hb0 k)) hbound⟩

private lemma discrete_young_l1_l2 {f g : (Fin 1 → ℤ) → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Summable f) (hg : Summable fun k ↦ g k ^ 2) :
    (∀ n : Fin 1 → ℤ, Summable fun k : Fin 1 → ℤ ↦ f k * g (n - k)) ∧
      Summable (fun n : Fin 1 → ℤ ↦ (∑' k : Fin 1 → ℤ, f k * g (n - k)) ^ 2) ∧
      ∑' n : Fin 1 → ℤ, (∑' k : Fin 1 → ℤ, f k * g (n - k)) ^ 2 ≤
        (∑' k : Fin 1 → ℤ, f k) ^ 2 * (∑' k : Fin 1 → ℤ, g k ^ 2) := by
  set F : ℝ := ∑' k : Fin 1 → ℤ, f k
  set G : ℝ := ∑' k : Fin 1 → ℤ, g k ^ 2
  have hF0 : 0 ≤ F := tsum_nonneg hf0
  have hshift (n : Fin 1 → ℤ) : Summable fun k : Fin 1 → ℤ ↦ g (n - k) ^ 2 :=
    ((Equiv.subLeft n).summable_iff.2 hg).congr fun k ↦ by simp [Equiv.subLeft_apply]
  have hshift_tsum (n : Fin 1 → ℤ) : ∑' k : Fin 1 → ℤ, g (n - k) ^ 2 = G := by
    simpa [G, Equiv.subLeft_apply] using (Equiv.subLeft n).tsum_eq (fun k ↦ g k ^ 2)
  have hweighted (n : Fin 1 → ℤ) :
      Summable (fun k : Fin 1 → ℤ ↦ f k * g (n - k) ^ 2) ∧
        ∑' k : Fin 1 → ℤ, f k * g (n - k) ^ 2 ≤ F * G := by
    have hbound : ∀ S : Finset (Fin 1 → ℤ), ∑ k ∈ S, f k * g (n - k) ^ 2 ≤ F * G := fun S ↦ by
      calc ∑ k ∈ S, f k * g (n - k) ^ 2
          ≤ ∑ k ∈ S, F * g (n - k) ^ 2 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hf.le_tsum k fun _ _ ↦ hf0 _) (sq_nonneg _)
        _ = F * ∑ k ∈ S, g (n - k) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ F * ∑' k : Fin 1 → ℤ, g (n - k) ^ 2 :=
            mul_le_mul_of_nonneg_left ((hshift n).sum_le_tsum S fun _ _ ↦ sq_nonneg _) hF0
        _ = F * G := by rw [hshift_tsum]
    exact ⟨summable_of_sum_le (fun k ↦ mul_nonneg (hf0 k) (sq_nonneg _)) hbound,
      Real.tsum_le_of_sum_le (fun k ↦ mul_nonneg (hf0 k) (sq_nonneg _)) hbound⟩
  have hcs_n (n : Fin 1 → ℤ) :
      Summable (fun k : Fin 1 → ℤ ↦ f k * g (n - k)) ∧
        (∑' k : Fin 1 → ℤ, f k * g (n - k)) ^ 2 ≤ F * ∑' k : Fin 1 → ℤ, f k * g (n - k) ^ 2 := by
    let a : (Fin 1 → ℤ) → ℝ := fun k ↦ Real.sqrt (f k)
    let b : (Fin 1 → ℤ) → ℝ := fun k ↦ Real.sqrt (f k) * g (n - k)
    have ha2 : Summable fun k ↦ a k ^ 2 := hf.congr fun k ↦ (Real.sq_sqrt (hf0 k)).symm
    have hb2 : Summable fun k ↦ b k ^ 2 := (hweighted n).1.congr fun k ↦ by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hf0 k)]
    have hab : (fun k ↦ a k * b k) = fun k ↦ f k * g (n - k) := funext fun k ↦ by
      dsimp only [a, b]; rw [← mul_assoc, Real.mul_self_sqrt (hf0 k)]
    obtain ⟨hsum_ab, hcs⟩ := cs_summable_tsum_le (fun _ ↦ Real.sqrt_nonneg _)
      (fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (hg0 _)) ha2 hb2
    rw [hab] at hsum_ab hcs; refine ⟨hsum_ab, ?_⟩
    have ha_sum : ∑' k, a k ^ 2 = F := tsum_congr fun k ↦ Real.sq_sqrt (hf0 k)
    have hb_sum : ∑' k, b k ^ 2 = ∑' k, f k * g (n - k) ^ 2 :=
      tsum_congr fun k ↦ by dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hf0 k)]
    rw [ha_sum, hb_sum] at hcs
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun k ↦ mul_nonneg (hf0 k) (hg0 _)) hcs 2
    rwa [mul_pow, Real.sq_sqrt hF0,
      Real.sq_sqrt (tsum_nonneg fun k ↦ mul_nonneg (hf0 k) (sq_nonneg _))] at hsq
  have hfin : ∀ N : Finset (Fin 1 → ℤ),
      ∑ n ∈ N, (∑' k : Fin 1 → ℤ, f k * g (n - k)) ^ 2 ≤ F ^ 2 * G := fun N ↦ by
    have hsub_le (k : Fin 1 → ℤ) : ∑ n ∈ N, g (n - k) ^ 2 ≤ G := by
      rw [← Finset.sum_image (f := fun m ↦ g m ^ 2) (g := fun n ↦ n - k)
        fun _ _ _ _ hab ↦ sub_left_injective hab]
      exact hg.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    calc ∑ n ∈ N, (∑' k : Fin 1 → ℤ, f k * g (n - k)) ^ 2
        ≤ ∑ n ∈ N, F * ∑' k : Fin 1 → ℤ, f k * g (n - k) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ (hcs_n n).2
      _ = F * ∑' k : Fin 1 → ℤ, f k * ∑ n ∈ N, g (n - k) ^ 2 := by
          rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun n _ ↦ (hweighted n).1]
          congr 1; exact tsum_congr fun k ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ F * ∑' k : Fin 1 → ℤ, f k * G := by
          refine mul_le_mul_of_nonneg_left ?_ hF0
          exact (Summable.of_nonneg_of_le
              (fun _ ↦ mul_nonneg (hf0 _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              (fun k ↦ mul_le_mul_of_nonneg_left (hsub_le k) (hf0 k))
              (hf.mul_right G)).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left (hsub_le k) (hf0 k))
            (hf.mul_right G)
      _ = F ^ 2 * G := by rw [tsum_mul_right]; ring
  exact ⟨fun n ↦ (hcs_n n).1, summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

private lemma torusBracketSq_submul_rpow_half (m : ℕ) (j n : Fin 1 → ℤ) :
    torusBracketSq n ^ ((m : ℝ) / 2) ≤
      (2 : ℝ) ^ m *
        (torusBracketSq j ^ ((m : ℝ) / 2) + torusBracketSq (n - j) ^ ((m : ℝ) / 2)) := by
  have h1 : torusBracketSq n ≤ 2 * (torusBracketSq j + torusBracketSq (n - j)) := by
    rw [torusBracketSq_apply, torusBracketSq_apply, torusBracketSq_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    have hn0 : (n 0 : ℝ) = (j 0 : ℝ) + ((n - j) 0 : ℝ) := by simp
    rw [hn0]; nlinarith [sq_nonneg ((j 0 : ℝ) - ((n - j) 0 : ℝ))]
  have hm_pow : torusBracketSq n ^ m ≤
      (4 : ℝ) ^ m * (torusBracketSq j ^ m + torusBracketSq (n - j) ^ m) := by
    have hadd := add_pow_le (torusBracketSq_pos j).le (torusBracketSq_pos (n - j)).le m
    calc torusBracketSq n ^ m
        ≤ (2 * (torusBracketSq j + torusBracketSq (n - j))) ^ m :=
          pow_le_pow_left₀ (torusBracketSq_pos n).le h1 m
      _ = (2 : ℝ) ^ m * (torusBracketSq j + torusBracketSq (n - j)) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m *
            ((2 : ℝ) ^ (m - 1) * (torusBracketSq j ^ m + torusBracketSq (n - j) ^ m)) :=
          mul_le_mul_of_nonneg_left hadd (pow_nonneg zero_le_two _)
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (torusBracketSq j ^ m + torusBracketSq (n - j) ^ m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le m 1))
              (add_nonneg (pow_nonneg (torusBracketSq_pos _).le _)
                (pow_nonneg (torusBracketSq_pos _).le _)))
            (pow_nonneg zero_le_two _)
      _ = (4 : ℝ) ^ m * (torusBracketSq j ^ m + torusBracketSq (n - j) ^ m) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have hsqrt := Real.sqrt_le_sqrt hm_pow
  have hleft : Real.sqrt (torusBracketSq n ^ m) = torusBracketSq n ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (torusBracketSq_pos n).le]
    congr 1; ring
  have hsqrt_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (a + b),
      Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.mul_self_sqrt (add_nonneg ha hb),
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hright : Real.sqrt ((4 : ℝ) ^ m * (torusBracketSq j ^ m + torusBracketSq (n - j) ^ m)) ≤
      (2 : ℝ) ^ m *
        (torusBracketSq j ^ ((m : ℝ) / 2) + torusBracketSq (n - j) ^ ((m : ℝ) / 2)) := by
    rw [Real.sqrt_mul (pow_nonneg (by norm_num) _)]
    have h4 : Real.sqrt ((4 : ℝ) ^ m) = (2 : ℝ) ^ m := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul,
        Real.sqrt_sq (pow_nonneg zero_le_two _)]
    rw [h4]
    refine mul_le_mul_of_nonneg_left
      ((hsqrt_add _ _ (pow_nonneg (torusBracketSq_pos _).le _)
        (pow_nonneg (torusBracketSq_pos _).le _)).trans_eq ?_)
      (pow_nonneg zero_le_two _)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (torusBracketSq_pos j).le, ← Real.rpow_mul (torusBracketSq_pos (n - j)).le]
    congr 2 <;> ring
  exact hleft ▸ hsqrt.trans hright

private lemma one_add_periodicFreqSq_pow_le_two_pi (m : ℕ) (k : Fin 1 → ℤ) :
    (1 + periodicFreqSq 1 k) ^ m ≤ (2 * Real.pi) ^ (2 * m) * torusBracketSq k ^ m := by
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  have h1 : 1 + periodicFreqSq 1 k ≤ (2 * Real.pi) ^ 2 * torusBracketSq k := by
    rw [torusBracketSq_apply, periodicFreqSq_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, div_one, mul_pow]
    nlinarith [sq_nonneg (k 0 : ℝ)]
  have hp := pow_le_pow_left₀ (le_trans zero_le_one (one_le_one_add_periodicFreqSq 1 k)) h1 m
  rwa [mul_pow, ← pow_mul] at hp

private lemma mFourierCoeff_sobolevRep_mul {m : ℕ} (hm : 1 ≤ m)
    (u v : PeriodicSobolev 1 1 m) (n : Fin 1 → ℤ) :
    mFourierCoeff (fun z : UnitAddTorus (Fin 1) ↦
        sobolevRep u.toFracSobolev.val z * sobolevRep v.toFracSobolev.val z) n =
      ∑' j : Fin 1 → ℤ,
        mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (n - j) := by
  have hs := half_lt_nat hm
  have hs0 : ((0 : ℕ) : ℝ) + (Fintype.card (Fin 1) : ℝ) / 2 < (m : ℝ) := by simpa using hs
  have hsum_u : Summable fun j : Fin 1 → ℤ ↦ ‖mFourierCoeff u.toFracSobolev.val j‖ := by
    simpa using summable_one_add_norm_pow_mul_norm_mFourierCoeff hs0 u.toFracSobolev.mem
  have hv_cont : Continuous (sobolevRep v.toFracSobolev.val) :=
    continuous_sobolevRep hs v.toFracSobolev.mem
  obtain ⟨Bv, hBv⟩ := (isCompact_univ (X := UnitAddTorus (Fin 1))).exists_bound_of_continuousOn
    hv_cont.continuousOn
  let B : ℝ := max Bv 0
  have hv_bdd (z : UnitAddTorus (Fin 1)) : ‖sobolevRep v.toFracSobolev.val z‖ ≤ B :=
    (hBv z (Set.mem_univ z)).trans (le_max_left _ _)
  let F : (Fin 1 → ℤ) → UnitAddTorus (Fin 1) → ℂ := fun j z ↦
    mFourier (-n) z • (mFourierCoeff u.toFracSobolev.val j * mFourier j z *
      sobolevRep v.toFracSobolev.val z)
  have hF_int (j : Fin 1 → ℤ) : Integrable (F j) volume :=
    ((mFourier (-n)).continuous.smul
      ((continuous_const.mul (mFourier j).continuous).mul hv_cont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hF_bound (j : Fin 1 → ℤ) (z : UnitAddTorus (Fin 1)) :
      ‖F j z‖ ≤ B * ‖mFourierCoeff u.toFracSobolev.val j‖ := by
    dsimp only [F]
    rw [norm_smul, norm_mFourier_apply, one_mul, norm_mul, norm_mul, norm_mFourier_apply, mul_one]
    exact (mul_le_mul_of_nonneg_left (hv_bdd z) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hsum_F : Summable fun j : Fin 1 → ℤ ↦ ∫ z, ‖F j z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ (integral_mono (hF_int j).norm (integrable_const _) (hF_bound j)).trans (by
        simp [measureReal_def]))
      (hsum_u.mul_left B)
  have hpoint (z : UnitAddTorus (Fin 1)) :
      mFourier (-n) z • (sobolevRep u.toFracSobolev.val z * sobolevRep v.toFracSobolev.val z) =
        ∑' j : Fin 1 → ℤ, F j z := by
    rw [sobolevRep_apply]
    have hsum_z : Summable fun j : Fin 1 → ℤ ↦
        mFourierCoeff u.toFracSobolev.val j * mFourier j z :=
      .of_norm (hsum_u.congr fun j ↦ by rw [norm_mul, norm_mFourier_apply, mul_one])
    rw [smul_eq_mul, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [F]; rw [smul_eq_mul]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [hpoint]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_F]
  refine tsum_congr fun j ↦ ?_
  have heq : (fun z : UnitAddTorus (Fin 1) ↦ F j z) =
      fun z ↦ mFourierCoeff u.toFracSobolev.val j *
        (mFourier (-(n - j)) z • sobolevRep v.toFracSobolev.val z) := funext fun z ↦ by
    dsimp only [F]
    rw [smul_eq_mul, smul_eq_mul]
    calc mFourier (-n) z *
          (mFourierCoeff u.toFracSobolev.val j * mFourier j z * sobolevRep v.toFracSobolev.val z)
        = mFourierCoeff u.toFracSobolev.val j *
            ((mFourier (-n) z * mFourier j z) * sobolevRep v.toFracSobolev.val z) := by ring
      _ = mFourierCoeff u.toFracSobolev.val j *
            (mFourier (-(n - j)) z * sobolevRep v.toFracSobolev.val z) := by
          rw [← mFourier_add, neg_sub, sub_eq_add_neg, add_comm j (-n)]
  rw [heq, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    mFourierCoeff_sobolevRep hs v.toFracSobolev.mem]

private lemma mFourierCoeff_congr_ae_vol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus (Fin 1) → E} (h : f =ᵐ[volume] g) (k : Fin 1 → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma periodicSobolev_mul_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u v : PeriodicSobolev 1 1 m,
      let w := Fourier.unitCircleToL2
        ((PeriodicSobolev.continuous_evalLift hm u).mul
          (PeriodicSobolev.continuous_evalLift hm v))
        ((PeriodicSobolev.periodic_evalLift hm u).mul
          (PeriodicSobolev.periodic_evalLift hm v))
      MemPeriodicSobolev 1 m w ∧
        ∑' k : Fin 1 → ℤ, (1 + periodicFreqSq 1 k) ^ m *
          (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
  have hs := half_lt_nat hm
  have hs0 : ((0 : ℕ) : ℝ) + (Fintype.card (Fin 1) : ℝ) / 2 < (m : ℝ) := by simpa using hs
  let M : ℝ := Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-(m : ℝ)))
  have hM_sum : Summable fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ (-(m : ℝ)) :=
    summable_torusBracketSq_rpow_neg (by linarith)
  have hM_ge1 : 1 ≤ ∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-(m : ℝ)) := by
    have h0 := hM_sum.le_tsum (0 : Fin 1 → ℤ) fun _ _ ↦ torusBracketSq_rpow_nonneg _ _
    simpa only [torusBracketSq_zero, Real.one_rpow] using h0
  have hM_pos : 0 < M := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hM_ge1)
  let C : ℝ := (2 * Real.pi) ^ m * (2 : ℝ) ^ (m + 1) * M
  refine ⟨C, by positivity, fun u v ↦ ?_⟩
  dsimp only
  set w := Fourier.unitCircleToL2
    ((PeriodicSobolev.continuous_evalLift hm u).mul
      (PeriodicSobolev.continuous_evalLift hm v))
    ((PeriodicSobolev.periodic_evalLift hm u).mul
      (PeriodicSobolev.periodic_evalLift hm v))
  let g_prod : UnitAddTorus (Fin 1) → ℝ := fun z ↦
    (sobolevRep u.toFracSobolev.val z).re * (sobolevRep v.toFracSobolev.val z).re
  have hg_prod_cont : Continuous g_prod :=
    (Complex.continuous_re.comp (continuous_sobolevRep hs u.toFracSobolev.mem)).mul
      (Complex.continuous_re.comp (continuous_sobolevRep hs v.toFracSobolev.mem))
  have hg_lift_eq : Fourier.unitCircleLift
      ((PeriodicSobolev.periodic_evalLift hm u).mul
        (PeriodicSobolev.periodic_evalLift hm v)) = g_prod := funext fun z ↦ by
    rw [unitAddTorus_finOne_eq_coe_out z, Fourier.unitCircleLift_coe, Pi.mul_apply]
    dsimp only [g_prod]
    simp_rw [PeriodicSobolev.evalLift_apply, ← unitAddTorus_finOne_eq_coe_out z,
      realSobolevRep_apply, ← RealFracSobolev.val_toFracSobolev,
      PeriodicSobolev.toFracSobolev_toRealFracSobolev]
  have ofReal_re_eq (x : PeriodicSobolev 1 1 m) (z : UnitAddTorus (Fin 1)) :
      ((sobolevRep x.toFracSobolev.val z).re : ℂ) = sobolevRep x.toFracSobolev.val z := by
    have h := ofReal_realSobolevRep hs x.toRealFracSobolev.mem z
    simp_rw [realSobolevRep_apply, ← RealFracSobolev.val_toFracSobolev,
      PeriodicSobolev.toFracSobolev_toRealFracSobolev] at h
    exact h
  have hc_prod_eq : (fun z : UnitAddTorus (Fin 1) ↦ (g_prod z : ℂ)) =
      fun z ↦ sobolevRep u.toFracSobolev.val z * sobolevRep v.toFracSobolev.val z :=
    funext fun z ↦ by dsimp only [g_prod]; push_cast; rw [ofReal_re_eq u z, ofReal_re_eq v z]
  have hcoeff_norm (k : Fin 1 → ℤ) :
      torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2 =
        ‖∑' j : Fin 1 → ℤ,
          mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ ^ 2 := by
    rw [Fourier.torusCosCoeff_unitCircleToL2, Fourier.torusSinCoeff_unitCircleToL2, hg_lift_eq]
    let G : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
      ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ ⟨g_prod, hg_prod_cont⟩
    have hG_ae : (G : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] g_prod :=
      ContinuousMap.coeFn_toAEEqFun volume ⟨g_prod, hg_prod_cont⟩
    have hmc := norm_sq_mFourierCoeff_ofRealLp G k
    have hmc_lhs : mFourierCoeff (Complex.ofRealCLM.compLpL 2
        (volume : Measure (UnitAddTorus (Fin 1))) G) k =
        mFourierCoeff (fun z : UnitAddTorus (Fin 1) ↦ (g_prod z : ℂ)) k := by
      refine mFourierCoeff_congr_ae_vol ?_ k
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL G, hG_ae] with z hz1 hz2
      rw [hz1, Complex.ofRealCLM_apply, hz2]
    rw [hmc_lhs, torusCosCoeff_congr_ae hG_ae k, torusSinCoeff_congr_ae hG_ae k,
      hc_prod_eq, mFourierCoeff_sobolevRep_mul hm u v k] at hmc
    exact hmc.symm
  let f₁ : (Fin 1 → ℤ) → ℝ := fun j ↦ ‖mFourierCoeff u.toFracSobolev.val j‖
  let g₁ : (Fin 1 → ℤ) → ℝ := fun j ↦
    torusBracketSq j ^ ((m : ℝ) / 2) * ‖mFourierCoeff v.toFracSobolev.val j‖
  let f₂ : (Fin 1 → ℤ) → ℝ := fun j ↦
    torusBracketSq j ^ ((m : ℝ) / 2) * ‖mFourierCoeff u.toFracSobolev.val j‖
  let g₂ : (Fin 1 → ℤ) → ℝ := fun j ↦ ‖mFourierCoeff v.toFracSobolev.val j‖
  have hf₁_sum : Summable f₁ := by
    simpa [f₁] using summable_one_add_norm_pow_mul_norm_mFourierCoeff hs0 u.toFracSobolev.mem
  have hg₂_sum : Summable g₂ := by
    simpa [g₂] using summable_one_add_norm_pow_mul_norm_mFourierCoeff hs0 v.toFracSobolev.mem
  have hf₂_sq : Summable fun j ↦ f₂ j ^ 2 :=
    ((memFracSobolev_iff (m : ℝ) u.toFracSobolev.val).1 u.toFracSobolev.mem).congr fun j ↦ by
      dsimp only [f₂]; rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ _),
        ← Real.rpow_mul (torusBracketSq_pos j).le]; congr 2; ring
  have hg₁_sq : Summable fun j ↦ g₁ j ^ 2 :=
    ((memFracSobolev_iff (m : ℝ) v.toFracSobolev.val).1 v.toFracSobolev.mem).congr fun j ↦ by
      dsimp only [g₁]; rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ _),
        ← Real.rpow_mul (torusBracketSq_pos j).le]; congr 2; ring
  obtain ⟨hy1_pt, hy1_sum, hy1_le⟩ := discrete_young_l1_l2 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)) hf₁_sum hg₁_sq
  obtain ⟨hy2_pt, hy2_sum, hy2_le⟩ := discrete_young_l1_l2 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)) hg₂_sum hf₂_sq
  have hconv_k (k : Fin 1 → ℤ) :
      torusBracketSq k ^ ((m : ℝ) / 2) *
          ‖∑' j : Fin 1 → ℤ,
            mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ ≤
        (2 : ℝ) ^ m *
          ((∑' j : Fin 1 → ℤ, f₁ j * g₁ (k - j)) + (∑' j : Fin 1 → ℤ, g₂ j * f₂ (k - j))) := by
    have hswap_sum : Summable fun j : Fin 1 → ℤ ↦ f₂ j * g₂ (k - j) :=
      ((Equiv.subLeft k).summable_iff.2 (hy2_pt k)).congr fun j ↦ by
        simp only [Equiv.subLeft_apply, Function.comp_apply, f₂, g₂, sub_sub_cancel,
          _root_.mul_comm]
    have hswap_tsum : ∑' j : Fin 1 → ℤ, f₂ j * g₂ (k - j) =
        ∑' j : Fin 1 → ℤ, g₂ j * f₂ (k - j) := by
      rw [← (Equiv.subLeft k).tsum_eq (fun j ↦ g₂ j * f₂ (k - j))]
      refine tsum_congr fun j ↦ ?_
      rw [Equiv.subLeft_apply, sub_sub_cancel, _root_.mul_comm]
    have hmaj := ((hy1_pt k).add hswap_sum).mul_left ((2 : ℝ) ^ m)
    have hpt_le (j : Fin 1 → ℤ) :
        torusBracketSq k ^ ((m : ℝ) / 2) *
          ‖mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ ≤
        (2 : ℝ) ^ m * (f₁ j * g₁ (k - j) + f₂ j * g₂ (k - j)) := by
      rw [norm_mul]
      calc torusBracketSq k ^ ((m : ℝ) / 2) *
            (‖mFourierCoeff u.toFracSobolev.val j‖ * ‖mFourierCoeff v.toFracSobolev.val (k - j)‖)
          ≤ ((2 : ℝ) ^ m *
              (torusBracketSq j ^ ((m : ℝ) / 2) + torusBracketSq (k - j) ^ ((m : ℝ) / 2))) *
            (‖mFourierCoeff u.toFracSobolev.val j‖ * ‖mFourierCoeff v.toFracSobolev.val (k - j)‖) :=
            mul_le_mul_of_nonneg_right (torusBracketSq_submul_rpow_half m j k) (by positivity)
        _ = (2 : ℝ) ^ m * (f₁ j * g₁ (k - j) + f₂ j * g₂ (k - j)) := by
            dsimp only [f₁, g₁, f₂, g₂]; ring
    have hnorm_sum : Summable fun j : Fin 1 → ℤ ↦
        torusBracketSq k ^ ((m : ℝ) / 2) *
          ‖mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ :=
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)) hpt_le hmaj
    have hnorm_inner : Summable fun j : Fin 1 → ℤ ↦
        ‖mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ := by
      have hpos := torusBracketSq_rpow_pos ((m : ℝ) / 2) k
      exact (hnorm_sum.mul_left ((torusBracketSq k ^ ((m : ℝ) / 2))⁻¹)).congr fun j ↦ by
        rw [inv_mul_cancel_left₀ hpos.ne']
    calc torusBracketSq k ^ ((m : ℝ) / 2) *
          ‖∑' j : Fin 1 → ℤ,
            mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖
        ≤ torusBracketSq k ^ ((m : ℝ) / 2) *
            ∑' j : Fin 1 → ℤ,
              ‖mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_inner)
            (torusBracketSq_rpow_nonneg _ _)
      _ = ∑' j : Fin 1 → ℤ, torusBracketSq k ^ ((m : ℝ) / 2) *
            ‖mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖ :=
          tsum_mul_left.symm
      _ ≤ ∑' j : Fin 1 → ℤ, (2 : ℝ) ^ m * (f₁ j * g₁ (k - j) + f₂ j * g₂ (k - j)) :=
          hnorm_sum.tsum_le_tsum hpt_le hmaj
      _ = (2 : ℝ) ^ m *
            ((∑' j : Fin 1 → ℤ, f₁ j * g₁ (k - j)) + (∑' j : Fin 1 → ℤ, g₂ j * f₂ (k - j))) := by
          rw [tsum_mul_left, (hy1_pt k).tsum_add hswap_sum, hswap_tsum]
  have hterm_le (k : Fin 1 → ℤ) :
      (1 + periodicFreqSq 1 k) ^ m * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) ≤
        (2 * Real.pi) ^ (2 * m) * (2 : ℝ) ^ (2 * m + 1) *
          ((∑' j : Fin 1 → ℤ, f₁ j * g₁ (k - j)) ^ 2 +
            (∑' j : Fin 1 → ℤ, g₂ j * f₂ (k - j)) ^ 2) := by
    have hsq1 := pow_le_pow_left₀
      (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)) (hconv_k k) 2
    have hleft_sq :
        (torusBracketSq k ^ ((m : ℝ) / 2) *
          ‖∑' j : Fin 1 → ℤ,
            mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (k - j)‖) ^ 2 =
        torusBracketSq k ^ m * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) := by
      have hexp : ((m : ℝ) / 2) * 2 = (m : ℝ) := by ring
      rw [mul_pow, ← Real.rpow_two (torusBracketSq k ^ _),
        ← Real.rpow_mul (torusBracketSq_pos k).le, hexp, Real.rpow_natCast, hcoeff_norm k]
    set A := ∑' j : Fin 1 → ℤ, f₁ j * g₁ (k - j)
    set B := ∑' j : Fin 1 → ℤ, g₂ j * f₂ (k - j)
    have hright_sq : ((2 : ℝ) ^ m * (A + B)) ^ 2 ≤ (2 : ℝ) ^ (2 * m + 1) * (A ^ 2 + B ^ 2) := by
      have hab : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
      calc ((2 : ℝ) ^ m * (A + B)) ^ 2
          = (2 : ℝ) ^ (2 * m) * (A + B) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]
        _ ≤ (2 : ℝ) ^ (2 * m) * (2 * (A ^ 2 + B ^ 2)) :=
            mul_le_mul_of_nonneg_left hab (by positivity)
        _ = (2 : ℝ) ^ (2 * m + 1) * (A ^ 2 + B ^ 2) := by rw [pow_succ]; ring
    rw [hleft_sq] at hsq1
    calc (1 + periodicFreqSq 1 k) ^ m * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)
        ≤ (2 * Real.pi) ^ (2 * m) *
            (torusBracketSq k ^ m * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_right (one_add_periodicFreqSq_pow_le_two_pi m k)
            (by positivity : 0 ≤ torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)
          linarith [show (2 * Real.pi) ^ (2 * m) * torusBracketSq k ^ m *
              (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) =
              (2 * Real.pi) ^ (2 * m) *
                (torusBracketSq k ^ m * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)) by ring]
      _ ≤ (2 * Real.pi) ^ (2 * m) * ((2 : ℝ) ^ (2 * m + 1) * (A ^ 2 + B ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq1.trans hright_sq) (by positivity)
      _ = _ := by ring
  have hmem : MemPeriodicSobolev 1 m w := by
    rw [memPeriodicSobolev_iff]
    exact Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos 1 m k).le
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      hterm_le ((hy1_sum.add hy2_sum).mul_left _)
  refine ⟨hmem, ?_⟩
  have hf₁_tsum : ∑' j, f₁ j ≤ M * ‖u‖ := by
    have hcs := tsum_one_add_norm_pow_mul_norm_mFourierCoeff_le hs0 u.toFracSobolev
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, one_mul, sub_zero] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_toFracSobolev_le u) hM_pos.le)
  have hg₂_tsum : ∑' j, g₂ j ≤ M * ‖v‖ := by
    have hcs := tsum_one_add_norm_pow_mul_norm_mFourierCoeff_le hs0 v.toFracSobolev
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, one_mul, sub_zero] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_toFracSobolev_le v) hM_pos.le)
  have hf₂_tsum : ∑' j, f₂ j ^ 2 ≤ ‖u‖ ^ 2 := by
    have heq : ∑' j, f₂ j ^ 2 = ‖u.toFracSobolev‖ ^ 2 := by
      rw [FracSobolev.norm_sq_eq_tsum]; refine tsum_congr fun j ↦ ?_
      dsimp only [f₂]; rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ _),
        ← Real.rpow_mul (torusBracketSq_pos j).le]; congr 2; ring
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_toFracSobolev_le u) 2
  have hg₁_tsum : ∑' j, g₁ j ^ 2 ≤ ‖v‖ ^ 2 := by
    have heq : ∑' j, g₁ j ^ 2 = ‖v.toFracSobolev‖ ^ 2 := by
      rw [FracSobolev.norm_sq_eq_tsum]; refine tsum_congr fun j ↦ ?_
      dsimp only [g₁]; rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ _),
        ← Real.rpow_mul (torusBracketSq_pos j).le]; congr 2; ring
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_toFracSobolev_le v) 2
  have hy1_bound : ∑' k, (∑' j, f₁ j * g₁ (k - j)) ^ 2 ≤ (M * ‖u‖ * ‖v‖) ^ 2 := by
    calc ∑' k, (∑' j, f₁ j * g₁ (k - j)) ^ 2
        ≤ (∑' j, f₁ j) ^ 2 * (∑' j, g₁ j ^ 2) := hy1_le
      _ ≤ (M * ‖u‖) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hf₁_tsum 2)
            hg₁_tsum (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (M * ‖u‖ * ‖v‖) ^ 2 := by ring
  have hy2_bound : ∑' k, (∑' j, g₂ j * f₂ (k - j)) ^ 2 ≤ (M * ‖u‖ * ‖v‖) ^ 2 := by
    calc ∑' k, (∑' j, g₂ j * f₂ (k - j)) ^ 2
        ≤ (∑' j, g₂ j) ^ 2 * (∑' j, f₂ j ^ 2) := hy2_le
      _ ≤ (M * ‖v‖) ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hg₂_tsum 2)
            hf₂_tsum (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (M * ‖u‖ * ‖v‖) ^ 2 := by ring
  calc ∑' k, (1 + periodicFreqSq 1 k) ^ m * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)
      ≤ ∑' k, (2 * Real.pi) ^ (2 * m) * (2 : ℝ) ^ (2 * m + 1) *
          ((∑' j, f₁ j * g₁ (k - j)) ^ 2 + (∑' j, g₂ j * f₂ (k - j)) ^ 2) :=
        ((memPeriodicSobolev_iff 1 m w).1 hmem).tsum_le_tsum hterm_le
          ((hy1_sum.add hy2_sum).mul_left _)
    _ = (2 * Real.pi) ^ (2 * m) * (2 : ℝ) ^ (2 * m + 1) *
          ((∑' k, (∑' j, f₁ j * g₁ (k - j)) ^ 2) + (∑' k, (∑' j, g₂ j * f₂ (k - j)) ^ 2)) := by
        rw [tsum_mul_left, hy1_sum.tsum_add hy2_sum]
    _ ≤ (2 * Real.pi) ^ (2 * m) * (2 : ℝ) ^ (2 * m + 1) *
          ((M * ‖u‖ * ‖v‖) ^ 2 + (M * ‖u‖ * ‖v‖) ^ 2) := by gcongr
    _ = (C * ‖u‖ * ‖v‖) ^ 2 := by
        dsimp only [C]
        have hp1 : ((2 * Real.pi) ^ m) ^ 2 = (2 * Real.pi) ^ (2 * m) := by
          rw [← pow_mul, mul_comm m 2]
        have hp2 : ((2 : ℝ) ^ (m + 1)) ^ 2 = (2 : ℝ) ^ (2 * m + 2) := by
          rw [← pow_mul]; congr 1; omega
        calc (2 * Real.pi) ^ (2 * m) * (2 : ℝ) ^ (2 * m + 1) *
              ((M * ‖u‖ * ‖v‖) ^ 2 + (M * ‖u‖ * ‖v‖) ^ 2)
            = (2 * Real.pi) ^ (2 * m) * (2 : ℝ) ^ (2 * m + 2) * (M * ‖u‖ * ‖v‖) ^ 2 := by
              rw [show (2 * m + 2 : ℕ) = (2 * m + 1) + 1 by omega, pow_succ]; ring
          _ = (((2 * Real.pi) ^ m) ^ 2) * (((2 : ℝ) ^ (m + 1)) ^ 2) * (M * ‖u‖ * ‖v‖) ^ 2 := by
              rw [hp1, hp2]
          _ = (((2 * Real.pi) ^ m * (2 : ℝ) ^ (m + 1) * M) * ‖u‖ * ‖v‖) ^ 2 := by ring

namespace PeriodicSobolev

/-- **Banach algebra multiplication** on `PeriodicSobolev 1 1 m` ($H^m_{\mathrm{per}}([0, 1])$)
for `1 ≤ m`, defined by pointwise multiplication of the canonical $C^{m-1}$ periodic
representatives `evalLift hm u` and `evalLift hm v`. -/
def mul {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) : PeriodicSobolev 1 1 m :=
  ⟨Fourier.unitCircleToL2
      ((continuous_evalLift hm u).mul (continuous_evalLift hm v))
      ((periodic_evalLift hm u).mul (periodic_evalLift hm v)),
    ((periodicSobolev_mul_bound hm).choose_spec.2 u v).1⟩

/-- Underlying `Lp` element of `PeriodicSobolev.mul hm u v`. -/
theorem val_mul {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) :
    (mul hm u v).val =
      Fourier.unitCircleToL2
        ((continuous_evalLift hm u).mul (continuous_evalLift hm v))
        ((periodic_evalLift hm u).mul (periodic_evalLift hm v)) := by
  unfold mul; rfl

/-- Pointwise evaluation compatibility:
`evalLift hm (mul hm u v) x = evalLift hm u x * evalLift hm v x`. -/
@[simp, grind =]
theorem evalLift_mul {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) (x : ℝ) :
    evalLift hm (mul hm u v) x = evalLift hm u x * evalLift hm v x :=
  (evalLift_eq_of_unitCircleToL2_eq hm
    ((continuous_evalLift hm u).mul (continuous_evalLift hm v))
    ((periodic_evalLift hm u).mul (periodic_evalLift hm v))
    (val_mul hm u v).symm x).symm

/-- **Banach algebra submultiplicative norm bound** on `PeriodicSobolev 1 1 m` (`1 ≤ m`). -/
theorem norm_mul_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u v : PeriodicSobolev 1 1 m, ‖mul hm u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC_pos, hC⟩ := periodicSobolev_mul_bound hm
  refine ⟨C, hC_pos, fun u v ↦ ?_⟩
  have hsq : ‖mul hm u v‖ ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_tsum, one_pow, one_mul]; exact (hC u v).2
  have hrhs : 0 ≤ C * ‖u‖ * ‖v‖ := by positivity
  nlinarith [norm_nonneg (mul hm u v), hrhs]

/-- Commutativity of `PeriodicSobolev.mul`. -/
theorem mul_comm {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) : mul hm u v = mul hm v u :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul]; ring)

/-- Associativity of `PeriodicSobolev.mul`. -/
theorem mul_assoc {m : ℕ} (hm : 1 ≤ m) (u v w : PeriodicSobolev 1 1 m) :
    mul hm (mul hm u v) w = mul hm u (mul hm v w) :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul]; ring)

/-- Left distributivity of `PeriodicSobolev.mul`. -/
theorem mul_add {m : ℕ} (hm : 1 ≤ m) (u v w : PeriodicSobolev 1 1 m) :
    mul hm u (v + w) = mul hm u v + mul hm u w :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_add]; ring)

/-- Right distributivity of `PeriodicSobolev.mul`. -/
theorem add_mul {m : ℕ} (hm : 1 ≤ m) (u v w : PeriodicSobolev 1 1 m) :
    mul hm (u + v) w = mul hm u w + mul hm v w :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_add]; ring)

/-- Left scalar compatibility of `PeriodicSobolev.mul`. -/
theorem smul_mul {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (u v : PeriodicSobolev 1 1 m) :
    mul hm (c • u) v = c • mul hm u v :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_smul]; ring)

/-- Right scalar compatibility of `PeriodicSobolev.mul`. -/
theorem mul_smul {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (u v : PeriodicSobolev 1 1 m) :
    mul hm u (c • v) = c • mul hm u v :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_smul]; ring)

/-- Left zero absorption for `PeriodicSobolev.mul`. -/
@[simp]
theorem zero_mul {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) : mul hm 0 u = 0 :=
  evalLift_injective hm
    (funext fun x ↦ by simp only [evalLift_mul, evalLift_zero, MulZeroClass.zero_mul])

/-- Right zero absorption for `PeriodicSobolev.mul`. -/
@[simp]
theorem mul_zero {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) : mul hm u 0 = 0 :=
  evalLift_injective hm
    (funext fun x ↦ by simp only [evalLift_mul, evalLift_zero, MulZeroClass.mul_zero])

/-- Left negation formula for `PeriodicSobolev.mul`. -/
theorem neg_mul {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) : mul hm (-u) v = -mul hm u v :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_neg]; ring)

/-- Right negation formula for `PeriodicSobolev.mul`. -/
theorem mul_neg {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 m) : mul hm u (-v) = -mul hm u v :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_neg]; ring)

/-- Left subtraction distributivity for `PeriodicSobolev.mul`. -/
theorem mul_sub {m : ℕ} (hm : 1 ≤ m) (u v w : PeriodicSobolev 1 1 m) :
    mul hm u (v - w) = mul hm u v - mul hm u w :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_sub]; ring)

/-- Right subtraction distributivity for `PeriodicSobolev.mul`. -/
theorem sub_mul {m : ℕ} (hm : 1 ≤ m) (u v w : PeriodicSobolev 1 1 m) :
    mul hm (u - v) w = mul hm u w - mul hm v w :=
  evalLift_injective hm (funext fun x ↦ by simp only [evalLift_mul, evalLift_sub]; ring)

/-- Compatibility of `PeriodicSobolev.mul` with `PeriodicSobolev.toLower`. -/
theorem mul_toLower {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂) (u v : PeriodicSobolev 1 1 m₂) :
    mul hm₁ (toLower h u) (toLower h v) = toLower h (mul (hm₁.trans h) u v) :=
  evalLift_injective hm₁ (funext fun x ↦ by simp only [evalLift_mul, evalLift_toLower])

/-- **Leibniz rule** for `PeriodicSobolev.derivL` and `PeriodicSobolev.mul` (`1 ≤ m`):
$$\partial_x(u v) = (\partial_x u)\,v + u\,(\partial_x v).$$ -/
theorem derivL_mul {m : ℕ} (hm : 1 ≤ m) (u v : PeriodicSobolev 1 1 (m + 1)) :
    derivL m (mul (by omega : 1 ≤ m + 1) u v) =
      mul hm (derivL m u) (toLower (Nat.le_succ m) v) +
        mul hm (toLower (Nat.le_succ m) u) (derivL m v) := by
  apply evalLift_injective hm; funext x
  have hm1 : 1 ≤ m + 1 := by omega
  have hfun : evalLift hm1 (mul hm1 u v) = fun t : ℝ ↦ evalLift hm1 u t * evalLift hm1 v t :=
    funext (evalLift_mul hm1 u v)
  have hderiv : HasDerivAt (fun t : ℝ ↦ evalLift hm1 u t * evalLift hm1 v t)
      (evalLift hm (derivL m u) x * evalLift hm1 v x +
        evalLift hm1 u x * evalLift hm (derivL m v) x) x :=
    (hasDerivAt_evalLift hm u x).mul (hasDerivAt_evalLift hm v x)
  rw [← deriv_evalLift hm (mul hm1 u v) x, hfun, hderiv.deriv]
  simp only [evalLift_add, evalLift_mul, evalLift_toLower]

/-- Constant `1`-periodic function embedded into `PeriodicSobolev 1 1 m`. -/
def const (m : ℕ) (c : ℝ) : PeriodicSobolev 1 1 m :=
  ofContDiff (f := fun _ : ℝ ↦ c) (fun _ ↦ rfl : Function.Periodic (fun _ : ℝ ↦ c) 1)
    contDiff_const

/-- Underlying `Lp` element of `PeriodicSobolev.const`. -/
theorem val_const (m : ℕ) (c : ℝ) :
    (const m c).val = Fourier.unitCircleToL2 (f := fun _ : ℝ ↦ c) continuous_const
      (fun _ ↦ rfl : Function.Periodic (fun _ : ℝ ↦ c) 1) := by
  unfold const ofContDiff; rfl

/-- Pointwise evaluation of `PeriodicSobolev.const` (`1 ≤ m`). -/
@[simp]
theorem evalLift_const {m : ℕ} (hm : 1 ≤ m) (c x : ℝ) : evalLift hm (const m c) x = c := by
  unfold const
  exact evalLift_ofContDiff hm (f := fun _ : ℝ ↦ c)
    (fun _ ↦ rfl : Function.Periodic (fun _ : ℝ ↦ c) 1) contDiff_const x

/-- Spectral derivative of a constant vanishes: `derivL m (const (m + 1) c) = 0`. -/
@[simp]
theorem derivL_const (m : ℕ) (c : ℝ) : derivL m (const (m + 1) c) = 0 := by
  have hper : Function.Periodic (fun _ : ℝ ↦ c) 1 := fun _ ↦ rfl
  have hval : (const (m + 1) c).val = Fourier.unitCircleToL2 continuous_const hper :=
    val_const (m + 1) c
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_derivL, hval, Fourier.torusSinCoeff_unitCircleToL2,
      Fourier.torusSinCoeff_unitCircleLift, val_zero, torusCosCoeff_zero_periodic one_pos]
    by_cases hk : k 0 = 0
    · simp [hk]
    · have hne : (2 * Real.pi * (k 0 : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hderiv : ∀ x : ℝ, HasDerivAt
          (fun t : ℝ ↦ -(2 * Real.pi * (k 0 : ℝ))⁻¹ * Real.cos (2 * Real.pi * (k 0 : ℝ) * t))
          (Real.sin (2 * Real.pi * (k 0 : ℝ) * x)) x := fun x ↦ by
        refine (((Real.hasDerivAt_cos (2 * Real.pi * (k 0 : ℝ) * x)).comp x
          ((hasDerivAt_id x).const_mul (2 * Real.pi * (k 0 : ℝ)))).const_mul
          (-(2 * Real.pi * (k 0 : ℝ))⁻¹)).congr_deriv (by
            simp only [mul_one]; field_simp [hne])
      have hint : ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k 0 : ℝ) * x) * c = 0 := by
        rw [intervalIntegral.integral_mul_const]
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
        have hcos1 : Real.cos (2 * Real.pi * (k 0 : ℝ) * 1) =
            Real.cos (2 * Real.pi * (k 0 : ℝ) * 0) := by
          rw [mul_one, MulZeroClass.mul_zero, Real.cos_zero,
            show 2 * Real.pi * (k 0 : ℝ) = (k 0 : ℝ) * (2 * Real.pi) by ring,
            Real.cos_int_mul_two_pi]
        rw [hi, hcos1, sub_self, MulZeroClass.zero_mul]
      rw [hint]; ring
  · rw [torusSinCoeff_derivL, hval, Fourier.torusCosCoeff_unitCircleToL2,
      Fourier.torusCosCoeff_unitCircleLift, val_zero, torusSinCoeff_zero_periodic one_pos]
    by_cases hk : k 0 = 0
    · simp [hk]
    · have hne : (2 * Real.pi * (k 0 : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hderiv : ∀ x : ℝ, HasDerivAt
          (fun t : ℝ ↦ (2 * Real.pi * (k 0 : ℝ))⁻¹ * Real.sin (2 * Real.pi * (k 0 : ℝ) * t))
          (Real.cos (2 * Real.pi * (k 0 : ℝ) * x)) x := fun x ↦ by
        refine (((Real.hasDerivAt_sin (2 * Real.pi * (k 0 : ℝ) * x)).comp x
          ((hasDerivAt_id x).const_mul (2 * Real.pi * (k 0 : ℝ)))).const_mul
          ((2 * Real.pi * (k 0 : ℝ))⁻¹)).congr_deriv (by
            simp only [mul_one]; field_simp [hne])
      have hint : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k 0 : ℝ) * x) * c = 0 := by
        rw [intervalIntegral.integral_mul_const]
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
        have hsin1 : Real.sin (2 * Real.pi * (k 0 : ℝ) * 1) =
            Real.sin (2 * Real.pi * (k 0 : ℝ) * 0) := by
          rw [mul_one, MulZeroClass.mul_zero, Real.sin_zero,
            show 2 * Real.pi * (k 0 : ℝ) = 0 + (k 0 : ℝ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_zero]
        rw [hi, hsin1, sub_self, MulZeroClass.zero_mul]
      rw [hint, MulZeroClass.mul_zero]

/-- Natural-number powers `u ^ n` in the Banach algebra `PeriodicSobolev 1 1 m` (`1 ≤ m`). -/
def mulPow {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) : ℕ → PeriodicSobolev 1 1 m
  | 0 => const m 1
  | n + 1 => mul hm (mulPow hm u n) u

@[simp]
theorem mulPow_zero {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    mulPow hm u 0 = const m 1 := by rw [mulPow.eq_1]

@[simp]
theorem mulPow_succ {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (n : ℕ) :
    mulPow hm u (n + 1) = mul hm (mulPow hm u n) u := by rw [mulPow.eq_2]

/-- Pointwise evaluation of `PeriodicSobolev.mulPow`. -/
@[simp]
theorem evalLift_mulPow {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (n : ℕ) (x : ℝ) :
    evalLift hm (mulPow hm u n) x = evalLift hm u x ^ n := by
  induction n with
  | zero => rw [mulPow_zero, evalLift_const, pow_zero]
  | succ n ih => rw [mulPow_succ, evalLift_mul, ih, pow_succ]

/-- Power-rule derivative formula for `PeriodicSobolev.mulPow`. -/
theorem derivL_mulPow {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 (m + 1)) (n : ℕ) :
    derivL m (mulPow (by omega : 1 ≤ m + 1) u (n + 1)) =
      ((n + 1 : ℕ) : ℝ) • mul hm (mulPow hm (toLower (Nat.le_succ m) u) n) (derivL m u) := by
  apply evalLift_injective hm; funext x
  have hm1 : 1 ≤ m + 1 := by omega
  have hfun : evalLift hm1 (mulPow hm1 u (n + 1)) =
      fun t : ℝ ↦ evalLift hm1 u t ^ (n + 1) := funext (evalLift_mulPow hm1 u (n + 1))
  have hd : HasDerivAt (fun t : ℝ ↦ evalLift hm1 u t ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * evalLift hm1 u x ^ n * evalLift hm (derivL m u) x) x := by
    refine ((hasDerivAt_pow (n + 1) (evalLift hm1 u x)).comp x
      (hasDerivAt_evalLift hm u x)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
  rw [← deriv_evalLift hm (mulPow hm1 u (n + 1)) x, hfun, hd.deriv]
  simp only [evalLift_smul, evalLift_mul, evalLift_mulPow, evalLift_toLower]; ring

end PeriodicSobolev
end BanachAlgebra

/-! ### 3. Non-Vacuity and Exact Mode Witnesses -/
section Witnesses

/-- Concrete non-triviality, multiplication, spectral differentiation, and Helmholtz inversion
witness on the mode `x ↦ Real.cos (2 * Real.pi * x)` in `PeriodicSobolev 1 1 2`. -/
theorem PeriodicSobolev.witness_oneDimCalculus_modes :
    let u : PeriodicSobolev 1 1 2 :=
      PeriodicSobolev.ofContDiff (f := fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
        (fun x ↦ by
          dsimp only
          rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
          exact Real.cos_add_two_pi _)
        ((Real.contDiff_cos (n := 2)).comp ((contDiff_const (c := 2 * Real.pi)).mul contDiff_id))
    u ≠ 0 ∧
      (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u x = Real.cos (2 * Real.pi * x)) ∧
      (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.mul (by omega : 1 ≤ 2) u u) x = (Real.cos (2 * Real.pi * x)) ^ 2) ∧
      (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
        (PeriodicSobolev.derivL 1 u) x = -(2 * Real.pi) * Real.sin (2 * Real.pi * x)) ∧
      (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.helmholtzInvL 0 (PeriodicSobolev.toLower (Nat.zero_le 2) u)) x =
          Real.cos (2 * Real.pi * x) / (1 + (2 * Real.pi) ^ 2)) := by
  have hper : Function.Periodic (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 1 := fun x ↦ by
    dsimp only; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi _
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) :=
    (Real.contDiff_cos (n := 2)).comp ((contDiff_const (c := 2 * Real.pi)).mul contDiff_id)
  let u : PeriodicSobolev 1 1 2 := PeriodicSobolev.ofContDiff hper hcd
  have hu_eval (x : ℝ) : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u x =
      Real.cos (2 * Real.pi * x) :=
    PeriodicSobolev.evalLift_ofContDiff (by omega : 1 ≤ 2) hper hcd x
  refine ⟨?_, hu_eval, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun v ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) v 0) h0
    rw [hu_eval 0, PeriodicSobolev.evalLift_zero] at hval; simp at hval
  · intro x; rw [PeriodicSobolev.evalLift_mul, hu_eval, sq]
  · intro x
    rw [← PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1) u x]
    have hfun : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u =
        fun t : ℝ ↦ Real.cos (2 * Real.pi * t) := funext hu_eval
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
        (-(2 * Real.pi) * Real.sin (2 * Real.pi * x)) x := by
      refine ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul (2 * Real.pi))).congr_deriv ?_
      simp only [mul_one]; ring
    rw [hfun, hd.deriv]
  · intro x
    let hu_low := PeriodicSobolev.toLower (by omega : 1 ≤ 2) u
    have h_inv_eq : PeriodicSobolev.helmholtzInvL 0 (PeriodicSobolev.toLower (Nat.zero_le 2) u) =
        PeriodicSobolev.toLower (by omega : 2 ≤ 3) (PeriodicSobolev.helmholtzInvL 1 hu_low) := by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [PeriodicSobolev.val_toLower, PeriodicSobolev.torusCosCoeff_helmholtzInvL,
          PeriodicSobolev.torusCosCoeff_helmholtzInvL, PeriodicSobolev.val_toLower,
          PeriodicSobolev.val_toLower]
      · rw [PeriodicSobolev.val_toLower, PeriodicSobolev.torusSinCoeff_helmholtzInvL,
          PeriodicSobolev.torusSinCoeff_helmholtzInvL, PeriodicSobolev.val_toLower,
          PeriodicSobolev.val_toLower]
    rw [h_inv_eq, PeriodicSobolev.evalLift_toLower,
      PeriodicSobolev.evalLift_helmholtzInvL (by omega : 1 ≤ 1) hu_low x]
    have hfun : PeriodicSobolev.evalLift (by omega : 1 ≤ 1) hu_low =
        fun t : ℝ ↦ Real.cos (2 * Real.pi * t) :=
      funext fun t ↦ by rw [PeriodicSobolev.evalLift_toLower, hu_eval t]
    rw [hfun, Fourier.unitHelmholtzConv_cos_two_pi x]

end Witnesses
end UnitAddTorus
