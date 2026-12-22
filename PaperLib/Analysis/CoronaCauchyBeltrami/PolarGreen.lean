module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.MeasureTheory.Integral.Circle.Haar

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Wirtinger Calculus Helpers and Polar Green–Laplacian Identity

standard Lean axioms Wirtinger derivative rules and the polar Green–Laplacian identity on the
unit disc,
used in Wolff's $\bar{\partial}$ proof of Carleson's corona theorem (`WolffCoronaH.lean`).

For any $u \in C^2(B(0, R))$ with $R > 1$,
$$\int_0^1 u(e^{2\pi i t})\,dt - u(0)
  = 4 \int_0^1 r \log(1/r) \int_0^1 (\partial\bar{\partial} u)(r e^{2\pi i t})\,dt\,dr.$$
-/

@[expose] public section

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate Real

namespace Complex

section PolarGreen

/-- Scalar holomorphic Wirtinger derivative $\partial u(z) = (\partial u)_z(1)$. -/
noncomputable def wD (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv u z 1

theorem wD_def (u : ℂ → ℂ) (z : ℂ) : wD u z = TauCeti.wirtingerDeriv u z 1 := rfl

lemma wD_congr_of_eventuallyEq {u v : ℂ → ℂ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    wD u z = wD v z := by
  rw [wD_def, wD_def, h.wirtingerDeriv_eq]

/-- Scalar antiholomorphic Wirtinger derivative $\bar{\partial} u(z) = (\bar{\partial} u)_z(1)$. -/
noncomputable def wDBar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv u z 1

theorem wDBar_def (u : ℂ → ℂ) (z : ℂ) : wDBar u z = TauCeti.conjWirtingerDeriv u z 1 := rfl

lemma wDBar_congr_of_eventuallyEq {u v : ℂ → ℂ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    wDBar u z = wDBar v z := by
  rw [wDBar_def, wDBar_def, h.conjWirtingerDeriv_eq]

/-- Unit-speed parametrization $t \mapsto e^{2\pi i t}$ of the unit circle. -/
noncomputable def circPt (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem circPt_def (t : ℝ) : circPt t = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := rfl

@[simp]
lemma norm_circPt (t : ℝ) : ‖circPt t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

@[simp]
lemma circPt_mul_conj (t : ℝ) : circPt t * conj (circPt t) = 1 := by
  rw [Complex.mul_conj', norm_circPt]; norm_num

@[simp]
lemma conj_mul_circPt (t : ℝ) : conj (circPt t) * circPt t = 1 := by
  rw [mul_comm, circPt_mul_conj]

lemma circPt_zero : circPt 0 = 1 := by simp [circPt]

lemma circPt_one : circPt 1 = 1 := by
  simp [circPt, mul_one, Complex.exp_two_pi_mul_I]

lemma circPt_eq_toCircle (t : ℝ) :
    circPt t = (AddCircle.toCircle (t : UnitAddCircle) : ℂ) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circPt]

lemma hasDerivAt_circPt (t : ℝ) :
    HasDerivAt circPt (((2 * Real.pi : ℝ) : ℂ) * Complex.I * circPt t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (hmul.ofReal_comp).mul_const Complex.I
  exact (h1.cexp).congr_deriv (by simp [circPt]; ring)

lemma contDiff_circPt {n : WithTop ℕ∞} : ContDiff ℝ n circPt :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

lemma continuous_circPt : Continuous circPt :=
  (contDiff_circPt (n := 0)).continuous

lemma wD_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : wD (f + g) z = wD f z + wD g z := by
  simp [wD, TauCeti.wirtingerDeriv_add hf hg]

lemma wD_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : wD (f - g) z = wD f z - wD g z := by
  simp [wD, TauCeti.wirtingerDeriv_sub hf hg]

lemma wDBar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : wDBar (f + g) z = wDBar f z + wDBar g z := by
  simp [wDBar, TauCeti.conjWirtingerDeriv_add hf hg]

lemma wDBar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : wDBar (f - g) z = wDBar f z - wDBar g z := by
  simp [wDBar, TauCeti.conjWirtingerDeriv_sub hf hg]

lemma wD_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wD (fun w ↦ f w * g w) z = f z * wD g z + wD f z * g z := by
  simpa [wD, smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hf hg (1 : ℂ)

lemma wDBar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wDBar (fun w ↦ f w * g w) z = f z * wDBar g z + wDBar f z * g z := by
  simpa [wDBar, smul_eq_mul] using TauCeti.conjWirtingerDeriv_smul_apply hf hg (1 : ℂ)

lemma wD_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {z : ℂ}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    wD (fun w ↦ ∑ i ∈ s, g i w) z = ∑ i ∈ s, wD (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [wD, TauCeti.wirtingerDeriv_apply]
  | insert a s has ih =>
    have ha : DifferentiableAt ℝ (g a) z := hg a (Finset.mem_insert_self a s)
    have hs : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ s, g i w) z :=
      DifferentiableAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    rw [show (fun w ↦ g a w + ∑ i ∈ s, g i w) = g a + (fun w ↦ ∑ i ∈ s, g i w) from rfl,
      wD_add ha hs, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

lemma wDBar_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {z : ℂ}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    wDBar (fun w ↦ ∑ i ∈ s, g i w) z = ∑ i ∈ s, wDBar (g i) z := by
  simp [wDBar, TauCeti.conjWirtingerDeriv_fun_sum hg]

lemma wD_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    wD f z = deriv f z := by
  rw [wD, hf.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

lemma wDBar_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    wDBar f z = 0 := by
  simp [wDBar, hf.conjWirtingerDeriv_eq_zero]

lemma wD_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wD (fun w ↦ conj (f w)) z = conj (wDBar f z) := by
  have hcomp : HasFDerivAt (fun w ↦ conj (f w)) (Complex.conjCLE.toContinuousLinearMap.comp
      (fderiv ℝ f z)) z := Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt
  rw [wD, wDBar, TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, map_mul, map_add, map_inv₀, map_ofNat,
    Complex.conj_I, neg_mul]
  ring

lemma wDBar_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wDBar (fun w ↦ conj (f w)) z = conj (wD f z) := by
  have hcomp : HasFDerivAt (fun w ↦ conj (f w)) (Complex.conjCLE.toContinuousLinearMap.comp
      (fderiv ℝ f z)) z := Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt
  rw [wD, wDBar, TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, map_mul, map_sub, map_inv₀, map_ofNat,
    Complex.conj_I, neg_mul, sub_neg_eq_add]

lemma wD_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf0 : f z ≠ 0) :
    wD (fun w ↦ (f w)⁻¹) z = -(wD f z / (f z) ^ 2) := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z := hf.inv hf0
  have h1 : wD (fun w ↦ f w * (f w)⁻¹) z = 0 := by
    have hev : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 z] (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hf.continuousAt.eventually_ne hf0] with w hw
      exact mul_inv_cancel₀ hw
    rw [wD, hev.wirtingerDeriv_eq, (differentiableAt_const (1 : ℂ)).wirtingerDeriv_eq_fderiv]
    simp
  rw [wD_mul hf hinv] at h1
  have h2 : f z * wD (fun w ↦ (f w)⁻¹) z = -(wD f z * (f z)⁻¹) :=
    eq_neg_of_add_eq_zero_left h1
  field_simp [hf0] at h2 ⊢
  linear_combination h2

lemma wDBar_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf0 : f z ≠ 0) :
    wDBar (fun w ↦ (f w)⁻¹) z = -(wDBar f z / (f z) ^ 2) := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z := hf.inv hf0
  have h1 : wDBar (fun w ↦ f w * (f w)⁻¹) z = 0 := by
    have hev : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 z] (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hf.continuousAt.eventually_ne hf0] with w hw
      exact mul_inv_cancel₀ hw
    rw [wDBar, hev.conjWirtingerDeriv_eq,
      (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero]
    simp
  rw [wDBar_mul hf hinv] at h1
  have h2 : f z * wDBar (fun w ↦ (f w)⁻¹) z = -(wDBar f z * (f z)⁻¹) :=
    eq_neg_of_add_eq_zero_left h1
  field_simp [hf0] at h2 ⊢
  linear_combination h2

lemma contDiffAt_wD {g : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (wD g) z := by
  have h (v : ℂ) : ContDiffAt ℝ m (fun w ↦ fderiv ℝ g w v) z :=
    (hg.fderiv_right hmn).clm_apply contDiffAt_const
  have hfun : wD g = fun w ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ g w 1 - Complex.I • fderiv ℝ g w Complex.I) := by
    ext w
    simp [wD, TauCeti.wirtingerDeriv_apply]
  rw [hfun]
  exact ((h 1).sub ((h Complex.I).const_smul Complex.I)).const_smul _

lemma contDiffAt_wDBar {g : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (wDBar g) z :=
  hg.conjWirtingerDeriv_apply hmn 1

private lemma hasFDerivAt_wD {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (wD g) ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) z).flip 1 -
      Complex.I • (fderiv ℝ (fderiv ℝ g) z).flip Complex.I)) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt
      (fun y ↦ (2 : ℂ)⁻¹ • (fderiv ℝ g y 1 - Complex.I • fderiv ℝ g y Complex.I))
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) z).flip 1 -
        Complex.I • (fderiv ℝ (fderiv ℝ g) z).flip Complex.I)) z := by
    refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).sub
      ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)).const_smul
        Complex.I)).const_smul (2 : ℂ)⁻¹).congr_fderiv ?_
    ext a
    simp
  refine h1.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp [wD, TauCeti.wirtingerDeriv_apply]

lemma wDBar_wD_eq_wD_wDBar {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    wDBar (wD g) z = wD (wDBar g) z := by
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  have h1 := (hasFDerivAt_wD hg).fderiv
  have h2 := (hg.hasFDerivAt_conjWirtingerDeriv_apply (1 : ℂ)).fderiv
  rw [wDBar, wD, TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  change (2 : ℂ)⁻¹ •
      (fderiv ℝ (wD g) z 1 + Complex.I • fderiv ℝ (wD g) z (Complex.I • 1)) =
    (2 : ℂ)⁻¹ • (fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv g y 1) z 1 -
      Complex.I • fderiv ℝ (fun y ↦ TauCeti.conjWirtingerDeriv g y 1) z (Complex.I • 1))
  rw [h1, h2]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    mul_one, hsymm Complex.I 1]
  ring

private lemma hasDerivAt_comp_real {g : ℂ → ℂ} {γ : ℝ → ℂ} {s : ℝ} {v : ℂ}
    (hg : DifferentiableAt ℝ g (γ s)) (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun x ↦ g (γ x)) (v * wD g (γ s) + conj v * wDBar g (γ s)) s := by
  have hcomp : HasDerivAt (fun x ↦ g (γ x)) ((fderiv ℝ g (γ s)) v) s :=
    hg.hasFDerivAt.comp_hasDerivAt s hγ
  refine hcomp.congr_deriv ?_
  rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
  simp [wD, wDBar, smul_eq_mul]

/-- Pointwise polar Laplacian identity for a $C^2$ function `u` on `ball 0 R`. -/
private lemma polar_laplacian_identity {u : ℂ → ℂ} {R : ℝ}
    (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) R)) {r t : ℝ} (hr : |r| < R) :
    let e := circPt t
    let z := (r : ℂ) * e
    HasDerivAt (fun ρ : ℝ ↦
        (ρ : ℂ) * (e * wD u ((ρ : ℂ) * e) + conj e * wDBar u ((ρ : ℂ) * e)))
      (e * wD u z + conj e * wDBar u z +
        (r : ℂ) * (e ^ 2 * wD (wD u) z + conj e ^ 2 * wDBar (wDBar u) z +
          2 * wD (wDBar u) z)) r ∧
    HasDerivAt (fun s : ℝ ↦
        (r : ℂ) * (Complex.I * circPt s * wD u ((r : ℂ) * circPt s) -
          Complex.I * conj (circPt s) * wDBar u ((r : ℂ) * circPt s)))
      (((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * (-(e * wD u z) - conj e * wDBar u z) +
        (r : ℂ) ^ 2 * (-(e ^ 2 * wD (wD u) z) - conj e ^ 2 * wDBar (wDBar u) z +
          2 * wD (wDBar u) z))) t := by
  intro e z
  have hz_mem : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt, mul_one]
    exact hr
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (isOpen_ball.mem_nhds hz_mem)
  have hd_wD : DifferentiableAt ℝ (wD u) z :=
    (contDiffAt_wD hu2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)
  have hd_wDBar : DifferentiableAt ℝ (wDBar u) z :=
    (contDiffAt_wDBar hu2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)
  have hcomm : wDBar (wD u) z = wD (wDBar u) z := wDBar_wD_eq_wD_wDBar hu2
  have hec : e * conj e = 1 := circPt_mul_conj t
  have hce : conj e * e = 1 := conj_mul_circPt t
  constructor
  · have hγ : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * e) e r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e
    have h1 := hasDerivAt_comp_real hd_wD hγ
    have h2 := hasDerivAt_comp_real hd_wDBar hγ
    have hsum : HasDerivAt
        (fun ρ : ℝ ↦ e * wD u ((ρ : ℂ) * e) + conj e * wDBar u ((ρ : ℂ) * e))
        (e * (e * wD (wD u) z + conj e * wDBar (wD u) z) +
          conj e * (e * wD (wDBar u) z + conj e * wDBar (wDBar u) z)) r :=
      (h1.const_mul e).add (h2.const_mul (conj e))
    have hprod := (Complex.ofRealCLM.hasDerivAt (x := r)).mul hsum
    refine hprod.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, hcomm]
    linear_combination (r : ℂ) * wD (wDBar u) z * hec + (r : ℂ) * wD (wDBar u) z * hce
  · have hce_deriv : HasDerivAt (fun s : ℝ ↦ conj (circPt s))
        (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I * conj e)) t := by
      have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circPt t)
      refine hc.congr_deriv ?_
      simp [e, Complex.conj_ofReal, map_ofNat]
    have hγ : HasDerivAt (fun s : ℝ ↦ (r : ℂ) * circPt s)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((r : ℂ) * e)) t :=
      ((hasDerivAt_circPt t).const_mul (r : ℂ)).congr_deriv (by ring)
    have hγ_conj : conj (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((r : ℂ) * e)) =
        -(((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((r : ℂ) * conj e)) := by
      simp [e, Complex.conj_ofReal, map_ofNat]
    have h1 := hasDerivAt_comp_real hd_wD hγ
    have h2 := hasDerivAt_comp_real hd_wDBar hγ
    have hA := ((hasDerivAt_circPt t).const_mul Complex.I).mul h1
    have hB := (hce_deriv.const_mul Complex.I).mul h2
    have hdiff := (hA.sub hB).const_mul (r : ℂ)
    refine hdiff.congr_deriv ?_
    have hc2 : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hγ_conj, hcomm, hc2]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination
      2 * (Real.pi : ℂ) * (r : ℂ) ^ 2 * wD (wDBar u) z * hec +
      2 * (Real.pi : ℂ) * (r : ℂ) ^ 2 * wD (wDBar u) z * hce

/-- **Polar Green–Laplacian identity** on the unit disc for any $C^2$ function on a larger ball
`ball 0 R` ($R > 1$). -/
theorem polar_green_identity {u : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) R)) :
    (∫ t in (0 : ℝ)..1, u (circPt t)) - u 0 =
      4 * ∫ r in (0 : ℝ)..1,
        (((r * Real.log (1 / r) : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..1, wD (wDBar u) ((r : ℂ) * circPt t)) := by
  let U : Set ℝ := Set.Ioo (-R) R
  have hU_open : IsOpen U := isOpen_Ioo
  have hmap_ball : ∀ p : ℝ × ℝ, p.1 ∈ U →
      (p.1 : ℂ) * circPt p.2 ∈ ball (0 : ℂ) R := fun p hp ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt, mul_one]
    exact abs_lt.mpr hp
  have hmap_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * circPt p.2) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_circPt.comp contDiff_snd)
  have hu_comp : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ u ((p.1 : ℂ) * circPt p.2))
      (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
    hu.comp hmap_cd.contDiffOn fun p hp ↦ hmap_ball p hp.1
  have hwD_cd : ContDiffOn ℝ 1 (wD u) (ball (0 : ℂ) R) := fun z hz ↦
    (contDiffAt_wD (hu.contDiffAt (isOpen_ball.mem_nhds hz))
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  have hwDB_cd : ContDiffOn ℝ 1 (wDBar u) (ball (0 : ℂ) R) := fun z hz ↦
    (contDiffAt_wDBar (hu.contDiffAt (isOpen_ball.mem_nhds hz))
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  have hwDD_c : ContinuousOn (wD (wD u)) (ball (0 : ℂ) R) := fun z hz ↦
    (contDiffAt_wD (hwD_cd.contDiffAt (isOpen_ball.mem_nhds hz))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hwBB_c : ContinuousOn (wDBar (wDBar u)) (ball (0 : ℂ) R) := fun z hz ↦
    (contDiffAt_wDBar (hwDB_cd.contDiffAt (isOpen_ball.mem_nhds hz))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hwDB_D_c : ContinuousOn (wD (wDBar u)) (ball (0 : ℂ) R) := fun z hz ↦
    (contDiffAt_wD (hwDB_cd.contDiffAt (isOpen_ball.mem_nhds hz))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  let M : ℝ → ℂ := fun r ↦ ∫ t in (0 : ℝ)..1, u ((r : ℂ) * circPt t)
  let radialDeriv : ℝ → ℝ → ℂ := fun r t ↦
    circPt t * wD u ((r : ℂ) * circPt t) + conj (circPt t) * wDBar u ((r : ℂ) * circPt t)
  let N : ℝ → ℂ := fun r ↦ (r : ℂ) * ∫ t in (0 : ℝ)..1, radialDeriv r t
  have hrad_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ radialDeriv p.1 p.2)
      (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
    ((contDiff_circPt.comp contDiff_snd).contDiffOn.mul
      (hwD_cd.comp (hmap_cd.of_le one_le_two).contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Set.uIcc (0 : ℝ) 1) ↦ hmap_ball p hp.1)).add
      (((Complex.conjCLE.contDiff.comp contDiff_circPt).comp contDiff_snd).contDiffOn.mul
      (hwDB_cd.comp (hmap_cd.of_le one_le_two).contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Set.uIcc (0 : ℝ) 1) ↦ hmap_ball p hp.1))
  have hradial_eq : ∀ r ∈ U, ∀ t : ℝ,
      HasDerivAt (fun ρ : ℝ ↦ u ((ρ : ℂ) * circPt t)) (radialDeriv r t) r := by
    intro r hr t
    have hz : (r : ℂ) * circPt t ∈ ball (0 : ℂ) R := hmap_ball (r, t) hr
    have hu1 : DifferentiableAt ℝ u ((r : ℂ) * circPt t) :=
      (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hγ : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * circPt t) (circPt t) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (circPt t)
    exact hasDerivAt_comp_real hu1 hγ
  have hM_deriv : ∀ r ∈ U, HasDerivAt M (∫ t in (0 : ℝ)..1, radialDeriv r t) r := by
    intro r hr
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (f := fun (ρ : ℝ) (t : ℝ) ↦ u ((ρ : ℂ) * circPt t)) (μ := volume) (x₀ := r)
      (u := U) (a := 0) (b := 1) (hU_open.mem_nhds hr) (hu_comp.of_le one_le_two)
    have hcont_r : ContinuousOn (fun t : ℝ ↦ radialDeriv r t) (Set.uIcc 0 1) :=
      hrad_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨hr, ht⟩
    have hint_fderiv : ContinuousOn
        (fun t : ℝ ↦ fderiv ℝ (fun ρ : ℝ ↦ u ((ρ : ℂ) * circPt t)) r) (Set.uIcc 0 1) := by
      have hclm : Continuous (fun c : ℂ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight c) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).continuous
      refine (hclm.comp_continuousOn hcont_r).congr fun t _ ↦ ?_
      ext
      simp only [Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      rw [fderiv_apply_one_eq_deriv, (hradial_eq r hr t).deriv]
    refine hfd.hasDerivAt.congr_deriv ?_
    rw [intervalIntegral.integral_of_le zero_le_one,
      ContinuousLinearMap.integral_apply hint_fderiv.intervalIntegrable.1,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [fderiv_apply_one_eq_deriv, (hradial_eq r hr t).deriv]
  have hN_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt N
        (4 * (r : ℂ) * ∫ t in (0 : ℝ)..1, wD (wDBar u) ((r : ℂ) * circPt t)) r := by
    intro r ⟨hr0, hrR⟩
    have hrU : r ∈ U := ⟨by linarith, hrR⟩
    have hr_abs : |r| < R := by rw [abs_of_pos hr0]; exact hrR
    have hcd_N : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * radialDeriv p.1 p.2)
        (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul hrad_cd
    let F2 : ℝ → ℂ := fun t ↦
      circPt t * wD u ((r : ℂ) * circPt t) + conj (circPt t) * wDBar u ((r : ℂ) * circPt t) +
        (r : ℂ) * (circPt t ^ 2 * wD (wD u) ((r : ℂ) * circPt t) +
          conj (circPt t) ^ 2 * wDBar (wDBar u) ((r : ℂ) * circPt t) +
          2 * wD (wDBar u) ((r : ℂ) * circPt t))
    have hpt : ∀ t : ℝ, HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * radialDeriv ρ t) (F2 t) r :=
      fun _ ↦ (polar_laplacian_identity hu hr_abs).1
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (f := fun (ρ : ℝ) (t : ℝ) ↦ (ρ : ℂ) * radialDeriv ρ t) (μ := volume) (x₀ := r)
      (u := U) (a := 0) (b := 1) (hU_open.mem_nhds hrU) hcd_N
    have hN_eq : (fun ρ : ℝ ↦ ∫ t in (0 : ℝ)..1, (ρ : ℂ) * radialDeriv ρ t) = N := by
      funext ρ; simp [N, intervalIntegral.integral_const_mul]
    rw [hN_eq] at hfd
    have hγ_c : Continuous (fun t : ℝ ↦ (r : ℂ) * circPt t) :=
      continuous_const.mul continuous_circPt
    have hγ_mem : ∀ t : ℝ, (r : ℂ) * circPt t ∈ ball (0 : ℂ) R :=
      fun t ↦ hmap_ball (r, t) hrU
    have hF2_cont : Continuous F2 :=
      ((continuous_circPt.mul (hwD_cd.continuousOn.comp_continuous hγ_c hγ_mem)).add
        ((Complex.conjCLE.continuous.comp continuous_circPt).mul
          (hwDB_cd.continuousOn.comp_continuous hγ_c hγ_mem))).add
        (continuous_const.mul (((continuous_circPt.pow 2).mul
          (hwDD_c.comp_continuous hγ_c hγ_mem)).add
          (((Complex.conjCLE.continuous.comp continuous_circPt).pow 2).mul
            (hwBB_c.comp_continuous hγ_c hγ_mem)) |>.add
          (continuous_const.mul (hwDB_D_c.comp_continuous hγ_c hγ_mem))))
    have hdN : HasDerivAt N (∫ t in (0 : ℝ)..1, F2 t) r := by
      refine hfd.hasDerivAt.congr_deriv ?_
      have hclm_cont : ContinuousOn
          (fun t : ℝ ↦ fderiv ℝ (fun ρ : ℝ ↦ (ρ : ℂ) * radialDeriv ρ t) r)
          (Set.uIcc 0 1) := by
        have hclm : Continuous (fun c : ℂ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight c) :=
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).continuous
        refine (hclm.comp hF2_cont).continuousOn.congr fun t _ ↦ ?_
        ext
        simp only [Function.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
        rw [fderiv_apply_one_eq_deriv, (hpt t).deriv]
      rw [intervalIntegral.integral_of_le zero_le_one,
        ContinuousLinearMap.integral_apply hclm_cont.intervalIntegrable.1,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [fderiv_apply_one_eq_deriv, (hpt t).deriv]
    refine hdN.congr_deriv ?_
    let g_ang : ℝ → ℂ := fun s ↦
      (r : ℂ) * (Complex.I * circPt s * wD u ((r : ℂ) * circPt s) -
        Complex.I * conj (circPt s) * wDBar u ((r : ℂ) * circPt s))
    let g_ang' : ℝ → ℂ := fun s ↦
      ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * (-(circPt s * wD u ((r : ℂ) * circPt s)) -
          conj (circPt s) * wDBar u ((r : ℂ) * circPt s)) +
        (r : ℂ) ^ 2 * (-(circPt s ^ 2 * wD (wD u) ((r : ℂ) * circPt s)) -
          conj (circPt s) ^ 2 * wDBar (wDBar u) ((r : ℂ) * circPt s) +
          2 * wD (wDBar u) ((r : ℂ) * circPt s)))
    have hrel' : ∀ s : ℝ, g_ang' s =
        ((2 * Real.pi : ℝ) : ℂ) * (4 * (r : ℂ) ^ 2 * wD (wDBar u) ((r : ℂ) * circPt s) -
          (r : ℂ) * F2 s) := fun s ↦ by dsimp [g_ang', F2]; ring
    have hwDB_D_cont : Continuous (fun t : ℝ ↦ wD (wDBar u) ((r : ℂ) * circPt t)) :=
      hwDB_D_c.comp_continuous hγ_c hγ_mem
    have hg_cont : Continuous g_ang' := by
      rw [show g_ang' = fun s ↦ ((2 * Real.pi : ℝ) : ℂ) *
          (4 * (r : ℂ) ^ 2 * wD (wDBar u) ((r : ℂ) * circPt s) - (r : ℂ) * F2 s) from
        funext hrel']
      exact continuous_const.mul
        ((continuous_const.mul hwDB_D_cont).sub (continuous_const.mul hF2_cont))
    have h_ang_zero : ∫ s in (0 : ℝ)..1, g_ang' s = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g_ang) (f' := g_ang') (a := 0) (b := 1)
        (fun s _ ↦ (polar_laplacian_identity hu hr_abs).2) (hg_cont.intervalIntegrable 0 1)
      rw [hftc]; simp [g_ang, circPt_zero, circPt_one]
    have hrel : ∀ t : ℝ, (r : ℂ) * F2 t + (((2 * Real.pi : ℝ) : ℂ))⁻¹ * g_ang' t =
        4 * (r : ℂ) ^ 2 * wD (wDBar u) ((r : ℂ) * circPt t) := fun t ↦ by
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
      rw [hrel' t]
      field_simp [h2pi]
      ring
    have hF2_int : IntervalIntegrable F2 volume 0 1 := hF2_cont.intervalIntegrable 0 1
    have hg_int : IntervalIntegrable g_ang' volume 0 1 := hg_cont.intervalIntegrable 0 1
    have hint_eq : (r : ℂ) * (∫ t in (0 : ℝ)..1, F2 t) =
        4 * (r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1, wD (wDBar u) ((r : ℂ) * circPt t) := by
      calc (r : ℂ) * (∫ t in (0 : ℝ)..1, F2 t)
          = (r : ℂ) * (∫ t in (0 : ℝ)..1, F2 t) +
              (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (∫ t in (0 : ℝ)..1, g_ang' t) := by
              rw [h_ang_zero, mul_zero, add_zero]
        _ = ∫ t in (0 : ℝ)..1,
              ((r : ℂ) * F2 t + (((2 * Real.pi : ℝ) : ℂ))⁻¹ * g_ang' t) := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_add (hF2_int.const_mul _) (hg_int.const_mul _)]
        _ = ∫ t in (0 : ℝ)..1, (4 * (r : ℂ) ^ 2 * wD (wDBar u) ((r : ℂ) * circPt t)) :=
            intervalIntegral.integral_congr fun t _ ↦ hrel t
        _ = 4 * (r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1, wD (wDBar u) ((r : ℂ) * circPt t) :=
            intervalIntegral.integral_const_mul _ _
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    exact mul_left_cancel₀ hr_ne (by linear_combination hint_eq)
  -- Integrate F(r) = M(r) + log(1/r) * N(r) on [ε, 1] and send ε → 0⁺.
  let I_lap : ℝ → ℂ := fun r ↦ ∫ t in (0 : ℝ)..1, wD (wDBar u) ((r : ℂ) * circPt t)
  have hI_lap_cont : ContinuousOn I_lap (Set.Icc 0 1) := by
    intro r₀ hr₀
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ wD (wDBar u) ((p.1 : ℂ) * circPt p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hwDB_D_c.comp hmap_cd.continuous.continuousOn fun p hp ↦
        hmap_ball p ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont2
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
        ((hcont2.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
          ⟨hr, by rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht⟩).mono
            Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
        Eventually.of_forall fun t ht ↦ by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
          exact hB (r, t) ⟨hr, ht'⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t ht ↦ by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        exact hcont2.comp (continuousOn_id.prodMk continuousOn_const)
          (fun r hr ↦ ⟨hr, ht'⟩) r₀ hr₀
  have hlog_lim0 : Tendsto (fun x : ℝ ↦ x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simpa [one_div, Real.log_inv, mul_comm, mul_neg] using h1.neg
  have hlog_cont : ContinuousOn (fun r : ℝ ↦ r * Real.log (1 / r)) (Set.Icc 0 1) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [ContinuousWithinAt, zero_mul, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlog_lim0 ε hε
      refine ⟨δ, hδ, fun x hx hdx ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa using hε
      · exact hlt (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hdx
    · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      exact (continuousAt_id.mul ((continuousAt_const.div continuousAt_id hpos.ne').log
        (div_pos one_pos hpos).ne')).continuousWithinAt
  let G_int : ℝ → ℂ := fun r ↦ (((r * Real.log (1 / r) : ℝ) : ℂ) * I_lap r)
  have hG_cont : ContinuousOn G_int (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hlog_cont).mul hI_lap_cont
  have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      M 1 - (M ε + (((Real.log (1 / ε) : ℝ) : ℂ) * N ε)) =
        4 * ∫ r in ε..1, G_int r := by
    intro ε ⟨hε0, hε1⟩
    let F : ℝ → ℂ := fun r ↦ M r + (((Real.log (1 / r) : ℝ) : ℂ) * N r)
    have hF_deriv : ∀ r ∈ Set.uIcc ε 1, HasDerivAt F (4 * G_int r) r := by
      intro r hr
      rw [Set.uIcc_of_le hε1.le] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hR
      have hrU : r ∈ U := ⟨by linarith, hrR⟩
      have hMd : HasDerivAt M (∫ t in (0 : ℝ)..1, radialDeriv r t) r := hM_deriv r hrU
      have hNd : HasDerivAt N (4 * (r : ℂ) * I_lap r) r := hN_deriv r ⟨hr0, hrR⟩
      have hlogd : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-r⁻¹) r := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-r⁻¹) r :=
          (Real.hasDerivAt_log hr0.ne').neg
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr0] with x _
        simp [one_div, Real.log_inv]
      have hlogC : HasDerivAt (fun x : ℝ ↦ ((Real.log (1 / x) : ℝ) : ℂ))
          (((-r⁻¹ : ℝ) : ℂ)) r := hlogd.ofReal_comp
      refine (hMd.add (hlogC.mul hNd)).congr_deriv ?_
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      dsimp only [N, G_int]
      push_cast
      field_simp [hr_ne]
      ring
    have hG_int : IntervalIntegrable (fun r ↦ 4 * G_int r) volume ε 1 :=
      ((continuousOn_const.mul hG_cont).mono (by
        rw [Set.uIcc_of_le hε1.le]; exact Set.Icc_subset_Icc hε0.le le_rfl)).intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hG_int
    rw [intervalIntegral.integral_const_mul] at h
    simpa [F, div_one, Real.log_one] using h.symm
  have hM_cont : ContinuousAt M 0 :=
    (hM_deriv 0 ⟨by linarith, by linarith⟩).continuousAt
  have hM0 : M 0 = u 0 := by simp [M]
  have hN_tendsto :
      Tendsto (fun ε : ℝ ↦ (((Real.log (1 / ε) : ℝ) : ℂ) * N ε))
        (𝓝[>] 0) (𝓝 0) := by
    have hrad_cont : ContinuousAt (fun r : ℝ ↦ ∫ t in (0 : ℝ)..1, radialDeriv r t) 0 :=
      (hrad_cd.parametric_intervalIntegral hU_open).continuousOn.continuousAt
        (hU_open.mem_nhds ⟨by linarith, by linarith⟩)
    have h1 : Tendsto (fun ε : ℝ ↦ (((ε * Real.log (1 / ε) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, radialDeriv ε t)) (𝓝[>] 0)
        (𝓝 (0 * ∫ t in (0 : ℝ)..1, radialDeriv 0 t)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hlog_lim0).mul
        (hrad_cont.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h1
    refine h1.congr' (Eventually.of_forall fun ε ↦ ?_)
    dsimp only [N]; push_cast; ring
  have hLHS : Tendsto (fun ε : ℝ ↦ M 1 - (M ε + (((Real.log (1 / ε) : ℝ) : ℂ) * N ε)))
      (𝓝[>] 0) (𝓝 (M 1 - u 0)) := by
    have := (tendsto_const_nhds (x := M 1)).sub
      ((hM_cont.tendsto.mono_left nhdsWithin_le_nhds).add hN_tendsto)
    simpa [hM0] using this
  have hRHS : Tendsto (fun ε : ℝ ↦ 4 * ∫ r in ε..1, G_int r)
      (𝓝[>] 0) (𝓝 (4 * ∫ r in (0 : ℝ)..1, G_int r)) := by
    have hint_all : IntervalIntegrable G_int volume 0 1 :=
      (hG_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hcont_prim : ContinuousOn (fun ε : ℝ ↦ ∫ r in (0 : ℝ)..ε, G_int r)
        (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
        (f := G_int) (μ := volume)
        (by rw [Set.uIcc_of_le zero_le_one]; exact hG_cont.integrableOn_Icc)
      rwa [Set.uIcc_of_le zero_le_one] at h
    have hprim0 : Tendsto (fun ε : ℝ ↦ ∫ r in (0 : ℝ)..ε, G_int r)
        (𝓝[>] 0) (𝓝 0) := by
      have hc := hcont_prim 0 ⟨le_rfl, zero_le_one⟩
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
      obtain ⟨η, hη, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc δ hδ
      refine ⟨min η 1, lt_min hη zero_lt_one,
        fun x hx hdx ↦ hlt ⟨hx.le, ?_⟩ (hdx.trans_le (min_le_left _ _))⟩
      have : |x| < 1 := by simpa [Real.dist_eq] using hdx.trans_le (min_le_right _ _)
      linarith [(abs_lt.mp this).2]
    have hsub : Tendsto
        (fun ε : ℝ ↦ (∫ r in (0 : ℝ)..1, G_int r) - ∫ r in (0 : ℝ)..ε, G_int r)
        (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..1, G_int r)) := by
      simpa using tendsto_const_nhds.sub hprim0
    refine (hsub.const_mul 4).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    congr 1
    have hε_mem : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hε0.le, hε1.le⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left hε_mem))
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right hε_mem))
    linear_combination -h1
  have heq := tendsto_nhds_unique hLHS (hRHS.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hFTC ε hε).symm))
  simpa [M, G_int, I_lap] using heq

end PolarGreen

end Complex
