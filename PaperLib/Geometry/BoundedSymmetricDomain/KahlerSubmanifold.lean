module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Kähler Connections, Holomorphic Second Fundamental Forms, and the Gauss Equation

Kähler potential metrics, Chern–Kähler Christoffel operators, holomorphic second fundamental forms,
totally geodesic holomorphic maps, Kähler geodesics, and the pointwise Kähler Gauss equation.

## Main declarations

* `Complex.wirtingerDeriv`, `Complex.wirtingerBarDeriv`, `Complex.metricOp`,
  `Complex.kahlerChristoffel`, `Complex.holomorphicSecondFundForm`,
  `Complex.kahlerBisectionalCurvature`, `Complex.IsKahlerPotentialMetricOn`,
  `Complex.IsHolomorphicIsometryOn`, `Complex.IsTotallyGeodesicHolomorphicMapOn`,
  `Complex.IsKahlerGeodesicOn`, and `Complex.holomorphicSecondFundForm_symm`.
-/

public section

open Filter Function Metric Set
open scoped Topology

namespace Complex
section NormedSpace
variable {E E₁ E₂ F F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F] [NormedSpace
  ℂ F] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]

/-- Complex-linear `(1, 0)` Wirtinger derivative `∂f(z) : E →ₗ[ℂ] F`. -/
noncomputable def wirtingerDeriv (f : E → F) (z : E) : E →ₗ[ℂ] F where
  toFun u := (2 : ℂ)⁻¹ • (fderiv ℝ f z u - I • fderiv ℝ f z (I • u))
  map_add' u v := by simp only [smul_add, map_add]; module
  map_smul' c u := by simp only [← TauCeti.wirtingerDeriv_apply f z, map_smul, RingHom.id_apply]

lemma wirtingerDeriv_apply (f : E → F) (z u : E) :
    wirtingerDeriv f z u = (2 : ℂ)⁻¹ • (fderiv ℝ f z u - I • fderiv ℝ f z (I • u)) := by rfl

/-- Conjugate-linear `(0, 1)` Wirtinger derivative `∂̄f(z) : E →ₗ⋆[ℂ] F`. -/
noncomputable def wirtingerBarDeriv (f : E → F) (z : E) : E →ₗ⋆[ℂ] F where
  toFun u := (2 : ℂ)⁻¹ • (fderiv ℝ f z u + I • fderiv ℝ f z (I • u))
  map_add' u v := by simp only [smul_add, map_add]; module
  map_smul' c u := by simp only [← TauCeti.conjWirtingerDeriv_apply f z, map_smulₛₗ]

lemma wirtingerBarDeriv_apply (f : E → F) (z u : E) :
    wirtingerBarDeriv f z u = (2 : ℂ)⁻¹ • (fderiv ℝ f z u + I • fderiv ℝ f z (I • u)) := by rfl

private lemma wirtingerDeriv_eq_tauCeti (f : E → F) (z u : E) : wirtingerDeriv f z u =
    TauCeti.wirtingerDeriv f z u := (TauCeti.wirtingerDeriv_apply f z u).symm

private lemma wirtingerBarDeriv_eq_tauCeti (f : E → F) (z u : E) : wirtingerBarDeriv f z u =
    TauCeti.conjWirtingerDeriv f z u := (TauCeti.conjWirtingerDeriv_apply f z u).symm

/-- The `(1, 0)` and `(0, 1)` Wirtinger derivatives sum to the real Fréchet derivative. -/
@[simp, grind =] theorem wirtingerDeriv_add_wirtingerBarDeriv (f : E → F) (z u : E) : wirtingerDeriv
    f z u + wirtingerBarDeriv f z u = fderiv ℝ f z u := by
  rw [wirtingerDeriv_apply, wirtingerBarDeriv_apply]; module

/-- Decomposition of the real Fréchet derivative into `(1, 0)` and `(0, 1)` Wirtinger parts. -/
theorem fderiv_eq_wirtingerDeriv_add_wirtingerBarDeriv (f : E → F) (z u : E) : fderiv ℝ f z u =
    wirtingerDeriv f z u + wirtingerBarDeriv f z u := (wirtingerDeriv_add_wirtingerBarDeriv f z
    u).symm

private lemma wirtingerDeriv_congr_of_eventuallyEq {f₁ f₂ : E → F} {z : E} (h : f₁ =ᶠ[𝓝 z] f₂) :
    wirtingerDeriv f₁ z = wirtingerDeriv f₂ z := by ext u; simp [wirtingerDeriv_apply, h.fderiv_eq]

private lemma wirtingerBarDeriv_congr_of_eventuallyEq {f₁ f₂ : E → F} {z : E} (h : f₁ =ᶠ[𝓝 z] f₂) :
    wirtingerBarDeriv f₁ z = wirtingerBarDeriv f₂ z := by
  ext u; simp [wirtingerBarDeriv_apply, h.fderiv_eq]

private lemma wirtingerDeriv_add {f₁ f₂ : E → F} {z : E} (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ :
    DifferentiableAt ℝ f₂ z) : wirtingerDeriv (fun w ↦ f₁ w + f₂ w) z = wirtingerDeriv f₁ z +
    wirtingerDeriv f₂ z := by
  ext u; simp only [wirtingerDeriv_eq_tauCeti, LinearMap.add_apply]
  exact congr($(TauCeti.wirtingerDeriv_add hf₁ hf₂) u)

private lemma wirtingerDeriv_fintype_sum {ι : Type*} [Fintype ι] {f : ι → E → F} {z : E} (hf : ∀ i,
    DifferentiableAt ℝ (f i) z) (u : E) : wirtingerDeriv (fun w ↦ ∑ i, f i w) z u = ∑ i,
    wirtingerDeriv (f i) z u := by
  simp only [wirtingerDeriv_apply, fderiv_fun_sum fun i _ ↦ hf i, sum_apply, Finset.smul_sum, ←
    Finset.sum_sub_distrib]

private lemma wirtingerBarDeriv_fintype_sum {ι : Type*} [Fintype ι] {f : ι → E → F} {z : E} (hf : ∀
    i, DifferentiableAt ℝ (f i) z) (u : E) : wirtingerBarDeriv (fun w ↦ ∑ i, f i w) z u = ∑ i,
    wirtingerBarDeriv (f i) z u := by
  simp only [wirtingerBarDeriv_apply, fderiv_fun_sum fun i _ ↦ hf i, sum_apply, Finset.smul_sum, ←
    Finset.sum_add_distrib]

private lemma wirtingerDeriv_sum₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {f : ι₁ → ι₂ → E → ℂ} {z
    u : E} (hf : ∀ i j, DifferentiableAt ℝ (f i j) z) : wirtingerDeriv (fun ζ ↦ ∑ i, ∑ j, f i j ζ) z
    u = ∑ i, ∑ j, wirtingerDeriv (f i j) z u := (wirtingerDeriv_fintype_sum (fun i ↦
    DifferentiableAt.fun_sum fun j _ ↦ hf i j) u).trans (Finset.sum_congr rfl fun i _ ↦
    wirtingerDeriv_fintype_sum (hf i) u)

private lemma wirtingerBarDeriv_sum₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {f : ι₁ → ι₂ → E → ℂ}
    {z u : E} (hf : ∀ i j, DifferentiableAt ℝ (f i j) z) : wirtingerBarDeriv (fun ζ ↦ ∑ i, ∑ j, f i
    j ζ) z u = ∑ i, ∑ j, wirtingerBarDeriv (f i j) z u := (wirtingerBarDeriv_fintype_sum (fun i ↦
    DifferentiableAt.fun_sum fun j _ ↦ hf i j) u).trans (Finset.sum_congr rfl fun i _ ↦
    wirtingerBarDeriv_fintype_sum (hf i) u)

private lemma wirtingerDeriv_sum₃ {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {f : ι₁
    → ι₂ → ι₃ → E → ℂ} {z u : E} (hf : ∀ i j m, DifferentiableAt ℝ (f i j m) z) : wirtingerDeriv
    (fun ζ ↦ ∑ i, ∑ j, ∑ m, f i j m ζ) z u = ∑ i, ∑ j, ∑ m, wirtingerDeriv (f i j m) z u :=
    (wirtingerDeriv_sum₂ fun i j ↦ DifferentiableAt.fun_sum fun m _ ↦ hf i j m).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ wirtingerDeriv_fintype_sum (hf i
    j) u)

/-- Complex scalar multiplication commutes with `wirtingerDeriv`. -/
@[simp] theorem wirtingerDeriv_const_smul (c : ℂ) (f : E → F) (z : E) : wirtingerDeriv (fun w ↦ c •
    f w) z = c • wirtingerDeriv f z := by
  ext u; rw [show (fun w ↦ c • f w) = c • f from rfl]
  simp only [wirtingerDeriv_apply, fderiv_const_smul_field c, Pi.smul_apply, smul_apply,
    LinearMap.smul_apply]; module

/-- Complex scalar multiplication commutes with `wirtingerBarDeriv`. -/
@[simp] theorem wirtingerBarDeriv_const_smul (c : ℂ) (f : E → F) (z : E) : wirtingerBarDeriv (fun w
    ↦ c • f w) z = c • wirtingerBarDeriv f z := by
  ext u; simp only [wirtingerBarDeriv_eq_tauCeti, LinearMap.smul_apply]
  exact congr($(TauCeti.conjWirtingerDeriv_const_smul (g := f) (x := z) c) u)

/-- If `f` is complex differentiable at `z`, `wirtingerDeriv f z` agrees with `fderiv ℂ f z`. -/
theorem wirtingerDeriv_eq_fderiv {f : E → F} {z : E} (hf : DifferentiableAt ℂ f z) : wirtingerDeriv
    f z = (fderiv ℂ f z).toLinearMap := by
  ext u; rw [wirtingerDeriv_eq_tauCeti, hf.wirtingerDeriv_eq_fderiv]; rfl

/-- Pointwise evaluation of `wirtingerDeriv` on a map complex differentiable at `z`. -/
theorem wirtingerDeriv_apply_of_differentiableAt {f : E → F} {z : E} (hf : DifferentiableAt ℂ f z)
    (u : E) : wirtingerDeriv f z u = fderiv ℂ f z u := congr($(wirtingerDeriv_eq_fderiv hf) u)

/-- Cauchy–Riemann vanishing of `wirtingerBarDeriv` when `DifferentiableAt ℂ f z`. -/
theorem wirtingerBarDeriv_eq_zero {f : E → F} {z : E} (hf : DifferentiableAt ℂ f z) :
    wirtingerBarDeriv f z = 0 := by
  ext u; rw [wirtingerBarDeriv_eq_tauCeti, hf.conjWirtingerDeriv_eq_zero]; rfl

/-- Pointwise Cauchy–Riemann vanishing of `wirtingerBarDeriv` for `DifferentiableAt ℂ f z`. -/
theorem wirtingerBarDeriv_apply_of_differentiableAt {f : E → F} {z : E} (hf : DifferentiableAt ℂ f
    z) (u : E) : wirtingerBarDeriv f z u = 0 := congr($(wirtingerBarDeriv_eq_zero hf) u)

/-- If `f` is eventually even near `0`, its real Fréchet derivative at `0` vanishes. -/
theorem fderiv_zero_of_eventuallyEq_neg {f : E → F} (h : (fun z ↦ f (-z)) =ᶠ[𝓝 0] f) : fderiv ℝ f 0
    = 0 := by
  by_cases hf : DifferentiableAt ℝ f 0
  · let negL : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
    have hf0 : HasFDerivAt f (fderiv ℝ f 0) (negL 0) := by simpa [negL] using hf.hasFDerivAt
    have heq := (hf0.comp (0 : E) negL.hasFDerivAt).unique (hf.hasFDerivAt.congr_of_eventuallyEq h)
    ext u; have hu : -(fderiv ℝ f 0 u) = fderiv ℝ f 0 u := by simpa [negL] using congr($heq u)
    have h2 : (2 : ℝ) • fderiv ℝ f 0 u = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hu.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · exact fderiv_zero_of_not_differentiableAt hf

/-- If `f` is globally even (`∀ z, f (-z) = f z`), `fderiv ℝ f 0 = 0`. -/
theorem fderiv_zero_of_even {f : E → F} (h : ∀ z, f (-z) = f z) : fderiv ℝ f 0 = 0 :=
    fderiv_zero_of_eventuallyEq_neg (Eventually.of_forall h)

/-- If `f` is eventually even near `0`, `wirtingerDeriv f 0 = 0`. -/
theorem wirtingerDeriv_zero_of_eventuallyEq_neg {f : E → F} (h : (fun z ↦ f (-z)) =ᶠ[𝓝 0] f) :
    wirtingerDeriv f 0 = 0 := by
  ext u; simp [wirtingerDeriv_apply, fderiv_zero_of_eventuallyEq_neg h]

/-- If `f` is eventually even near `0`, `wirtingerBarDeriv f 0 = 0`. -/
theorem wirtingerBarDeriv_zero_of_eventuallyEq_neg {f : E → F} (h : (fun z ↦ f (-z)) =ᶠ[𝓝 0] f) :
    wirtingerBarDeriv f 0 = 0 := by
  ext u; simp [wirtingerBarDeriv_apply, fderiv_zero_of_eventuallyEq_neg h]

/-- If `f` is globally even (`∀ z, f (-z) = f z`), `wirtingerDeriv f 0 = 0`. -/
theorem wirtingerDeriv_zero_of_even {f : E → F} (h : ∀ z, f (-z) = f z) : wirtingerDeriv f 0 = 0 :=
    wirtingerDeriv_zero_of_eventuallyEq_neg (Eventually.of_forall h)

/-- If `f` is globally even (`∀ z, f (-z) = f z`), `wirtingerBarDeriv f 0 = 0`. -/
theorem wirtingerBarDeriv_zero_of_even {f : E → F} (h : ∀ z, f (-z) = f z) : wirtingerBarDeriv f 0 =
    0 := wirtingerBarDeriv_zero_of_eventuallyEq_neg (Eventually.of_forall h)

/-- Conjugation rule: `∂̄(conj ∘ f) = conj ∘ ∂f`. -/
@[simp] theorem wirtingerBarDeriv_conj_apply (f : E → ℂ) (z u : E) : wirtingerBarDeriv (fun w ↦
    starRingEnd ℂ (f w)) z u = starRingEnd ℂ (wirtingerDeriv f z u) := by
  rw [wirtingerBarDeriv_apply, wirtingerDeriv_apply, show fderiv ℝ (fun w ↦ starRingEnd ℂ (f w)) z =
    (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) from conjCLE.comp_fderiv]; apply Complex.ext <;> simp
    [sub_eq_add_neg]

/-- Conjugation rule: `∂(conj ∘ f) = conj ∘ ∂̄f`. -/
@[simp] theorem wirtingerDeriv_conj_apply (f : E → ℂ) (z u : E) : wirtingerDeriv (fun w ↦
    starRingEnd ℂ (f w)) z u = starRingEnd ℂ (wirtingerBarDeriv f z u) := by
  rw [wirtingerDeriv_apply, wirtingerBarDeriv_apply, show fderiv ℝ (fun w ↦ starRingEnd ℂ (f w)) z =
    (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) from conjCLE.comp_fderiv]; apply Complex.ext <;> simp
    [sub_eq_add_neg]

private lemma fderiv_comp_holomorphic_apply {F_map : E₁ → E₂} {h : E₂ → F} {z : E₁} (hh :
    DifferentiableAt ℝ h (F_map z)) (hF : DifferentiableAt ℂ F_map z) (a : E₁) : fderiv ℝ (h ∘
    F_map) z a = fderiv ℝ h (F_map z) (fderiv ℂ F_map z a) := by
  rw [fderiv_comp z hh (hF.restrictScalars ℝ), ContinuousLinearMap.comp_apply,
    hF.fderiv_restrictScalars ℝ]; rfl

/-- Chain rule for `wirtingerDeriv` along holomorphic `F_map` and real-differentiable `h`. -/
theorem wirtingerDeriv_comp_holomorphic_apply {F_map : E₁ → E₂} {h : E₂ → F} {z : E₁} (hh :
    DifferentiableAt ℝ h (F_map z)) (hF : DifferentiableAt ℂ F_map z) (u : E₁) : wirtingerDeriv (h ∘
    F_map) z u = wirtingerDeriv h (F_map z) (fderiv ℂ F_map z u) := by
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, fderiv_comp_holomorphic_apply hh hF,
    fderiv_comp_holomorphic_apply hh hF, map_smul]

/-- Chain rule for `wirtingerBarDeriv` along holomorphic `F_map` and real-differentiable `h`. -/
theorem wirtingerBarDeriv_comp_holomorphic_apply {F_map : E₁ → E₂} {h : E₂ → F} {z : E₁} (hh :
    DifferentiableAt ℝ h (F_map z)) (hF : DifferentiableAt ℂ F_map z) (u : E₁) : wirtingerBarDeriv
    (h ∘ F_map) z u = wirtingerBarDeriv h (F_map z) (fderiv ℂ F_map z u) := by
  rw [wirtingerBarDeriv_apply, wirtingerBarDeriv_apply, fderiv_comp_holomorphic_apply hh hF,
    fderiv_comp_holomorphic_apply hh hF, map_smul]

private lemma wirtingerDeriv_clm_comp (L : F₁ →L[ℂ] F₂) {f : E → F₁} {z : E} (hf : DifferentiableAt
    ℝ f z) (u : E) : wirtingerDeriv (fun z' ↦ L (f z')) z u = L (wirtingerDeriv f z u) := by
  let Lr : F₁ →L[ℝ] F₂ := L.restrictScalars ℝ
  have hL (a : E) : fderiv ℝ (fun z' ↦ L (f z')) z a = L (fderiv ℝ f z a) := by
    rw [show (fun z' ↦ L (f z')) = Lr ∘ f from rfl, fderiv_comp z Lr.differentiableAt hf, Lr.fderiv]
    rfl
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, hL u, hL (I • u), L.map_smul, L.map_sub,
    L.map_smul]

private lemma wirtingerDeriv_conj_mul_mul {q r s : E → ℂ} {z : E} (hq : DifferentiableAt ℂ q z)
    (hr : DifferentiableAt ℝ r z) (hs : DifferentiableAt ℝ s z) (u : E) : wirtingerDeriv (fun w ↦
    starRingEnd ℂ (q w) * (r w * s w)) z u = starRingEnd ℂ (q z) * (r z * wirtingerDeriv s z u +
    wirtingerDeriv r z u * s z) := by
  have hmul {a b : E → ℂ} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    wirtingerDeriv (fun w ↦ a w * b w) z u = a z * wirtingerDeriv b z u + wirtingerDeriv a z u * b
    z := by
    simpa only [wirtingerDeriv_eq_tauCeti, smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply ha
      hb u
  have hqc : DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (q w)) z := (conjCLE : ℂ →L[ℝ]
    ℂ).differentiableAt.comp z (hq.restrictScalars ℝ)
  rw [hmul hqc (hr.fun_mul hs), hmul hr hs, wirtingerDeriv_conj_apply,
    wirtingerBarDeriv_apply_of_differentiableAt hq u, map_zero, zero_mul, add_zero]

private lemma wirtingerDeriv_wirtingerDeriv_comm {ψ : E → F} {z : E} (hψ : ContDiffAt ℝ 2 ψ z) (u
    v : E) : wirtingerDeriv (fun y ↦ wirtingerDeriv ψ y v) z u = wirtingerDeriv (fun y ↦
    wirtingerDeriv ψ y u) z v := by
  have hsymm := hψ.isSymmSndFDerivAt (by simp)
  have hD := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd (a : E) : HasFDerivAt (fun y ↦ wirtingerDeriv ψ y a) ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ ψ)
    z).flip a - I • (fderiv ℝ (fderiv ℝ ψ) z).flip (I • a))) z := by
    refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const a z)).sub
      ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (I • a) z)).const_smul I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun y ↦ wirtingerDeriv_apply _ y a)
      |>.congr_fderiv (by ext b; simp)
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, (hd v).fderiv, (hd u).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, hsymm u v, hsymm (I • u) v,
    hsymm u (I • v), hsymm (I • u) (I • v)]; module

private lemma contDiffAt_leviForm_apply {Φ : E → ℝ} {z : E} {m n : WithTop ℕ∞} (hΦ : ContDiffAt ℝ n
    Φ z) (hmn : m + 2 ≤ n) (w v : E) : ContDiffAt ℝ m (fun z' ↦ TauCeti.leviForm Φ z' w v) z := by
  have hD2 : ContDiffAt ℝ m (fun z' ↦ fderiv ℝ (fderiv ℝ Φ) z') z :=
    (hΦ.fderiv_right (by rw [add_assoc]; exact_mod_cast hmn)).fderiv_right le_rfl
  have hc (a b : E) : ContDiffAt ℝ m (fun z' ↦ (fderiv ℝ (fderiv ℝ Φ) z' a b : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z ((hD2.clm_apply contDiffAt_const).clm_apply
    contDiffAt_const)
  rw [show (fun z' ↦ TauCeti.leviForm Φ z' w v) = fun z' ↦ (4 : ℂ)⁻¹ *
      (((fderiv ℝ (fderiv ℝ Φ) z' w v : ℂ) + (fderiv ℝ (fderiv ℝ Φ) z' (I • w) (I • v) : ℂ)) + I *
        ((fderiv ℝ (fderiv ℝ Φ) z' (I • w) v : ℂ) - (fderiv ℝ (fderiv ℝ Φ) z' w (I • v) : ℂ)))
    from funext fun z' ↦ by rw [TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply]; simp]
  exact (((hc w v).add (hc (I • w) (I • v))).add (((hc (I • w) v).sub (hc w (I • v))).const_smul
    I)).const_smul (4 : ℂ)⁻¹

variable {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : Set E} {g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ} {g₂ :
  E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ} {U₁ : Set E₁} {W : Set E₂} {F : E₁ → E₂}

/-- `g` is a Kähler potential metric with `C⁴` real potential `Φ` on an open set `U ⊆ E`. -/
def IsKahlerPotentialMetricOn (Φ : E → ℝ) (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (U : Set E) : Prop := IsOpen
    U ∧ ContDiffOn ℝ 4 Φ U ∧ (∀ z ∈ U, g z = TauCeti.leviForm Φ z) ∧ ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 <
    (g z v v).re

lemma isKahlerPotentialMetricOn_def (Φ : E → ℝ) (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (U : Set E) :
    IsKahlerPotentialMetricOn Φ g U = (IsOpen U ∧ ContDiffOn ℝ 4 Φ U ∧
      (∀ z ∈ U, g z = TauCeti.leviForm Φ z) ∧ ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < (g z v v).re) := by rfl

@[simp, grind =] lemma isKahlerPotentialMetricOn_iff :
    IsKahlerPotentialMetricOn Φ g U ↔ IsOpen U ∧ ContDiffOn ℝ 4 Φ U ∧
      (∀ z ∈ U, g z = TauCeti.leviForm Φ z) ∧ ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < (g z v v).re := by rfl

private lemma IsKahlerPotentialMetricOn.contDiffAt_apply (h : IsKahlerPotentialMetricOn Φ g U)
    {z : E} (hz : z ∈ U) (w v : E) : ContDiffAt ℝ 2 (fun z' ↦ g z' w v) z :=
  (contDiffAt_leviForm_apply (h.2.1.contDiffAt (h.1.mem_nhds hz)) (by norm_num) w
    v).congr_of_eventuallyEq
    (eventually_of_mem (h.1.mem_nhds hz) fun y hy ↦ congr($(h.2.2.1 y hy) w v))

private lemma IsKahlerPotentialMetricOn.differentiableAt_apply (h : IsKahlerPotentialMetricOn Φ g U)
    {z : E} (hz : z ∈ U) (w v : E) : DifferentiableAt ℝ (fun z' ↦ g z' w v) z :=
  (h.contDiffAt_apply hz w v).differentiableAt (by norm_num)

private lemma IsKahlerPotentialMetricOn.conj_apply (h : IsKahlerPotentialMetricOn Φ g U) {z : E}
    (hz : z ∈ U) (w v : E) : starRingEnd ℂ (g z w v) = g z v w := by
  rw [h.2.2.1 z hz]
  exact (TauCeti.isSymm_leviForm ((h.2.1.contDiffAt (h.1.mem_nhds hz)).of_le (by norm_num))).eq w v

private lemma IsKahlerPotentialMetricOn.coe_re_apply_self (h : IsKahlerPotentialMetricOn Φ g U) {z :
    E} (hz : z ∈ U) (v : E) : ((g z v v).re : ℂ) = g z v v := by
  rw [h.2.2.1 z hz, TauCeti.leviForm_apply_self
    ((h.2.1.contDiffAt (h.1.mem_nhds hz)).of_le (by norm_num)) v, ofReal_re]

/-- `F : E₁ → E₂` is a holomorphic isometry from `(U₁, g₁)` into `(W, g₂)`. -/
def IsHolomorphicIsometryOn (g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ) (g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ) (U₁ :
    Set E₁) (W : Set E₂) (F : E₁ → E₂) : Prop := MapsTo F U₁ W ∧ DifferentiableOn ℂ F U₁ ∧ ∀ z ∈ U₁,
    ∀ u v : E₁, g₂ (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) = g₁ z u v

lemma isHolomorphicIsometryOn_def (g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ) (g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ)
    (U₁ : Set E₁) (W : Set E₂) (F : E₁ → E₂) :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W F = (MapsTo F U₁ W ∧ DifferentiableOn ℂ F U₁ ∧
      ∀ z ∈ U₁, ∀ u v : E₁, g₂ (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) = g₁ z u v) := by rfl

@[simp, grind =] lemma isHolomorphicIsometryOn_iff :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W F ↔ MapsTo F U₁ W ∧ DifferentiableOn ℂ F U₁ ∧
      ∀ z ∈ U₁, ∀ u v : E₁, g₂ (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) = g₁ z u v := by rfl

/-- Every holomorphic isometry out of a point with positive definite metric is an immersion. -/
theorem IsHolomorphicIsometryOn.fderiv_injective (hF : IsHolomorphicIsometryOn g₁ g₂ U₁ W F) {z :
    E₁} (hz : z ∈ U₁) (hpos : ∀ v : E₁, v ≠ 0 → 0 < (g₁ z v v).re) : Injective (fderiv ℂ F z) := by
  rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0; have hlt := hpos v hv0
  rw [← hF.2.2 z hz v v, hv, map_zero, zero_re] at hlt; exact lt_irrefl 0 hlt
end NormedSpace

section HilbertSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Levi form of the squared Hilbert norm `w ↦ ‖w‖ ^ 2` is `innerₛₗ ℂ`. -/
theorem leviForm_norm_sq (z : E) : TauCeti.leviForm (fun w : E ↦ ‖w‖ ^ 2) z = innerₛₗ ℂ := by
  ext u v
  rw [← TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm (contDiff_norm_sq ℂ).contDiffAt u v]
  have hbar (y : E) : TauCeti.conjWirtingerDeriv (fun w : E ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) y u = innerSL ℂ u
    y := by
    have hdf (a : E) : fderiv ℝ (fun w : E ↦ inner ℂ w w) y a = inner ℂ y a + inner ℂ a y := by
      simpa using fderiv_inner_apply ℂ (differentiableAt_id (x := y)) differentiableAt_id a
    rw [show (fun w : E ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ inner ℂ w w from funext fun w ↦ by
        rw [ofReal_pow]; exact (inner_self_eq_norm_sq_to_K w).symm,
      TauCeti.conjWirtingerDeriv_apply, hdf u, hdf (I • u)]
    simp only [inner_smul_left, inner_smul_right, conj_I, innerSL_apply_apply, smul_eq_mul]
    linear_combination (2 : ℂ)⁻¹ * (inner ℂ y u - inner ℂ u y) * I_mul_I
  simp_rw [hbar]
  rw [((innerSL ℂ u).differentiableAt (x := z)).wirtingerDeriv_eq_fderiv, (innerSL ℂ u).fderiv]; rfl

/-- On every open `U ⊆ E`, `z ↦ ‖z‖ ^ 2` defines a Kähler potential metric for `innerₛₗ ℂ`. -/
theorem isKahlerPotentialMetricOn_norm_sq {U : Set E} (hU : IsOpen U) : IsKahlerPotentialMetricOn
    (fun z : E ↦ ‖z‖ ^ 2) (fun _ ↦ innerₛₗ ℂ) U := by
  refine ⟨hU, (contDiff_norm_sq ℂ).contDiffOn, fun z _ ↦ (leviForm_norm_sq z).symm, fun _ _ v hv ↦
    ?_⟩
  rw [innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K]
  exact_mod_cast pow_pos (norm_pos_iff.mpr hv) 2
end HilbertSpace

section ConnectionAndCurvature
variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U :
  Set E} {g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ} {g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ} {U₁ : Set E₁} {W : Set
  E₂} {F : E₁ → E₂} {I_set : Set ℝ} {γ : ℝ → E}

private noncomputable def metricDualFunctional
    (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z v : E) : StrongDual ℂ E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ starRingEnd ℂ (g z w v), map_add' := by simp, map_smul' := by simp }

/-- Hermitian metric endomorphism `metricOp g z : E →ₗ[ℂ] E` for `g z`. -/
noncomputable def metricOp (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) : E →ₗ[ℂ] E :=
  have h (w v : E) : inner ℂ w ((InnerProductSpace.toDual ℂ E).symm
      (metricDualFunctional g z v)) = g z w v := by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]; simp [metricDualFunctional]
  { toFun := fun v ↦ (InnerProductSpace.toDual ℂ E).symm (metricDualFunctional g z v)
    map_add' := fun v₁ v₂ ↦ ext_inner_left ℂ fun w ↦ by rw [inner_add_right, h, h, h, map_add]
    map_smul' := fun c v ↦ ext_inner_left ℂ fun w ↦ by
      rw [inner_smul_right, RingHom.id_apply, h, h, map_smul, smul_eq_mul] }

/-- Defining inner-product identity for `metricOp`: `inner ℂ w (metricOp g z v) = g z w v`. -/
@[simp, grind =] theorem inner_metricOp_apply (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z w v : E) : inner ℂ w
    (metricOp g z v) = g z w v := by
  change inner ℂ w ((InnerProductSpace.toDual ℂ E).symm (metricDualFunctional g z v)) = g z w v
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]; simp [metricDualFunctional]

/-- On a finite-dimensional complex Hilbert space, `metricOp g z` is bijective iff injective. -/
theorem metricOp_bijective_iff_injective (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) : Bijective (metricOp
    g z) ↔ Injective (metricOp g z) := ⟨Bijective.injective, fun hinj ↦ ⟨hinj,
    LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- If `g z` has strictly positive real diagonal on nonzero vectors, `metricOp g z` is injective. -/
theorem metricOp_injective_of_re_pos {z : E} (hpos : ∀ w : E, w ≠ 0 → 0 < (g z w w).re) : Injective
    (metricOp g z) := by
  rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0; have hlt := hpos v hv0
  rw [← inner_metricOp_apply, hv, inner_zero_right, zero_re] at hlt; exact lt_irrefl 0 hlt

/-- If `g z` has strictly positive real diagonal on nonzero vectors, `metricOp g z` is bijective. -/
theorem metricOp_bijective_of_re_pos {z : E} (hpos : ∀ w : E, w ≠ 0 → 0 < (g z w w).re) : Bijective
    (metricOp g z) := (metricOp_bijective_iff_injective g z).mpr (metricOp_injective_of_re_pos hpos)

/-- Kähler `(1, 0)`-connection Christoffel operator `Γ_z(u, v)` (`0` when degenerate). -/
noncomputable def kahlerChristoffel (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u v : E) : E := by
  classical
  exact if hg : Injective (metricOp g z) then
    (LinearEquiv.ofBijective (metricOp g z) ((metricOp_bijective_iff_injective g z).mpr hg)).symm
      (wirtingerDeriv (fun z' ↦ metricOp g z' v) z u) else 0

lemma kahlerChristoffel_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u v : E) :
    kahlerChristoffel g z u v = @dite _ (Injective (metricOp g z)) (Classical.propDecidable _)
      (fun hg ↦ (LinearEquiv.ofBijective (metricOp g z) ((metricOp_bijective_iff_injective g z).mpr
        hg)).symm (wirtingerDeriv (fun z' ↦ metricOp g z' v) z u)) (fun _ ↦ 0) := by rfl

/-- When `metricOp g z` is not injective, `kahlerChristoffel g z u v = 0`. -/
theorem kahlerChristoffel_of_not_injective {z : E} (hg : ¬ Injective (metricOp g z)) (u v : E) :
    kahlerChristoffel g z u v = 0 := by rw [kahlerChristoffel_def]; split_ifs; rfl

private lemma differentiableAt_metricOp_of_forall {z v : E} (hd : ∀ w : E, DifferentiableAt ℝ (fun
    z' ↦ g z' w v) z) : DifferentiableAt ℝ (fun z' ↦ metricOp g z' v) z := by
  let b := stdOrthonormalBasis ℂ E
  rw [show (fun z' ↦ metricOp g z' v) = fun z' ↦ ∑ i, g z' (b i) v • b i from funext fun z' ↦ by
    simpa only [b.repr_apply_apply, inner_metricOp_apply] using (b.sum_repr (metricOp g z' v)).symm]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hd (b i)).smul_const (b i)

/-- Defining sesquilinear characterization of `kahlerChristoffel`. -/
theorem kahlerChristoffel_spec {z v : E} (hg : Injective (metricOp g z)) (hd : ∀ w : E,
    DifferentiableAt ℝ (fun z' ↦ g z' w v) z) (u w : E) : g z w (kahlerChristoffel g z u v) =
    wirtingerDeriv (fun z' ↦ g z' w v) z u := by
  have hm : metricOp g z (kahlerChristoffel g z u v) = wirtingerDeriv (fun z' ↦ metricOp g z' v) z
    u := by
    rw [kahlerChristoffel_def]; split_ifs
    exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (metricOp g z)
      ((metricOp_bijective_iff_injective g z).mpr hg)) _
  rw [← inner_metricOp_apply, hm]
  simpa only [innerSL_apply_apply, inner_metricOp_apply] using (wirtingerDeriv_clm_comp (innerSL ℂ
    w) (differentiableAt_metricOp_of_forall hd) u).symm

/-- Uniqueness of the Kähler Christoffel vector characterized by `g z w Γ = wirtingerDeriv ...`. -/
theorem eq_kahlerChristoffel_of_forall_eq {z u v Γ : E} (hg : Injective (metricOp g z)) (hd : ∀ w :
    E, DifferentiableAt ℝ (fun z' ↦ g z' w v) z) (hΓ : ∀ w : E, g z w Γ = wirtingerDeriv (fun z' ↦ g
    z' w v) z u) : Γ = kahlerChristoffel g z u v := by
  apply hg; apply ext_inner_left ℂ; intro w
  rw [inner_metricOp_apply, inner_metricOp_apply, hΓ w, kahlerChristoffel_spec hg hd u w]

@[simp] lemma kahlerChristoffel_zero_left (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z v : E) :
    kahlerChristoffel g z 0 v = 0 := by rw [kahlerChristoffel_def]; split_ifs <;> simp

lemma kahlerChristoffel_add_left (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u₁ u₂ v : E) : kahlerChristoffel g
    z (u₁ + u₂) v = kahlerChristoffel g z u₁ v + kahlerChristoffel g z u₂ v := by
  simp only [kahlerChristoffel_def]; split_ifs <;> simp

lemma kahlerChristoffel_smul_left (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) (c : ℂ) (u v : E) :
    kahlerChristoffel g z (c • u) v = c • kahlerChristoffel g z u v := by
  simp only [kahlerChristoffel_def]; split_ifs <;> simp [map_smul]

@[simp] lemma kahlerChristoffel_zero_right (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u : E) :
    kahlerChristoffel g z u 0 = 0 := by
  rw [kahlerChristoffel_def]; split_ifs <;> simp [wirtingerDeriv_apply]

lemma kahlerChristoffel_smul_right (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) (c : ℂ) (u v : E) :
    kahlerChristoffel g z u (c • v) = c • kahlerChristoffel g z u v := by
  simp only [kahlerChristoffel_def]; split_ifs <;> simp [map_smul, wirtingerDeriv_const_smul]

lemma kahlerChristoffel_add_right {z v₁ v₂ : E} (hd₁ : ∀ w : E, DifferentiableAt ℝ (fun z' ↦ g z' w
    v₁) z) (hd₂ : ∀ w : E, DifferentiableAt ℝ (fun z' ↦ g z' w v₂) z) (u : E) : kahlerChristoffel g
    z u (v₁ + v₂) = kahlerChristoffel g z u v₁ + kahlerChristoffel g z u v₂ := by
  simp only [kahlerChristoffel_def]; split_ifs with hg
  · simp only [map_add, wirtingerDeriv_add (differentiableAt_metricOp_of_forall hd₁)
      (differentiableAt_metricOp_of_forall hd₂), LinearMap.add_apply]
  · simp

/-- On a constant Hermitian form, `kahlerChristoffel` vanishes identically. -/
@[simp] theorem kahlerChristoffel_const (g₀ : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u v : E) : kahlerChristoffel
    (fun _ ↦ g₀) z u v = 0 := by
  rw [kahlerChristoffel_def]; split_ifs
  · rw [show (fun z' : E ↦ metricOp (fun _ : E ↦ g₀) z' v) = fun _ ↦ metricOp (fun _ ↦ g₀) z v
      from funext fun z' ↦ ext_inner_left ℂ fun w ↦ by simp]; simp [wirtingerDeriv_apply]
  · rfl

/-- If `g` is eventually even near `0`, `kahlerChristoffel g 0` vanishes identically. -/
theorem kahlerChristoffel_zero_of_eventuallyEq_neg (h : (fun z ↦ g (-z)) =ᶠ[𝓝 0] g) (u v : E) :
    kahlerChristoffel g 0 u v = 0 := by
  rw [kahlerChristoffel_def]; split_ifs
  · have hm : (fun z ↦ metricOp g (-z) v) =ᶠ[𝓝 0] fun z ↦ metricOp g z v :=
      h.mono fun z hz ↦ ext_inner_left ℂ fun w ↦ by
        rw [inner_metricOp_apply, inner_metricOp_apply]; exact congr($hz w v)
    rw [congr($(wirtingerDeriv_zero_of_eventuallyEq_neg hm) u)]; simp
  · rfl

/-- If `g` is globally even (`∀ z, g (-z) = g z`), `kahlerChristoffel g 0 u v = 0`. -/
theorem kahlerChristoffel_zero_of_even (h : ∀ z, g (-z) = g z) (u v : E) : kahlerChristoffel g 0 u v
    = 0 := kahlerChristoffel_zero_of_eventuallyEq_neg (Eventually.of_forall h) u v

/-- Torsion-freeness (symmetry) of the Kähler connection for a `C³` potential `Φ`. -/
theorem kahlerChristoffel_symm {z : E} (hΦ : ContDiffAt ℝ 3 Φ z) (hg : g =ᶠ[𝓝 z] TauCeti.leviForm Φ)
    (u v : E) : kahlerChristoffel g z u v = kahlerChristoffel g z v u := by
  by_cases hinj : Injective (metricOp g z)
  · have hd (a w : E) : DifferentiableAt ℝ (fun z' ↦ g z' w a) z :=
      ((contDiffAt_leviForm_apply hΦ (by norm_num) w a).differentiableAt
        one_ne_zero).congr_of_eventuallyEq (hg.mono fun _ hz' ↦ congr($hz' w a))
    apply hinj; apply ext_inner_left ℂ; intro w
    rw [inner_metricOp_apply, inner_metricOp_apply, kahlerChristoffel_spec hinj (hd v) u w,
      kahlerChristoffel_spec hinj (hd u) v w]
    have hΦ_coe : ContDiffAt ℝ 3 (fun ζ ↦ (Φ ζ : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hΦ
    have hev_fn (a : E) : (fun z' ↦ g z' w a) =ᶠ[𝓝 z] fun z' ↦ wirtingerDeriv (fun y ↦
      TauCeti.conjWirtingerDeriv (fun ζ ↦ (Φ ζ : ℂ)) y w) z' a := by
      filter_upwards [hg, hΦ.eventually (by norm_num)] with z' hz' hΦz'
      rw [hz', ← TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm (hΦz'.of_le (by norm_num)),
        ← wirtingerDeriv_eq_tauCeti]
    rw [congr($(wirtingerDeriv_congr_of_eventuallyEq (hev_fn v)) u),
      congr($(wirtingerDeriv_congr_of_eventuallyEq (hev_fn u)) v)]
    exact wirtingerDeriv_wirtingerDeriv_comm
      (hΦ_coe.conjWirtingerDeriv_apply (m := 2) (by norm_num) w) u v
  · rw [kahlerChristoffel_of_not_injective hinj, kahlerChristoffel_of_not_injective hinj]

private lemma IsKahlerPotentialMetricOn.kahlerChristoffel_spec (h : IsKahlerPotentialMetricOn Φ g U)
    {z : E} (hz : z ∈ U) (u v w : E) : g z w (kahlerChristoffel g z u v) = wirtingerDeriv (fun z' ↦
    g z' w v) z u := Complex.kahlerChristoffel_spec (metricOp_injective_of_re_pos (h.2.2.2 z hz))
    (fun w' ↦ h.differentiableAt_apply hz w' v) u w

private lemma IsKahlerPotentialMetricOn.kahlerChristoffel_symm (h : IsKahlerPotentialMetricOn Φ g U)
    {z : E} (hz : z ∈ U) (u v : E) : kahlerChristoffel g z u v = kahlerChristoffel g z v u :=
  Complex.kahlerChristoffel_symm ((h.2.1.contDiffAt (h.1.mem_nhds hz)).of_le (by norm_num))
    (eventually_of_mem (h.1.mem_nhds hz) fun y hy ↦ h.2.2.1 y hy) u v

private lemma IsKahlerPotentialMetricOn.kahlerChristoffel_add_right (h : IsKahlerPotentialMetricOn Φ
    g U) {z : E} (hz : z ∈ U) (u v₁ v₂ : E) : kahlerChristoffel g z u (v₁ + v₂) = kahlerChristoffel
    g z u v₁ + kahlerChristoffel g z u v₂ := Complex.kahlerChristoffel_add_right (fun w ↦
    h.differentiableAt_apply hz w v₁) (fun w ↦ h.differentiableAt_apply hz w v₂) u

/-- Holomorphic second fundamental form `σ_z(u, v) : E₂` of `F : E₁ → E₂` for `g₁` and `g₂`. -/
noncomputable def holomorphicSecondFundForm (g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ) (g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂
    →ₗ[ℂ] ℂ) (F : E₁ → E₂) (z u v : E₁) : E₂ := fderiv ℂ (fderiv ℂ F) z u v + kahlerChristoffel g₂
    (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) - fderiv ℂ F z (kahlerChristoffel g₁ z u v)

lemma holomorphicSecondFundForm_def (g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ)
    (g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ) (F : E₁ → E₂) (z u v : E₁) :
    holomorphicSecondFundForm g₁ g₂ F z u v = fderiv ℂ (fderiv ℂ F) z u v +
      kahlerChristoffel g₂ (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) -
      fderiv ℂ F z (kahlerChristoffel g₁ z u v) := by rfl

@[simp] lemma holomorphicSecondFundForm_zero_left (z v : E₁) :
    holomorphicSecondFundForm g₁ g₂ F z 0 v = 0 := by simp [holomorphicSecondFundForm_def]

@[simp] lemma holomorphicSecondFundForm_zero_right (z u : E₁) :
    holomorphicSecondFundForm g₁ g₂ F z u 0 = 0 := by simp [holomorphicSecondFundForm_def]

lemma holomorphicSecondFundForm_add_left (z u₁ u₂ v : E₁) : holomorphicSecondFundForm g₁ g₂ F z (u₁
    + u₂) v = holomorphicSecondFundForm g₁ g₂ F z u₁ v + holomorphicSecondFundForm g₁ g₂ F z u₂ v :=
    by
  simp only [holomorphicSecondFundForm_def, map_add, add_apply, kahlerChristoffel_add_left]; abel

lemma holomorphicSecondFundForm_smul_left (z : E₁) (c : ℂ) (u v : E₁) : holomorphicSecondFundForm g₁
    g₂ F z (c • u) v = c • holomorphicSecondFundForm g₁ g₂ F z u v := by
  simp only [holomorphicSecondFundForm_def, map_smul, smul_apply, kahlerChristoffel_smul_left,
    smul_sub, smul_add]

lemma holomorphicSecondFundForm_smul_right (z : E₁) (c : ℂ) (u v : E₁) : holomorphicSecondFundForm
    g₁ g₂ F z u (c • v) = c • holomorphicSecondFundForm g₁ g₂ F z u v := by
  simp only [holomorphicSecondFundForm_def, map_smul, kahlerChristoffel_smul_right, smul_sub,
    smul_add]

/-- At a symmetric origin (`F 0 = 0`, `g₁`, `g₂` even), `σ_0(u, v) = d²F_0(u, v)`. -/
theorem holomorphicSecondFundForm_at_origin (hF0 : F 0 = 0) (hg₁ : ∀ z, g₁ (-z) = g₁ z) (hg₂ : ∀ w,
    g₂ (-w) = g₂ w) (u v : E₁) : holomorphicSecondFundForm g₁ g₂ F 0 u v = fderiv ℂ (fderiv ℂ F) 0 u
    v := by
  rw [holomorphicSecondFundForm_def, hF0, kahlerChristoffel_zero_of_even hg₁,
    kahlerChristoffel_zero_of_even hg₂, map_zero, add_zero, sub_zero]

/-- Holomorphic bisectional curvature `R_g(z; u, v) : ℝ` of `g` at `z` in directions `(u, v)`. -/
noncomputable def kahlerBisectionalCurvature (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u v : E) : ℝ :=
    -(TauCeti.leviForm (fun w ↦ (g w v v).re) z u u).re + (g z (kahlerChristoffel g z u v)
    (kahlerChristoffel g z u v)).re

lemma kahlerBisectionalCurvature_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z u v : E) :
    kahlerBisectionalCurvature g z u v = -(TauCeti.leviForm (fun w ↦ (g w v v).re) z u u).re +
      (g z (kahlerChristoffel g z u v) (kahlerChristoffel g z u v)).re := by rfl

@[simp] lemma kahlerBisectionalCurvature_zero_left (z v : E) :
    kahlerBisectionalCurvature g z 0 v = 0 := by simp [kahlerBisectionalCurvature_def]

@[simp] lemma kahlerBisectionalCurvature_zero_right (z u : E) : kahlerBisectionalCurvature g z u 0 =
    0 := by simp [kahlerBisectionalCurvature_def, TauCeti.leviForm_def]

/-- At an even metric origin (`∀ w, g (-w) = g w`), `R_g(0; u, v) = -Re L(g(·)(v, v))(0)(u, u)`. -/
theorem kahlerBisectionalCurvature_at_origin (hg : ∀ w, g (-w) = g w) (u v : E) :
    kahlerBisectionalCurvature g 0 u v = -(TauCeti.leviForm (fun w ↦ (g w v v).re) 0 u u).re := by
  simp [kahlerBisectionalCurvature_def, kahlerChristoffel_zero_of_even hg]

/-- `F : E₁ → E₂` is a totally geodesic holomorphic map from `(U₁, g₁)` into `(W, g₂)`. -/
def IsTotallyGeodesicHolomorphicMapOn (g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ) (g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ]
    ℂ) (U₁ : Set E₁) (W : Set E₂) (F : E₁ → E₂) : Prop := IsHolomorphicIsometryOn g₁ g₂ U₁ W F ∧ ∀ z
    ∈ U₁, ∀ u v : E₁, holomorphicSecondFundForm g₁ g₂ F z u v = 0

lemma isTotallyGeodesicHolomorphicMapOn_def (g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ)
    (g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ) (U₁ : Set E₁) (W : Set E₂) (F : E₁ → E₂) :
    IsTotallyGeodesicHolomorphicMapOn g₁ g₂ U₁ W F = (IsHolomorphicIsometryOn g₁ g₂ U₁ W F ∧
      ∀ z ∈ U₁, ∀ u v : E₁, holomorphicSecondFundForm g₁ g₂ F z u v = 0) := by rfl

@[simp, grind =] lemma isTotallyGeodesicHolomorphicMapOn_iff :
    IsTotallyGeodesicHolomorphicMapOn g₁ g₂ U₁ W F ↔ IsHolomorphicIsometryOn g₁ g₂ U₁ W F ∧
      ∀ z ∈ U₁, ∀ u v : E₁, holomorphicSecondFundForm g₁ g₂ F z u v = 0 := by rfl

/-- `γ : ℝ → E` is a Kähler geodesic on `I_set ⊆ ℝ` into `(U, g)`. -/
def IsKahlerGeodesicOn (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (U : Set E) (I_set : Set ℝ) (γ : ℝ → E) :
    Prop := MapsTo γ I_set U ∧ ContDiffOn ℝ 2 γ I_set ∧ ∀ t ∈ I_set, deriv (deriv γ) t +
    kahlerChristoffel g (γ t) (deriv γ t) (deriv γ t) = 0

lemma isKahlerGeodesicOn_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (U : Set E) (I_set : Set ℝ) (γ : ℝ → E) :
    IsKahlerGeodesicOn g U I_set γ = (MapsTo γ I_set U ∧ ContDiffOn ℝ 2 γ I_set ∧ ∀ t ∈ I_set, deriv
    (deriv γ) t + kahlerChristoffel g (γ t) (deriv γ t) (deriv γ t) = 0) := by rfl

@[simp, grind =] lemma isKahlerGeodesicOn_iff : IsKahlerGeodesicOn g U I_set γ ↔ MapsTo γ I_set U ∧
    ContDiffOn ℝ 2 γ I_set ∧ ∀ t ∈ I_set, deriv (deriv γ) t + kahlerChristoffel g (γ t) (deriv γ t)
    (deriv γ t) = 0 := by rfl

section SubmanifoldCalculus
variable {Φ₁ : E₁ → ℝ} {Φ₂ : E₂ → ℝ} {φ : E₁ → E₂}

/-- Symmetry of the holomorphic second fundamental form `σ_z(u, v) = σ_z(v, u)`. -/
theorem holomorphicSecondFundForm_symm (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hg₂ :
    IsKahlerPotentialMetricOn Φ₂ g₂ W) (hFM : MapsTo F U₁ W) (hFd : DifferentiableOn ℂ F U₁) {z :
    E₁} (hz : z ∈ U₁) (u v : E₁) : holomorphicSecondFundForm g₁ g₂ F z u v =
    holomorphicSecondFundForm g₁ g₂ F z v u := by
  have hFc2 : ContDiffAt ℂ 2 F z := (hFd.contDiffOn_of_finiteDimensional hg₁.1).contDiffAt
    (hg₁.1.mem_nhds hz)
  rw [holomorphicSecondFundForm_def, holomorphicSecondFundForm_def,
    hFc2.isSymmSndFDerivAt (by simp) u v,
    hg₂.kahlerChristoffel_symm (hFM hz) (fderiv ℂ F z u) (fderiv ℂ F z v),
    hg₁.kahlerChristoffel_symm hz u v]

lemma holomorphicSecondFundForm_add_right (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hg₂ :
    IsKahlerPotentialMetricOn Φ₂ g₂ W) (hFM : MapsTo F U₁ W) (hFd : DifferentiableOn ℂ F U₁) {z :
    E₁} (hz : z ∈ U₁) (u v₁ v₂ : E₁) : holomorphicSecondFundForm g₁ g₂ F z u (v₁ + v₂) =
    holomorphicSecondFundForm g₁ g₂ F z u v₁ + holomorphicSecondFundForm g₁ g₂ F z u v₂ := by
  rw [holomorphicSecondFundForm_symm hg₁ hg₂ hFM hFd hz u (v₁ + v₂),
    holomorphicSecondFundForm_add_left, holomorphicSecondFundForm_symm hg₁ hg₂ hFM hFd hz v₁ u,
    holomorphicSecondFundForm_symm hg₁ hg₂ hFM hFd hz v₂ u]

/-- Polarization identity `σ_z(u + v, u + v) = σ_z(u, u) + 2 • σ_z(u, v) + σ_z(v, v)`. -/
theorem holomorphicSecondFundForm_add_self (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hg₂ :
    IsKahlerPotentialMetricOn Φ₂ g₂ W) (hFM : MapsTo F U₁ W) (hFd : DifferentiableOn ℂ F U₁) {z :
    E₁} (hz : z ∈ U₁) (u v : E₁) : holomorphicSecondFundForm g₁ g₂ F z (u + v) (u + v) =
    holomorphicSecondFundForm g₁ g₂ F z u u + (2 : ℂ) • holomorphicSecondFundForm g₁ g₂ F z u v +
    holomorphicSecondFundForm g₁ g₂ F z v v := by
  rw [holomorphicSecondFundForm_add_left, holomorphicSecondFundForm_add_right hg₁ hg₂ hFM hFd hz u u
    v, holomorphicSecondFundForm_add_right hg₁ hg₂ hFM hFd hz v u v, holomorphicSecondFundForm_symm
    hg₁ hg₂ hFM hFd hz v u, two_smul]; abel

/-- Diagonal vanishing equivalence: `σ_z(w, w) = 0` for all `w` iff `σ_z` vanishes identically. -/
theorem forall_holomorphicSecondFundForm_self_eq_zero_iff (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁)
    (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hFM : MapsTo F U₁ W) (hFd : DifferentiableOn ℂ F U₁)
    {z : E₁} (hz : z ∈ U₁) : (∀ w : E₁, holomorphicSecondFundForm g₁ g₂ F z w w = 0) ↔ ∀ u v : E₁,
    holomorphicSecondFundForm g₁ g₂ F z u v = 0 := by
  refine ⟨fun hd u v ↦ ?_, fun h w ↦ h w w⟩
  have hpol := holomorphicSecondFundForm_add_self hg₁ hg₂ hFM hFd hz u v
  rw [hd (u + v), hd u, hd v, zero_add, add_zero] at hpol
  exact (smul_eq_zero.mp hpol.symm).resolve_left two_ne_zero

private noncomputable abbrev b₂ := stdOrthonormalBasis ℂ E₂

private lemma sesquilinear_basis_expand (B : E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ) (x y : E₂) : B x y = ∑ i, ∑ j,
    starRingEnd ℂ (inner ℂ (b₂ i) x) * (inner ℂ (b₂ j) y * B (b₂ i) (b₂ j)) := by
  have hx : B x y = ∑ i, starRingEnd ℂ (inner ℂ (b₂ i) x) * B (b₂ i) y := by
    conv_lhs => rw [← b₂.sum_repr x]
    simp only [b₂.repr_apply_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul]
  rw [hx]; refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_lhs => arg 2; rw [← b₂.sum_repr y]
  simp only [b₂.repr_apply_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]

private lemma wirtingerDeriv_kahler_pullback {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F_map A X : G → E₂} {z : G} (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hzW : F_map z ∈ W) (hF :
    DifferentiableAt ℂ F_map z) (hA : DifferentiableAt ℂ A z) (hX : DifferentiableAt ℂ X z) (u :
    G) : DifferentiableAt ℝ (fun ζ ↦ g₂ (F_map ζ) (A ζ) (X ζ)) z ∧ wirtingerDeriv (fun ζ ↦ g₂ (F_map
    ζ) (A ζ) (X ζ)) z u = g₂ (F_map z) (A z) (fderiv ℂ X z u + kahlerChristoffel g₂ (F_map z)
    (fderiv ℂ F_map z u) (X z)) := by
  have hAi (i) : DifferentiableAt ℂ (fun ζ ↦ inner ℂ (b₂ i) (A ζ)) z := (innerSL ℂ (b₂
    i)).differentiableAt.comp z hA
  have hXj (j) : DifferentiableAt ℂ (fun ζ ↦ inner ℂ (b₂ j) (X ζ)) z := (innerSL ℂ (b₂
    j)).differentiableAt.comp z hX
  have hgij (i j) : DifferentiableAt ℝ (fun ζ ↦ g₂ (F_map ζ) (b₂ i) (b₂ j)) z :=
    (hg₂.differentiableAt_apply hzW (b₂ i) (b₂ j)).comp z (hF.restrictScalars ℝ)
  have hterm (i j) : DifferentiableAt ℝ (fun ζ ↦ starRingEnd ℂ (inner ℂ (b₂ i) (A ζ)) * (inner ℂ (b₂
    j) (X ζ) * g₂ (F_map ζ) (b₂ i) (b₂ j))) z := ((conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z
    ((hAi i).restrictScalars ℝ)).fun_mul (((hXj j).restrictScalars ℝ).fun_mul (hgij i j))
  have hexp : (fun ζ ↦ g₂ (F_map ζ) (A ζ) (X ζ)) = fun ζ ↦ ∑ i, ∑ j, starRingEnd ℂ (inner ℂ (b₂ i)
    (A ζ)) * (inner ℂ (b₂ j) (X ζ) * g₂ (F_map ζ) (b₂ i) (b₂ j)) := funext fun ζ ↦
    sesquilinear_basis_expand (g₂ (F_map ζ)) (A ζ) (X ζ)
  refine ⟨hexp ▸ DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hterm i j,
    ?_⟩
  rw [hexp, wirtingerDeriv_sum₂ hterm]
  have hs {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → E₂) : kahlerChristoffel g₂ (F_map z)
    (fderiv ℂ F_map z u) (∑ j ∈ s, c j • x j) = ∑ j ∈ s, c j • kahlerChristoffel g₂ (F_map z)
    (fderiv ℂ F_map z u) (x j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, hg₂.kahlerChristoffel_add_right hzW,
        kahlerChristoffel_smul_right, ih]
  have hGamma : g₂ (F_map z) (A z) (kahlerChristoffel g₂ (F_map z) (fderiv ℂ F_map z u) (X z)) = ∑
    i, ∑ j, starRingEnd ℂ (inner ℂ (b₂ i) (A z)) * (inner ℂ (b₂ j) (X z) * g₂ (F_map z) (b₂ i)
    (kahlerChristoffel g₂ (F_map z) (fderiv ℂ F_map z u) (b₂ j))) := by
    conv_lhs => rw [← b₂.sum_repr (A z), ← b₂.sum_repr (X z)]
    rw [hs Finset.univ (fun j ↦ (b₂.repr (X z)).ofLp j) (fun j ↦ b₂ j)]
    simp only [b₂.repr_apply_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [map_add, sesquilinear_basis_expand (g₂ (F_map z)) (A z) (fderiv ℂ X z u), hGamma, ←
    Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wirtingerDeriv_conj_mul_mul (hAi i) ((hXj j).restrictScalars ℝ) (hgij i j) u,
    wirtingerDeriv_apply_of_differentiableAt (hXj j) u, show fderiv ℂ (fun ζ ↦ inner ℂ (b₂ j) (X ζ))
    z u = inner ℂ (b₂ j) (fderiv ℂ X z u) from congr($(((innerSL ℂ (b₂ j)).hasFDerivAt.comp z
    hX.hasFDerivAt).fderiv) u), show (fun ζ ↦ g₂ (F_map ζ) (b₂ i) (b₂ j)) = (fun y ↦ g₂ y (b₂ i) (b₂
    j)) ∘ F_map from rfl, wirtingerDeriv_comp_holomorphic_apply (hg₂.differentiableAt_apply hzW (b₂
    i) (b₂ j)) hF u, ← hg₂.kahlerChristoffel_spec hzW (fderiv ℂ F_map z u) (b₂ j) (b₂ i)]; ring

private lemma wirtingerBarDeriv_kahler_pullback {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F_map A X : G → E₂} {z : G} (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hzW : F_map z ∈ W) (hF :
    DifferentiableAt ℂ F_map z) (hA : DifferentiableAt ℂ A z) (hX : DifferentiableAt ℂ X z) (u :
    G) : wirtingerBarDeriv (fun ζ ↦ g₂ (F_map ζ) (A ζ) (X ζ)) z u = g₂ (F_map z) (fderiv ℂ A z u +
    kahlerChristoffel g₂ (F_map z) (fderiv ℂ F_map z u) (A z)) (X z) := by
  have hev : (fun ζ ↦ g₂ (F_map ζ) (A ζ) (X ζ)) =ᶠ[𝓝 z] fun ζ ↦ starRingEnd ℂ (g₂ (F_map ζ) (X ζ) (A
    ζ)) := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (hg₂.1.mem_nhds hzW)] with ζ hζ
    exact (hg₂.conj_apply hζ (X ζ) (A ζ)).symm
  rw [congr($(wirtingerBarDeriv_congr_of_eventuallyEq hev) u), wirtingerBarDeriv_conj_apply,
    (wirtingerDeriv_kahler_pullback hg₂ hzW hF hX hA u).2, hg₂.conj_apply hzW]

/-- **Normal orthogonality**: `σ_z(u, v)` is `g₂(F z)`-orthogonal to `dF_z(E₁)`. -/
theorem IsHolomorphicIsometryOn.holomorphicSecondFundForm_orthog_left (hg₁ :
    IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hF :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W F) {z : E₁} (hz : z ∈ U₁) (w u v : E₁) : g₂ (F z) (fderiv ℂ F
    z w) (holomorphicSecondFundForm g₁ g₂ F z u v) = 0 := by
  have hFc2 : ContDiffAt ℂ 2 F z := (hF.2.1.contDiffOn_of_finiteDimensional hg₁.1).contDiffAt
    (hg₁.1.mem_nhds hz)
  have hev : (fun ζ ↦ g₂ (F ζ) (fderiv ℂ F ζ w) (fderiv ℂ F ζ v)) =ᶠ[𝓝 z] fun ζ ↦ g₁ ζ w v :=
    eventually_of_mem (hg₁.1.mem_nhds hz) fun ζ hζ ↦ hF.2.2 ζ hζ w v
  have hpull := (wirtingerDeriv_kahler_pullback hg₂ (hF.1 hz) (hFc2.differentiableAt (by norm_num))
    (hFc2.hasFDerivAt_fderiv_apply le_rfl w).differentiableAt
    (hFc2.hasFDerivAt_fderiv_apply le_rfl v).differentiableAt u).2
  rw [congr($(wirtingerDeriv_congr_of_eventuallyEq hev) u), ← hg₁.kahlerChristoffel_spec hz u v w, ←
    hF.2.2 z hz w (kahlerChristoffel g₁ z u v), congr($((hFc2.hasFDerivAt_fderiv_apply le_rfl
    v).fderiv) u)] at hpull
  rw [holomorphicSecondFundForm_def, map_sub, sub_eq_zero]; exact hpull.symm

/-- Every biholomorphic Kähler isometry has vanishing holomorphic second fundamental form. -/
theorem IsBiholomorphicOn.holomorphicSecondFundForm_eq_zero (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁
    U₁) (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hφ : IsBiholomorphicOn φ U₁ W) (hiso :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W φ) {z : E₁} (hz : z ∈ U₁) (u v : E₁) :
    holomorphicSecondFundForm g₁ g₂ φ z u v = 0 := by
  rw [isBiholomorphicOn_iff] at hφ; obtain ⟨hφd, hbij, ψ, hψd, hleft, hright⟩ := hφ
  have hψM : MapsTo ψ W U₁ := fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hw; simpa only [hleft hx] using hx
  let e := fderivEquivOfOpen hg₁.1 hg₂.1 hbij.mapsTo hψM hleft hright hφd hψd hz
  apply metricOp_injective_of_re_pos (hg₂.2.2.2 _ (hbij.mapsTo hz)); apply ext_inner_left ℂ; intro y
  rw [map_zero, inner_zero_right, inner_metricOp_apply, (e.apply_symm_apply y).symm.trans
    (fderivEquivOfOpen_apply hg₁.1 hg₂.1 hbij.mapsTo hψM hleft hright hφd hψd hz (e.symm y))]
  exact hiso.holomorphicSecondFundForm_orthog_left hg₁ hg₂ hz (e.symm y) u v

/-- Every biholomorphic Kähler isometry is totally geodesic. -/
theorem IsBiholomorphicOn.isTotallyGeodesicHolomorphicMapOn (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁
    U₁) (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hφ : IsBiholomorphicOn φ U₁ W) (hiso :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W φ) : IsTotallyGeodesicHolomorphicMapOn g₁ g₂ U₁ W φ := ⟨hiso,
    fun _ hz u v ↦ hφ.holomorphicSecondFundForm_eq_zero hg₁ hg₂ hiso hz u v⟩

/-- **Geodesic pushforward**: a totally geodesic holomorphic map pushes Kähler geodesics forward. -/
theorem IsTotallyGeodesicHolomorphicMapOn.isKahlerGeodesicOn_comp {γ : ℝ → E₁} (hU : IsOpen U₁)
    (hI : IsOpen I_set) (hF : IsTotallyGeodesicHolomorphicMapOn g₁ g₂ U₁ W F) (hγ :
    IsKahlerGeodesicOn g₁ U₁ I_set γ) : IsKahlerGeodesicOn g₂ W I_set (F ∘ γ) := by
  have hFc : ContDiffOn ℂ 2 F U₁ := hF.1.2.1.contDiffOn_of_finiteDimensional hU
  refine ⟨hF.1.1.comp hγ.1, (hFc.restrict_scalars ℝ).comp hγ.2.1 hγ.1, fun t ht ↦ ?_⟩
  have hFc2 : ContDiffAt ℂ 2 F (γ t) := hFc.contDiffAt (hU.mem_nhds (hγ.1 ht))
  have hγc2 : ContDiffAt ℝ 2 γ t := hγ.2.1.contDiffAt (hI.mem_nhds ht)
  have hFd : DifferentiableAt ℂ F (γ t) := hFc2.differentiableAt (by norm_num)
  have hd1 : deriv (F ∘ γ) t = fderiv ℂ F (γ t) (deriv γ t) := by
    have hc := ((hFd.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγc2.differentiableAt (by norm_num)).hasDerivAt).deriv
    rwa [hFd.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars'] at hc
  have hd2 : deriv (deriv (F ∘ γ)) t = fderiv ℂ (fderiv ℂ F) (γ t) (deriv γ t) (deriv γ t) + fderiv
    ℂ F (γ t) (deriv (deriv γ) t) := by
    simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one,
      hFc2.fderiv_fderiv_restrictScalars_apply, hFd.fderiv_restrictScalars ℝ,
      ContinuousLinearMap.coe_restrictScalars'] using TauCeti.iteratedDeriv_two_comp
      (hFc2.restrict_scalars ℝ) hγc2
  have hσ := hF.2 (γ t) (hγ.1 ht) (deriv γ t) (deriv γ t); rw [holomorphicSecondFundForm_def] at hσ
  rw [hd2, hd1, eq_neg_of_add_eq_zero_left (hγ.2.2 t ht), map_neg, Function.comp_apply, ← hσ]; abel

private lemma g_kahlerChristoffel_left (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) {w : E₂} (hw : w ∈
    W) (u' v₁ v₂ : E₂) : g₂ w (kahlerChristoffel g₂ w u' v₁) v₂ = wirtingerBarDeriv (fun y ↦ g₂ y v₁
    v₂) w u' := by
  have hev : (fun y ↦ starRingEnd ℂ (g₂ y v₂ v₁)) =ᶠ[𝓝 w] fun y ↦ g₂ y v₁ v₂ := eventually_of_mem
    (hg₂.1.mem_nhds hw) fun y hy ↦ hg₂.conj_apply hy v₂ v₁
  rw [← hg₂.conj_apply hw v₂ (kahlerChristoffel g₂ w u' v₁), hg₂.kahlerChristoffel_spec hw u' v₁ v₂,
    ← wirtingerBarDeriv_conj_apply, congr($(wirtingerBarDeriv_congr_of_eventuallyEq hev) u')]

private lemma kahlerChristoffel_bar_sum (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) {w : E₂} (hw : w ∈
    W) (u' v₁ v₂ : E₂) : g₂ w (kahlerChristoffel g₂ w u' v₁) v₂ = ∑ i, ∑ j, ∑ m, starRingEnd ℂ
    (inner ℂ (b₂ i) v₁ * inner ℂ (b₂ m) u') * (inner ℂ (b₂ j) v₂ * wirtingerBarDeriv (fun y ↦ g₂ y
    (b₂ i) (b₂ j)) w (b₂ m)) := by
  have hdiff (i j) : DifferentiableAt ℝ (fun y ↦ (starRingEnd ℂ (inner ℂ (b₂ i) v₁) * inner ℂ (b₂ j)
    v₂) * g₂ y (b₂ i) (b₂ j)) w := (differentiableAt_const _).fun_mul (hg₂.differentiableAt_apply hw
    (b₂ i) (b₂ j))
  have hbar (m) : wirtingerBarDeriv (fun y ↦ g₂ y v₁ v₂) w (b₂ m) = ∑ i, ∑ j, (starRingEnd ℂ (inner
    ℂ (b₂ i) v₁) * inner ℂ (b₂ j) v₂) * wirtingerBarDeriv (fun y ↦ g₂ y (b₂ i) (b₂ j)) w (b₂ m) :=
    by
    rw [show (fun y ↦ g₂ y v₁ v₂) = fun y ↦ ∑ i, ∑ j,
        (starRingEnd ℂ (inner ℂ (b₂ i) v₁) * inner ℂ (b₂ j) v₂) * g₂ y (b₂ i) (b₂ j) from
      funext fun y ↦ by simpa only [mul_assoc] using sesquilinear_basis_expand (g₂ y) v₁ v₂,
      wirtingerBarDeriv_sum₂ hdiff]
    simp_rw [← smul_eq_mul, wirtingerBarDeriv_const_smul, LinearMap.smul_apply]
  rw [g_kahlerChristoffel_left hg₂ hw u' v₁ v₂]; conv_lhs => rw [← b₂.sum_repr u']
  simp only [b₂.repr_apply_apply, map_sum, map_smulₛₗ, smul_eq_mul, hbar, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Pointwise Kähler Gauss equation**: `Re g₂(σ, σ) = R_{g₂}(dF u, dF v) - R_{g₁}(u, v)`. -/
theorem IsHolomorphicIsometryOn.re_holomorphicSecondFundForm_self_eq (hg₁ :
    IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hF :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W F) {z : E₁} (hz : z ∈ U₁) (u v : E₁) : (g₂ (F z)
    (holomorphicSecondFundForm g₁ g₂ F z u v) (holomorphicSecondFundForm g₁ g₂ F z u v)).re =
    kahlerBisectionalCurvature g₂ (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) -
    kahlerBisectionalCurvature g₁ z u v := by
  let u₀ : E₂ := fderiv ℂ F z u; let v₀ : E₂ := fderiv ℂ F z v
  let X : E₁ → E₂ := fun ζ ↦ fderiv ℂ F ζ v; let Y : E₁ → E₂ := fun ζ ↦ fderiv ℂ X ζ u
  let H : E₂ := fderiv ℂ (fderiv ℂ F) z u v; let σ : E₂ := holomorphicSecondFundForm g₁ g₂ F z u v
  let Γ₁ : E₁ := kahlerChristoffel g₁ z u v; let Γ₂ : E₂ := kahlerChristoffel g₂ (F z) u₀ v₀
  have hFc : ContDiffOn ℂ ⊤ F U₁ := hF.2.1.contDiffOn_of_finiteDimensional hg₁.1
  have hDFc : ContDiffOn ℂ ⊤ (fderiv ℂ F) U₁ := hFc.fderiv_of_isOpen hg₁.1 le_top
  have hXc : ContDiffOn ℂ ⊤ X U₁ := hDFc.clm_apply contDiffOn_const
  have hFd_on (ζ) (hζ : ζ ∈ U₁) : DifferentiableAt ℂ F ζ :=
    (hFc.contDiffAt (hg₁.1.mem_nhds hζ)).differentiableAt (by simp)
  have hXd_on (ζ) (hζ : ζ ∈ U₁) : DifferentiableAt ℂ X ζ :=
    (hXc.contDiffAt (hg₁.1.mem_nhds hζ)).differentiableAt (by simp)
  have hYc : ContDiffOn ℂ ⊤ Y U₁ := (hXc.fderiv_of_isOpen hg₁.1 le_top).clm_apply contDiffOn_const
  have hYd : DifferentiableAt ℂ Y z :=
    (hYc.contDiffAt (hg₁.1.mem_nhds hz)).differentiableAt (by simp)
  have hUDF : DifferentiableAt ℂ (fun ζ ↦ fderiv ℂ F ζ u) z :=
    ((hDFc.clm_apply contDiffOn_const).contDiffAt (hg₁.1.mem_nhds hz)).differentiableAt (by simp)
  have hYz : Y z = H := congr($((((hFc.contDiffAt (hg₁.1.mem_nhds hz)).of_le (m := 2)
    le_top).hasFDerivAt_fderiv_apply le_rfl v).fderiv) u)
  have hφ₁_c2 : ContDiffAt ℝ 2 (fun ζ ↦ (g₁ ζ v v).re) z := Complex.reCLM.contDiff.contDiffAt.comp z
    (hg₁.contDiffAt_apply hz v v)
  have hφ₂_c2 : ContDiffAt ℝ 2 (fun w ↦ (g₂ w v₀ v₀).re) (F z) :=
    Complex.reCLM.contDiff.contDiffAt.comp (F z) (hg₂.contDiffAt_apply (hF.1 hz) v₀ v₀)
  have hL₁_eq : TauCeti.leviForm (fun ζ ↦ (g₁ ζ v v).re) z u u = wirtingerDeriv (fun ζ ↦ g₂ (F ζ) (Y
    ζ) (X ζ) + g₂ (F ζ) (kahlerChristoffel g₂ (F ζ) (fderiv ℂ F ζ u) (X ζ)) (X ζ)) z u := by
    rw [← TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hφ₁_c2 u u, ←
      wirtingerDeriv_eq_tauCeti]; refine congr($(wirtingerDeriv_congr_of_eventuallyEq ?_) u)
    filter_upwards [hg₁.1.mem_nhds hz] with ζ hζ
    have hevζ : (fun ζ' ↦ (((g₁ ζ' v v).re : ℝ) : ℂ)) =ᶠ[𝓝 ζ] fun ζ' ↦ g₂ (F ζ') (X ζ') (X ζ') := by
      filter_upwards [hg₁.1.mem_nhds hζ] with ζ' hζ'
      rw [hg₁.coe_re_apply_self hζ' v, ← hF.2.2 ζ' hζ' v v]
    rw [← wirtingerBarDeriv_eq_tauCeti, congr($(wirtingerBarDeriv_congr_of_eventuallyEq hevζ) u),
      wirtingerBarDeriv_kahler_pullback hg₂ (hF.1 hζ) (hFd_on ζ hζ) (hXd_on ζ hζ) (hXd_on ζ hζ) u,
      map_add, LinearMap.add_apply]
  obtain ⟨hTermA_diff, hTermA⟩ := wirtingerDeriv_kahler_pullback hg₂ (hF.1 hz) (hFd_on z hz) hYd
    (hXd_on z hz) u
  change _ = g₂ (F z) (Y z) (Y z + Γ₂) at hTermA; rw [hYz] at hTermA
  let k (i j m) (w : E₂) : ℂ := wirtingerBarDeriv (fun y ↦ g₂ y (b₂ i) (b₂ j)) w (b₂ m)
  have hk_diff (i j m) : DifferentiableAt ℝ (k i j m) (F z) := by
    simpa only [k, wirtingerBarDeriv_eq_tauCeti] using ((hg₂.contDiffAt_apply (hF.1 hz) (b₂ i)
      (b₂ j)).conjWirtingerDeriv_apply (m := 1) (by norm_num) (b₂ m)).differentiableAt one_ne_zero
  let S (i j m) (ζ : E₁) : ℂ := starRingEnd ℂ (inner ℂ (b₂ i) (X ζ) * inner ℂ (b₂ m) (fderiv ℂ F ζ
    u)) * (inner ℂ (b₂ j) (X ζ) * k i j m (F ζ))
  have hq_diff (i m) : DifferentiableAt ℂ (fun ζ ↦ inner ℂ (b₂ i) (X ζ) * inner ℂ (b₂ m) (fderiv ℂ F
    ζ u)) z := ((innerSL ℂ (b₂ i)).differentiableAt.comp z (hXd_on z hz)).fun_mul ((innerSL ℂ (b₂
    m)).differentiableAt.comp z hUDF)
  have hr_diff (j) : DifferentiableAt ℂ (fun ζ ↦ inner ℂ (b₂ j) (X ζ)) z := (innerSL ℂ (b₂
    j)).differentiableAt.comp z (hXd_on z hz)
  have hs_diff (i j m) : DifferentiableAt ℝ (fun ζ ↦ k i j m (F ζ)) z := (hk_diff i j m).comp z
    ((hFd_on z hz).restrictScalars ℝ)
  have hS_diff (i j m) : DifferentiableAt ℝ (S i j m) z := ((conjCLE : ℂ →L[ℝ]
    ℂ).differentiableAt.comp z ((hq_diff i m).restrictScalars ℝ)).fun_mul (((hr_diff
    j).restrictScalars ℝ).fun_mul (hs_diff i j m))
  have hTermB_ev : (fun ζ ↦ g₂ (F ζ) (kahlerChristoffel g₂ (F ζ) (fderiv ℂ F ζ u) (X ζ)) (X ζ)) =ᶠ[𝓝
    z] fun ζ ↦ ∑ i, ∑ j, ∑ m, S i j m ζ := eventually_of_mem (hg₁.1.mem_nhds hz) fun ζ hζ ↦
    kahlerChristoffel_bar_sum hg₂ (hF.1 hζ) (fderiv ℂ F ζ u) (X ζ) (X ζ)
  have hTermB_diff := (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    DifferentiableAt.fun_sum fun m _ ↦ hS_diff i j m).congr_of_eventuallyEq hTermB_ev
  let c (i j m) : ℂ := starRingEnd ℂ (inner ℂ (b₂ i) v₀ * inner ℂ (b₂ m) u₀) * inner ℂ (b₂ j) v₀
  have hL₂_sum : ∑ i, ∑ j, ∑ m, c i j m * wirtingerDeriv (k i j m) (F z) u₀ = TauCeti.leviForm (fun
    w ↦ (g₂ w v₀ v₀).re) (F z) u₀ u₀ := by
    have hpull : ∑ i, ∑ j, ∑ m, c i j m * wirtingerDeriv (k i j m) (F z) u₀ = wirtingerDeriv (fun w
      ↦ ∑ i, ∑ j, ∑ m, c i j m * k i j m w) (F z) u₀ := by
      rw [wirtingerDeriv_sum₃ fun i j m ↦ (differentiableAt_const (c i j m)).fun_mul (hk_diff i j
        m)]
      simp_rw [← smul_eq_mul, wirtingerDeriv_const_smul, LinearMap.smul_apply]
    have hev_bar : (fun w ↦ ∑ i, ∑ j, ∑ m, c i j m * k i j m w) =ᶠ[𝓝 (F z)] fun w ↦
      TauCeti.conjWirtingerDeriv (fun y ↦ (((g₂ y v₀ v₀).re : ℝ) : ℂ)) w u₀ := by
      filter_upwards [hg₂.1.mem_nhds (hF.1 hz)] with w hw
      have hev_y : (fun y ↦ (((g₂ y v₀ v₀).re : ℝ) : ℂ)) =ᶠ[𝓝 w] fun y ↦ g₂ y v₀ v₀ :=
        eventually_of_mem (hg₂.1.mem_nhds hw) fun y hy ↦ hg₂.coe_re_apply_self hy v₀
      rw [← wirtingerBarDeriv_eq_tauCeti, congr($(wirtingerBarDeriv_congr_of_eventuallyEq hev_y)
        u₀), ← g_kahlerChristoffel_left hg₂ hw u₀ v₀ v₀, kahlerChristoffel_bar_sum hg₂ hw u₀ v₀ v₀]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp only [c, k]; ring
    rw [hpull, congr($(wirtingerDeriv_congr_of_eventuallyEq hev_bar) u₀), wirtingerDeriv_eq_tauCeti,
      TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hφ₂_c2 u₀ u₀]
  have hTermB : wirtingerDeriv (fun ζ ↦ g₂ (F ζ) (kahlerChristoffel g₂ (F ζ) (fderiv ℂ F ζ u) (X ζ))
    (X ζ)) z u = TauCeti.leviForm (fun w ↦ (g₂ w v₀ v₀).re) (F z) u₀ u₀ + g₂ (F z) Γ₂ H := by
    rw [congr($(wirtingerDeriv_congr_of_eventuallyEq hTermB_ev) u), wirtingerDeriv_sum₃ hS_diff]
    have hSd (i j m) : wirtingerDeriv (S i j m) z u = c i j m * wirtingerDeriv (k i j m) (F z) u₀ +
      starRingEnd ℂ (inner ℂ (b₂ i) v₀ * inner ℂ (b₂ m) u₀) * (inner ℂ (b₂ j) H * k i j m (F z)) :=
      by
      rw [wirtingerDeriv_conj_mul_mul (hq_diff i m) ((hr_diff j).restrictScalars ℝ)
          (hs_diff i j m) u, wirtingerDeriv_apply_of_differentiableAt (hr_diff j) u,
        show fderiv ℂ (fun ζ ↦ inner ℂ (b₂ j) (X ζ)) z u = inner ℂ (b₂ j) H by
          rw [← hYz]
          exact congr($(((innerSL ℂ (b₂ j)).hasFDerivAt.comp z (hXd_on z hz).hasFDerivAt).fderiv)
            u),
        show (fun ζ ↦ k i j m (F ζ)) = k i j m ∘ F from rfl,
        wirtingerDeriv_comp_holomorphic_apply (hk_diff i j m) (hFd_on z hz) u]
      simp only [c]; ring
    simp_rw [hSd, Finset.sum_add_distrib]
    rw [hL₂_sum, ← kahlerChristoffel_bar_sum hg₂ (hF.1 hz) u₀ v₀ H]
  have horth1 : g₂ (F z) (fderiv ℂ F z Γ₁) σ = 0 :=
    hF.holomorphicSecondFundForm_orthog_left hg₁ hg₂ hz Γ₁ u v
  have horth2 : g₂ (F z) σ (fderiv ℂ F z Γ₁) = 0 := by
    rw [← hg₂.conj_apply (hF.1 hz) (fderiv ℂ F z Γ₁) σ, horth1, map_zero]
  have hpyth : g₂ (F z) (H + Γ₂) (H + Γ₂) = g₂ (F z) σ σ + g₁ z Γ₁ Γ₁ := by
    rw [show H + Γ₂ = σ + fderiv ℂ F z Γ₁ by
      simp only [σ, H, Γ₂, Γ₁, u₀, v₀, holomorphicSecondFundForm_def]; abel]
    simp only [map_add, LinearMap.add_apply, horth1, horth2, hF.2.2 z hz Γ₁ Γ₁, add_zero, zero_add]
  have hsum_all : TauCeti.leviForm (fun ζ ↦ (g₁ ζ v v).re) z u u = TauCeti.leviForm (fun w ↦ (g₂ w
    v₀ v₀).re) (F z) u₀ u₀ + (g₂ (F z) σ σ + g₁ z Γ₁ Γ₁ - g₂ (F z) Γ₂ Γ₂) := by
    rw [← hpyth, hL₁_eq, congr($(wirtingerDeriv_add hTermA_diff hTermB_diff) u),
      LinearMap.add_apply, hTermA, hTermB]; simp only [map_add, LinearMap.add_apply]; ring
  have hre := congrArg Complex.re hsum_all; simp only [add_re, sub_re] at hre
  rw [kahlerBisectionalCurvature_def, kahlerBisectionalCurvature_def]; linarith

/-- **Curvature monotonicity**: submanifold bisectional curvature is at most ambient curvature. -/
theorem IsHolomorphicIsometryOn.kahlerBisectionalCurvature_le (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁
    U₁) (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hF : IsHolomorphicIsometryOn g₁ g₂ U₁ W F) {z :
    E₁} (hz : z ∈ U₁) (u v : E₁) : kahlerBisectionalCurvature g₁ z u v ≤ kahlerBisectionalCurvature
    g₂ (F z) (fderiv ℂ F z u) (fderiv ℂ F z v) := by
  have hnn : 0 ≤ (g₂ (F z) (holomorphicSecondFundForm g₁ g₂ F z u v) (holomorphicSecondFundForm g₁
    g₂ F z u v)).re := by
    rcases eq_or_ne (holomorphicSecondFundForm g₁ g₂ F z u v) 0 with h0 | hne
    · simp [h0]
    · exact (hg₂.2.2.2 (F z) (hF.1 hz) _ hne).le
  linarith [hF.re_holomorphicSecondFundForm_self_eq hg₁ hg₂ hz u v]

/-- **Invariance of holomorphic bisectional curvature under biholomorphic Kähler isometries**. -/
theorem IsBiholomorphicOn.kahlerBisectionalCurvature_eq (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁)
    (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ W) (hφ : IsBiholomorphicOn φ U₁ W) (hiso :
    IsHolomorphicIsometryOn g₁ g₂ U₁ W φ) {z : E₁} (hz : z ∈ U₁) (u v : E₁) :
    kahlerBisectionalCurvature g₂ (φ z) (fderiv ℂ φ z u) (fderiv ℂ φ z v) =
    kahlerBisectionalCurvature g₁ z u v := by
  have hgauss := hiso.re_holomorphicSecondFundForm_self_eq hg₁ hg₂ hz u v
  rw [hφ.holomorphicSecondFundForm_eq_zero hg₁ hg₂ hiso hz u v, map_zero, zero_re] at hgauss
  linarith
end SubmanifoldCalculus

section Equivariance
variable {E₃ E₄ : Type*} [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [FiniteDimensional ℂ E₃]
  [NormedAddCommGroup E₄] [InnerProductSpace ℂ E₄] [FiniteDimensional ℂ E₄] {Φ₁ : E₁ → ℝ} {Φ₂ : E₂ →
  ℝ} {Φ₃ : E₃ → ℝ} {Φ₄ : E₄ → ℝ} {g₃ : E₃ → E₃ →ₗ⋆[ℂ] E₃ →ₗ[ℂ] ℂ} {g₄ : E₄ → E₄ →ₗ⋆[ℂ] E₄ →ₗ[ℂ] ℂ}
  {U₂ : Set E₂} {W₁ : Set E₃} {W₂ : Set E₄}

/-- **Biholomorphic Kähler equivariance**: `σ^{ψ ∘ F ∘ φ} = dψ(σ^F(dφ u, dφ v))`. -/
theorem holomorphicSecondFundForm_comp_biholomorphic {φ : E₁ → E₂} {F : E₂ → E₃} {ψ : E₃ → E₄}
    (hg₁ : IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hg₂ : IsKahlerPotentialMetricOn Φ₂ g₂ U₂) (hg₃ :
    IsKahlerPotentialMetricOn Φ₃ g₃ W₁) (hg₄ : IsKahlerPotentialMetricOn Φ₄ g₄ W₂) (hφ :
    IsBiholomorphicOn φ U₁ U₂) (hφ_iso : IsHolomorphicIsometryOn g₁ g₂ U₁ U₂ φ) (hFM : MapsTo F U₂
    W₁) (hFd : DifferentiableOn ℂ F U₂) (hψ : IsBiholomorphicOn ψ W₁ W₂) (hψ_iso :
    IsHolomorphicIsometryOn g₃ g₄ W₁ W₂ ψ) {z : E₁} (hz : z ∈ U₁) (u v : E₁) :
    holomorphicSecondFundForm g₁ g₄ (ψ ∘ F ∘ φ) z u v = fderiv ℂ ψ (F (φ z))
    (holomorphicSecondFundForm g₂ g₃ F (φ z) (fderiv ℂ φ z u) (fderiv ℂ φ z v)) := by
  have hφc : ContDiffAt ℂ 2 φ z := (hφ_iso.2.1.contDiffOn_of_finiteDimensional hg₁.1).contDiffAt
    (hg₁.1.mem_nhds hz)
  have hFc : ContDiffAt ℂ 2 F (φ z) := (hFd.contDiffOn_of_finiteDimensional hg₂.1).contDiffAt
    (hg₂.1.mem_nhds (hφ_iso.1 hz))
  have hψc : ContDiffAt ℂ 2 ψ (F (φ z)) := (hψ_iso.2.1.contDiffOn_of_finiteDimensional
    hg₃.1).contDiffAt (hg₃.1.mem_nhds (hFM (hφ_iso.1 hz)))
  have hψFc : ContDiffAt ℂ 2 (ψ ∘ F) (φ z) := hψc.comp (φ z) hFc
  have hcd₁ (a : E₂) : fderiv ℂ (ψ ∘ F) (φ z) a = fderiv ℂ ψ (F (φ z)) (fderiv ℂ F (φ z) a) := by
    rw [fderiv_comp (φ z) (hψc.differentiableAt (by norm_num)) (hFc.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
  have hcd₂ (a : E₁) : fderiv ℂ (ψ ∘ F ∘ φ) z a = fderiv ℂ ψ (F (φ z)) (fderiv ℂ F (φ z) (fderiv ℂ φ
    z a)) := by
    rw [show ψ ∘ F ∘ φ = (ψ ∘ F) ∘ φ from rfl, fderiv_comp z (hψFc.differentiableAt (by norm_num))
      (hφc.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply, hcd₁]
  have hφ0 := sub_eq_zero.mp (hφ.holomorphicSecondFundForm_eq_zero hg₁ hg₂ hφ_iso hz u v)
  have hψ0 := sub_eq_zero.mp (hψ.holomorphicSecondFundForm_eq_zero hg₃ hg₄ hψ_iso (hFM (hφ_iso.1
    hz)) (fderiv ℂ F (φ z) (fderiv ℂ φ z u)) (fderiv ℂ F (φ z) (fderiv ℂ φ z v)))
  rw [holomorphicSecondFundForm_def, hcd₂ u, hcd₂ v, hcd₂ (kahlerChristoffel g₁ z u v),
    show ψ ∘ F ∘ φ = (ψ ∘ F) ∘ φ from rfl, TauCeti.fderiv_fderiv_comp_apply hψFc hφc u v,
    TauCeti.fderiv_fderiv_comp_apply hψc hFc, hcd₁, ← hφ0, map_add,
    holomorphicSecondFundForm_def, map_sub, map_add]
  simp only [Function.comp_apply, map_add] at hψ0 ⊢; rw [← hψ0]; abel
end Equivariance

/-- Non-vacuity witness: `z ↦ -z` is a non-identity totally geodesic map on `ball (0 : E₁) 1`. -/
theorem exists_isTotallyGeodesicHolomorphicMapOn_witness [Nontrivial E₁] : ∃ (Φ : E₁ → ℝ) (g : E₁ →
    E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ) (F : E₁ → E₁), F ≠ id ∧ IsKahlerPotentialMetricOn Φ g (ball (0 : E₁) 1) ∧
    IsTotallyGeodesicHolomorphicMapOn g g (ball (0 : E₁) 1) (ball (0 : E₁) 1) F := by
  let T : E₁ →L[ℂ] E₁ := -ContinuousLinearMap.id ℂ E₁
  have hfd : fderiv ℂ (T : E₁ → E₁) = fun _ ↦ T := funext fun _ ↦ T.fderiv
  refine ⟨fun z ↦ ‖z‖ ^ 2, fun _ ↦ innerₛₗ ℂ, T, ?_, isKahlerPotentialMetricOn_norm_sq isOpen_ball,
    ⟨⟨fun z hz ↦ by simpa [T] using hz, T.differentiable.differentiableOn,
      fun z _ u v ↦ by rw [congr_fun hfd z]; simp [T]⟩,
      fun _ _ _ _ ↦ by simp [holomorphicSecondFundForm_def, hfd]⟩⟩
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (by simpa [T] using (congr_fun h v).symm)
  exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Negative witness: constant `0` on `ball (0 : E₁) 1` is holomorphic but not totally geodesic. -/
theorem exists_not_isTotallyGeodesicHolomorphicMapOn_witness [Nontrivial E₁] : ∃ (Φ : E₁ → ℝ) (g :
    E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ) (F : E₁ → E₁), IsKahlerPotentialMetricOn Φ g (ball (0 : E₁) 1) ∧
    DifferentiableOn ℂ F (ball (0 : E₁) 1) ∧ MapsTo F (ball (0 : E₁) 1) (ball (0 : E₁) 1) ∧ ¬
    IsTotallyGeodesicHolomorphicMapOn g g (ball (0 : E₁) 1) (ball (0 : E₁) 1) F := by
  refine ⟨fun z ↦ ‖z‖ ^ 2, fun _ ↦ innerₛₗ ℂ, fun _ ↦ 0, isKahlerPotentialMetricOn_norm_sq
    isOpen_ball, differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have hiso := h.1.2.2 0 (mem_ball_self zero_lt_one) v v
  rw [fderiv_const_apply, zero_apply, innerₛₗ_apply_apply, innerₛₗ_apply_apply,
    inner_zero_left] at hiso
  exact hv (inner_self_eq_zero.mp hiso.symm)
end ConnectionAndCurvature
end Complex
end
