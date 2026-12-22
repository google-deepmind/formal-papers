module

public import PaperLib.Analysis.SturmLiouville.LegendreBessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory Fundamental Solutions of Regular Sturm–Liouville Equations

Existence, uniqueness, Duhamel integral equation, Wronskian constancy, spectral parity,
and reality for Carathéodory ($W^{2,2}(0, L)$) solutions of $-y'' + q(x) y = \rho^2 y$ with
real-valued $q \in L^2(0, L)$.

## Main declarations

* `SturmLiouville.IsCaratheodorySol`, `SturmLiouville.duhamelStep`,
  `SturmLiouville.cauchyBase`, `SturmLiouville.cauchyPicard`, `SturmLiouville.cauchySol`,
  `SturmLiouville.cauchySolDeriv`, `SturmLiouville.phiSol`, `SturmLiouville.phiDeriv`,
  `SturmLiouville.sinSol`, `SturmLiouville.sinDeriv`, `SturmLiouville.termSol`,
  `SturmLiouville.termDeriv`, `SturmLiouville.expSol`, `SturmLiouville.expDeriv`.
* `SturmLiouville.cauchySol_eq_duhamel`, `SturmLiouville.isCaratheodorySol_cauchySol`,
  `SturmLiouville.eq_cauchySol_of_isCaratheodorySol`,
  `SturmLiouville.wronskian_isCaratheodorySol_const`,
  `SturmLiouville.phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol`,
  `SturmLiouville.cauchySol_neg_rho`, `SturmLiouville.cauchySol_im_eq_zero_of_sq_im_eq_zero`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

/-- A complex-valued function $y \colon [0, L] \to \mathbb{C}$ is a Carathéodory solution of
$-y'' + q(x) y = \rho^2 y$ on $[0, L]$ if there exists a continuous derivative function
$y' \colon [0, L] \to \mathbb{C}$ satisfying the integrated first- and second-order Cauchy equations
on $[0, L]$. -/
def IsCaratheodorySol (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) (y : ℝ → ℂ) : Prop :=
  ∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
    (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * y t)

/-- One Volterra Duhamel integral step
$(\mathcal{V}_\rho y)(x) = \int_0^x (x - s)\, j_0(\rho(x - s))\, q(s)\, y(s)\,ds$. -/
def duhamelStep (q : ℝ → ℝ) (ρ : ℂ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) * y s

lemma duhamelStep_def (q : ℝ → ℝ) (ρ : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    duhamelStep q ρ y x =
      ∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) * y s :=
  rfl

/-- Unperturbed Sturm–Liouville solution $y_0(\rho, a, b; x) = a\cos(\rho x) + b x\, j_0(\rho x)$
for $q \equiv 0$ with initial data $y_0(0) = a$ and $y_0'(0) = b$. -/
def cauchyBase (ρ : ℂ) (a b : ℂ) (x : ℝ) : ℂ :=
  a * cos (ρ * x) + b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)

lemma cauchyBase_def (ρ : ℂ) (a b : ℂ) (x : ℝ) :
    cauchyBase ρ a b x = a * cos (ρ * x) + b * (x : ℂ) * sphericalBesselJ 0 (ρ * x) := rfl

/-- The $m$-th Picard iterate $y_m = \mathcal{V}_\rho^m y_0$ for the Sturm–Liouville Duhamel
Volterra integral equation. -/
def cauchyPicard (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) : ℕ → ℝ → ℂ
  | 0 => cauchyBase ρ a b
  | m + 1 => duhamelStep q ρ (cauchyPicard q ρ a b m)

@[simp] lemma cauchyPicard_zero (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) :
    cauchyPicard q ρ a b 0 = cauchyBase ρ a b := rfl

@[simp] lemma cauchyPicard_succ (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) (m : ℕ) :
    cauchyPicard q ρ a b (m + 1) = duhamelStep q ρ (cauchyPicard q ρ a b m) := rfl

/-- Unique Carathéodory Cauchy solution $y(\rho, a, b; x) = \sum_{m=0}^\infty y_m(\rho, a, b; x)$
of $-y'' + q(x) y = \rho^2 y$ with initial data $y(0) = a$ and $y'(0) = b$. -/
def cauchySol (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) (x : ℝ) : ℂ :=
  ∑' m : ℕ, cauchyPicard q ρ a b m x

lemma cauchySol_def (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) (x : ℝ) :
    cauchySol q ρ a b x = ∑' m : ℕ, cauchyPicard q ρ a b m x := rfl

/-- First spatial derivative $y'(\rho, a, b; x) = b + \int_0^x (q(t) - \rho^2) y(\rho, a, b; t)\,dt$
of the Cauchy solution. -/
def cauchySolDeriv (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) (x : ℝ) : ℂ :=
  b + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t

lemma cauchySolDeriv_def (q : ℝ → ℝ) (ρ : ℂ) (a b : ℂ) (x : ℝ) :
    cauchySolDeriv q ρ a b x =
      b + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t := rfl

/-- Neumann-normalized fundamental solution $\varphi(\rho, x)$ satisfying $\varphi(\rho, 0) = 1$
and $\varphi'(\rho, 0) = 0$. -/
def phiSol (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ := cauchySol q ρ 1 0 x

lemma phiSol_def (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : phiSol q ρ x = cauchySol q ρ 1 0 x := rfl

/-- Spatial derivative $\varphi'(\rho, x)$ of the Neumann-normalized fundamental solution. -/
def phiDeriv (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ := cauchySolDeriv q ρ 1 0 x

lemma phiDeriv_def (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : phiDeriv q ρ x = cauchySolDeriv q ρ 1 0 x := rfl

/-- Dirichlet-normalized fundamental solution $S(\rho, x)$ satisfying $S(\rho, 0) = 0$ and
$S'(\rho, 0) = 1$. -/
def sinSol (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ := cauchySol q ρ 0 1 x

lemma sinSol_def (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : sinSol q ρ x = cauchySol q ρ 0 1 x := rfl

/-- Spatial derivative $S'(\rho, x)$ of the Dirichlet-normalized fundamental solution. -/
def sinDeriv (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ := cauchySolDeriv q ρ 0 1 x

lemma sinDeriv_def (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : sinDeriv q ρ x = cauchySolDeriv q ρ 0 1 x := rfl

/-- Right-endpoint Dirichlet-normalized fundamental solution
$T(\rho, x) = -\widetilde{S}(\rho, L - x)$ satisfying $T(\rho, L) = 0$ and $T'(\rho, L) = 1$. -/
def termSol (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  -sinSol (fun u ↦ q (L - u)) ρ (L - x)

lemma termSol_def (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) (x : ℝ) :
    termSol q L ρ x = -sinSol (fun u ↦ q (L - u)) ρ (L - x) := rfl

/-- Spatial derivative $T'(\rho, x) = \widetilde{S}'(\rho, L - x)$ of the right-endpoint
fundamental solution. -/
def termDeriv (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  sinDeriv (fun u ↦ q (L - u)) ρ (L - x)

lemma termDeriv_def (q : ℝ → ℝ) (L : ℝ) (ρ : ℂ) (x : ℝ) :
    termDeriv q L ρ x = sinDeriv (fun u ↦ q (L - u)) ρ (L - x) := rfl

/-- Exponential-data fundamental solution $e(\rho, x) = \varphi(\rho, x) + i\rho S(\rho, x)$
satisfying $e(\rho, 0) = 1$ and $e'(\rho, 0) = i\rho$. -/
def expSol (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  phiSol q ρ x + I * ρ * sinSol q ρ x

lemma expSol_def (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    expSol q ρ x = phiSol q ρ x + I * ρ * sinSol q ρ x := rfl

/-- Spatial derivative $e'(\rho, x) = \varphi'(\rho, x) + i\rho S'(\rho, x)$ of the
exponential-data fundamental solution. -/
def expDeriv (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  phiDeriv q ρ x + I * ρ * sinDeriv q ρ x

lemma expDeriv_def (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    expDeriv q ρ x = phiDeriv q ρ x + I * ρ * sinDeriv q ρ x := rfl

/-! ### Private $L^1$ / $L^2$ integrability, integration by parts, and Picard bounds -/

private lemma integrableOn_Icc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Icc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Icc_iff_integrableOn_Ioo]

private lemma integrableOn_Ioc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Ioc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Ioc_iff_integrableOn_Ioo]

private lemma intervalIntegrable_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable q volume a b := by
  have hIcc : IntegrableOn q (Icc 0 L) volume := integrableOn_Icc_of_memLp_two hq
  rw [intervalIntegrable_iff]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

private lemma intervalIntegrable_q_complex {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable (fun t ↦ (q t : ℂ)) volume a b := by
  have h := intervalIntegrable_q hq ha hb
  exact ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩

private lemma intervalIntegrable_q_mul_cont {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 L))
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable (fun t ↦ (q t : ℂ) * g t) volume a b :=
  (intervalIntegrable_q_complex hq ha hb).mul_continuousOn (hg.mono (uIcc_subset_Icc ha hb))

private lemma hasSum_real_pow_div_factorial (R : ℝ) :
    HasSum (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).congr_fun fun m ↦ ?_
  rfl

private lemma integral_mul_pow_primitive {f : ℝ → ℝ} {L x : ℝ}
    (hf : IntervalIntegrable f volume 0 L) (hx : x ∈ Icc 0 L) (m : ℕ) :
    (∫ t in (0 : ℝ)..x, f t * (∫ u in (0 : ℝ)..t, f u) ^ m) =
      (∫ u in (0 : ℝ)..x, f u) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u
  induction m generalizing x with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one, Nat.cast_one, div_one]
  | succ m ih =>
    have hsub_uIcc : uIcc 0 x ⊆ uIcc 0 L :=
      uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2)
    have hfx : IntervalIntegrable f volume 0 x := hf.mono_set hsub_uIcc
    have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
      hfx.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hF_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt F (f t) t := by
      filter_upwards [hfx.ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    let I_m : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u * F u ^ m
    have hint_m : IntervalIntegrable (fun u ↦ f u * F u ^ m) volume 0 x :=
      hfx.mul_continuousOn (hF_ac.continuousOn.pow m)
    have hIm_ac : AbsolutelyContinuousOnInterval I_m 0 x :=
      hint_m.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hIm_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt I_m (f t * F t ^ m) t := by
      filter_upwards [hint_m.ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    have hibp := hIm_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hF_ac hIm_ae hF_ae
    have hIm_eq : ∀ t ∈ Icc 0 x, I_m t = F t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun t ht ↦
      ih ⟨ht.1, ht.2.trans hx.2⟩
    have hIm0 : I_m 0 = 0 := by simp [I_m]
    have hF0 : F 0 = 0 := by simp [F]
    have hImx : I_m x = F x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := hIm_eq x ⟨hx.1, le_rfl⟩
    have hleft : (∫ t in (0 : ℝ)..x, I_m t * f t) =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      rw [hIm_eq t ht, pow_succ]
      ring
    have hright : (∫ t in (0 : ℝ)..x, (f t * F t ^ m) * F t) =
        ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [pow_succ]; ring
    rw [hleft, hright, hImx, hIm0, hF0] at hibp
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; field_simp [hm1]; ring
    have hcomb : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)) =
        F x ^ (m + 2) / ((m + 1 : ℕ) : ℝ) := by
      rw [h1]; linear_combination hibp
    calc ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)
        = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
            ((((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)) := by field_simp [hm1, hm2]
      _ = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (F x ^ (m + 2) / ((m + 1 : ℕ) : ℝ)) := by
          rw [hcomb]
      _ = F x ^ (m + 2) / ((m + 2 : ℕ) : ℝ) := by field_simp [hm1, hm2]

private lemma norm_sub_mul_sphericalBesselJ_zero_le {L x s : ℝ} (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hs : s ∈ Icc 0 x) (ρ : ℂ) :
    ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ ≤
      L * Real.cosh (|ρ.im| * L) := by
  have hxs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
  have hxsL : x - s ≤ L := by linarith [hx.2, hs.1]
  set u : ℝ := (x - s) / L
  have hu : u ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, (div_le_one hL).mpr hxsL⟩
    have : 0 ≤ u := div_nonneg hxs0 hL.le
    linarith
  have hmul : (L : ℂ) * (u : ℂ) = ((x - s : ℝ) : ℂ) := by
    dsimp [u]; push_cast; field_simp [hL.ne']
  have hcast : ((x - s : ℝ) : ℂ) = (x : ℂ) - (s : ℂ) := Complex.ofReal_sub x s
  have hrew : ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) =
      (L : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * L) * u)) := by
    rw [← mul_assoc, hmul, mul_assoc (ρ : ℂ), hmul]
  rw [← hcast, hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hb := Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * L) hu
  have him : |(ρ * L).im| = |ρ.im| * L := by
    simp [Complex.mul_im, abs_mul, abs_of_pos hL]
  have hcosh : Real.cosh (ρ * L).im ≤ Real.cosh (|ρ.im| * L) := by
    rw [← Real.cosh_abs, him]
  exact mul_le_mul_of_nonneg_left (hb.trans hcosh) hL.le

private lemma norm_cauchyBase_le {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) (ρ a b : ℂ) :
    ‖cauchyBase ρ a b x‖ ≤ (‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L) := by
  rw [cauchyBase_def]
  set u : ℝ := x / L
  have hu : u ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, (div_le_one hL).mpr hx.2⟩
    have : 0 ≤ u := div_nonneg hx.1 hL.le
    linarith
  have hLu : (L : ℂ) * (u : ℂ) = (x : ℂ) := by
    dsimp [u]; push_cast; field_simp [hL.ne']
  have hcos : ‖cos (ρ * x)‖ ≤ Real.cosh (|ρ.im| * L) := by
    rw [← hLu, ← mul_assoc]
    have hc := Complex.norm_cos_mul_le_cosh (ρ * L) hu
    have him : |(ρ * L).im| = |ρ.im| * L := by
      simp [Complex.mul_im, abs_mul, abs_of_pos hL]
    exact hc.trans (by rw [← Real.cosh_abs, him])
  have hsin : ‖(x : ℂ) * sphericalBesselJ 0 (ρ * x)‖ ≤ L * Real.cosh (|ρ.im| * L) := by
    rw [← hLu, mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    have hs := Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * L) hu
    rw [mul_assoc ρ] at hs
    have him : |(ρ * L).im| = |ρ.im| * L := by
      simp [Complex.mul_im, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (hs.trans (by rw [← Real.cosh_abs, him])) hL.le
  calc ‖a * cos (ρ * x) + b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)‖
      = ‖a * cos (ρ * x) + b * ((x : ℂ) * sphericalBesselJ 0 (ρ * x))‖ := by ring_nf
    _ ≤ ‖a * cos (ρ * x)‖ + ‖b * ((x : ℂ) * sphericalBesselJ 0 (ρ * x))‖ := norm_add_le _ _
    _ = ‖a‖ * ‖cos (ρ * x)‖ + ‖b‖ * ‖(x : ℂ) * sphericalBesselJ 0 (ρ * x)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖a‖ * Real.cosh (|ρ.im| * L) + ‖b‖ * (L * Real.cosh (|ρ.im| * L)) := by
        gcongr
    _ = (‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L) := by ring

private lemma continuousOn_duhamelStep {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {y : ℝ → ℂ}
    (hy : ContinuousOn y (Icc 0 L)) :
    ContinuousOn (duhamelStep q ρ y) (Icc 0 L) := by
  have hint_q : IntegrableOn q (Ioc 0 L) volume := integrableOn_Ioc_of_memLp_two hq
  obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min L x)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc 0 L := fun x ↦
    ⟨le_max_left 0 _, max_le hL.le (min_le_left L x)⟩
  have hclamp_eq : ∀ x ∈ Icc 0 L, clamp x = x := fun x hx ↦ by
    dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let K : ℝ → ℝ → ℂ := fun x s ↦
    if s ≤ clamp x then
      ((clamp x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (clamp x - s))
    else 0
  have hker_cont : Continuous (fun p : ℝ × ℝ ↦
      ((clamp p.1 - p.2 : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (clamp p.1 - p.2))) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ ((clamp p.1 - p.2 : ℝ) : ℂ)) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ ↦ sphericalBesselJ 0 (ρ * (clamp p.1 - p.2))) :=
      (Complex.continuous_sphericalBesselJ 0).comp (by fun_prop)
    exact h1.mul h2
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) := by
    refine Continuous.if ?_ hker_cont continuous_const
    intro p hp
    have hsub : p ∈ {q : ℝ × ℝ | q.2 = clamp q.1} :=
      frontier_le_subset_eq continuous_snd (hc.comp continuous_fst) hp
    have hpeq : clamp p.1 = p.2 := hsub.symm
    simp [hpeq]
  have hcomp_ker : IsCompact ((Icc (0 : ℝ) L) ×ˢ (Icc (0 : ℝ) L)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_k, hM_k⟩ := hcomp_ker.exists_bound_of_continuousOn hker_cont.continuousOn
  have hdom_int : Integrable (fun s ↦ (max M_k 0 * max M_y 0) * |q s|)
      (volume.restrict (Ioc 0 L)) := hint_q.norm.const_mul _
  have hK_int_cont :
      Continuous (fun x : ℝ ↦ ∫ s in Ioc (0 : ℝ) L, K x s * (q s : ℂ) * y s) := by
    refine continuous_of_dominated
      (bound := fun s ↦ (max M_k 0 * max M_y 0) * |q s|) ?_ ?_ hdom_int ?_
    · intro x
      have h1 : Continuous (fun s : ℝ ↦ K x s) :=
        hK_cont.comp (by fun_prop : Continuous fun s ↦ (x, s))
      have h2 : AEStronglyMeasurable (fun s : ℝ ↦ (q s : ℂ)) (volume.restrict (Ioc 0 L)) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hint_q.aestronglyMeasurable
      have h3 : AEStronglyMeasurable y (volume.restrict (Ioc 0 L)) :=
        (hy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact (h1.aestronglyMeasurable.mul h2).mul h3
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc 0 L := Ioc_subset_Icc_self hs
      dsimp [K]; split_ifs
      · have hk := (hM_k (clamp x, s) ⟨hclamp_mem x, hs'⟩).trans (le_max_left M_k 0)
        have hk' : ‖((clamp x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (clamp x - s))‖ ≤
            max M_k 0 := by
          simpa [clamp, hclamp_eq (clamp x) (hclamp_mem x)] using hk
        have hy_s := (hM_y s hs').trans (le_max_left M_y 0)
        calc ‖((clamp x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (clamp x - s)) *
                (q s : ℂ) * y s‖
            = ‖((clamp x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (clamp x - s))‖ *
                ‖(q s : ℂ)‖ * ‖y s‖ := by simp only [norm_mul]
          _ ≤ max M_k 0 * |q s| * max M_y 0 := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)) hy_s
                (norm_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _))
          _ = (max M_k 0 * max M_y 0) * |q s| := by ring
      · simp only [zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _)
    · filter_upwards with s
      have h1 : Continuous (fun x : ℝ ↦ K x s) :=
        hK_cont.comp (by fun_prop : Continuous fun x ↦ (x, s))
      exact (h1.mul continuous_const).mul continuous_const
  refine hK_int_cont.continuousOn.congr fun x hx ↦ ?_
  dsimp only
  rw [duhamelStep_def, intervalIntegral.integral_of_le hx.1]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [indicator_apply, mem_Ioc]
  by_cases hs0 : 0 < s
  · by_cases hsL : s ≤ L
    · by_cases hsx : s ≤ x
      · simp [hs0, hsx, hsL, K, hclamp_eq x hx]
      · simp [hs0, hsx, hsL, K, hclamp_eq x hx]
    · have hsx : ¬ s ≤ x := fun h ↦ hsL (h.trans hx.2)
      simp [hs0, hsx, hsL]
  · simp [hs0]

private lemma norm_cauchyPicard_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) (m : ℕ) :
    ContinuousOn (cauchyPicard q ρ a b m) (Icc 0 L) ∧
      ∀ x ∈ Icc 0 L, ‖cauchyPicard q ρ a b m x‖ ≤
        ((‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L)) *
          (L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..x, |q u|) ^ m / (m.factorial : ℝ) := by
  let C₀ : ℝ := (‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L)
  let A : ℝ := L * Real.cosh (|ρ.im| * L)
  let Q : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, |q u|
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hint_abs : IntervalIntegrable (fun u ↦ |q u|) volume 0 L :=
    (intervalIntegrable_q hq h0L hLL).norm
  induction m with
  | zero =>
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [cauchyPicard_zero]
      have h1 : Continuous (fun x : ℝ ↦ a * cos (ρ * x)) := by fun_prop
      have h2 : Continuous (fun x : ℝ ↦ b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)) :=
        (continuous_const.mul Complex.continuous_ofReal).mul
          ((Complex.continuous_sphericalBesselJ 0).comp (by fun_prop))
      exact (h1.add h2).continuousOn
    · simp only [cauchyPicard_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact norm_cauchyBase_le hL hx ρ a b
  | succ m ih =>
    rcases ih with ⟨hcont_m, hbound_m⟩
    refine ⟨continuousOn_duhamelStep hL hq ρ hcont_m, fun x hx ↦ ?_⟩
    rw [cauchyPicard_succ, duhamelStep_def]
    have hnorm_le' : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
        (q s : ℂ) * cauchyPicard q ρ a b m s‖ ≤
        (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * ∫ s in (0 : ℝ)..x, |q s| * Q s ^ m := by
      have hconst_mul :
          (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * ∫ s in (0 : ℝ)..x, |q s| * Q s ^ m =
            ∫ s in (0 : ℝ)..x, (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * (|q s| * Q s ^ m) :=
        (intervalIntegral.integral_const_mul _ _).symm
      rw [hconst_mul]
      have hQ_cont : ContinuousOn Q (Icc 0 L) := by
        rw [← uIcc_of_le hL.le]
        exact (hint_abs.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      have hg_int : IntervalIntegrable
          (fun s ↦ (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * (|q s| * Q s ^ m)) volume 0 x :=
        ((hint_abs.mono_set
          (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))).mul_continuousOn
          ((hQ_cont.mono (uIcc_subset_Icc h0L hx)).pow m)).const_mul _
      refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ hg_int
      filter_upwards with s hs
      have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
      have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2⟩
      have hk := norm_sub_mul_sphericalBesselJ_zero_le hL hx hsIcc ρ
      have hy := hbound_m s hsL
      have hA_nn : 0 ≤ A := by positivity
      calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
              (q s : ℂ) * cauchyPicard q ρ a b m s‖
          = ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ *
              ‖(q s : ℂ)‖ * ‖cauchyPicard q ρ a b m s‖ := by simp only [norm_mul]
        _ ≤ A * |q s| * (C₀ * (A * Q s) ^ m / (m.factorial : ℝ)) := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hy
              (norm_nonneg _) (mul_nonneg hA_nn (abs_nonneg _))
        _ = (A ^ (m + 1) * C₀ / (m.factorial : ℝ)) * (|q s| * Q s ^ m) := by
            rw [mul_pow, pow_succ]; ring
    refine hnorm_le'.trans ?_
    rw [integral_mul_pow_primitive hint_abs hx m]
    have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmul_eq : A ^ (m + 1) * C₀ / (m.factorial : ℝ) * (Q x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
        C₀ * (A * Q x) ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_pow]; field_simp [hm1, hmfac]; dsimp only [A, C₀, Q]; rw [mul_pow]; ring
    exact le_of_eq hmul_eq

/-! ### Duhamel equation, Carathéodory existence/uniqueness, Wronskians, and asymptotics -/

private lemma tendstoUniformlyOn_cauchyPicard {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    TendstoUniformlyOn (fun N x ↦ ∑ m ∈ Finset.range N, cauchyPicard q ρ a b m x)
      (cauchySol q ρ a b) atTop (Icc 0 L) := by
  let C₀ : ℝ := (‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L)
  let R_L : ℝ := L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..L, |q u|
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hsum : Summable (fun m : ℕ ↦ C₀ * (R_L ^ m / (m.factorial : ℝ))) :=
    ((hasSum_real_pow_div_factorial R_L).mul_left C₀).summable
  have hterm : ∀ m : ℕ, ∀ x ∈ Icc 0 L,
      ‖cauchyPicard q ρ a b m x‖ ≤ C₀ * (R_L ^ m / (m.factorial : ℝ)) := by
    intro m x hx
    have hQ_le : (∫ u in (0 : ℝ)..x, |q u|) ≤ ∫ u in (0 : ℝ)..L, |q u| :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_q hq h0L hLL).norm
    have hQ_nn : 0 ≤ ∫ u in (0 : ℝ)..x, |q u| :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
    have hR_le : L * Real.cosh (|ρ.im| * L) * (∫ u in (0 : ℝ)..x, |q u|) ≤ R_L := by
      dsimp [R_L]; gcongr
    have hR_nn : 0 ≤ L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..x, |q u| := by positivity
    have hC_nn : 0 ≤ C₀ := by positivity
    calc ‖cauchyPicard q ρ a b m x‖
        ≤ C₀ * ((L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..x, |q u|) ^ m /
            (m.factorial : ℝ)) := by
          simpa [mul_div_assoc] using (norm_cauchyPicard_le hL hq ρ a b m).2 x hx
      _ ≤ C₀ * (R_L ^ m / (m.factorial : ℝ)) := by gcongr
  have hu_finset := tendstoUniformlyOn_tsum hsum hterm
  rw [Metric.tendstoUniformlyOn_iff] at hu_finset ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hu_finset ε hε)
  rw [eventually_atTop]
  obtain ⟨N₀, hN₀⟩ := Finset.exists_nat_subset_range s₀
  refine ⟨N₀, fun N hN x hx ↦ hs₀ (Finset.range N) (hN₀.trans (Finset.range_mono hN)) x hx⟩

/-- Uniform convergence of the Picard series on $[0, L]$ and norm bound on `cauchySol`. -/
theorem norm_cauchySol_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ‖cauchySol q ρ a b x‖ ≤
      ((‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L)) *
        Real.exp (L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..x, |q u|) := by
  let C₀ : ℝ := (‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L)
  let R : ℝ := L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..x, |q u|
  have hsum : HasSum (fun m : ℕ ↦ C₀ * (R ^ m / (m.factorial : ℝ))) (C₀ * Real.exp R) :=
    (hasSum_real_pow_div_factorial R).mul_left C₀
  have hnorm : ∀ m : ℕ, ‖cauchyPicard q ρ a b m x‖ ≤ C₀ * (R ^ m / (m.factorial : ℝ)) := fun m ↦ by
    simpa [mul_div_assoc] using (norm_cauchyPicard_le hL hq ρ a b m).2 x hx
  rw [cauchySol_def]
  have hsum_norm : Summable (fun m : ℕ ↦ ‖cauchyPicard q ρ a b m x‖) :=
    hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hnorm hsum.summable).trans_eq hsum.tsum_eq)

/-- Continuity of `cauchySol q ρ a b` on $[0, L]$. -/
theorem continuousOn_cauchySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    ContinuousOn (cauchySol q ρ a b) (Icc 0 L) := by
  have hcont_fin : ∀ N : ℕ, ContinuousOn (fun x ↦ ∑ m ∈ Finset.range N, cauchyPicard q ρ a b m x)
      (Icc 0 L) := by
    intro N
    induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      have hrew : (fun x ↦ ∑ m ∈ Finset.range (N + 1), cauchyPicard q ρ a b m x) =
          fun x ↦ (∑ m ∈ Finset.range N, cauchyPicard q ρ a b m x) +
            cauchyPicard q ρ a b N x := by
        ext x; exact Finset.sum_range_succ _ N
      rw [hrew]
      exact ih.add (norm_cauchyPicard_le hL hq ρ a b N).1
  exact (tendstoUniformlyOn_cauchyPicard hL hq ρ a b).continuousOn
    (Filter.Eventually.of_forall hcont_fin).frequently

/-- Duhamel's Volterra integral equation for `cauchySol q ρ a b` on $[0, L]$. -/
theorem cauchySol_eq_duhamel {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    cauchySol q ρ a b x = cauchyBase ρ a b x + duhamelStep q ρ (cauchySol q ρ a b) x := by
  let C₀ : ℝ := (‖a‖ + ‖b‖ * L) * Real.cosh (|ρ.im| * L)
  let R_L : ℝ := L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..L, |q u|
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hsum_u : Summable (fun m : ℕ ↦ C₀ * (R_L ^ m / (m.factorial : ℝ))) :=
    ((hasSum_real_pow_div_factorial R_L).mul_left C₀).summable
  have hterm_le : ∀ m : ℕ, ∀ s ∈ Icc 0 L,
      ‖cauchyPicard q ρ a b m s‖ ≤ C₀ * (R_L ^ m / (m.factorial : ℝ)) := by
    intro m s hs
    have hQ_le : (∫ u in (0 : ℝ)..s, |q u|) ≤ ∫ u in (0 : ℝ)..L, |q u| :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_q hq h0L hLL).norm
    have hQ_nn : 0 ≤ ∫ u in (0 : ℝ)..s, |q u| :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
    have hR_le : L * Real.cosh (|ρ.im| * L) * (∫ u in (0 : ℝ)..s, |q u|) ≤ R_L := by
      dsimp [R_L]; gcongr
    have hR_nn : 0 ≤ L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..s, |q u| := by positivity
    have hC_nn : 0 ≤ C₀ := by positivity
    calc ‖cauchyPicard q ρ a b m s‖
        ≤ C₀ * ((L * Real.cosh (|ρ.im| * L) * ∫ u in (0 : ℝ)..s, |q u|) ^ m /
            (m.factorial : ℝ)) := by
          simpa [mul_div_assoc] using (norm_cauchyPicard_le hL hq ρ a b m).2 s hs
      _ ≤ C₀ * (R_L ^ m / (m.factorial : ℝ)) := by gcongr
  have hunif := tendstoUniformlyOn_cauchyPicard hL hq ρ a b
  have hsummable_x : Summable (fun m : ℕ ↦ cauchyPicard q ρ a b m x) :=
    (hsum_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hterm_le m x hx)).of_norm
  have hsplit : cauchySol q ρ a b x =
      cauchyBase ρ a b x + ∑' m : ℕ, cauchyPicard q ρ a b (m + 1) x := by
    rw [cauchySol_def, hsummable_x.tsum_eq_zero_add, cauchyPicard_zero]
  rw [hsplit]
  congr 1
  have hint_q : IntervalIntegrable (fun s ↦ |q s|) volume 0 x :=
    (intervalIntegrable_q hq h0L hx).norm
  have hker_x : Continuous (fun s : ℝ ↦
      ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))) := by
    simp only [Complex.ofReal_sub]
    exact (continuous_const.sub Complex.continuous_ofReal).mul
      ((Complex.continuous_sphericalBesselJ 0).comp
        (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))
  have hcont_fin : ∀ N : ℕ, ContinuousOn (fun s ↦ ∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s)
      (Icc 0 L) := by
    intro N
    induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      have hrew : (fun s ↦ ∑ m ∈ Finset.range (N + 1), cauchyPicard q ρ a b m s) =
          fun s ↦ (∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s) +
            cauchyPicard q ρ a b N s := by
        ext s; exact Finset.sum_range_succ _ N
      rw [hrew]; exact ih.add (norm_cauchyPicard_le hL hq ρ a b N).1
  have hstep_tendsto : Tendsto (fun N : ℕ ↦
      ∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) *
        (∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s))
      atTop (nhds (duhamelStep q ρ (cauchySol q ρ a b) x)) := by
    rw [duhamelStep_def]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ L * Real.cosh (|ρ.im| * L) * |q s| * (C₀ * Real.exp R_L)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      have h2 : AEStronglyMeasurable (fun s : ℝ ↦ (q s : ℂ)) (volume.restrict (Ioc 0 x)) :=
        (intervalIntegrable_q_complex hq h0L hx).1.aestronglyMeasurable
      rw [uIoc_of_le hx.1]
      exact (hker_x.aestronglyMeasurable.mul h2).mul
        (((hcont_fin N).mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))).aestronglyMeasurable
            measurableSet_Ioc)
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      filter_upwards with s hs
      rw [uIoc_of_le hx.1] at hs
      have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
      have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2⟩
      have hk := norm_sub_mul_sphericalBesselJ_zero_le hL hx hsIcc ρ
      have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
      have hRL_nn : 0 ≤ R_L := by
        dsimp [R_L]
        have hq_nn : 0 ≤ ∫ u in (0 : ℝ)..L, |q u| :=
          intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
        positivity
      have hsum_le : ‖∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s‖ ≤ C₀ * Real.exp R_L := by
        calc ‖∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s‖
            ≤ ∑ m ∈ Finset.range N, ‖cauchyPicard q ρ a b m s‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range N, C₀ * (R_L ^ m / (m.factorial : ℝ)) :=
              Finset.sum_le_sum fun m _ ↦ hterm_le m s hsL
          _ ≤ C₀ * Real.exp R_L :=
              (hsum_u.sum_le_tsum (Finset.range N) (fun m _ ↦ by positivity)).trans_eq
                (((hasSum_real_pow_div_factorial R_L).mul_left C₀).tsum_eq)
      have hA_nn : 0 ≤ L * Real.cosh (|ρ.im| * L) := by positivity
      calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) *
              (∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s)‖
          = ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ *
              ‖(q s : ℂ)‖ * ‖∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s‖ := by
            simp only [norm_mul]
        _ ≤ L * Real.cosh (|ρ.im| * L) * |q s| * (C₀ * Real.exp R_L) := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hsum_le
              (norm_nonneg _) (mul_nonneg hA_nn (abs_nonneg _))
    · exact (hint_q.const_mul _).mul_const _
    · filter_upwards with s hs
      rw [uIoc_of_le hx.1] at hs
      have hsL : s ∈ Icc 0 L := ⟨hs.1.le, hs.2.trans hx.2⟩
      exact tendsto_const_nhds.mul (hunif.tendsto_at hsL)
  have hstep_sum : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N, cauchyPicard q ρ a b (m + 1) x)
      atTop (nhds (duhamelStep q ρ (cauchySol q ρ a b) x)) := by
    refine hstep_tendsto.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hInt1 : IntervalIntegrable (fun s ↦
          ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) *
            ∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s) volume 0 x :=
        ((intervalIntegrable_q_mul_cont hq (hcont_fin N) h0L hx).continuousOn_mul
          hker_x.continuousOn).congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
      have hInt2 : IntervalIntegrable (fun s ↦
          ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) *
            cauchyPicard q ρ a b N s) volume 0 x :=
        ((intervalIntegrable_q_mul_cont hq (norm_cauchyPicard_le hL hq ρ a b N).1 h0L
          hx).continuousOn_mul hker_x.continuousOn).congr_ae
          (Filter.Eventually.of_forall fun s ↦ by ring)
      have hcongr : (∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
          (q s : ℂ) * ∑ m ∈ Finset.range (N + 1), cauchyPicard q ρ a b m s) =
          ∫ s in (0 : ℝ)..x, (((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
          (q s : ℂ) * ∑ m ∈ Finset.range N, cauchyPicard q ρ a b m s +
          ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) *
          cauchyPicard q ρ a b N s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [Finset.sum_range_succ]; ring
      rw [hcongr, intervalIntegral.integral_add hInt1 hInt2, cauchyPicard_succ, duhamelStep_def]
  have hhas : HasSum (fun m : ℕ ↦ cauchyPicard q ρ a b (m + 1) x)
      (duhamelStep q ρ (cauchySol q ρ a b) x) :=
    (hasSum_iff_tendsto_nat_of_summable_norm
      (hsummable_x.norm.comp_injective (add_left_injective 1))).mpr hstep_sum
  exact hhas.tsum_eq

private lemma hasDerivAt_mul_sphericalBesselJ_zero (ρ : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * sphericalBesselJ 0 (ρ * t)) (cos (ρ * z)) z := by
  by_cases hρ : ρ = 0
  · subst hρ
    have hfun : (fun t : ℝ ↦ (t : ℂ) * sphericalBesselJ 0 ((0 : ℂ) * t)) = fun t : ℝ ↦ (t : ℂ) := by
      ext t; simp
    rw [hfun, zero_mul, cos_zero]; exact Complex.ofRealCLM.hasDerivAt
  · have hfun : (fun t : ℝ ↦ (t : ℂ) * sphericalBesselJ 0 (ρ * t)) =
        fun t : ℝ ↦ sin (ρ * t) / ρ := by
      ext t
      exact eq_div_of_mul_eq hρ (by
        calc ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) * ρ
            = (ρ * (t : ℂ)) * sphericalBesselJ 0 (ρ * t) := by ring
          _ = sin (ρ * t) := mul_sphericalBesselJ_zero_eq_sin (ρ * t))
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) (ρ * 1) z :=
      (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul ρ
    have h2 := (Complex.hasDerivAt_sin (ρ * z)).comp z h1
    convert h2.div_const ρ using 1
    · rfl
    · field_simp

private lemma hasDerivAt_cos_mul_real (ρ : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cos (ρ * t))
      (-ρ ^ 2 * ((z : ℂ) * sphericalBesselJ 0 (ρ * z))) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) (ρ * 1) z :=
    (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul ρ
  have h2 := (Complex.hasDerivAt_cos (ρ * z)).comp z h1
  convert h2 using 1
  · rfl
  · rw [← mul_sphericalBesselJ_zero_eq_sin (ρ * z)]; ring

private lemma integral_cos_sub_eq (ρ : ℂ) (s x : ℝ) :
    (∫ t in s..x, cos (ρ * (t - s))) =
      ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) := by
  let F : ℝ → ℂ := fun t ↦ ((t - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (t - s))
  have hF_deriv : ∀ t ∈ uIcc s x, HasDerivAt F (cos (ρ * (t - s))) t := by
    intro t _
    have hsub : HasDerivAt (fun u : ℝ ↦ u - s) 1 t := (hasDerivAt_id t).sub_const s
    convert (hasDerivAt_mul_sphericalBesselJ_zero ρ (t - s)).scomp t hsub using 1
    · ext u; simp [F]
    · simp
  have hint : IntervalIntegrable (fun t : ℝ ↦ cos (ρ * (t - s))) volume s x :=
    (Complex.continuous_cos.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.sub continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]; simp [F]

private lemma integral_sub_mul_j0_eq (ρ : ℂ) (s t : ℝ) :
    (∫ u in s..t, ((u - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (u - s)) * (-ρ ^ 2)) =
      cos (ρ * (t - s)) - 1 := by
  let F : ℝ → ℂ := fun u ↦ cos (ρ * (u - s))
  have hF_deriv : ∀ u ∈ uIcc s t,
      HasDerivAt F (((u - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (u - s)) * (-ρ ^ 2)) u := by
    intro u _
    have hsub : HasDerivAt (fun v : ℝ ↦ v - s) 1 u := (hasDerivAt_id u).sub_const s
    convert (hasDerivAt_cos_mul_real ρ (u - s)).scomp u hsub using 1
    · ext v; simp [F]
    · simp only [Complex.ofReal_sub, one_smul]; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ ((u - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (u - s)) * (-ρ ^ 2)) volume s t := by
    have hsub_c : Continuous (fun u : ℝ ↦ ((u - s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
    have hc := (hsub_c.mul ((Complex.continuous_sphericalBesselJ 0).comp
      ((continuous_const (y := ρ)).mul hsub_c))).mul (continuous_const (y := -ρ ^ 2))
    convert hc.intervalIntegrable (μ := volume) s t using 2; simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]; simp [F]

private lemma fubini_triangle {g : ℝ → ℂ} (hg : Continuous g) {f : ℝ → ℂ} {x : ℝ}
    (hx : 0 ≤ x) (hf : IntervalIntegrable f volume 0 x) :
    (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, g (t - s) * f s) =
      ∫ s in (0 : ℝ)..x, (∫ t in s..x, g (t - s)) * f s := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  obtain ⟨M_g, hM_g⟩ :=
    (isCompact_Icc (a := -x) (b := x)).exists_bound_of_continuousOn hg.continuousOn
  let F : ℝ → ℝ → ℂ := fun s t ↦ if s ≤ t then g (t - s) * f s else 0
  have hf_int : Integrable f μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hf
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g (p.2 - p.1) * f p.1) (μ.prod μ) :=
      (hg.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable.comp_fst
    exact h1.restrict.piecewise (measurableSet_le measurable_fst measurable_snd).nullMeasurableSet
      aestronglyMeasurable_const
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hdom1 : Integrable (fun s : ℝ ↦ max M_g 0 * ‖f s‖) μ :=
      hf_int.norm.const_mul (max M_g 0)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max M_g 0 * ‖f p.1‖) (μ.prod μ) := by
      simpa using hdom1.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hF_meas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Ioc 0 x ×ˢ Ioc 0 x := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    dsimp only [Function.uncurry, F]
    split_ifs
    · have hsub : p.2 - p.1 ∈ Icc (-x) x :=
        ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
      have hgb : ‖g (p.2 - p.1)‖ ≤ max M_g 0 := (hM_g _ hsub).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hgb (norm_nonneg _)
    · simp only [norm_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  have hlhs : (∫ t in Ioc 0 x, ∫ s in (0 : ℝ)..t, g (t - s) * f s) =
      ∫ t in Ioc 0 x, ∫ s in Ioc 0 x, F s t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [indicator_apply, mem_Ioc, F]
    by_cases hs0 : 0 < s
    · by_cases hst : s ≤ t
      · simp [hs0, hst, hst.trans ht.2]
      · simp [hs0, hst]
    · simp [hs0]
  have hrhs : (∫ s in Ioc 0 x, (∫ t in s..x, g (t - s)) * f s) =
      ∫ s in Ioc 0 x, ∫ t in Ioc 0 x, F s t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hs.2,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with t hts
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hts
    simp only [indicator_apply, mem_Ioc, F]
    by_cases h0 : 0 < t ∧ t ≤ x
    · by_cases hst : s ≤ t
      · have hst' : s < t := lt_of_le_of_ne hst (Ne.symm hts)
        simp [h0, hst, hst']
      · have hnst : ¬ (s < t) := fun h ↦ hst h.le
        simp [h0, hst, hnst]
    · have hnst : ¬ (s < t ∧ t ≤ x) := fun h ↦ h0 ⟨hs.1.trans h.1, h.2⟩
      simp [h0, hnst]
  rw [hlhs, hrhs, ← hswap]

/-- Initial value `cauchySol q ρ a b 0 = a`. -/
@[simp] theorem cauchySol_zero_point (q : ℝ → ℝ) (ρ a b : ℂ) :
    cauchySol q ρ a b 0 = a := by
  have h0 : ∀ m : ℕ, cauchyPicard q ρ a b m 0 = if m = 0 then a else 0 := by
    intro m
    cases m <;> simp [cauchyPicard_zero, cauchyPicard_succ, duhamelStep_def, cauchyBase_def]
  simp [cauchySol_def, h0]

/-- Initial derivative `cauchySolDeriv q ρ a b 0 = b`. -/
@[simp] theorem cauchySolDeriv_zero_point (q : ℝ → ℝ) (ρ a b : ℂ) :
    cauchySolDeriv q ρ a b 0 = b := by
  simp [cauchySolDeriv_def]

@[simp] theorem phiSol_zero (q : ℝ → ℝ) (ρ : ℂ) : phiSol q ρ 0 = 1 :=
  cauchySol_zero_point q ρ 1 0

@[simp] theorem phiDeriv_zero (q : ℝ → ℝ) (ρ : ℂ) : phiDeriv q ρ 0 = 0 :=
  cauchySolDeriv_zero_point q ρ 1 0

@[simp] theorem sinSol_zero (q : ℝ → ℝ) (ρ : ℂ) : sinSol q ρ 0 = 0 :=
  cauchySol_zero_point q ρ 0 1

@[simp] theorem sinDeriv_zero (q : ℝ → ℝ) (ρ : ℂ) : sinDeriv q ρ 0 = 1 :=
  cauchySolDeriv_zero_point q ρ 0 1

@[simp] theorem expSol_zero (q : ℝ → ℝ) (ρ : ℂ) : expSol q ρ 0 = 1 := by
  simp [expSol_def]

@[simp] theorem expDeriv_zero (q : ℝ → ℝ) (ρ : ℂ) : expDeriv q ρ 0 = I * ρ := by
  simp [expDeriv_def]

private lemma isCaratheodorySol_with_cauchySolDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    ContinuousOn (cauchySolDeriv q ρ a b) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, cauchySol q ρ a b x =
        cauchySol q ρ a b 0 + ∫ t in (0 : ℝ)..x, cauchySolDeriv q ρ a b t) ∧
      (∀ x ∈ Icc 0 L, cauchySolDeriv q ρ a b x =
        cauchySolDeriv q ρ a b 0 +
          ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) := by
  let y : ℝ → ℂ := cauchySol q ρ a b
  let y' : ℝ → ℂ := cauchySolDeriv q ρ a b
  have hy_cont : ContinuousOn y (Icc 0 L) := continuousOn_cauchySol hL hq ρ a b
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hqy_int : IntervalIntegrable (fun t ↦ (q t : ℂ) * y t) volume 0 L :=
    intervalIntegrable_q_mul_cont hq hy_cont h0L hLL
  have hode_int : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * y t) volume 0 L := by
    have h1 : IntervalIntegrable (fun t ↦ (q t : ℂ) * y t - ρ ^ 2 * y t) volume 0 L :=
      hqy_int.sub ((hy_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable.const_mul (ρ ^ 2))
    exact h1.congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
  have hcos_cont : Continuous (fun z : ℝ ↦ cos (ρ * z)) :=
    Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
  have hj0_cont : Continuous (fun z : ℝ ↦ (z : ℂ) * sphericalBesselJ 0 (ρ * z)) :=
    Complex.continuous_ofReal.mul
      ((Complex.continuous_sphericalBesselJ 0).comp
        (continuous_const.mul Complex.continuous_ofReal))
  let baseDeriv : ℝ → ℂ := fun t ↦
    a * (-ρ ^ 2 * ((t : ℂ) * sphericalBesselJ 0 (ρ * t))) + b * cos (ρ * t)
  refine ⟨?_, ?_, ?_⟩
  · have hac := hode_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hcont_int :
        ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * y t) (Icc 0 L) := by
      rw [← uIcc_of_le hL.le]; exact hac.continuousOn
    exact continuousOn_const.add hcont_int
  · intro x hx
    rw [cauchySol_zero_point]
    have hqy_int_x : IntervalIntegrable (fun s ↦ (q s : ℂ) * y s) volume 0 x :=
      hqy_int.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))
    have hy_int_x : IntervalIntegrable y volume 0 x :=
      (hy_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    have hy'_eq : ∀ t ∈ Icc 0 x,
        y' t = baseDeriv t + ∫ s in (0 : ℝ)..t, cos (ρ * (t - s)) * ((q s : ℂ) * y s) := by
      intro t ht
      have htL : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hx.2⟩
      have hqy_int_t : IntervalIntegrable (fun s ↦ (q s : ℂ) * y s) volume 0 t :=
        hqy_int.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le htL.1 htL.2))
      have hy_int_t : IntervalIntegrable y volume 0 t :=
        (hy_cont.mono (uIcc_subset_Icc h0L htL)).intervalIntegrable
      have hfub := fubini_triangle hj0_cont ht.1 hqy_int_t
      have hbase_int : (∫ u in (0 : ℝ)..t, ρ ^ 2 * cauchyBase ρ a b u) = b - baseDeriv t := by
        have hderiv : ∀ u ∈ uIcc 0 t,
            HasDerivAt (fun v : ℝ ↦ -baseDeriv v) (ρ ^ 2 * cauchyBase ρ a b u) u := by
          intro u _
          have hd1 := (hasDerivAt_mul_sphericalBesselJ_zero ρ u).const_mul (-ρ ^ 2) |>.const_mul a
          have hd2 := (hasDerivAt_cos_mul_real ρ u).const_mul b
          convert (hd1.add hd2).neg using 1
          simp only [cauchyBase_def]; ring
        have hint_b : IntervalIntegrable (fun u : ℝ ↦ ρ ^ 2 * cauchyBase ρ a b u) volume 0 t :=
          (((hcos_cont.const_mul a).add
            ((hj0_cont.const_mul b).congr fun u ↦ by ring)).const_mul (ρ ^ 2)).intervalIntegrable
            _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_b]
        simp [baseDeriv]; ring
      have hsplit_ode : (∫ s in (0 : ℝ)..t, ((q s : ℂ) - ρ ^ 2) * y s) =
          (∫ s in (0 : ℝ)..t, (q s : ℂ) * y s) - ρ ^ 2 * ∫ s in (0 : ℝ)..t, y s := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hqy_int_t (hy_int_t.const_mul (ρ ^ 2))]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      dsimp [y', cauchySolDeriv]
      rw [hsplit_ode]
      have hy_int_split : ρ ^ 2 * ∫ u in (0 : ℝ)..t, y u =
          (∫ u in (0 : ℝ)..t, ρ ^ 2 * cauchyBase ρ a b u) +
            ((∫ s in (0 : ℝ)..t, (q s : ℂ) * y s) -
              ∫ s in (0 : ℝ)..t, cos (ρ * (t - s)) * ((q s : ℂ) * y s)) := by
        have hy_congr : (∫ u in (0 : ℝ)..t, y u) =
            ∫ u in (0 : ℝ)..t, (cauchyBase ρ a b u + duhamelStep q ρ y u) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le ht.1] at hu
          exact cauchySol_eq_duhamel hL hq ρ a b ⟨hu.1, hu.2.trans htL.2⟩
        have hcb_int : IntervalIntegrable (cauchyBase ρ a b) volume 0 t :=
          ((hcos_cont.const_mul a).add
            ((hj0_cont.const_mul b).congr fun u ↦ by ring)).intervalIntegrable _ _
        have hduh_cont : ContinuousOn (duhamelStep q ρ y) (Icc 0 L) := by
          have hy_sum : ∀ z ∈ Icc 0 L, duhamelStep q ρ y z = y z - cauchyBase ρ a b z := fun z hz ↦
            (sub_eq_iff_eq_add'.mpr (cauchySol_eq_duhamel hL hq ρ a b hz)).symm
          refine (hy_cont.sub ?_).congr hy_sum
          exact ((hcos_cont.const_mul a).add
            ((hj0_cont.const_mul b).congr fun u ↦ by ring)).continuousOn
        have hduh_int : IntervalIntegrable (duhamelStep q ρ y) volume 0 t :=
          (hduh_cont.mono (uIcc_subset_Icc h0L htL)).intervalIntegrable
        have hmul_cb : (∫ u in (0 : ℝ)..t, ρ ^ 2 * cauchyBase ρ a b u) =
            ρ ^ 2 * ∫ u in (0 : ℝ)..t, cauchyBase ρ a b u :=
          intervalIntegral.integral_const_mul _ _
        have hduh_fub : ρ ^ 2 * (∫ u in (0 : ℝ)..t, duhamelStep q ρ y u) =
            (∫ s in (0 : ℝ)..t, (q s : ℂ) * y s) -
              ∫ s in (0 : ℝ)..t, cos (ρ * (t - s)) * ((q s : ℂ) * y s) := by
          have h1 : (∫ u in (0 : ℝ)..t, duhamelStep q ρ y u) =
              ∫ s in (0 : ℝ)..t, (∫ u in s..t,
                ((u - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (u - s))) * ((q s : ℂ) * y s) := by
            have hcongr0 : (∫ u in (0 : ℝ)..t, duhamelStep q ρ y u) =
                ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u,
                  ((u - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (u - s)) * ((q s : ℂ) * y s) := by
              refine intervalIntegral.integral_congr fun u _ ↦ ?_
              rw [duhamelStep_def]
              refine intervalIntegral.integral_congr fun s _ ↦ ?_
              simp only [Complex.ofReal_sub]; ring
            simp only [Complex.ofReal_sub] at hcongr0 hfub ⊢
            exact hcongr0.trans hfub
          rw [h1, ← intervalIntegral.integral_const_mul]
          have h2 : (∫ s in (0 : ℝ)..t, ρ ^ 2 *
              ((∫ u in s..t, ((u - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (u - s))) *
                ((q s : ℂ) * y s))) =
              ∫ s in (0 : ℝ)..t, (1 - cos (ρ * (t - s))) * ((q s : ℂ) * y s) := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            have hint_j0 := integral_sub_mul_j0_eq ρ s t
            rw [intervalIntegral.integral_mul_const] at hint_j0
            linear_combination -hint_j0 * ((q s : ℂ) * y s)
          rw [h2]
          have hcos_int : IntervalIntegrable
              (fun s ↦ cos (ρ * (t - s)) * ((q s : ℂ) * y s)) volume 0 t := by
            have hc_s : Continuous (fun s : ℝ ↦ cos (ρ * (t - s))) :=
              Complex.continuous_cos.comp
                (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))
            exact (hqy_int_t.continuousOn_mul hc_s.continuousOn).congr_ae
              (Filter.Eventually.of_forall fun s ↦ by ring)
          rw [← intervalIntegral.integral_sub hqy_int_t hcos_int]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [hy_congr, intervalIntegral.integral_add hcb_int hduh_int, mul_add, hmul_cb, hduh_fub]
      dsimp only [baseDeriv] at hbase_int ⊢
      linear_combination -hbase_int - hy_int_split
    have hbd_cont : Continuous baseDeriv :=
      ((hj0_cont.const_mul (-ρ ^ 2)).const_mul a).add (hcos_cont.const_mul b)
    have hcongr_y' : (∫ t in (0 : ℝ)..x, y' t) =
        (∫ t in (0 : ℝ)..x, baseDeriv t) +
          ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, cos (ρ * (t - s)) * ((q s : ℂ) * y s) := by
      have hbd_int : IntervalIntegrable baseDeriv volume 0 x := hbd_cont.intervalIntegrable _ _
      have hfub_int : IntervalIntegrable
          (fun t ↦ ∫ s in (0 : ℝ)..t, cos (ρ * (t - s)) * ((q s : ℂ) * y s)) volume 0 x := by
        have hy'_int : IntervalIntegrable y' volume 0 x := by
          have hac := hode_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
          have hcont_y' : ContinuousOn y' (Icc 0 L) := by
            refine continuousOn_const.add ?_
            rw [← uIcc_of_le hL.le]; exact hac.continuousOn
          exact (hcont_y'.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
        have hdiff : IntervalIntegrable (fun t ↦ y' t - baseDeriv t) volume 0 x :=
          hy'_int.sub hbd_int
        refine hdiff.congr fun t ht ↦ ?_
        rw [uIoc_of_le hx.1] at ht
        rw [hy'_eq t ⟨ht.1.le, ht.2⟩]; ring
      rw [← intervalIntegral.integral_add hbd_int hfub_int]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      exact hy'_eq t ht
    have hbase_total : (∫ t in (0 : ℝ)..x, baseDeriv t) = cauchyBase ρ a b x - a := by
      have hderiv : ∀ t ∈ uIcc 0 x, HasDerivAt (cauchyBase ρ a b) (baseDeriv t) t := by
        intro t _
        have hd1 := (hasDerivAt_cos_mul_real ρ t).const_mul a
        have hd2 := (hasDerivAt_mul_sphericalBesselJ_zero ρ t).const_mul b
        convert hd1.add hd2 using 1
        ext y; simp [cauchyBase_def, mul_assoc]
      have hbd_int : IntervalIntegrable baseDeriv volume 0 x := hbd_cont.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hbd_int]
      simp [cauchyBase_def]
    have hfub_cos := fubini_triangle hcos_cont hx.1 hqy_int_x
    simp only [Complex.ofReal_sub] at hfub_cos
    rw [hcongr_y', hbase_total, hfub_cos]
    have hduh_x : (∫ s in (0 : ℝ)..x, (∫ t in s..x, cos (ρ * (t - s))) * ((q s : ℂ) * y s)) =
        duhamelStep q ρ y x := by
      rw [duhamelStep_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [integral_cos_sub_eq ρ s x]; ring
    rw [hduh_x, cauchySol_eq_duhamel hL hq ρ a b hx]
    simp only [y]; ring
  · intro x _
    simp [cauchySolDeriv_def]

/-- `cauchySol q ρ a b` is a Carathéodory solution of $-y'' + q y = \rho^2 y$ on $[0, L]$. -/
theorem isCaratheodorySol_cauchySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    IsCaratheodorySol q L ρ (cauchySol q ρ a b) :=
  ⟨cauchySolDeriv q ρ a b, isCaratheodorySol_with_cauchySolDeriv hL hq ρ a b⟩

private lemma gronwall_zero_right {q : ℝ → ℝ} {L x₀ : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) (hx₀ : x₀ ∈ Icc 0 L)
    {w w' : ℝ → ℂ} (hw_cont : ContinuousOn w (Icc 0 L)) (hw'_cont : ContinuousOn w' (Icc 0 L))
    (hw0 : w x₀ = 0) (hw'0 : w' x₀ = 0)
    (hw_int : ∀ x ∈ Icc x₀ L, w x = w x₀ + ∫ t in x₀..x, w' t)
    (hw'_int : ∀ x ∈ Icc x₀ L, w' x = w' x₀ + ∫ t in x₀..x, ((q t : ℂ) - ρ ^ 2) * w t) :
    ∀ x ∈ Icc x₀ L, w x = 0 ∧ w' x = 0 := by
  let M : ℝ → ℝ := fun x ↦ ‖w x‖ + ‖w' x‖
  let k : ℝ → ℝ := fun s ↦ 1 + ‖(q s : ℂ) - ρ ^ 2‖
  have hM_cont : ContinuousOn M (Icc 0 L) := hw_cont.norm.add hw'_cont.norm
  obtain ⟨C_M, hC_M⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  let C : ℝ := max C_M 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hM_le_C : ∀ s ∈ Icc 0 L, M s ≤ C := fun s hs ↦
    (le_abs_self (M s)).trans ((hC_M s hs).trans (le_max_left _ _))
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hk_int : IntervalIntegrable k volume x₀ L := by
    have hq_sub : IntervalIntegrable (fun s ↦ (q s : ℂ) - ρ ^ 2) volume x₀ L :=
      (intervalIntegrable_q_complex hq hx₀ hLL).sub (intervalIntegrable_const)
    exact intervalIntegrable_const.add hq_sub.norm
  have hk_nn : ∀ s : ℝ, 0 ≤ k s := fun s ↦ by dsimp [k]; positivity
  have hstep : ∀ x ∈ Icc x₀ L, M x ≤ ∫ s in x₀..x, k s * M s := by
    intro x hx
    have hxL : x ∈ Icc 0 L := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hw_le : ‖w x‖ ≤ ∫ s in x₀..x, ‖w' s‖ := by
      have h1 := hw_int x hx
      rw [hw0, zero_add] at h1
      rw [h1]
      exact intervalIntegral.norm_integral_le_integral_norm hx.1
    have hw'_le : ‖w' x‖ ≤ ∫ s in x₀..x, ‖(q s : ℂ) - ρ ^ 2‖ * ‖w s‖ := by
      have h1 := hw'_int x hx
      rw [hw'0, zero_add] at h1
      rw [h1]
      refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans_eq ?_
      exact intervalIntegral.integral_congr fun s _ ↦ norm_mul _ _
    have hint1 : IntervalIntegrable (fun s ↦ ‖w' s‖) volume x₀ x :=
      (hw'_cont.norm.mono (uIcc_subset_Icc hx₀ hxL)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ ‖(q s : ℂ) - ρ ^ 2‖ * ‖w s‖) volume x₀ x := by
      have hq_sub : IntervalIntegrable (fun s ↦ ‖(q s : ℂ) - ρ ^ 2‖) volume x₀ x :=
        ((intervalIntegrable_q_complex hq hx₀ hxL).sub intervalIntegrable_const).norm
      exact hq_sub.mul_continuousOn (hw_cont.norm.mono (uIcc_subset_Icc hx₀ hxL))
    calc M x = ‖w x‖ + ‖w' x‖ := rfl
      _ ≤ (∫ s in x₀..x, ‖w' s‖) + ∫ s in x₀..x, ‖(q s : ℂ) - ρ ^ 2‖ * ‖w s‖ :=
          add_le_add hw_le hw'_le
      _ = ∫ s in x₀..x, (‖w' s‖ + ‖(q s : ℂ) - ρ ^ 2‖ * ‖w s‖) :=
          (intervalIntegral.integral_add hint1 hint2).symm
      _ ≤ ∫ s in x₀..x, k s * M s := by
          refine intervalIntegral.integral_mono_on hx.1 (hint1.add hint2) ?_ fun s hs ↦ ?_
          · exact (hk_int.mono_set
              (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))).mul_continuousOn
              (hM_cont.mono (uIcc_subset_Icc hx₀ hxL))
          · dsimp only [k, M]
            have h1 : 0 ≤ ‖w' s‖ := norm_nonneg _
            have h2 : 0 ≤ ‖(q s : ℂ) - ρ ^ 2‖ := norm_nonneg _
            have h3 : 0 ≤ ‖w s‖ := norm_nonneg _
            nlinarith
  have hiter : ∀ (n : ℕ), ∀ x ∈ Icc x₀ L,
      M x ≤ C * (∫ u in x₀..x, k u) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hM_le_C x ⟨hx₀.1.trans hx.1, hx.2⟩
    | succ n ih =>
      intro x hx
      have hxL : x ∈ Icc 0 L := ⟨hx₀.1.trans hx.1, hx.2⟩
      have hkx_int : IntervalIntegrable k volume x₀ x :=
        hk_int.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))
      have hK_cont : ContinuousOn (fun s ↦ ∫ u in x₀..s, k u) (Icc x₀ L) := by
        rw [← uIcc_of_le hx₀.2]
        exact (hk_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      have hshift_prim : (∫ s in x₀..x, k s * (∫ u in x₀..s, k u) ^ n) =
          (∫ u in x₀..x, k u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        have h0 : 0 ≤ L - x₀ := sub_nonneg.mpr hx₀.2
        have hx' : x - x₀ ∈ Icc 0 (L - x₀) := ⟨sub_nonneg.mpr hx.1, sub_le_sub_right hx.2 x₀⟩
        have hk_shift : IntervalIntegrable (fun t ↦ k (t + x₀)) volume 0 (L - x₀) := by
          simpa using hk_int.comp_add_right x₀
        have hprim := integral_mul_pow_primitive hk_shift hx' n
        have hsub_int : ∀ z ∈ Icc x₀ L,
            (∫ u in (0 : ℝ)..(z - x₀), k (u + x₀)) = ∫ u in x₀..z, k u := by
          intro z _
          simp
        rw [hsub_int x hx] at hprim
        have hleft_shift :
            (∫ t in (0 : ℝ)..(x - x₀), k (t + x₀) * (∫ u in (0 : ℝ)..t, k (u + x₀)) ^ n) =
            ∫ s in x₀..x, k s * (∫ u in x₀..s, k u) ^ n := by
          have h1 := intervalIntegral.integral_comp_add_right
            (fun s ↦ k s * (∫ u in x₀..s, k u) ^ n) (a := 0) (b := x - x₀) x₀
          simp only [zero_add, sub_add_cancel] at h1
          rw [← h1]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (sub_nonneg.mpr hx.1)] at ht
          have ht_mem : t + x₀ ∈ Icc x₀ L := ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
          have h2 := hsub_int (t + x₀) ht_mem
          simp only [add_sub_cancel_right] at h2
          rw [h2]
        rw [hleft_shift] at hprim
        exact hprim
      refine (hstep x hx).trans ?_
      have hrhs_int : IntervalIntegrable
          (fun s ↦ C * (∫ u in x₀..s, k u) ^ n / (n.factorial : ℝ) * k s) volume x₀ x :=
        ((hkx_int.continuousOn_mul
          ((hK_cont.mono (uIcc_subset_Icc ⟨le_rfl, hx₀.2⟩ hx)).pow n)).const_mul
          (C / (n.factorial : ℝ))).congr_ae (Filter.Eventually.of_forall fun s ↦ by
            dsimp only [Pi.pow_apply]; ring)
      calc ∫ s in x₀..x, k s * M s
          ≤ ∫ s in x₀..x, C * (∫ u in x₀..s, k u) ^ n / (n.factorial : ℝ) * k s := by
            refine intervalIntegral.integral_mono_on hx.1
              (hkx_int.mul_continuousOn (hM_cont.mono (uIcc_subset_Icc hx₀ hxL))) hrhs_int
              fun s hs ↦ ?_
            exact (mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans hx.2⟩) (hk_nn s)).trans_eq
              (by ring)
        _ = (C / (n.factorial : ℝ)) * ∫ s in x₀..x, k s * (∫ u in x₀..s, k u) ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun s _ ↦ by ring
        _ = (C / (n.factorial : ℝ)) * ((∫ u in x₀..x, k u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
            rw [hshift_prim]
        _ = C * (∫ u in x₀..x, k u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; field_simp
  intro x hx
  let R : ℝ := ∫ u in x₀..x, k u
  have hsum : Summable (fun n : ℕ ↦ C * (R ^ n / (n.factorial : ℝ))) :=
    ((hasSum_real_pow_div_factorial R).mul_left C).summable
  have htend : Tendsto (fun n : ℕ ↦ C * (R ^ n / (n.factorial : ℝ))) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hM_nonpos : M x ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall fun n ↦ by
      simpa [mul_div_assoc] using hiter n x hx)
  have hw_norm0 : ‖w x‖ = 0 := by
    have : 0 ≤ ‖w x‖ := norm_nonneg _
    have : 0 ≤ ‖w' x‖ := norm_nonneg _
    dsimp [M] at hM_nonpos; linarith
  have hw'_norm0 : ‖w' x‖ = 0 := by
    have : 0 ≤ ‖w x‖ := norm_nonneg _
    have : 0 ≤ ‖w' x‖ := norm_nonneg _
    dsimp [M] at hM_nonpos; linarith
  exact ⟨norm_eq_zero.mp hw_norm0, norm_eq_zero.mp hw'_norm0⟩

/-- Uniqueness of Carathéodory Cauchy solutions on $[0, L]$. -/
theorem eq_cauchySol_of_isCaratheodorySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {y y' : ℝ → ℂ}
    (hy'_cont : ContinuousOn y' (Icc 0 L))
    (hy_int : ∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hy'_int : ∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * y t) :
    ∀ x ∈ Icc 0 L, y x = cauchySol q ρ (y 0) (y' 0) x := by
  rcases isCaratheodorySol_with_cauchySolDeriv hL hq ρ (y 0) (y' 0) with
    ⟨hc'_cont, hc_int, hc'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hy_cont : ContinuousOn y (Icc 0 L) := by
    have h1 : IntervalIntegrable y' volume 0 L :=
      (hy'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hy_int x hx
    rw [← uIcc_of_le hL.le]
    exact (h1.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hc_cont : ContinuousOn (cauchySol q ρ (y 0) (y' 0)) (Icc 0 L) :=
    continuousOn_cauchySol hL hq ρ (y 0) (y' 0)
  let w : ℝ → ℂ := fun x ↦ y x - cauchySol q ρ (y 0) (y' 0) x
  let w' : ℝ → ℂ := fun x ↦ y' x - cauchySolDeriv q ρ (y 0) (y' 0) x
  have hw0 : w 0 = 0 := by simp [w]
  have hw'0 : w' 0 = 0 := by simp [w']
  have hw_eq : ∀ x ∈ Icc 0 L, w x = w 0 + ∫ t in (0 : ℝ)..x, w' t := by
    intro x hx
    have h1 : IntervalIntegrable y' volume 0 x :=
      (hy'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    have h2 : IntervalIntegrable (cauchySolDeriv q ρ (y 0) (y' 0)) volume 0 x :=
      (hc'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    dsimp [w, w']
    rw [hy_int x hx, hc_int x hx, intervalIntegral.integral_sub h1 h2]
    ring
  have hw'_eq : ∀ x ∈ Icc 0 L, w' x = w' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * w t := by
    intro x hx
    have h1 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * y t) volume 0 x :=
      ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
        (hy_cont.mono (uIcc_subset_Icc h0L hx))
    have h2 : IntervalIntegrable
        (fun t ↦ ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ (y 0) (y' 0) t) volume 0 x :=
      ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
        (hc_cont.mono (uIcc_subset_Icc h0L hx))
    dsimp [w, w']
    rw [hy'_int x hx, hc'_int x hx]
    have hsub := intervalIntegral.integral_sub h1 h2
    have hcongr : (∫ t in (0 : ℝ)..x,
        (((q t : ℂ) - ρ ^ 2) * y t - ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ (y 0) (y' 0) t)) =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * (y t - cauchySol q ρ (y 0) (y' 0) t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    linear_combination -hsub + hcongr
  intro x hx
  have hzero := (gronwall_zero_right hL hq ρ h0L (hy_cont.sub hc_cont) (hy'_cont.sub hc'_cont)
    hw0 hw'0 hw_eq hw'_eq x hx).1
  exact sub_eq_zero.mp hzero

theorem isCaratheodorySol_phiSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsCaratheodorySol q L ρ (phiSol q ρ) :=
  isCaratheodorySol_cauchySol hL hq ρ 1 0

theorem isCaratheodorySol_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsCaratheodorySol q L ρ (sinSol q ρ) :=
  isCaratheodorySol_cauchySol hL hq ρ 0 1

theorem isCaratheodorySol_expSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsCaratheodorySol q L ρ (expSol q ρ) := by
  rcases isCaratheodorySol_phiSol hL hq ρ with ⟨p', hp'_cont, hp_int, hp'_int⟩
  rcases isCaratheodorySol_sinSol hL hq ρ with ⟨s', hs'_cont, hs_int, hs'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hp_cont : ContinuousOn (phiSol q ρ) (Icc 0 L) := continuousOn_cauchySol hL hq ρ 1 0
  have hs_cont : ContinuousOn (sinSol q ρ) (Icc 0 L) := continuousOn_cauchySol hL hq ρ 0 1
  refine ⟨fun x ↦ p' x + I * ρ * s' x, hp'_cont.add (hs'_cont.const_mul _), ?_, ?_⟩
  · intro x hx
    have h1 : IntervalIntegrable p' volume 0 x :=
      (hp'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    have h2 : IntervalIntegrable s' volume 0 x :=
      (hs'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    dsimp [expSol]
    rw [hp_int x hx, hs_int x hx, intervalIntegral.integral_add h1 (h2.const_mul _),
      intervalIntegral.integral_const_mul]
    ring
  · intro x hx
    have h1 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * phiSol q ρ t) volume 0 x :=
      ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
        (hp_cont.mono (uIcc_subset_Icc h0L hx))
    have h2 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * sinSol q ρ t) volume 0 x :=
      ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
        (hs_cont.mono (uIcc_subset_Icc h0L hx))
    dsimp only
    rw [hp'_int x hx, hs'_int x hx, mul_add,
      add_add_add_comm (p' 0)
        (∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * phiSol q ρ t) (I * ρ * s' 0),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h1 (h2.const_mul _)]
    have hcongr : (∫ t in (0 : ℝ)..x,
        (((q t : ℂ) - ρ ^ 2) * phiSol q ρ t + I * ρ * (((q t : ℂ) - ρ ^ 2) * sinSol q ρ t))) =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * expSol q ρ t :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [expSol]; ring
    rw [hcongr]

/-- Constancy of the Wronskian $u(x) v'(x) - u'(x) v(x)$ of two Carathéodory solutions
on $[0, L]$. -/
theorem wronskian_isCaratheodorySol_const {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {u u' v v' : ℝ → ℂ}
    (hu'_cont : ContinuousOn u' (Icc 0 L))
    (hu_int : ∀ x ∈ Icc 0 L, u x = u 0 + ∫ t in (0 : ℝ)..x, u' t)
    (hu'_int : ∀ x ∈ Icc 0 L, u' x = u' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * u t)
    (hv'_cont : ContinuousOn v' (Icc 0 L))
    (hv_int : ∀ x ∈ Icc 0 L, v x = v 0 + ∫ t in (0 : ℝ)..x, v' t)
    (hv'_int : ∀ x ∈ Icc 0 L, v' x = v' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * v t)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    u x * v' x - u' x * v x = u 0 * v' 0 - u' 0 * v 0 := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hu_cont : ContinuousOn u (Icc 0 L) := by
    have h1 : IntervalIntegrable u' volume 0 L :=
      (hu'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hu_int x hx
    rw [← uIcc_of_le hL.le]
    exact (h1.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hv_cont : ContinuousOn v (Icc 0 L) := by
    have h1 : IntervalIntegrable v' volume 0 L :=
      (hv'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hv_int x hx
    rw [← uIcc_of_le hL.le]
    exact (h1.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hu'_x : IntervalIntegrable u' volume 0 x :=
    (hu'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
  have hv'_x : IntervalIntegrable v' volume 0 x :=
    (hv'_cont.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
  have hqu_x : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * u t) volume 0 x :=
    ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
      (hu_cont.mono (uIcc_subset_Icc h0L hx))
  have hqv_x : IntervalIntegrable (fun t ↦ ((q t : ℂ) - ρ ^ 2) * v t) volume 0 x :=
    ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
      (hv_cont.mono (uIcc_subset_Icc h0L hx))
  let U₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, u' s
  let U'₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, ((q s : ℂ) - ρ ^ 2) * u s
  let V₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, v' s
  let V'₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, ((q s : ℂ) - ρ ^ 2) * v s
  have hU_ac : AbsolutelyContinuousOnInterval U₀ 0 x :=
    hu'_x.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hU'_ac : AbsolutelyContinuousOnInterval U'₀ 0 x :=
    hqu_x.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hV_ac : AbsolutelyContinuousOnInterval V₀ 0 x :=
    hv'_x.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hV'_ac : AbsolutelyContinuousOnInterval V'₀ 0 x :=
    hqv_x.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hU_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt U₀ (u' t) t :=
    hu'_x.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hU'_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt U'₀ (((q t : ℂ) - ρ ^ 2) * u t) t :=
    hqu_x.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hV_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt V₀ (v' t) t :=
    hv'_x.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hV'_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt V'₀ (((q t : ℂ) - ρ ^ 2) * v t) t :=
    hqv_x.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hibp1 := hU_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hV'_ac hU_ae hV'_ae
  have hibp2 := hU'_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hV_ac hU'_ae hV_ae
  have hU0 : U₀ 0 = 0 := by simp [U₀]
  have hUx : U₀ x = u x - u 0 := (sub_eq_iff_eq_add'.mpr (hu_int x hx)).symm
  have hU'0 : U'₀ 0 = 0 := by simp [U'₀]
  have hU'x : U'₀ x = u' x - u' 0 := (sub_eq_iff_eq_add'.mpr (hu'_int x hx)).symm
  have hV0 : V₀ 0 = 0 := by simp [V₀]
  have hVx : V₀ x = v x - v 0 := (sub_eq_iff_eq_add'.mpr (hv_int x hx)).symm
  have hV'0 : V'₀ 0 = 0 := by simp [V'₀]
  have hV'x : V'₀ x = v' x - v' 0 := (sub_eq_iff_eq_add'.mpr (hv'_int x hx)).symm
  rw [hUx, hU0, hV'x, hV'0] at hibp1
  rw [hU'x, hU'0, hVx, hV0] at hibp2
  have hlin1 : (∫ t in (0 : ℝ)..x, U₀ t * (((q t : ℂ) - ρ ^ 2) * v t)) -
      ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * u t * V₀ t =
      -u 0 * (v' x - v' 0) + v 0 * (u' x - u' 0) := by
    have hdiff_int := intervalIntegral.integral_sub
      ((hqv_x.continuousOn_mul hU_ac.continuousOn).congr_ae
        (Filter.Eventually.of_forall fun t ↦ mul_comm _ _))
      (hqu_x.mul_continuousOn hV_ac.continuousOn)
    have hcongr1 : (∫ t in (0 : ℝ)..x, U₀ t * (((q t : ℂ) - ρ ^ 2) * v t)) =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * v t * U₀ t :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    have hcongr : (∫ t in (0 : ℝ)..x,
        (((q t : ℂ) - ρ ^ 2) * v t * U₀ t - ((q t : ℂ) - ρ ^ 2) * u t * V₀ t)) =
        ∫ t in (0 : ℝ)..x,
          (-u 0 * (((q t : ℂ) - ρ ^ 2) * v t) + v 0 * (((q t : ℂ) - ρ ^ 2) * u t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      have htL : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hx.2⟩
      have hUt : U₀ t = u t - u 0 := (sub_eq_iff_eq_add'.mpr (hu_int t htL)).symm
      have hVt : V₀ t = v t - v 0 := (sub_eq_iff_eq_add'.mpr (hv_int t htL)).symm
      rw [hUt, hVt]; ring
    rw [hcongr1, ← hdiff_int, hcongr,
      intervalIntegral.integral_add (hqv_x.const_mul _) (hqu_x.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change -u 0 * V'₀ x + v 0 * U'₀ x = -u 0 * (v' x - v' 0) + v 0 * (u' x - u' 0)
    rw [hV'x, hU'x]
  have hlin2 : (∫ t in (0 : ℝ)..x, u' t * V'₀ t) - ∫ t in (0 : ℝ)..x, U'₀ t * v' t =
      -v' 0 * (u x - u 0) + u' 0 * (v x - v 0) := by
    have hdiff_int := intervalIntegral.integral_sub
      (hu'_x.mul_continuousOn hV'_ac.continuousOn)
      ((hv'_x.continuousOn_mul hU'_ac.continuousOn).congr_ae
        (Filter.Eventually.of_forall fun t ↦ mul_comm _ _))
    have hcongr2 : (∫ t in (0 : ℝ)..x, U'₀ t * v' t) =
        ∫ t in (0 : ℝ)..x, v' t * U'₀ t :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    have hcongr : (∫ t in (0 : ℝ)..x, (u' t * V'₀ t - v' t * U'₀ t)) =
        ∫ t in (0 : ℝ)..x, (-v' 0 * u' t + u' 0 * v' t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      have htL : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hx.2⟩
      have hU't : U'₀ t = u' t - u' 0 := (sub_eq_iff_eq_add'.mpr (hu'_int t htL)).symm
      have hV't : V'₀ t = v' t - v' 0 := (sub_eq_iff_eq_add'.mpr (hv'_int t htL)).symm
      rw [hU't, hV't]; ring
    rw [hcongr2, ← hdiff_int, hcongr,
      intervalIntegral.integral_add (hu'_x.const_mul _) (hv'_x.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change -v' 0 * U₀ x + u' 0 * V₀ x = -v' 0 * (u x - u 0) + u' 0 * (v x - v 0)
    rw [hUx, hVx]
  linear_combination -hibp1 + hibp2 + hlin1 + hlin2

/-- Unit Wronskian $\varphi(\rho, x) S'(\rho, x) - \varphi'(\rho, x) S(\rho, x) = 1$. -/
theorem phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    phiSol q ρ x * sinDeriv q ρ x - phiDeriv q ρ x * sinSol q ρ x = 1 := by
  rcases isCaratheodorySol_with_cauchySolDeriv hL hq ρ 1 0 with ⟨hp'_cont, hp_int, hp'_int⟩
  rcases isCaratheodorySol_with_cauchySolDeriv hL hq ρ 0 1 with ⟨hs'_cont, hs_int, hs'_int⟩
  have hw := wronskian_isCaratheodorySol_const hL hq ρ hp'_cont hp_int hp'_int
    hs'_cont hs_int hs'_int hx
  simpa [phiSol_def, sinSol_def, phiDeriv_def, sinDeriv_def] using hw

/-- Spectral parity `cauchySol q (-ρ) a b x = cauchySol q ρ a b x` on $[0, L]$. -/
theorem cauchySol_neg_rho {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    cauchySol q (-ρ) a b x = cauchySol q ρ a b x := by
  rcases isCaratheodorySol_with_cauchySolDeriv hL hq (-ρ) a b with ⟨hy'_cont, hy_int, hy'_int⟩
  have hy'_int' : ∀ z ∈ Icc 0 L, cauchySolDeriv q (-ρ) a b z =
      cauchySolDeriv q (-ρ) a b 0 + ∫ t in (0 : ℝ)..z, ((q t : ℂ) - ρ ^ 2) *
        cauchySol q (-ρ) a b t := by
    intro z hz
    simpa [neg_sq] using hy'_int z hz
  rw [eq_cauchySol_of_isCaratheodorySol hL hq ρ hy'_cont hy_int hy'_int' x hx,
    cauchySol_zero_point, cauchySolDeriv_zero_point]

theorem phiSol_neg_rho {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    phiSol q (-ρ) x = phiSol q ρ x := cauchySol_neg_rho hL hq ρ 1 0 hx

theorem sinSol_neg_rho {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    sinSol q (-ρ) x = sinSol q ρ x := cauchySol_neg_rho hL hq ρ 0 1 hx

/-- Reality of `cauchySol q ρ a b x` when $\rho^2 \in \mathbb{R}$ and $a, b \in \mathbb{R}$. -/
theorem cauchySol_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ a b : ℂ}
    (hρ : (ρ ^ 2).im = 0) (ha : a.im = 0) (hb : b.im = 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (cauchySol q ρ a b x).im = 0 := by
  rcases isCaratheodorySol_with_cauchySolDeriv hL hq ρ a b with ⟨hy'_cont, hy_int, hy'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  let yc : ℝ → ℂ := fun t ↦ star (cauchySol q ρ a b t)
  let yc' : ℝ → ℂ := fun t ↦ star (cauchySolDeriv q ρ a b t)
  have hconj_ρ2 : star (ρ ^ 2) = ρ ^ 2 := Complex.conj_eq_iff_im.mpr hρ
  have hyc'_cont : ContinuousOn yc' (Icc 0 L) := continuous_star.comp_continuousOn hy'_cont
  have hyc_int : ∀ z ∈ Icc 0 L, yc z = yc 0 + ∫ t in (0 : ℝ)..z, yc' t := by
    intro z hz
    have h1 : IntervalIntegrable (cauchySolDeriv q ρ a b) volume 0 z :=
      (hy'_cont.mono (uIcc_subset_Icc h0L hz)).intervalIntegrable
    have hcomm : (∫ t in (0 : ℝ)..z, starRingEnd ℂ (cauchySolDeriv q ρ a b t)) =
        starRingEnd ℂ (∫ t in (0 : ℝ)..z, cauchySolDeriv q ρ a b t) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm h1
    dsimp [yc, yc']; rw [hy_int z hz, map_add, hcomm]
  have hyc'_int : ∀ z ∈ Icc 0 L, yc' z = yc' 0 + ∫ t in (0 : ℝ)..z, ((q t : ℂ) - ρ ^ 2) * yc t := by
    intro z hz
    have hy_cont : ContinuousOn (cauchySol q ρ a b) (Icc 0 L) := continuousOn_cauchySol hL hq ρ a b
    have h1 : IntervalIntegrable
        (fun t ↦ ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) volume 0 z :=
      ((intervalIntegrable_q_complex hq h0L hz).sub intervalIntegrable_const).mul_continuousOn
        (hy_cont.mono (uIcc_subset_Icc h0L hz))
    have hcomm : (∫ t in (0 : ℝ)..z, starRingEnd ℂ (((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t)) =
        starRingEnd ℂ (∫ t in (0 : ℝ)..z, ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm h1
    dsimp [yc, yc']; rw [hy'_int z hz, map_add, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change star (((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) = _
    simp [hconj_ρ2]
  have huniq := eq_cauchySol_of_isCaratheodorySol hL hq ρ hyc'_cont hyc_int hyc'_int x hx
  have hyc0 : yc 0 = a := by
    dsimp [yc]; rw [cauchySol_zero_point]; exact Complex.conj_eq_iff_im.mpr ha
  have hyc'0 : yc' 0 = b := by
    dsimp [yc']; rw [cauchySolDeriv_zero_point]; exact Complex.conj_eq_iff_im.mpr hb
  rw [hyc0, hyc'0] at huniq
  exact Complex.conj_eq_iff_im.mp huniq

theorem phiSol_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : (ρ ^ 2).im = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) : (phiSol q ρ x).im = 0 :=
  cauchySol_im_eq_zero_of_sq_im_eq_zero hL hq hρ (by simp) (by simp) hx

theorem sinSol_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : (ρ ^ 2).im = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) : (sinSol q ρ x).im = 0 :=
  cauchySol_im_eq_zero_of_sq_im_eq_zero hL hq hρ (by simp) (by simp) hx

end SturmLiouville
