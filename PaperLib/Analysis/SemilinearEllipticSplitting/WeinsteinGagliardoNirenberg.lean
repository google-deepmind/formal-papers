module

public import PaperLib.Analysis.PDE.NehariMinimization

import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevVirial
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.L1Convergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Weinstein's Sharp Mass-Critical Gagliardo--Nirenberg Inequality in Every Dimension

Proves Weinstein's sharp mass-critical Gagliardo--Nirenberg inequality in every positive dimension
$N \ge 1$ for real $u \in H^1(\mathbb{R}^N; \mathbb{R})$ and complex $u \in H^1(\mathbb{R}^N;
\mathbb{C})$ (as pairs $(u_{\mathrm{re}}, u_{\mathrm{im}}) \in H^1(\mathbb{R}^N)^2$ or classical
$C^1$ maps $u : \mathbb{R}^N \to \mathbb{C}$ with $u, \nabla u \in L^2$), directly from the (under
standard Lean axioms) Nehari ground state $Q$ (`PaperLib.Analysis.PDE.exists_nehari_minimizer`) and
whole-space
Pohozaev identity (`TauCeti.pohozaev_wholeSpace_identity_proof`):
$$
  \int_{\mathbb{R}^N} |u(x)|^{2 + 4/N} \, dx
  \le \frac{N + 2}{N}
      \left(\frac{\|u\|_{L^2(\mathbb{R}^N)}}{\|Q\|_{L^2(\mathbb{R}^N)}}\right)^{4/N}
      \|\nabla u\|_{L^2(\mathbb{R}^N)}^2,
$$
with exact equality attained at $u = Q$.

## Main declarations

* `TauCeti.isEnergySubcritical_massCritical`: $p = 2 + 4 / N$ is energy-subcritical for $N \ge 1$.
* `TauCeti.weinsteinGroundState`: canonical nonzero a.e.-nonnegative mass-critical ground state
  $Q \in H^1(\mathbb{R}^N)$ solving $-\Delta Q + Q = |Q|^{4/N} Q$, with positivity, $L^{2 + 4/N}$
  membership, and Pohozaev--Nehari identities (`weinsteinGroundState_norm_gradient_sq`,
  `weinsteinGroundState_integral_rpow`, `weinsteinGroundState_autonomousAction`,
  `weinsteinGroundState_autonomousEnergy`).
* `TauCeti.weinstein_gagliardoNirenberg_real`,
  `TauCeti.weinstein_gagliardoNirenberg_real_eq_groundState`: sharp Weinstein
  Gagliardo--Nirenberg inequality and integrability for real $u \in H^1(\mathbb{R}^N)$, with
  equality at $u = Q$.
* `TauCeti.weinstein_gagliardoNirenberg_complex_pair`,
  `TauCeti.weinstein_gagliardoNirenberg_complex_contDiff`: sharp complex Weinstein
  Gagliardo--Nirenberg inequality and integrability via smooth diamagnetic regularization and Fatou.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Mass-critical exponent subcriticality and ground-state Pohozaev--Nehari identities -/

section GroundState

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- For every dimension $N \ge 1$, the mass-critical exponent $p = 2 + 4 / N$ is
energy-subcritical ($2 < p$ and $p < 2N / (N - 2)$ whenever $N \ge 3$). -/
theorem isEnergySubcritical_massCritical {N : ℕ} (hN : 1 ≤ N) :
    IsEnergySubcritical N (2 + 4 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine isEnergySubcritical_iff.mpr
    ⟨hN, by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hN_pos], fun hN3 ↦ ?_⟩
  rw [sobolevCriticalExp_def]
  refine (lt_div_iff₀ (by linarith [show (3 : ℝ) ≤ N from Nat.cast_le.mpr hN3])).mpr ?_
  have hmul : (2 + 4 / (N : ℝ)) * ((N : ℝ) - 2) = 2 * (N : ℝ) - 8 / (N : ℝ) := by
    field_simp [hN_pos.ne']; ring
  linarith [div_pos (by norm_num : (0 : ℝ) < 8) hN_pos]

/-- Canonical nonzero a.e.-nonnegative mass-critical ground state $Q \in H^1(\mathbb{R}^N)$ solving
$-\Delta Q + Q = |Q|^{4/N} Q$ and minimizing $E_{1,\infty}$ over $\mathcal{N}_{1,\infty}$, for
every dimension $N \ge 1$. -/
def weinsteinGroundState (N : ℕ) (hN : 1 ≤ N) : H₀¹(⊤Ω[N]) :=
  (PaperLib.Analysis.PDE.exists_nehari_minimizer (isEnergySubcritical_massCritical hN)
    zero_lt_one).choose

/-- Definitional equality for `TauCeti.weinsteinGroundState`. -/
theorem weinsteinGroundState_def (N : ℕ) (hN : 1 ≤ N) :
    weinsteinGroundState N hN =
      (PaperLib.Analysis.PDE.exists_nehari_minimizer (isEnergySubcritical_massCritical hN)
        zero_lt_one).choose := by rfl

private lemma weinsteinGroundState_spec {N : ℕ} (hN : 1 ≤ N) :
    weinsteinGroundState N hN ≠ 0 ∧
    (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N])) x) ∧
    IsMassNehariMember ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 0 (weinsteinGroundState N hN) ∧
    IsAutonomousLimitSol (2 + 4 / (N : ℝ)) 1 (weinsteinGroundState N hN) ∧
    ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 0 v →
      autonomousAction ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 (weinsteinGroundState N hN) ≤
        autonomousAction ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 v :=
  (PaperLib.Analysis.PDE.exists_nehari_minimizer (isEnergySubcritical_massCritical hN)
    zero_lt_one).choose_spec

/-- The mass-critical ground state `weinsteinGroundState N hN` is nonzero. -/
theorem weinsteinGroundState_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    weinsteinGroundState N hN ≠ 0 := (weinsteinGroundState_spec hN).1

/-- The mass-critical ground state `weinsteinGroundState N hN` is a.e. nonnegative. -/
theorem weinsteinGroundState_ae_nonneg {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N])) x :=
  (weinsteinGroundState_spec hN).2.1

/-- The mass-critical ground state belongs to the $\lambda = 1$ Nehari manifold. -/
theorem weinsteinGroundState_isMassNehariMember {N : ℕ} (hN : 1 ≤ N) :
    IsMassNehariMember ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 0 (weinsteinGroundState N hN) :=
  (weinsteinGroundState_spec hN).2.2.1

/-- The mass-critical ground state solves $-\Delta Q + Q = |Q|^{4/N} Q$ weakly on $\mathbb{R}^N$. -/
theorem weinsteinGroundState_isAutonomousLimitSol {N : ℕ} (hN : 1 ≤ N) :
    IsAutonomousLimitSol (2 + 4 / (N : ℝ)) 1 (weinsteinGroundState N hN) :=
  (weinsteinGroundState_spec hN).2.2.2.1

/-- The mass-critical ground state minimizes $E_{1,\infty}$ over $\mathcal{N}_{1,\infty}$. -/
theorem weinsteinGroundState_minimizes_action {N : ℕ} (hN : 1 ≤ N) {v : H₀¹(⊤Ω[N])}
    (hv : IsMassNehariMember ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 0 v) :
    autonomousAction ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 (weinsteinGroundState N hN) ≤
      autonomousAction ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 v :=
  (weinsteinGroundState_spec hN).2.2.2.2 v hv

/-- The $L^2(\mathbb{R}^N)$ norm of `weinsteinGroundState N hN` is strictly positive. -/
theorem weinsteinGroundState_norm_value_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ :=
  norm_pos_iff.mpr fun h0 ↦ weinsteinGroundState_ne_zero hN <|
    W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, map_zero])

private lemma massCritical_memLp_and_integrable {N : ℕ} (hN : 1 ≤ N) (u : H₀¹(⊤Ω[N])) :
    MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal (2 + 4 / (N : ℝ))) volume ∧
      Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) volume := by
  have hsub := isEnergySubcritical_massCritical hN
  have h := (kwong_memLp_of_le_sobolevCritical hN (isEnergySubcritical_iff.mp hsub).2.1.le
    (fun h3 ↦ ((isEnergySubcritical_iff.mp hsub).2.2 h3).le)).choose_spec.2 u
  exact ⟨h.1, h.2.1⟩

/-- The mass-critical ground state belongs to $L^{2 + 4/N}(\mathbb{R}^N)$. -/
theorem weinsteinGroundState_memLp {N : ℕ} (hN : 1 ≤ N) :
    MemLp (W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N])))
      (ENNReal.ofReal (2 + 4 / (N : ℝ))) volume :=
  (massCritical_memLp_and_integrable hN (weinsteinGroundState N hN)).1

/-- Exact Pohozaev--Nehari gradient identity
$\|\nabla Q\|_{L^2(\mathbb{R}^N)}^2 = \frac{N}{2} \|Q\|_{L^2(\mathbb{R}^N)}^2$. -/
theorem weinsteinGroundState_norm_gradient_sq {N : ℕ} (hN : 1 ≤ N) :
    ‖W1p.gradient (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ ^ 2 =
      ((N : ℝ) / 2) * ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  have hneh := (isMassNehariMember_iff.mp (weinsteinGroundState_isMassNehariMember hN)).2.2.2
  simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at hneh
  have hpoh := pohozaev_wholeSpace_identity_proof (isEnergySubcritical_massCritical hN)
    (weinsteinGroundState_isAutonomousLimitSol hN)
  simp only [mul_one] at hpoh
  rw [show (N : ℝ) / (2 + 4 / (N : ℝ)) = (N : ℝ) ^ 2 / (2 * ((N : ℝ) + 2)) by
      field_simp [hN_pos.ne', hN2_pos.ne']; ring, ← hneh] at hpoh
  field_simp [hN2_pos.ne'] at hpoh; nlinarith

/-- Exact Pohozaev--Nehari potential-integral identity
$\int_{\mathbb{R}^N} |Q|^{2 + 4/N} \, dx = \frac{N + 2}{2} \|Q\|_{L^2(\mathbb{R}^N)}^2$. -/
theorem weinsteinGroundState_integral_rpow {N : ℕ} (hN : 1 ≤ N) :
    (∫ x : ℝ^[N], |W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) =
      (((N : ℝ) + 2) / 2) * ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hneh := (isMassNehariMember_iff.mp (weinsteinGroundState_isMassNehariMember hN)).2.2.2
  simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at hneh
  rw [← hneh, weinsteinGroundState_norm_gradient_sq hN]; ring

/-- Exact ground-state action $E_{1,\infty}(Q) = \frac{1}{2} \|Q\|_{L^2(\mathbb{R}^N)}^2$. -/
theorem weinsteinGroundState_autonomousAction {N : ℕ} (hN : 1 ≤ N) :
    autonomousAction ⊤Ω[N] (2 + 4 / (N : ℝ)) 1 (weinsteinGroundState N hN) =
      (1 / 2 : ℝ) * ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  rw [autonomousAction_def, autonomousEnergy_def]; simp only [Opens.coe_top, setIntegral_univ]
  rw [weinsteinGroundState_norm_gradient_sq hN, weinsteinGroundState_integral_rpow hN]
  field_simp [hN_pos.ne', hN2_pos.ne']; ring

/-- The mass-critical ground state has zero focusing autonomous energy $E_\infty(Q) = 0$. -/
theorem weinsteinGroundState_autonomousEnergy {N : ℕ} (hN : 1 ≤ N) :
    autonomousEnergy ⊤Ω[N] (2 + 4 / (N : ℝ)) (weinsteinGroundState N hN) = 0 := by
  have hact := weinsteinGroundState_autonomousAction hN
  rw [autonomousAction_def] at hact; linarith

end GroundState

/-! ### Real-valued Weinstein sharp Gagliardo--Nirenberg inequality -/

section RealWeinstein

private lemma w1p0_norm_value_smul_sq {N : ℕ} {c : ℝ} (hc : 0 < c) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
      c ^ 2 * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  rw [Submodule.coe_smul, map_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]

private lemma w1p0_norm_gradient_smul_sq {N : ℕ} {c : ℝ} (hc : 0 < c) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
      c ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  rw [Submodule.coe_smul, map_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]

private lemma w1p0_integral_abs_rpow_smul {N : ℕ} {c : ℝ} (hc : 0 < c) (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =
      c ^ p * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  have h1 := W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2) c (u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  have hae : (fun x : ℝ^[N] ↦ |W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume]
      fun x ↦ c ^ p * |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
    h1.mono fun x hx ↦ by
      change |W1p.value (c • (u : H¹(⊤Ω[N]))) x| ^ p = _
      rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
        Real.mul_rpow hc.le (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul]

private lemma eq_zero_of_gradient_eq_zero_top {N : ℕ} (hN : 1 ≤ N) {u : H₀¹(⊤Ω[N])}
    (hg : W1p.gradient (u : H¹(⊤Ω[N])) = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (Omega := ⊤Ω[N]) (by simp [isPreconnected_univ]) hg
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  have hc0 : c = 0 := by
    by_contra hne
    have hmem := ((Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))).mono_measure (by simp)).ae_eq hc
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hinf := measure_univ_of_isAddLeftInvariant (volume : Measure ℝ^[N])
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_const c (by norm_num) (by intro h0; simp [h0] at hinf), hinf,
      ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (eNorm_ne_zero.mpr hne)] at hlt
    exact lt_irrefl ∞ hlt
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have hc_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume.restrict ⊤Ω[N]] 0 := by
    simp only [Opens.coe_top, Measure.restrict_univ]; exact hc.mono fun _ hx ↦ hx.trans hc0
  rw [Submodule.coe_zero, map_zero]
  exact hc_ae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).symm

private lemma fiberDilate_integral_abs_rpow {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) =
      β ^ 2 * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [W1p0.fiberDilateUniv_def, w1p0_integral_abs_rpow_smul (Real.rpow_pos_of_pos hβ _) _ _,
    W1p0.integral_abs_rpow_dilateUniv β hβ _ u, ← mul_assoc, ← Real.rpow_mul hβ.le,
    ← Real.rpow_add hβ, show (N : ℝ) / 2 * (2 + 4 / (N : ℝ)) + -(N : ℝ) = (2 : ℝ) by
      field_simp [hN_pos.ne']; ring, Real.rpow_two]

private lemma isMassNehariMember_top_zero_of_eq {N : ℕ} {p : ℝ} {w : H₀¹(⊤Ω[N])} (hw_ne : w ≠ 0)
    (hw_int : Integrable (fun x : ℝ^[N] ↦ |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) volume)
    (heq : ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 + ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 =
      ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) :
    IsMassNehariMember ⊤Ω[N] p 1 0 w :=
  isMassNehariMember_iff.mpr ⟨hw_ne, by simp,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using hw_int,
    by simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
         setIntegral_univ]; exact heq⟩

private lemma autonomousAction_top_one_eq_of_parts {N : ℕ} {p gSq vSq I target : ℝ}
    {w : H₀¹(⊤Ω[N])}
    (hg : ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 = gSq) (hv : ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 = vSq)
    (hI : (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) = I)
    (halg : ((1 / 2 : ℝ) * gSq - (1 / p) * I) + (1 / 2 : ℝ) * vSq = target) :
    autonomousAction ⊤Ω[N] p 1 w = target := by
  rw [autonomousAction_def, autonomousEnergy_def]; simp only [Opens.coe_top, setIntegral_univ]
  exact (congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (congrArg ((1 / 2 : ℝ) * ·) hg) (congrArg ((1 / p) * ·) hI))
    (congrArg ((1 / 2 : ℝ) * ·) hv)).trans halg

private lemma nehari_smul_identities {N : ℕ} (hN : 1 ≤ N) {α M G I : ℝ} (hα : 0 < α)
    (hG : G = ((N : ℝ) / 2) * M) (hI : α ^ (4 / (N : ℝ)) * I = (((N : ℝ) + 2) / 2) * M) :
    α ^ (2 + 4 / (N : ℝ)) * I = (((N : ℝ) + 2) / 2) * (α ^ 2 * M) ∧
    α ^ 2 * G + α ^ 2 * M = (((N : ℝ) + 2) / 2) * (α ^ 2 * M) ∧
    ((1 / 2 : ℝ) * (α ^ 2 * G) - (1 / (2 + 4 / (N : ℝ))) * ((((N : ℝ) + 2) / 2) * (α ^ 2 * M))) +
        (1 / 2 : ℝ) * (α ^ 2 * M) = (1 / 2 : ℝ) * (α ^ 2 * M) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  refine ⟨by rw [Real.rpow_add hα, Real.rpow_two, mul_assoc, hI]; ring, by rw [hG]; ring, ?_⟩
  rw [hG]; field_simp [hN_pos.ne', hN2_pos.ne']; ring

private lemma smul_nehari_action_bound {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {v₁ : H₀¹(⊤Ω[N])} (hv₁_ne : v₁ ≠ 0)
    (hv₁_grad : ‖W1p.gradient (v₁ : H¹(⊤Ω[N]))‖ ^ 2 =
      ((N : ℝ) / 2) * ‖W1p.value (v₁ : H¹(⊤Ω[N]))‖ ^ 2)
    (hα_eq : α ^ (4 / (N : ℝ)) *
        (∫ x : ℝ^[N], |W1p.value (v₁ : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) =
      (((N : ℝ) + 2) / 2) * ‖W1p.value (v₁ : H¹(⊤Ω[N]))‖ ^ 2) :
    ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ ^ 2 ≤
      α ^ 2 * ‖W1p.value (v₁ : H¹(⊤Ω[N]))‖ ^ 2 := by
  obtain ⟨halg_int, halg_neh, halg_act⟩ := nehari_smul_identities hN hα hv₁_grad hα_eq
  have hv_val := w1p0_norm_value_smul_sq hα v₁
  have hv_grad := w1p0_norm_gradient_smul_sq hα v₁
  have hv_int := (w1p0_integral_abs_rpow_smul hα (2 + 4 / (N : ℝ)) v₁).trans halg_int
  have hv_neh := isMassNehariMember_top_zero_of_eq (smul_ne_zero hα.ne' hv₁_ne)
    (massCritical_memLp_and_integrable hN (α • v₁)).2
    ((congrArg₂ (· + ·) hv_grad hv_val).trans (halg_neh.trans hv_int.symm))
  have hv_act := autonomousAction_top_one_eq_of_parts hv_grad hv_val hv_int halg_act
  exact le_of_mul_le_mul_left
    ((weinsteinGroundState_autonomousAction hN).symm.trans_le
      ((weinsteinGroundState_minimizes_action hN hv_neh).trans_eq hv_act))
    (by norm_num : (0 : ℝ) < 1 / 2)

private lemma weinstein_fiber_identities {N : ℕ} (hN : 1 ≤ N)
    {uN gN Iu : ℝ} (hu : 0 < uN) (hg : 0 < gN) (hI : 0 < Iu) :
    let β : ℝ := √((N : ℝ) / 2) * uN / gN
    let c : ℝ := (((N : ℝ) + 2) / (N : ℝ)) * gN ^ 2 / Iu
    0 < β ∧ (β * gN) ^ 2 = ((N : ℝ) / 2) * uN ^ 2 ∧ 0 < c ^ ((N : ℝ) / 4) ∧
    (c ^ ((N : ℝ) / 4)) ^ (4 / (N : ℝ)) = c ∧
    (c ^ ((N : ℝ) / 4)) ^ (4 / (N : ℝ)) * (β ^ 2 * Iu) = (((N : ℝ) + 2) / 2) * uN ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let β : ℝ := √((N : ℝ) / 2) * uN / gN
  let c : ℝ := (((N : ℝ) + 2) / (N : ℝ)) * gN ^ 2 / Iu
  have hβg : (β * gN) ^ 2 = ((N : ℝ) / 2) * uN ^ 2 := by
    dsimp only [β]; rw [div_mul_cancel₀ _ hg.ne', mul_pow, Real.sq_sqrt (by positivity)]
  have hc_pos : 0 < c := div_pos (mul_pos (by positivity) (sq_pos_of_pos hg)) hI
  have hα_rpow : (c ^ ((N : ℝ) / 4)) ^ (4 / (N : ℝ)) = c := by
    rw [← Real.rpow_mul hc_pos.le,
      show (N : ℝ) / 4 * (4 / (N : ℝ)) = 1 by field_simp [hN_pos.ne'], Real.rpow_one]
  refine ⟨div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hu) hg, hβg,
    Real.rpow_pos_of_pos hc_pos _, hα_rpow, ?_⟩
  rw [hα_rpow]; dsimp only [c, β]
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hN_pos.ne', hg.ne', hI.ne']

private lemma sq_rpow_two_div {N : ℕ} {x : ℝ} (hx : 0 < x) :
    (x ^ 2) ^ (2 / (N : ℝ)) = x ^ (4 / (N : ℝ)) := by
  rw [← Real.rpow_two x, ← Real.rpow_mul hx.le]; congr 1; ring

private lemma weinstein_real_algebra_fiber {N : ℕ} (hN : 1 ≤ N)
    {qN uN gN Iu α : ℝ} (hq : 0 < qN) (hu : 0 < uN) (hI : 0 < Iu) (hα : 0 < α)
    (hα_rpow : α ^ (4 / (N : ℝ)) = (((N : ℝ) + 2) / (N : ℝ)) * gN ^ 2 / Iu)
    (hle : qN ^ 2 ≤ α ^ 2 * uN ^ 2) :
    Iu ≤ (((N : ℝ) + 2) / (N : ℝ)) * (uN / qN) ^ (4 / (N : ℝ)) * gN ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrpow := Real.rpow_le_rpow (sq_nonneg qN) hle (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))
  rw [sq_rpow_two_div hq, Real.mul_rpow (sq_nonneg α) (sq_nonneg uN), sq_rpow_two_div hα,
    sq_rpow_two_div hu, hα_rpow, div_mul_eq_mul_div, le_div_iff₀ hI] at hrpow
  have hq_rpow : 0 < qN ^ (4 / (N : ℝ)) := Real.rpow_pos_of_pos hq _
  rw [Real.div_rpow hu.le hq.le]
  exact ((le_div_iff₀ hq_rpow).mpr (by linarith :
    Iu * qN ^ (4 / (N : ℝ)) ≤ ((N : ℝ) + 2) / (N : ℝ) * gN ^ 2 * uN ^ (4 / (N : ℝ)))).trans_eq
    (by field_simp [hq_rpow.ne'])

/-- **Weinstein's sharp mass-critical Gagliardo--Nirenberg inequality** for real-valued Sobolev
functions $u \in H^1(\mathbb{R}^N)$ in every dimension $N \ge 1$:
$u \in L^{2 + 4/N}(\mathbb{R}^N)$ and
$$
  \int_{\mathbb{R}^N} |u(x)|^{2 + 4/N} \, dx
  \le \frac{N + 2}{N}
      \left(\frac{\|u\|_{L^2(\mathbb{R}^N)}}{\|Q\|_{L^2(\mathbb{R}^N)}}\right)^{4/N}
      \|\nabla u\|_{L^2(\mathbb{R}^N)}^2,
$$
where $Q = \mathrm{weinsteinGroundState}\ N\ hN$. -/
theorem weinstein_gagliardoNirenberg_real {N : ℕ} (hN : 1 ≤ N) (u : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) volume ∧
    (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) ≤
      (((N : ℝ) + 2) / (N : ℝ)) *
        (‖W1p.value (u : H¹(⊤Ω[N]))‖ /
          ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖) ^ (4 / (N : ℝ)) *
        ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < 2 + 4 / (N : ℝ) := by positivity
  refine ⟨(massCritical_memLp_and_integrable hN u).2, ?_⟩
  have hQ_pos := weinsteinGroundState_norm_value_pos hN
  have hIu_nn : 0 ≤ ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ)) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  by_cases hIu0 : (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) = 0
  · exact hIu0.trans_le (mul_nonneg (mul_nonneg (div_nonneg (by linarith) hN_pos.le)
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hQ_pos.le) _)) (sq_nonneg _))
  have hIu_pos := lt_of_le_of_ne hIu_nn (Ne.symm hIu0)
  have hu_ne : u ≠ 0 := by
    intro h0; apply hIu0; rw [h0, Submodule.coe_zero, map_zero]
    have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hz
    have hae0 : (fun x : ℝ^[N] ↦
        |(0 : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) x| ^ (2 + 4 / (N : ℝ))) =ᵐ[volume]
        (0 : ℝ^[N] → ℝ) :=
      hz.mono fun x hx ↦ by
        change |(0 : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) x| ^ (2 + 4 / (N : ℝ)) = 0
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne']
    rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
  have hu_val_pos : 0 < ‖W1p.value (u : H¹(⊤Ω[N]))‖ := norm_pos_iff.mpr fun h0 ↦
    hu_ne (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, map_zero]))
  have hu_grad_pos : 0 < ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ := norm_pos_iff.mpr fun h0 ↦
    hu_ne (eq_zero_of_gradient_eq_zero_top hN h0)
  obtain ⟨hβ_pos, hβg, hα_pos, hα_rpow, hα_prod⟩ :=
    weinstein_fiber_identities hN hu_val_pos hu_grad_pos hIu_pos
  have hv₁_val := W1p0.norm_value_fiberDilateUniv _ hβ_pos u
  have hv₁_ne : W1p0.fiberDilateUniv _ hβ_pos u ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ‖W1p.value (W1p0.fiberDilateUniv _ hβ_pos u : H¹(⊤Ω[N]))‖ :=
      hv₁_val.symm ▸ hu_val_pos
    rw [h0, Submodule.coe_zero, map_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hv₁_grad_sq := (congrArg (· ^ 2) (W1p0.norm_gradient_fiberDilateUniv _ hβ_pos u)).trans
    (hβg.trans (congrArg (((N : ℝ) / 2) * · ^ 2) hv₁_val.symm))
  have hα_eq := (congrArg (_ * ·) (fiberDilate_integral_abs_rpow hN hβ_pos u)).trans
    (hα_prod.trans (congrArg ((((N : ℝ) + 2) / 2) * · ^ 2) hv₁_val.symm))
  exact weinstein_real_algebra_fiber hN hQ_pos hu_val_pos hIu_pos hα_pos hα_rpow
    ((smul_nehari_action_bound hN hα_pos hv₁_ne hv₁_grad_sq hα_eq).trans_eq
      (congrArg (_ * · ^ 2) hv₁_val))

/-- Exact equality attainment in `weinstein_gagliardoNirenberg_real` at $u = Q$. -/
theorem weinstein_gagliardoNirenberg_real_eq_groundState {N : ℕ} (hN : 1 ≤ N) :
    (∫ x : ℝ^[N], |W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N])) x| ^ (2 + 4 / (N : ℝ))) =
      (((N : ℝ) + 2) / (N : ℝ)) *
        (‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ /
          ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖) ^ (4 / (N : ℝ)) *
        ‖W1p.gradient (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [weinsteinGroundState_integral_rpow hN, weinsteinGroundState_norm_gradient_sq hN,
    div_self (weinsteinGroundState_norm_value_pos hN).ne', Real.one_rpow, mul_one]
  field_simp [hN_pos.ne']

end RealWeinstein

/-! ### Complex diamagnetic regularization and complex Weinstein Gagliardo--Nirenberg inequality -/

section ComplexWeinstein

private def regNorm (ε : ℝ) (a b : ℝ) : ℝ := √(a ^ 2 + b ^ 2 + ε ^ 2) - ε

private def regCoeffA (ε : ℝ) (p : ℝ × ℝ) : ℝ := p.1 / √(p.1 ^ 2 + p.2 ^ 2 + ε ^ 2)

private def regCoeffB (ε : ℝ) (p : ℝ × ℝ) : ℝ := regCoeffA ε p.swap

private lemma regNorm_nonneg {ε : ℝ} (hε : 0 < ε) (a b : ℝ) : 0 ≤ regNorm ε a b := by
  dsimp only [regNorm]
  linarith [(Real.sqrt_sq hε.le).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b] : ε ^ 2 ≤ a ^ 2 + b ^ 2 + ε ^ 2))]

private lemma regNorm_le_sqrt {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    regNorm ε a b ≤ √(a ^ 2 + b ^ 2) := by
  dsimp only [regNorm]
  linarith [(sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ √(a ^ 2 + b ^ 2) + ε)).mp
    (by rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)] :
      (√(a ^ 2 + b ^ 2 + ε ^ 2)) ^ 2 ≤ (√(a ^ 2 + b ^ 2) + ε) ^ 2)]

private lemma sqrt_sub_le_regNorm {ε : ℝ} (a b : ℝ) : √(a ^ 2 + b ^ 2) - ε ≤ regNorm ε a b := by
  dsimp only [regNorm]
  linarith [Real.sqrt_le_sqrt (by linarith [sq_nonneg ε] : a ^ 2 + b ^ 2 ≤ a ^ 2 + b ^ 2 + ε ^ 2)]

private lemma continuous_regNorm (ε : ℝ) : Continuous (fun p : ℝ × ℝ ↦ regNorm ε p.1 p.2) :=
  (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const).sqrt.sub
    continuous_const

private lemma continuous_regCoeffA {ε : ℝ} (hε : 0 < ε) : Continuous (regCoeffA ε) :=
  continuous_fst.div
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const).sqrt)
    (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma continuous_regCoeffB {ε : ℝ} (hε : 0 < ε) : Continuous (regCoeffB ε) :=
  (continuous_regCoeffA hε).comp continuous_swap

private lemma nnnorm_regCoeffA_le_one {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖regCoeffA ε p‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]; dsimp only [regCoeffA]
  have hr : 0 < √(p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hr, div_le_one hr, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2, sq_nonneg ε])

private lemma nnnorm_regCoeffB_le_one {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖regCoeffB ε p‖₊ ≤ 1 := nnnorm_regCoeffA_le_one hε p.swap

private lemma regNorm_lipschitz {ε : ℝ} (hε : 0 < ε) (a₁ b₁ a₂ b₂ : ℝ) :
    |regNorm ε a₁ b₁ - regNorm ε a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  dsimp only [regNorm]; rw [sub_sub_sub_cancel_right]
  have hsum_pos : 0 < √(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) + √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2) :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hdiff : √(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) - √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2) =
      ((a₁ - a₂) * (a₁ + a₂) + (b₁ - b₂) * (b₁ + b₂)) /
        (√(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) + √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2)) := by
    field_simp [hsum_pos.ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + b₁ ^ 2 + ε ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ a₂ ^ 2 + b₂ ^ 2 + ε ^ 2)]
  rw [hdiff, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  have ha : ∀ x y : ℝ, |x| ≤ √(x ^ 2 + y ^ 2 + ε ^ 2) := fun x y ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y, sq_nonneg ε])
  have hb : ∀ x y : ℝ, |y| ≤ √(x ^ 2 + y ^ 2 + ε ^ 2) := fun x y ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg ε])
  calc |(a₁ - a₂) * (a₁ + a₂) + (b₁ - b₂) * (b₁ + b₂)|
      ≤ |a₁ - a₂| * |a₁ + a₂| + |b₁ - b₂| * |b₁ + b₂| := by
          simpa only [abs_mul] using abs_add_le ((a₁ - a₂) * (a₁ + a₂)) ((b₁ - b₂) * (b₁ + b₂))
    _ ≤ |a₁ - a₂| * (√(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) + √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2)) +
        |b₁ - b₂| * (√(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) + √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2)) := by
          gcongr
          · exact (abs_add_le a₁ a₂).trans (add_le_add (ha a₁ b₁) (ha a₂ b₂))
          · exact (abs_add_le b₁ b₂).trans (add_le_add (hb a₁ b₁) (hb a₂ b₂))
    _ = (|a₁ - a₂| + |b₁ - b₂|) * (√(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) + √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2)) := by
          ring

private lemma diamagnetic_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (a b : ℝ) (ga gb : E) :
    ‖regCoeffA ε (a, b) • ga + regCoeffB ε (a, b) • gb‖ ^ 2 ≤ ‖ga‖ ^ 2 + ‖gb‖ ^ 2 := by
  dsimp only [regCoeffB, regCoeffA, Prod.swap]
  rw [show b ^ 2 + a ^ 2 + ε ^ 2 = a ^ 2 + b ^ 2 + ε ^ 2 by ring]
  set r : ℝ := √(a ^ 2 + b ^ 2 + ε ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [show (a / r) • ga + (b / r) • gb = r⁻¹ • (a • ga + b • gb) by
      rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow,
    inv_mul_le_iff₀ (sq_pos_of_pos hr_pos), hr_sq, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  have h2ab : 2 * (a * (b * ⟪ga, gb⟫_ℝ)) ≤ b ^ 2 * ‖ga‖ ^ 2 + a ^ 2 * ‖gb‖ ^ 2 := by
    have hprod : 2 * (a * (b * ⟪ga, gb⟫_ℝ)) ≤ 2 * |a * b| * (‖ga‖ * ‖gb‖) :=
      (le_abs_self _).trans (by
        rw [← mul_assoc a b, ← mul_assoc 2, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ga gb) (by positivity))
    exact hprod.trans (by
      rw [abs_mul]; nlinarith [sq_nonneg (|b| * ‖ga‖ - |a| * ‖gb‖), sq_abs a, sq_abs b])
  nlinarith [sq_nonneg ε, sq_nonneg ‖ga‖, sq_nonneg ‖gb‖]

private lemma memLp_regNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε : ℝ} (hε : 0 < ε) {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    MemLp (fun x ↦ regNorm ε (a x) (b x)) 2 μ := by
  refine MemLp.of_le (ha.norm.add hb.norm)
    ((continuous_regNorm ε).comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (regNorm_nonneg hε _ _), Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact (regNorm_le_sqrt hε (a x) (b x)).trans ((sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    (by rw [Real.sq_sqrt (by positivity), add_sq, sq_abs, sq_abs]
        nlinarith [abs_nonneg (a x), abs_nonneg (b x)]))

private lemma memLp_regGrad {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) {a b : α → ℝ}
    {ga gb : α → E} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hga : MemLp ga 2 μ) (hgb : MemLp gb 2 μ) :
    MemLp (fun x ↦ regCoeffA ε (a x, b x) • ga x + regCoeffB ε (a x, b x) • gb x) 2 μ := by
  have hab := ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable
  refine MemLp.of_le (hga.norm.add hgb.norm)
    ((((continuous_regCoeffA hε).comp_aestronglyMeasurable hab).smul hga.aestronglyMeasurable).add
      (((continuous_regCoeffB hε).comp_aestronglyMeasurable hab).smul hgb.aestronglyMeasurable))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    ((diamagnetic_norm_sq_le hε (a x) (b x) (ga x) (gb x)).trans
      (by rw [add_sq]; nlinarith [norm_nonneg (ga x), norm_nonneg (gb x)]))

private lemma hasFDerivAt_regNorm_testFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε)
    (φ ψ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    HasFDerivAt (fun y : E ↦ regNorm ε (φ y) (ψ y))
      (innerSL ℝ (regCoeffA ε (φ x, ψ x) • ∇ (φ : E → ℝ) x +
        regCoeffB ε (φ x, ψ x) • ∇ (ψ : E → ℝ) x)) x := by
  have hd : ∀ χ : 𝓓((⊤ : Opens E), ℝ), HasFDerivAt (χ : E → ℝ) (innerSL ℝ (∇ (χ : E → ℝ) x)) x :=
    fun χ ↦ (((χ.contDiff.differentiable (by simp)) x).hasFDerivAt).congr_fderiv <| by
      ext y; simp [inner_gradient_left (𝕜 := ℝ) (f := (χ : E → ℝ)) (x := x) (y := y)]
  have hsum : HasFDerivAt (fun y : E ↦ φ y ^ 2 + ψ y ^ 2 + ε ^ 2)
      ((2 * φ x) • innerSL ℝ (∇ (φ : E → ℝ) x) + (2 * ψ x) • innerSL ℝ (∇ (ψ : E → ℝ) x)) x := by
    simpa [Nat.cast_ofNat, pow_one] using
      (((hasDerivAt_pow 2 (φ x)).comp_hasFDerivAt x (hd φ)).add
        ((hasDerivAt_pow 2 (ψ x)).comp_hasFDerivAt x (hd ψ))).add_const (ε ^ 2)
  refine (((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt x hsum).sub_const ε).congr_fderiv
    ?_
  ext y; have hswap : ψ x ^ 2 + φ x ^ 2 + ε ^ 2 = φ x ^ 2 + ψ x ^ 2 + ε ^ 2 := by ring
  simp only [regCoeffB, regCoeffA, Prod.swap, hswap, smul_apply, add_apply, innerSL_apply_apply,
    map_add, map_smul, smul_eq_mul]; ring

private lemma tendsto_lintegral_regNorm_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) {a b : ℕ → Lp ℝ 2 μ} {a₀ b₀ : Lp ℝ 2 μ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun i ↦ ∫⁻ x, ‖regNorm ε (a i x) (b i x) - regNorm ε (a₀ x) (b₀ x)‖ₑ ∂μ)
      atTop (𝓝 0) := by
  refine tendsto_lintegral_zero_of_le_add (μ := μ)
    (g := fun i x ↦ ‖a i x - a₀ x‖ₑ) (h := fun i x ↦ ‖b i x - b₀ x‖ₑ)
    (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun i ↦
      ((Lp.aestronglyMeasurable (a i)).sub (Lp.aestronglyMeasurable a₀)).eNorm)
    (tendsto_lintegral_enorm_sub_of_tendsto_Lp ha) (tendsto_lintegral_enorm_sub_of_tendsto_Lp hb)
  simpa only [Pi.add_apply, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] using
    ENNReal.ofReal_le_ofReal (regNorm_lipschitz hε (a i x) (b i x) (a₀ x) (b₀ x))

private lemma tendsto_lintegral_regGrad_sub {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {mu : Measure E} {V : Opens E}
    [IsFiniteMeasure (mu.restrict (V : Set E))] {ε : ℝ} (hε : 0 < ε)
    {a b : ℕ → Lp ℝ 2 (mu.restrict (V : Set E))} {a₀ b₀ : Lp ℝ 2 (mu.restrict (V : Set E))}
    {ga gb : ℕ → Lp E 2 (mu.restrict (V : Set E))} {ga₀ gb₀ : Lp E 2 (mu.restrict (V : Set E))}
    (hab_ae : ∀ᵐ x ∂mu.restrict (V : Set E),
      Tendsto (fun i ↦ (a i x, b i x)) atTop (𝓝 (a₀ x, b₀ x)))
    (hga : Tendsto ga atTop (𝓝 ga₀)) (hgb : Tendsto gb atTop (𝓝 gb₀)) :
    Tendsto (fun i ↦ ∫⁻ x in (V : Set E),
      ‖innerSL ℝ (regCoeffA ε (a i x, b i x) • ga i x + regCoeffB ε (a i x, b i x) • gb i x) -
        innerSL ℝ (regCoeffA ε (a₀ x, b₀ x) • ga₀ x + regCoeffB ε (a₀ x, b₀ x) • gb₀ x)‖ₑ ∂mu)
      atTop (𝓝 0) := by
  have hterm : ∀ (c : ℝ × ℝ → ℝ) (hc_cont : Continuous c) (hc_bd : ∀ p, ‖c p‖₊ ≤ 1)
      (g : ℕ → Lp E 2 (mu.restrict (V : Set E))) (g₀ : Lp E 2 (mu.restrict (V : Set E)))
      (hg : Tendsto g atTop (𝓝 g₀)),
      Tendsto (fun i ↦ ∫⁻ x in (V : Set E),
        ‖c (a i x, b i x) • g i x - c (a₀ x, b₀ x) • g₀ x‖ₑ ∂mu) atTop (𝓝 0) :=
    fun c hc_cont hc_bd g g₀ hg ↦ tendsto_lintegral_enorm_smul_sub (M := 1)
      (fun i ↦ hc_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (a i)).prodMk (Lp.aestronglyMeasurable (b i))))
      (Lp.aestronglyMeasurable g₀) (fun _ ↦ Eventually.of_forall fun _ ↦ hc_bd _)
      (hab_ae.mono fun _ hx ↦ (hc_cont.tendsto _).comp hx)
      ((Lp.memLp g₀).integrable Fact.out).2.ne (tendsto_lintegral_enorm_sub_of_tendsto_Lp hg)
  have hsum := tendsto_setLIntegral_enorm_add_sub
    (a := fun i x ↦ regCoeffA ε (a i x, b i x) • ga i x)
    (b := fun i x ↦ regCoeffB ε (a i x, b i x) • gb i x)
    (a₀ := fun x ↦ regCoeffA ε (a₀ x, b₀ x) • ga₀ x)
    (b₀ := fun x ↦ regCoeffB ε (a₀ x, b₀ x) • gb₀ x)
    (fun _ ↦ (((continuous_regCoeffA hε).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))).smul
        (Lp.aestronglyMeasurable _)).sub
      (((continuous_regCoeffA hε).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))).smul
        (Lp.aestronglyMeasurable _)))
    (hterm (regCoeffA ε) (continuous_regCoeffA hε) (nnnorm_regCoeffA_le_one hε) ga ga₀ hga)
    (hterm (regCoeffB ε) (continuous_regCoeffB hε) (nnnorm_regCoeffB_le_one hε) gb gb₀ hgb)
  refine hsum.congr fun _ ↦ lintegral_congr fun _ ↦ ?_
  rw [← map_sub, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

section AbstractBivariateChainRule

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma hasWeakFDerivOn_regNorm_testFunction {ε : ℝ} (hε : 0 < ε)
    (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    HasWeakFDerivOn mu (⊤ : Opens E) (fun y : E ↦ regNorm ε (φ y) (ψ y))
      (fun x ↦ innerSL ℝ (regCoeffA ε (φ x, ψ x) • ∇ (φ : E → ℝ) x +
        regCoeffB ε (φ x, ψ x) • ∇ (ψ : E → ℝ) x)) := by
  have heq : fderiv ℝ (fun y : E ↦ regNorm ε (φ y) (ψ y)) =
      fun x ↦ innerSL ℝ (regCoeffA ε (φ x, ψ x) • ∇ (φ : E → ℝ) x +
        regCoeffB ε (φ x, ψ x) • ∇ (ψ : E → ℝ) x) :=
    funext fun x ↦ (hasFDerivAt_regNorm_testFunction hε φ ψ x).fderiv
  rw [← heq]
  have hgrad : ∀ χ : 𝓓((⊤ : Opens E), ℝ), Continuous (∇ (χ : E → ℝ)) := fun χ ↦
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (χ.contDiff.continuous_fderiv (by simp))
  have hpair : Continuous (fun x : E ↦ (φ x, ψ x)) := φ.continuous.prodMk ψ.continuous
  have hcont : Continuous (fun x ↦ innerSL ℝ (regCoeffA ε (φ x, ψ x) • ∇ (φ : E → ℝ) x +
      regCoeffB ε (φ x, ψ x) • ∇ (ψ : E → ℝ) x)) :=
    (innerSL ℝ).continuous.comp ((((continuous_regCoeffA hε).comp hpair).smul (hgrad φ)).add
      (((continuous_regCoeffB hε).comp hpair).smul (hgrad ψ)))
  refine hasWeakFDerivOn_of_differentiableOn ?_ fun x _ ↦
    (hasFDerivAt_regNorm_testFunction hε φ ψ x).differentiableAt
  rw [heq]; exact hcont.locallyIntegrable.locallyIntegrableOn _

private lemma hasWeakFDerivOn_regNorm_restrict_testFunction {ε : ℝ} (hε : 0 < ε)
    {V : Opens E} (hV_top : V ≤ (⊤ : Opens E)) (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    let uφ := W1p.restrictL hV_top (W1p.ofTestFunctionₗ mu (⊤ : Opens E) 2 φ)
    let uψ := W1p.restrictL hV_top (W1p.ofTestFunctionₗ mu (⊤ : Opens E) 2 ψ)
    HasWeakFDerivOn mu V (fun x ↦ regNorm ε (W1p.value uφ x) (W1p.value uψ x))
      (fun x ↦ innerSL ℝ (regCoeffA ε (W1p.value uφ x, W1p.value uψ x) • W1p.gradient uφ x +
        regCoeffB ε (W1p.value uφ x, W1p.value uψ x) • W1p.gradient uψ x)) := by
  have hg : ∀ χ : 𝓓((⊤ : Opens E), ℝ),
      ⇑(W1p.gradient (W1p.restrictL hV_top (W1p.ofTestFunctionₗ mu (⊤ : Opens E) 2 χ)))
        =ᵐ[mu.restrict (V : Set E)] ∇ (χ : E → ℝ) := fun χ ↦
    (W1p.gradient_restrictL_ae hV_top _).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hV_top)
        (by rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 _))
  have hv_φ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := 2) hV_top φ
  have hv_ψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := 2) hV_top ψ
  refine (((hasWeakFDerivOn_regNorm_testFunction hε φ ψ).mono hV_top).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hv_φ, hv_ψ] with _ hx1 hx2; rw [hx1, hx2]
  · filter_upwards [hv_φ, hv_ψ, hg φ, hg ψ] with _ hx1 hx2 hg1 hg2; rw [hx1, hx2, hg1, hg2]

omit [FiniteDimensional ℝ E] in
private lemma locallyIntegrableOn_innerSL_regGrad {ε : ℝ} (hε : 0 < ε)
    {V : Opens E} [IsFiniteMeasure (mu.restrict (V : Set E))] (uReV uImV : W1p mu V 2) (v : E) :
    LocallyIntegrableOn
      (fun x ↦ innerSL ℝ (regCoeffA ε (W1p.value uReV x, W1p.value uImV x) • W1p.gradient uReV x +
        regCoeffB ε (W1p.value uReV x, W1p.value uImV x) • W1p.gradient uImV x) v) V mu := by
  refine locallyIntegrableOn_of_locallyIntegrable_restrict
    ((((memLp_regGrad hε (Lp.memLp (W1p.value uReV)) (Lp.memLp (W1p.value uImV))
        (Lp.memLp (W1p.gradient uReV)) (Lp.memLp (W1p.gradient uImV))).const_inner (𝕜 := ℝ) v
      ).integrable Fact.out).congr (Eventually.of_forall fun _ ↦ ?_)).locallyIntegrable
  rw [innerSL_apply_apply, real_inner_comm]

private lemma exists_testFunction_restrict_approx (u : W1p mu ⊤ 2)
    {V : Opens E} (hV_top : V ≤ (⊤ : Opens E)) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), ℝ),
      Tendsto (fun n ↦ W1p.value (W1p.restrictL hV_top (W1p.ofTestFunctionₗ mu ⊤ 2 (φ n))))
        atTop (𝓝 (W1p.value (W1p.restrictL hV_top u))) ∧
      Tendsto (fun n ↦ W1p.gradient (W1p.restrictL hV_top (W1p.ofTestFunctionₗ mu ⊤ 2 (φ n))))
        atTop (𝓝 (W1p.gradient (W1p.restrictL hV_top u))) := by
  obtain ⟨an, han_mem, han_lim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := mu) (p := 2) ENNReal.ofNat_ne_top u)
  choose φ hφ using han_mem
  have hlim : Tendsto (fun n ↦ W1p.restrictL hV_top (W1p.ofTestFunctionₗ mu ⊤ 2 (φ n)))
      atTop (𝓝 (W1p.restrictL hV_top u)) := by
    simpa only [hφ, Function.comp_def] using
      ((W1p.restrictL hV_top).continuous.tendsto u).comp han_lim
  exact ⟨φ,
    by simpa only [Function.comp_def] using (W1p.value.continuous.tendsto _).comp hlim,
    by simpa only [Function.comp_def] using (W1p.gradient.continuous.tendsto _).comp hlim⟩

private lemma hasWeakFDerivOn_regNorm_on_compact {ε : ℝ} (hε : 0 < ε) (u_re u_im : W1p mu ⊤ 2)
    {V : Opens E} (hVc : IsCompact (closure (V : Set E))) :
    HasWeakFDerivOn mu V (fun x ↦ regNorm ε (W1p.value u_re x) (W1p.value u_im x))
      (fun x ↦ innerSL ℝ (regCoeffA ε (W1p.value u_re x, W1p.value u_im x) • W1p.gradient u_re x +
        regCoeffB ε (W1p.value u_re x, W1p.value u_im x) • W1p.gradient u_im x)) := by
  have : IsFiniteMeasure (mu.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hV_top : V ≤ (⊤ : Opens E) := le_top
  obtain ⟨φ₀, haVal, haGrad⟩ := exists_testFunction_restrict_approx u_re hV_top
  obtain ⟨ψ₀, hbVal, hbGrad⟩ := exists_testFunction_restrict_approx u_im hV_top
  obtain ⟨ns₁, hns₁, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp haVal).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hns₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hbVal.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hns : StrictMono (ns₁ ∘ ns₂) := hns₁.comp hns₂
  have hab_ae := ((hns₁_ae.mono fun _ hx ↦ hx.comp hns₂.tendsto_atTop).and hns₂_ae).mono
    fun _ ⟨h1, h2⟩ ↦ h1.prodMk_nhds h2
  have hloc_val : LocallyIntegrableOn
      (fun x ↦ regNorm ε (W1p.value (W1p.restrictL hV_top u_re) x)
        (W1p.value (W1p.restrictL hV_top u_im) x)) V mu :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_regNorm hε (Lp.memLp _) (Lp.memLp _)).integrable Fact.out).locallyIntegrable
  refine ((hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub hloc_val
    (locallyIntegrableOn_innerSL_regGrad hε (W1p.restrictL hV_top u_re) (W1p.restrictL hV_top u_im))
    (fun i ↦
      hasWeakFDerivOn_regNorm_restrict_testFunction hε hV_top (φ₀ (ns₁ (ns₂ i))) (ψ₀ (ns₁ (ns₂ i))))
    (tendsto_lintegral_regNorm_sub hε (haVal.comp hns.tendsto_atTop) (hbVal.comp hns.tendsto_atTop))
    (tendsto_lintegral_regGrad_sub hε hab_ae
      (haGrad.comp hns.tendsto_atTop) (hbGrad.comp hns.tendsto_atTop))).congr_ae ?_
    ).congr_ae_deriv ?_
  · filter_upwards [W1p.value_restrictL_ae hV_top u_re, W1p.value_restrictL_ae hV_top u_im]
      with _ hx1 hx2; rw [hx1, hx2]
  · filter_upwards [W1p.value_restrictL_ae hV_top u_re, W1p.value_restrictL_ae hV_top u_im,
      W1p.gradient_restrictL_ae hV_top u_re, W1p.gradient_restrictL_ae hV_top u_im]
      with _ hx1 hx2 hg1 hg2; rw [hx1, hx2, hg1, hg2]

private lemma l2_norm_sq_le_sum_of_ae_le {α F G H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    (f : Lp F 2 μ) (g : Lp G 2 μ) (h : Lp H 2 μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ‖g x‖ ^ 2 + ‖h x‖ ^ 2) : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq g,
    ← Lp.integral_norm_sq_eq_norm_sq h,
    ← integral_add (Lp.memLp g).norm.integrable_sq (Lp.memLp h).norm.integrable_sq]
  exact integral_mono_ae (Lp.memLp f).norm.integrable_sq
    ((Lp.memLp g).norm.integrable_sq.add (Lp.memLp h).norm.integrable_sq) hle

private lemma exists_regNorm_w1p0_bounds_abstract {ε : ℝ} (hε : 0 < ε)
    (u_re u_im : W1p0 mu ⊤ 2) :
    ∃ w : W1p0 mu ⊤ 2,
      (W1p.value (w : W1p mu ⊤ 2) : E → ℝ) =ᵐ[mu]
        (fun x ↦ regNorm ε (W1p.value (u_re : W1p mu ⊤ 2) x) (W1p.value (u_im : W1p mu ⊤ 2) x)) ∧
      ‖W1p.value (w : W1p mu ⊤ 2)‖ ≤
        √(‖W1p.value (u_re : W1p mu ⊤ 2)‖ ^ 2 + ‖W1p.value (u_im : W1p mu ⊤ 2)‖ ^ 2) ∧
      ‖W1p.gradient (w : W1p mu ⊤ 2)‖ ^ 2 ≤
        ‖W1p.gradient (u_re : W1p mu ⊤ 2)‖ ^ 2 + ‖W1p.gradient (u_im : W1p mu ⊤ 2)‖ ^ 2 := by
  let uRe : W1p mu ⊤ 2 := (u_re : W1p mu ⊤ 2); let uIm : W1p mu ⊤ 2 := (u_im : W1p mu ⊤ 2)
  have hval_mem := memLp_regNorm hε (Lp.memLp (W1p.value uRe)) (Lp.memLp (W1p.value uIm))
  have hgrad_mem := memLp_regGrad hε (Lp.memLp (W1p.value uRe)) (Lp.memLp (W1p.value uIm))
    (Lp.memLp (W1p.gradient uRe)) (Lp.memLp (W1p.gradient uIm))
  have hweak : HasWeakFDerivOn mu ⊤ (fun x ↦ regNorm ε (W1p.value uRe x) (W1p.value uIm x))
      (fun x ↦ innerSL ℝ (regCoeffA ε (W1p.value uRe x, W1p.value uIm x) • W1p.gradient uRe x +
        regCoeffB ε (W1p.value uRe x, W1p.value uIm x) • W1p.gradient uIm x)) :=
    hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun _ hVc _ ↦
      hasWeakFDerivOn_regNorm_on_compact hε uRe uIm hVc
  let wH : W1p mu ⊤ 2 := W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _)
    ((hweak.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_mem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))
  let w : W1p0 mu ⊤ 2 := ⟨wH, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top wH⟩
  have hwv_top : (W1p.value wH : E → ℝ) =ᵐ[mu.restrict (⊤ : Opens E)]
      (fun x ↦ regNorm ε (W1p.value uRe x) (W1p.value uIm x)) := by
    rw [show W1p.value wH = hval_mem.toLp _ from W1p.value_mk _ _ _]; exact hval_mem.coeFn_toLp
  have hwg_top : (W1p.gradient wH : E → E) =ᵐ[mu.restrict (⊤ : Opens E)]
      (fun x ↦ regCoeffA ε (W1p.value uRe x, W1p.value uIm x) • W1p.gradient uRe x +
        regCoeffB ε (W1p.value uRe x, W1p.value uIm x) • W1p.gradient uIm x) := by
    rw [show W1p.gradient wH = hgrad_mem.toLp _ from W1p.gradient_mk _ _ _]
    exact hgrad_mem.coeFn_toLp
  have hval_sq : ‖W1p.value wH‖ ^ 2 ≤ ‖W1p.value uRe‖ ^ 2 + ‖W1p.value uIm‖ ^ 2 := by
    refine l2_norm_sq_le_sum_of_ae_le _ _ _ (hwv_top.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, hx]
    have h1 := regNorm_le_sqrt hε (W1p.value uRe x) (W1p.value uIm x)
    have h2 := regNorm_nonneg hε (W1p.value uRe x) (W1p.value uIm x)
    exact (by nlinarith : (regNorm ε (W1p.value uRe x) (W1p.value uIm x)) ^ 2 ≤
      (√((W1p.value uRe x) ^ 2 + (W1p.value uIm x) ^ 2)) ^ 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have hgrad_sq : ‖W1p.gradient wH‖ ^ 2 ≤ ‖W1p.gradient uRe‖ ^ 2 + ‖W1p.gradient uIm‖ ^ 2 :=
    l2_norm_sq_le_sum_of_ae_le _ _ _ (hwg_top.mono fun x hx ↦ by
      rw [hx]; exact diamagnetic_norm_sq_le hε (W1p.value uRe x) (W1p.value uIm x) _ _)
  exact ⟨w, by simpa only [w, Opens.coe_top, Measure.restrict_univ] using hwv_top,
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hval_sq), hgrad_sq⟩

end AbstractBivariateChainRule

private lemma fatou_regNorm_rpow_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hbound : ∀ ε : ℝ, 0 < ε →
      (∫⁻ x, ENNReal.ofReal ((regNorm ε (a x) (b x)) ^ p) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable (fun x ↦ (√(a x ^ 2 + b x ^ 2)) ^ p) μ ∧
      (∫ x, (√(a x ^ 2 + b x ^ 2)) ^ p ∂μ) ≤ B := by
  have hrpow_aesm : AEStronglyMeasurable (fun x ↦ (√(a x ^ 2 + b x ^ 2)) ^ p) μ :=
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.comp_aestronglyMeasurable
      (ha.prodMk hb)).aemeasurable.pow_const p).aestronglyMeasurable
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have heps_pos : ∀ n, 0 < eps n := fun _ ↦ by positivity
  have hfn_meas : ∀ n, AEMeasurable
      (fun x ↦ ENNReal.ofReal ((regNorm (eps n) (a x) (b x)) ^ p)) μ := fun n ↦
    (((continuous_regNorm (eps n)).rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
      (ha.prodMk hb)).aemeasurable.ennreal_ofReal
  have heps0 : Tendsto eps atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt_lim : ∀ x : α, Tendsto (fun n ↦ ENNReal.ofReal ((regNorm (eps n) (a x) (b x)) ^ p))
      atTop (𝓝 (ENNReal.ofReal ((√(a x ^ 2 + b x ^ 2)) ^ p))) := fun x ↦ by
    have hlow : Tendsto (fun n ↦ √(a x ^ 2 + b x ^ 2) - eps n) atTop (𝓝 (√(a x ^ 2 + b x ^ 2))) :=
      by simpa only [sub_zero] using (tendsto_const_nhds (x := √(a x ^ 2 + b x ^ 2))).sub heps0
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun _ ↦ sqrt_sub_le_regNorm (a x) (b x))
          (fun n ↦ regNorm_le_sqrt (heps_pos n) (a x) (b x))))
  have hfatou : (∫⁻ x, ENNReal.ofReal ((√(a x ^ 2 + b x ^ 2)) ^ p) ∂μ) ≤ ENNReal.ofReal B := by
    rw [show (fun x : α ↦ ENNReal.ofReal ((√(a x ^ 2 + b x ^ 2)) ^ p)) =
        fun x ↦ liminf (fun n ↦ ENNReal.ofReal ((regNorm (eps n) (a x) (b x)) ^ p)) atTop from
      funext fun x ↦ (hpt_lim x).liminf_eq.symm]
    exact (lintegral_liminf_le' hfn_meas).trans
      (liminf_le_of_le (by isBoundedDefault) fun _ hb_ev ↦ by
        obtain ⟨n, hn⟩ := hb_ev.exists; exact hn.trans (hbound (eps n) (heps_pos n)))
  refine ⟨⟨hrpow_aesm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm, show (∫⁻ x, ‖(√(a x ^ 2 + b x ^ 2)) ^ p‖ₑ ∂μ) =
        ∫⁻ x, ENNReal.ofReal ((√(a x ^ 2 + b x ^ 2)) ^ p) ∂μ from
      lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p)]]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) p) hrpow_aesm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou).trans_eq (ENNReal.toReal_ofReal hB)

private lemma gn_rhs_nonneg {N : ℕ} (hN : 1 ≤ N) {uReN uImN qN gReN gImN : ℝ} (hq : 0 < qN) :
    0 ≤ (((N : ℝ) + 2) / (N : ℝ)) *
      (√(uReN ^ 2 + uImN ^ 2) / qN) ^ (4 / (N : ℝ)) * (gReN ^ 2 + gImN ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); positivity

private lemma gn_rhs_mono {N : ℕ} (hN : 1 ≤ N) {wN uReN uImN qN gwSq gReN gImN : ℝ}
    (hwN : 0 ≤ wN) (hq : 0 < qN) (hgw : 0 ≤ gwSq) (hval : wN ≤ √(uReN ^ 2 + uImN ^ 2))
    (hgrad : gwSq ≤ gReN ^ 2 + gImN ^ 2) :
    (((N : ℝ) + 2) / (N : ℝ)) * (wN / qN) ^ (4 / (N : ℝ)) * gwSq ≤
      (((N : ℝ) + 2) / (N : ℝ)) *
        (√(uReN ^ 2 + uImN ^ 2) / qN) ^ (4 / (N : ℝ)) * (gReN ^ 2 + gImN ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrpow : (wN / qN) ^ (4 / (N : ℝ)) ≤ (√(uReN ^ 2 + uImN ^ 2) / qN) ^ (4 / (N : ℝ)) :=
    Real.rpow_le_rpow (div_nonneg hwN hq.le) (div_le_div_of_nonneg_right hval hq.le) (by positivity)
  gcongr

private lemma lintegral_ofReal_rpow_le_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {p B : ℝ} (hfg : f =ᵐ[μ] fun x ↦ |g x|)
    (hg_int : Integrable (fun x ↦ |g x| ^ p) μ) (hg_le : (∫ x, |g x| ^ p ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ≤ ENNReal.ofReal B :=
  (lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg (fun t ↦ ENNReal.ofReal (t ^ p)) hx)).trans_le
    ((ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hg_le))

/-- **Weinstein's sharp mass-critical Gagliardo--Nirenberg inequality for complex $H^1$ pairs**:
for every $N \ge 1$ and $(u_{\mathrm{re}}, u_{\mathrm{im}}) \in H^1(\mathbb{R}^N)^2$, setting
$|u(x)| = \sqrt{u_{\mathrm{re}}(x)^2 + u_{\mathrm{im}}(x)^2}$, $|u|^{2 + 4/N}$ is integrable on
$\mathbb{R}^N$ and $\int_{\mathbb{R}^N} |u|^{2 + 4/N} \le \frac{N + 2}{N}
((\|u_{\mathrm{re}}\|_{L^2}^2 + \|u_{\mathrm{im}}\|_{L^2}^2)^{1/2} / \|Q\|_{L^2})^{4/N}
(\|\nabla u_{\mathrm{re}}\|_{L^2}^2 + \|\nabla u_{\mathrm{im}}\|_{L^2}^2)$. -/
theorem weinstein_gagliardoNirenberg_complex_pair {N : ℕ} (hN : 1 ≤ N)
    (u_re u_im : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦
      (√(W1p.value (u_re : H¹(⊤Ω[N])) x ^ 2 + W1p.value (u_im : H¹(⊤Ω[N])) x ^ 2)) ^
        (2 + 4 / (N : ℝ))) volume ∧
    (∫ x : ℝ^[N],
      (√(W1p.value (u_re : H¹(⊤Ω[N])) x ^ 2 + W1p.value (u_im : H¹(⊤Ω[N])) x ^ 2)) ^
        (2 + 4 / (N : ℝ))) ≤ (((N : ℝ) + 2) / (N : ℝ)) *
      (√(‖W1p.value (u_re : H¹(⊤Ω[N]))‖ ^ 2 + ‖W1p.value (u_im : H¹(⊤Ω[N]))‖ ^ 2) /
        ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖) ^ (4 / (N : ℝ)) *
      (‖W1p.gradient (u_re : H¹(⊤Ω[N]))‖ ^ 2 + ‖W1p.gradient (u_im : H¹(⊤Ω[N]))‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hQ_pos := weinsteinGroundState_norm_value_pos hN
  refine fatou_regNorm_rpow_bound (by positivity) (gn_rhs_nonneg hN hQ_pos)
    ((Lp.aestronglyMeasurable _).mono_measure (by simp))
    ((Lp.aestronglyMeasurable _).mono_measure (by simp)) fun ε hε ↦ ?_
  obtain ⟨w, hwv, hwnorm, hwgrad⟩ := exists_regNorm_w1p0_bounds_abstract hε u_re u_im
  obtain ⟨hw_int, hw_gn⟩ := weinstein_gagliardoNirenberg_real hN w
  exact lintegral_ofReal_rpow_le_of_ae
    (hwv.mono fun _ hx ↦ (abs_of_nonneg (regNorm_nonneg hε _ _)).symm.trans (congrArg abs hx.symm))
    hw_int (hw_gn.trans (gn_rhs_mono hN (norm_nonneg _) hQ_pos (sq_nonneg _) hwnorm hwgrad))

private lemma exists_w1p0_of_clm_comp {N : ℕ} {u : ℝ^[N] → ℂ}
    (hu_c1 : ContDiff ℝ 1 u) (hu_l2 : MemLp u 2 volume) (hdu_l2 : MemLp (fderiv ℝ u) 2 volume)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    ∃ U : H₀¹(⊤Ω[N]), (W1p.value (U : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] (fun x ↦ L (u x)) ∧
      Integrable (fun x : ℝ^[N] ↦ (L (u x)) ^ 2) volume ∧
      Integrable (fun x : ℝ^[N] ↦ ‖∇ (fun y ↦ L (u y)) x‖ ^ 2) volume ∧
      ‖W1p.value (U : H¹(⊤Ω[N]))‖ ^ 2 = (∫ x : ℝ^[N], (L (u x)) ^ 2) ∧
      ‖W1p.gradient (U : H¹(⊤Ω[N]))‖ ^ 2 = ∫ x : ℝ^[N], ‖∇ (fun y ↦ L (u y)) x‖ ^ 2 := by
  have hg_c1 : ContDiff ℝ 1 (fun x ↦ L (u x)) := L.contDiff.comp hu_c1
  have hL_op : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z ↦ by rw [one_mul, Real.norm_eq_abs]; exact hL z
  have hg_l2 : MemLp (fun x ↦ L (u x)) 2 volume :=
    MemLp.of_le hu_l2.norm (L.continuous.comp_aestronglyMeasurable hu_l2.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, norm_norm]; exact hL (u z))
  have hgrad_l2 : MemLp (∇ (fun x ↦ L (u x))) 2 volume := by
    refine MemLp.of_le hdu_l2.norm (((InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp
      (hg_c1.continuous_fderiv one_ne_zero)).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    have hfd : fderiv ℝ (fun y ↦ L (u y)) x = L.comp (fderiv ℝ u x) :=
      (L.hasFDerivAt.comp x (hu_c1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [norm_gradient_eq_norm_fderiv, norm_norm, hfd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL_op (norm_nonneg (fderiv ℝ u x)))
  have hg_l2_top : MemLp (fun x ↦ L (u x)) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hg_l2
  have hgrad_l2_top : MemLp (∇ (fun x ↦ L (u x))) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hgrad_l2
  obtain ⟨UH, hUv, hUg⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hg_c1.contDiffOn hg_l2_top hgrad_l2_top
  simp only [Opens.coe_top, Measure.restrict_univ] at hUv hUg
  let U : H₀¹(⊤Ω[N]) := ⟨UH, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top UH⟩
  have h1 : ‖W1p.value (U : H¹(⊤Ω[N]))‖ ^ 2 = ∫ x : ℝ^[N], (W1p.value UH x) ^ 2 := by
    simpa only [U, Opens.coe_top, setIntegral_univ] using
      (W1p.integral_value_sq_eq_norm_value_sq UH).symm
  have h2 : ‖W1p.gradient (U : H¹(⊤Ω[N]))‖ ^ 2 = ∫ x : ℝ^[N], ‖W1p.gradient UH x‖ ^ 2 := by
    simpa only [U, Opens.coe_top, setIntegral_univ] using
      (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq UH).symm
  exact ⟨U, hUv, hg_l2.integrable_sq, hgrad_l2.norm.integrable_sq,
    h1.trans (integral_congr_ae (hUv.mono fun _ hx ↦ congrArg (· ^ 2) hx)),
    h2.trans (integral_congr_ae (hUg.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx))⟩

/-- **Weinstein's sharp mass-critical Gagliardo--Nirenberg inequality for classical $C^1$ complex
maps**: for every $N \ge 1$ and $u \in C^1(\mathbb{R}^N; \mathbb{C})$ with $u, Du \in L^2$,
$\|u\|^{2 + 4/N}$ is integrable on $\mathbb{R}^N$ and $\int_{\mathbb{R}^N} \|u\|^{2 + 4/N} \le
\frac{N + 2}{N} (\|u\|_{L^2} / \|Q\|_{L^2})^{4/N} \int_{\mathbb{R}^N} \sum_j \|\partial_j u\|^2$. -/
theorem weinstein_gagliardoNirenberg_complex_contDiff {N : ℕ} (hN : 1 ≤ N) {u : ℝ^[N] → ℂ}
    (hu_c1 : ContDiff ℝ 1 u) (hu_l2 : MemLp u 2 volume) (hdu_l2 : MemLp (fderiv ℝ u) 2 volume) :
    Integrable (fun x : ℝ^[N] ↦ ‖u x‖ ^ (2 + 4 / (N : ℝ))) volume ∧
    (∫ x : ℝ^[N], ‖u x‖ ^ (2 + 4 / (N : ℝ))) ≤ (((N : ℝ) + 2) / (N : ℝ)) *
      ((eLpNorm u 2 volume).toReal /
        ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖) ^ (4 / (N : ℝ)) *
      (∫ x : ℝ^[N], ∑ j : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) := by
  obtain ⟨Ure, hUre_v, hre_int, hgre_int, hre_sq, hgre_sq⟩ := exists_w1p0_of_clm_comp
    hu_c1 hu_l2 hdu_l2 Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨Uim, hUim_v, him_int, hgim_int, him_sq, hgim_sq⟩ := exists_w1p0_of_clm_comp
    hu_c1 hu_l2 hdu_l2 Complex.imCLM Complex.abs_im_le_norm
  obtain ⟨hint_pair, hgn_pair⟩ := weinstein_gagliardoNirenberg_complex_pair hN Ure Uim
  have hmod_ae : (fun x : ℝ^[N] ↦
      (√(W1p.value (Ure : H¹(⊤Ω[N])) x ^ 2 + W1p.value (Uim : H¹(⊤Ω[N])) x ^ 2)) ^
        (2 + 4 / (N : ℝ))) =ᵐ[volume] fun x : ℝ^[N] ↦ ‖u x‖ ^ (2 + 4 / (N : ℝ)) := by
    filter_upwards [hUre_v, hUim_v] with x hx1 hx2
    exact congrArg (· ^ (2 + 4 / (N : ℝ))) (by
      rw [hx1, hx2, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.norm_def, Complex.normSq_apply, sq, sq])
  have hL2_eq : √(‖W1p.value (Ure : H¹(⊤Ω[N]))‖ ^ 2 + ‖W1p.value (Uim : H¹(⊤Ω[N]))‖ ^ 2) =
      (eLpNorm u 2 volume).toReal := by
    have hsum_int : (∫ x : ℝ^[N], (Complex.reCLM (u x)) ^ 2) +
        (∫ x : ℝ^[N], (Complex.imCLM (u x)) ^ 2) = ∫ x : ℝ^[N], ‖u x‖ ^ 2 :=
      (integral_add hre_int him_int).symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.sq_norm, Complex.normSq_apply]; ring))
    have hae := hu_l2.coeFn_toLp.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx
    rw [hre_sq, him_sq, hsum_int, (integral_congr_ae hae).symm.trans
      ((Lp.integral_norm_sq_eq_norm_sq (hu_l2.toLp u)).trans
        (congrArg (· ^ 2) (Lp.norm_toLp u hu_l2))), Real.sqrt_sq ENNReal.toReal_nonneg]
  have hgrad_eq : ‖W1p.gradient (Ure : H¹(⊤Ω[N]))‖ ^ 2 + ‖W1p.gradient (Uim : H¹(⊤Ω[N]))‖ ^ 2 =
      ∫ x : ℝ^[N], ∑ j : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2 := by
    refine (congrArg₂ (· + ·) hgre_sq hgim_sq).trans ((integral_add hgre_int hgim_int).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    dsimp only
    have hpt : ∀ L : ℂ →L[ℝ] ℝ, ‖∇ (fun y ↦ L (u y)) x‖ ^ 2 =
        ∑ j : Fin N, (L (fderiv ℝ u x (EuclideanSpace.single j 1))) ^ 2 := fun L ↦ by
      have hfd : fderiv ℝ (fun y ↦ L (u y)) x = L.comp (fderiv ℝ u x) :=
        (L.hasFDerivAt.comp x (hu_c1.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : (∇ (fun y ↦ L (u y)) x) j =
          fderiv ℝ (fun y ↦ L (u y)) x (EuclideanSpace.single j 1) := by
        simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
          star_trivial] using inner_gradient_left (𝕜 := ℝ) (f := fun y ↦ L (u y)) (x := x)
            (y := EuclideanSpace.single j (1 : ℝ))
      rw [Real.norm_eq_abs, sq_abs, hcj, hfd, ContinuousLinearMap.comp_apply]
    rw [hpt Complex.reCLM, hpt Complex.imCLM, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.reCLM_apply, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply]; ring
  exact ⟨hint_pair.congr hmod_ae, (integral_congr_ae hmod_ae).symm.trans_le
    (hgn_pair.trans_eq (congrArg₂ (· * ·)
      (congrArg (fun t ↦ (((N : ℝ) + 2) / (N : ℝ)) *
        (t / ‖W1p.value (weinsteinGroundState N hN : H¹(⊤Ω[N]))‖) ^ (4 / (N : ℝ))) hL2_eq)
      hgrad_eq))⟩

end ComplexWeinstein

end TauCeti
