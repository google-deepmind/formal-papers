module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import PaperLib.NumberTheory.ExponentialSum.WeightedOscillatory
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.AnalyticLConvexity
public import PaperLib.NumberTheory.LFunctions.FunctionalFactor
public import PaperLib.NumberTheory.LSeries.PerronRiesz

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Stirling Phase Asymptotics for Ray-Class Functional Factors

This module analyzes the asymmetric functional-equation factor $W_\psi(s)$ (`feFactor`) attached
to a primitive ray class character $\psi$ of an algebraic number field $K$ of degree
$d = [K : \mathbb{Q}] \ge 1$ (`TauCeti.LFunctions.rayClassLFunctionData`).
We prove half-plane holomorphy on $\mathrm{Re}(s) < 1$, express $W_\psi(s)$ exactly in terms
of the Riemann-zeta functional factor $X(s) = \Gamma_{\mathbb{R}}(1 - s) / \Gamma_{\mathbb{R}}(s)$
and $(-s / (2\pi)) X(s + 1)$, and derive uniform quantitative $O(t^{-1})$ Stirling
phase-and-amplitude asymptotics for $W_\psi(\sigma \pm i t)$ and
$W_\psi(\sigma \pm i t) / P_m(\sigma \pm i t)$ on compact horizontal strips $\sigma \in [a_0, b_0]$,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.LSeries.analyticAt_rayClassFeFactor_of_re_lt_one`: holomorphy of
  `(rayClassLFunctionData ψ).feFactor` on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 1\}$.
* `PaperLib.LSeries.rayClassFeFactor_eq_prod_functionalFactor`: exact factorization of
  `(rayClassLFunctionData ψ).feFactor s` ($s \ne 0$) into $r_1 - a + r_2$ copies of
  `RiemannZeta.functionalFactor s` and $a + r_2$ copies of
  `(-s / (2π)) * RiemannZeta.functionalFactor (s + 1)`.
* `PaperLib.LSeries.exists_relError_prod`, `PaperLib.LSeries.exists_relError_pow`:
  multiplicative combination of $(1 + O(t^{-1}))$ relative error factors.
* `PaperLib.LSeries.exists_rayClassFeFactor_asymp_pos`,
  `PaperLib.LSeries.exists_rayClassFeFactor_asymp_neg`,
  `PaperLib.LSeries.cpow_mul_stdExp_landauGammaPhase_one`: uniform quantitative Stirling phase
  asymptotics for $W_\psi(\sigma \pm i t)$ on compact strips $\sigma \in [a_0, b_0]$.
* `PaperLib.LSeries.exists_rayClassFeFactor_div_rieszDenom_asymp_pos`,
  `PaperLib.LSeries.exists_rayClassFeFactor_div_rieszDenom_asymp_neg`: uniform quantitative
  Stirling phase asymptotics for $W_\psi(\sigma \pm i t) / P_m(\sigma \pm i t)$ on compact
  strips $\sigma \in [a_0, b_0]$.

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. by D. R. Heath-Brown),
  Oxford Univ. Press, 1986.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Topology
open scoped ComplexConjugate

namespace PaperLib.LSeries

open CircleMethod NumberField NumberField.InfinitePlace PaperLib.ExponentialSum RiemannZeta
open TauCeti.LFunctions _root_.LSeries

section Decomposition

variable {K : Type*} [Field K] [NumberField K]

private lemma dual_gammaR_rayClass (ψ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData ψ).dual.gammaR = (rayClassLFunctionData ψ).gammaR := by
  rw [AnalyticLFunctionData.dual_gammaR, rayClassLFunctionData_gammaR, Multiset.map_add,
    Multiset.map_replicate, Multiset.map_replicate, map_zero, map_one]

private lemma dual_gammaC_rayClass (ψ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData ψ).dual.gammaC = (rayClassLFunctionData ψ).gammaC := by
  rw [AnalyticLFunctionData.dual_gammaC, rayClassLFunctionData_gammaC,
    Multiset.map_replicate, map_zero]

private lemma dual_gammaFactor_rayClass (ψ : PrimitiveRayClassCharacter K) (z : ℂ) :
    (rayClassLFunctionData ψ).dual.gammaFactor z = (rayClassLFunctionData ψ).gammaFactor z := by
  rw [AnalyticLFunctionData.gammaFactor_def, AnalyticLFunctionData.gammaFactor_def,
    dual_gammaR_rayClass, dual_gammaC_rayClass]

private lemma dual_invGammaFactor_rayClass (ψ : PrimitiveRayClassCharacter K) (z : ℂ) :
    (rayClassLFunctionData ψ).dual.invGammaFactor z =
      (rayClassLFunctionData ψ).invGammaFactor z := by
  rw [AnalyticLFunctionData.invGammaFactor_def, AnalyticLFunctionData.invGammaFactor_def,
    dual_gammaFactor_rayClass]

/-- For every primitive ray class character $\psi$, `(rayClassLFunctionData ψ).feFactor` is
analytic at every point $s \in \mathbb{C}$ with $\mathrm{Re}(s) < 1$. -/
theorem analyticAt_rayClassFeFactor_of_re_lt_one (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : s.re < 1) : AnalyticAt ℂ (rayClassLFunctionData ψ).feFactor s := by
  refine (rayClassLFunctionData ψ).analyticAt_feFactor ?_
  rw [dual_gammaFactor_rayClass]
  refine rayClassLFunctionData_gammaFactor_ne_zero ψ ?_
  simpa using sub_pos.mpr hs

private lemma infinitePart_card_le_nrReal (ψ : PrimitiveRayClassCharacter K) :
    ψ.conductor.infinitePart.card ≤ nrRealPlaces K := by
  classical
  have h : ψ.conductor.infinitePart.card ≤ Fintype.card {w : InfinitePlace K // w.IsReal} :=
    Finset.card_le_univ _
  simpa [nrRealPlaces, Nat.card_eq_fintype_card] using h

private lemma inv_gammaR_mul_gammaR_one_sub (s : ℂ) :
    (Complex.Gammaℝ s)⁻¹ * Complex.Gammaℝ (1 - s) = functionalFactor s := by
  rw [functionalFactor_def, div_eq_inv_mul]

private lemma inv_gammaR_add_one_mul_gammaR_two_sub {s : ℂ} (hs : s ≠ 0) :
    (Complex.Gammaℝ (s + 1))⁻¹ * Complex.Gammaℝ (2 - s) =
      (-s / (2 * (Real.pi : ℂ))) * functionalFactor (s + 1) := by
  have hneg : -s ≠ 0 := neg_ne_zero.mpr hs
  have hadd := Complex.Gammaℝ_add_two hneg
  have h2 : (-s : ℂ) + 2 = 2 - s := by ring
  have h1 : (1 : ℂ) - (s + 1) = -s := by ring
  rw [h2] at hadd
  rw [hadd, ← h1, functionalFactor_def]
  ring

/-- **Exact functional-factor decomposition** of `(rayClassLFunctionData ψ).feFactor s` for
$s \ne 0$:
$$W_\psi(s) = \varepsilon_\psi\, N_\psi^{\frac{1}{2} - s}\, X(s)^{r_1 - a + r_2}
  \left(\frac{-s}{2\pi}\, X(s + 1)\right)^{a + r_2},$$
where $X(s) = \Gamma_{\mathbb{R}}(1 - s) / \Gamma_{\mathbb{R}}(s)$ and
$a = |\mathfrak{f}_\infty| \le r_1$. -/
theorem rayClassFeFactor_eq_prod_functionalFactor (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : s ≠ 0) :
    (rayClassLFunctionData ψ).feFactor s =
      (rayClassLFunctionData ψ).rootNumber *
        (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
        functionalFactor s ^ (nrRealPlaces K - ψ.conductor.infinitePart.card + nrComplexPlaces K) *
        ((-s / (2 * (Real.pi : ℂ))) * functionalFactor (s + 1)) ^
          (ψ.conductor.infinitePart.card + nrComplexPlaces K) := by
  set a := ψ.conductor.infinitePart.card
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  rw [AnalyticLFunctionData.feFactor_def, AnalyticLFunctionData.invGammaFactor_eq_prod,
    dual_gammaFactor_rayClass, rayClassLFunctionData_gammaFactor, rayClassLFunctionData_gammaR,
    rayClassLFunctionData_gammaC]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    add_zero]
  have hγC_inv : (Complex.Gammaℂ s)⁻¹ = (Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  have hγC_one_sub : Complex.Gammaℂ (1 - s) =
      Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (2 - s) := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, show (1 - s) + 1 = 2 - s by ring]
  have hadd_one : (1 - s) + 1 = 2 - s := by ring
  rw [hγC_inv, hγC_one_sub, hadd_one]
  have hgroup :
      (Complex.Gammaℝ s)⁻¹ ^ (r₁ - a) * (Complex.Gammaℝ (s + 1))⁻¹ ^ a *
          ((Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℝ (s + 1))⁻¹) ^ r₂ *
        (Complex.Gammaℝ (1 - s) ^ (r₁ - a) * Complex.Gammaℝ (2 - s) ^ a *
          (Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (2 - s)) ^ r₂) =
      ((Complex.Gammaℝ s)⁻¹ * Complex.Gammaℝ (1 - s)) ^ (r₁ - a + r₂) *
        ((Complex.Gammaℝ (s + 1))⁻¹ * Complex.Gammaℝ (2 - s)) ^ (a + r₂) := by
    simp only [mul_pow, pow_add]
    ring
  calc (rayClassLFunctionData ψ).rootNumber *
        (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
        ((Complex.Gammaℝ s)⁻¹ ^ (r₁ - a) * (Complex.Gammaℝ (s + 1))⁻¹ ^ a *
          ((Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℝ (s + 1))⁻¹) ^ r₂) *
        (Complex.Gammaℝ (1 - s) ^ (r₁ - a) * Complex.Gammaℝ (2 - s) ^ a *
          (Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (2 - s)) ^ r₂)
      = (rayClassLFunctionData ψ).rootNumber *
          (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
          ((Complex.Gammaℝ s)⁻¹ ^ (r₁ - a) * (Complex.Gammaℝ (s + 1))⁻¹ ^ a *
            ((Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℝ (s + 1))⁻¹) ^ r₂ *
          (Complex.Gammaℝ (1 - s) ^ (r₁ - a) * Complex.Gammaℝ (2 - s) ^ a *
            (Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (2 - s)) ^ r₂)) := by ring
    _ = (rayClassLFunctionData ψ).rootNumber *
          (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
          (functionalFactor s ^ (r₁ - a + r₂) *
            ((-s / (2 * (Real.pi : ℂ))) * functionalFactor (s + 1)) ^ (a + r₂)) := by
        rw [hgroup, inv_gammaR_mul_gammaR_one_sub, inv_gammaR_add_one_mul_gammaR_two_sub hs]
    _ = _ := by ring

end Decomposition

section RelativeError

/-- **Multiplicative combination of $(1 + O(|s.\mathrm{im}|^{-1}))$ error factors**: if
$\lVert E_k(s) \rVert \le C_k / |s.\mathrm{im}|$ on
$S \subseteq \{s \mid T_0 \le |s.\mathrm{im}|\}$,
then $(1 + E_1)(1 + E_2) = 1 + E_{12}$ with
$\lVert E_{12}(s) \rVert \le (C_1 + C_2 + C_1 C_2 / T_0) / |s.\mathrm{im}|$ on $S$. -/
theorem exists_relError_prod {T₀ C₁ C₂ : ℝ} (hT₀ : 1 ≤ T₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {S : Set ℂ} (hS : ∀ s ∈ S, T₀ ≤ |s.im|) {E₁ E₂ : ℂ → ℂ}
    (hE₁ : ∀ s ∈ S, ‖E₁ s‖ ≤ C₁ / |s.im|) (hE₂ : ∀ s ∈ S, ‖E₂ s‖ ≤ C₂ / |s.im|) :
    ∃ E₁₂ : ℂ → ℂ,
      (∀ s ∈ S, ‖E₁₂ s‖ ≤ (C₁ + C₂ + C₁ * C₂ / T₀) / |s.im|) ∧
      ∀ s : ℂ, (1 + E₁ s) * (1 + E₂ s) = 1 + E₁₂ s := by
  refine ⟨fun s ↦ E₁ s + E₂ s + E₁ s * E₂ s, fun s hs ↦ ?_, fun s ↦ by ring⟩
  have htim : T₀ ≤ |s.im| := hS s hs
  have htim_pos : 0 < |s.im| := lt_of_lt_of_le zero_lt_one (hT₀.trans htim)
  have h1 : ‖E₁ s‖ ≤ C₁ / |s.im| := hE₁ s hs
  have h2 : ‖E₂ s‖ ≤ C₂ / |s.im| := hE₂ s hs
  have h12 : ‖E₁ s * E₂ s‖ ≤ (C₁ * C₂ / T₀) / |s.im| := by
    rw [norm_mul]
    calc ‖E₁ s‖ * ‖E₂ s‖
        ≤ (C₁ / |s.im|) * (C₂ / |s.im|) :=
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hC₁ htim_pos.le)
      _ = (C₁ * C₂ / |s.im|) / |s.im| := by ring
      _ ≤ (C₁ * C₂ / T₀) / |s.im| := by gcongr
  have htri : ‖E₁ s + E₂ s + E₁ s * E₂ s‖ ≤ ‖E₁ s‖ + ‖E₂ s‖ + ‖E₁ s * E₂ s‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans ?_
  calc ‖E₁ s‖ + ‖E₂ s‖ + ‖E₁ s * E₂ s‖
      ≤ C₁ / |s.im| + C₂ / |s.im| + (C₁ * C₂ / T₀) / |s.im| :=
        add_le_add (add_le_add h1 h2) h12
    _ = (C₁ + C₂ + C₁ * C₂ / T₀) / |s.im| := by ring

/-- **Power combination of a $(1 + O(|s.\mathrm{im}|^{-1}))$ error factor**: by induction on
$m \in \mathbb{N}$, $(1 + E(s))^m = 1 + E^{(m)}(s)$ with
$\lVert E^{(m)}(s) \rVert \le C^{(m)} / |s.\mathrm{im}|$ on $S$. -/
theorem exists_relError_pow (m : ℕ) {T₀ C₁ : ℝ} (hT₀ : 1 ≤ T₀) (hC₁ : 0 ≤ C₁)
    {S : Set ℂ} (hS : ∀ s ∈ S, T₀ ≤ |s.im|) {E : ℂ → ℂ}
    (hE : ∀ s ∈ S, ‖E s‖ ≤ C₁ / |s.im|) :
    ∃ Cₘ : ℝ, 0 ≤ Cₘ ∧ ∃ Eₘ : ℂ → ℂ,
      (∀ s ∈ S, ‖Eₘ s‖ ≤ Cₘ / |s.im|) ∧
      ∀ s : ℂ, (1 + E s) ^ m = 1 + Eₘ s := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun _ ↦ 0, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Cₘ, hCₘ, Eₘ, hEₘ, hpow⟩ := ih
    obtain ⟨E', hE', hmul⟩ := exists_relError_prod hT₀ hCₘ hC₁ hS hEₘ hE
    refine ⟨Cₘ + C₁ + Cₘ * C₁ / T₀, by positivity, E', hE', fun s ↦ ?_⟩
    rw [pow_succ, hpow s, hmul s]

end RelativeError

section Asymptotic

variable {K : Type*} [Field K] [NumberField K]

/-- Phase-shift identity relating $y^{\sigma + i s_0 t} e(s_0 \phi_{d, A, 1}(t))$ to
$y^\sigma e(s_0 \phi_{d, A, y}(t))$ for $A, y > 0$ and $s_0, \sigma, t \in \mathbb{R}$. -/
theorem cpow_mul_stdExp_landauGammaPhase_one {d : ℕ} {A y σ t s₀ : ℝ}
    (hA : 0 < A) (hy : 0 < y) :
    (y : ℂ) ^ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) *
        stdExp (s₀ * landauGammaPhase d A 1 t) =
      ((y ^ σ : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d A y t) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_add _ _ hy_ne, Complex.ofReal_cpow hy.le, mul_assoc]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hy_ne, ← Complex.ofReal_log hy.le,
    stdExp_def, stdExp_def, ← Complex.exp_add]
  congr 1
  have hlog : Real.log (y / A) = Real.log (1 / A) + Real.log y := by
    rw [Real.log_div hy.ne' hA.ne', Real.log_div one_ne_zero hA.ne', Real.log_one]; ring
  rw [landauGammaPhase_def, landauGammaPhase_def, hlog]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma sub_neg_factor_eq_mul_exp {σ t : ℝ} (ht : 0 < t) :
    -(((σ : ℂ) + (t : ℂ) * I) / (2 * (Real.pi : ℂ))) =
      Complex.exp (-I * (Real.pi : ℂ) / 2) * (((t / (2 * Real.pi) : ℝ) : ℂ)) *
        (1 + (-I * (σ : ℂ) / (t : ℂ))) := by
  have hexp : Complex.exp (-I * (Real.pi : ℂ) / 2) = -I := by
    rw [show -I * (Real.pi : ℂ) / 2 = -((Real.pi : ℂ) / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hexp]
  push_cast
  field_simp [ht_ne, hpi]
  ring_nf
  simp [I_sq]

private lemma leading_phase_prod_eq_stdExp (d : ℕ) {N : ℕ} (hN : 0 < N) (σ t : ℝ) :
    ((N : ℂ) ^ ((1 : ℂ) / 2 - ((σ : ℂ) + (t : ℂ) * I))) *
        (Complex.exp (-I * (t : ℂ) *
          (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ d =
      (((N : ℝ) ^ (1 / 2 - σ) : ℝ) : ℂ) *
        stdExp (landauGammaPhase d (N : ℝ) 1 t) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have harg : (1 : ℂ) / 2 - ((σ : ℂ) + (t : ℂ) * I) =
      (((1 / 2 - σ : ℝ) : ℂ)) + ((-t : ℝ) : ℂ) * I := by
    push_cast; ring
  have hpowN : ((N : ℂ) ^ ((1 : ℂ) / 2 - ((σ : ℂ) + (t : ℂ) * I))) =
      (((N : ℝ) ^ (1 / 2 - σ) : ℝ) : ℂ) *
        Complex.exp (-I * (t : ℂ) * (Real.log (N : ℝ) : ℂ)) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) from rfl, harg, Complex.cpow_add _ _ hN_ne,
      Complex.ofReal_cpow hN_pos.le]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hN_ne, ← Complex.ofReal_log hN_pos.le]
    congr 1; push_cast; ring
  rw [hpowN, mul_assoc, ← Complex.exp_natCast_mul]
  congr 1
  simp only [stdExp_def, ← Complex.exp_add]
  congr 1
  rw [landauGammaPhase_def, Real.log_div one_ne_zero hN_pos.ne', Real.log_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- **Uniform Stirling phase asymptotic for $W_\psi(\sigma + i t)$** in the upper half-plane on
compact vertical strips $\sigma \in [a_0, b_0]$. -/
theorem exists_rayClassFeFactor_asymp_pos (ψ : PrimitiveRayClassCharacter K) (a₀ b₀ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t → ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) =
          c₀ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            stdExp (landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E ((σ : ℂ) + (t : ℂ) * I)) := by
  set d := Module.finrank ℚ K
  set a := ψ.conductor.infinitePart.card
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  set m₁ := r₁ - a + r₂
  set m₂ := a + r₂
  have hm_sum : m₁ + m₂ = d := by
    have ha : a ≤ r₁ := infinitePart_card_le_nrReal ψ
    have hdeg : r₁ + 2 * r₂ = d := by
      simpa [r₁, r₂, d, nrRealPlaces, nrComplexPlaces, Nat.card_eq_fintype_card] using
        NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨C₀, hC₀, E₀, hE₀_bd, hE₀_eq⟩ := exists_functionalFactor_asymp a₀ (b₀ + 1)
  let B : ℝ := max |a₀| |b₀|
  let T₀ : ℝ := max 1 (2 * B)
  have hT₀ : 1 ≤ T₀ := le_max_left _ _
  let S : Set ℂ := {s : ℂ | s.re ∈ Set.Icc a₀ b₀ ∧ T₀ ≤ s.im}
  have hS_im : ∀ s ∈ S, T₀ ≤ |s.im| := fun s hs ↦ by
    have him : 0 ≤ s.im := (zero_le_one.trans hT₀).trans hs.2
    simpa [abs_of_nonneg him] using hs.2
  have hE₀_S1 : ∀ s ∈ S, ‖E₀ s‖ ≤ C₀ / |s.im| := fun s hs ↦ by
    have him_nn : 0 ≤ s.im := (zero_le_one.trans hT₀).trans hs.2
    have ht1 : 1 ≤ s.im := hT₀.trans hs.2
    have hre : s.re ∈ Set.Icc a₀ (b₀ + 1) := ⟨hs.1.1, by linarith [hs.1.2]⟩
    have hs_eq : ((s.re : ℂ) + (s.im : ℂ) * I) = s := Complex.re_add_im s
    have hbd := hE₀_bd s.re hre s.im ht1
    rwa [hs_eq, ← abs_of_nonneg him_nn] at hbd
  have hE₀_S2 : ∀ s ∈ S, ‖E₀ (s + 1)‖ ≤ C₀ / |s.im| := fun s hs ↦ by
    have him_nn : 0 ≤ s.im := (zero_le_one.trans hT₀).trans hs.2
    have ht1 : 1 ≤ s.im := hT₀.trans hs.2
    have hre : s.re + 1 ∈ Set.Icc a₀ (b₀ + 1) := ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hs_eq : ((s.re + 1 : ℝ) : ℂ) + (s.im : ℂ) * I = s + 1 := by
      apply Complex.ext <;> simp
    have hbd := hE₀_bd (s.re + 1) hre s.im ht1
    rwa [hs_eq, ← abs_of_nonneg him_nn] at hbd
  let E_lin : ℂ → ℂ := fun s ↦ -I * (s.re : ℂ) / (s.im : ℂ)
  have hE_lin : ∀ s ∈ S, ‖E_lin s‖ ≤ B / |s.im| := fun s hs ↦ by
    have hre_abs : |s.re| ≤ B := abs_le.mpr
      ⟨by linarith [neg_abs_le a₀, le_max_left |a₀| |b₀|, hs.1.1],
       by linarith [le_abs_self b₀, le_max_right |a₀| |b₀|, hs.1.2]⟩
    have htim_pos : 0 < s.im := lt_of_lt_of_le zero_lt_one (hT₀.trans hs.2)
    have hnorm : ‖E_lin s‖ = |s.re| / |s.im| := by
      dsimp [E_lin]
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hnorm]
    exact div_le_div_of_nonneg_right hre_abs (abs_nonneg _)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨E_right, hE_right_bd, hE_right_eq⟩ :=
    exists_relError_prod hT₀ hB_nn hC₀.le hS_im hE_lin hE₀_S2
  have hE_right_nn : 0 ≤ B + C₀ + B * C₀ / T₀ := by positivity
  obtain ⟨C_p1, hC_p1, E_p1, hE_p1_bd, hE_p1_eq⟩ :=
    exists_relError_pow m₁ hT₀ hC₀.le hS_im hE₀_S1
  obtain ⟨C_p2, hC_p2, E_p2, hE_p2_bd, hE_p2_eq⟩ :=
    exists_relError_pow m₂ hT₀ hE_right_nn hS_im hE_right_bd
  obtain ⟨E_tot, hE_tot_bd, hE_tot_eq⟩ :=
    exists_relError_prod hT₀ hC_p1 hC_p2 hS_im hE_p1_bd hE_p2_bd
  set C_final : ℝ := C_p1 + C_p2 + C_p1 * C_p2 / T₀ + 1
  have hC_final_pos : 0 < C_final := by positivity
  set c₀ : ℂ := (rayClassLFunctionData ψ).rootNumber *
    (Complex.exp (I * (Real.pi : ℂ) / 4)) ^ m₁ *
    (Complex.exp (-I * (Real.pi : ℂ) / 4)) ^ m₂
  have hc₀_norm : ‖c₀‖ = 1 := by
    have hroot : ‖(rayClassLFunctionData ψ).rootNumber‖ = 1 :=
      (rayClassLFunctionData_hasFunctionalEquation ψ).norm_rootNumber
    have he1 : ‖Complex.exp (I * (Real.pi : ℂ) / 4)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have he2 : ‖Complex.exp (-I * (Real.pi : ℂ) / 4)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    dsimp [c₀]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hroot, he1, he2, one_pow, one_pow, mul_one, mul_one]
  refine ⟨T₀, hT₀, C_final, hC_final_pos, c₀, hc₀_norm, E_tot, fun σ hσ t ht ↦ ?_,
    fun σ hσ t ht ↦ ?_⟩
  · set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_mem : s ∈ S := ⟨by simpa [s] using hσ, by simpa [s] using ht⟩
    have htim_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT₀.trans ht)
    have hbd := hE_tot_bd s hs_mem
    have him : |s.im| = t := by simp [s, abs_of_pos htim_pos]
    rw [him] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (by dsimp [C_final]; linarith) htim_pos.le)
  · set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT₀.trans ht)
    have ht1 : 1 ≤ t := hT₀.trans ht
    have hs_ne : s ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_im] at him
      linarith
    have hfac1 : functionalFactor s =
        Complex.exp (I * (Real.pi : ℂ) / 4) *
          (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
          Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
          (1 + E₀ s) :=
      hE₀_eq σ ⟨hσ.1, by linarith [hσ.2]⟩ t ht1
    have hfac2 : (-s / (2 * (Real.pi : ℂ))) * functionalFactor (s + 1) =
        Complex.exp (-I * (Real.pi : ℂ) / 4) *
          (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
          Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
          (1 + E_right s) := by
      have hX2 := hE₀_eq (σ + 1) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht1
      have hs1_eq : (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I) = s + 1 := by
        apply Complex.ext <;> simp [s]
      rw [hs1_eq] at hX2
      have hlin := sub_neg_factor_eq_mul_exp (σ := σ) ht_pos
      have hlin_s : -s / (2 * (Real.pi : ℂ)) =
          Complex.exp (-I * (Real.pi : ℂ) / 2) * (((t / (2 * Real.pi) : ℝ) : ℂ)) *
            (1 + E_lin s) := by
        have hlin0 : -s / (2 * (Real.pi : ℂ)) =
            -(((σ : ℂ) + (t : ℂ) * I) / (2 * (Real.pi : ℂ))) := by
          dsimp [s]; ring
        rw [hlin0, hlin]
        simp [E_lin, s]
      rw [hlin_s, hX2]
      have hexp_mul : Complex.exp (-I * (Real.pi : ℂ) / 2) * Complex.exp (I * (Real.pi : ℂ) / 4) =
          Complex.exp (-I * (Real.pi : ℂ) / 4) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hbase_pos : 0 < t / (2 * Real.pi) := by positivity
      have hrpow_mul : (((t / (2 * Real.pi) : ℝ) : ℂ)) *
            (((t / (2 * Real.pi)) ^ (1 / 2 - (σ + 1)) : ℝ) : ℂ) =
          (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (t / (2 * Real.pi))]
        rw [← Real.rpow_add hbase_pos]
        congr 1; ring
      calc Complex.exp (-I * (Real.pi : ℂ) / 2) * (((t / (2 * Real.pi) : ℝ) : ℂ)) *
              (1 + E_lin s) *
            (Complex.exp (I * (Real.pi : ℂ) / 4) *
              (((t / (2 * Real.pi)) ^ (1 / 2 - (σ + 1)) : ℝ) : ℂ) *
              Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
              (1 + E₀ (s + 1)))
          = (Complex.exp (-I * (Real.pi : ℂ) / 2) * Complex.exp (I * (Real.pi : ℂ) / 4)) *
              ((((t / (2 * Real.pi) : ℝ) : ℂ)) *
                (((t / (2 * Real.pi)) ^ (1 / 2 - (σ + 1)) : ℝ) : ℂ)) *
              Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
              ((1 + E_lin s) * (1 + E₀ (s + 1))) := by ring
        _ = Complex.exp (-I * (Real.pi : ℂ) / 4) *
              (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) *
              Complex.exp (-I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
              (1 + E_right s) := by rw [hexp_mul, hrpow_mul, hE_right_eq s]
    rw [rayClassFeFactor_eq_prod_functionalFactor ψ hs_ne]
    change (rayClassLFunctionData ψ).rootNumber *
        (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
        functionalFactor s ^ m₁ *
        ((-s / (2 * (Real.pi : ℂ))) * functionalFactor (s + 1)) ^ m₂ = _
    rw [hfac1, hfac2, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      hE_p1_eq s, hE_p2_eq s]
    have hN_pos : 0 < ((rayClassLFunctionData ψ).conductor : ℕ) :=
      (rayClassLFunctionData ψ).conductor.pos
    have hphase := leading_phase_prod_eq_stdExp d hN_pos σ t
    have hbase_pos : 0 < t / (2 * Real.pi) := by positivity
    have ht_rpow : (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) ^ m₁ *
          (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) ^ m₂ =
        (((t / (2 * Real.pi)) ^ ((d : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) := by
      rw [← pow_add, hm_sum, ← Complex.ofReal_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hbase_pos.le, mul_comm (1 / 2 - σ) (d : ℝ)]
    have hexp_pow : (Complex.exp (-I * (t : ℂ) *
            (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ m₁ *
          (Complex.exp (-I * (t : ℂ) *
            (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ m₂ =
        (Complex.exp (-I * (t : ℂ) *
          (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ d := by
      rw [← pow_add, hm_sum]
    calc (rayClassLFunctionData ψ).rootNumber *
          (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
          (Complex.exp (I * (Real.pi : ℂ) / 4) ^ m₁ *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) ^ m₁ *
            (Complex.exp (-I * (t : ℂ) *
              (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ m₁ *
            (1 + E_p1 s)) *
          (Complex.exp (-I * (Real.pi : ℂ) / 4) ^ m₂ *
            (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) ^ m₂ *
            (Complex.exp (-I * (t : ℂ) *
              (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ m₂ *
            (1 + E_p2 s))
        = c₀ *
            ((((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) ^ m₁ *
              (((t / (2 * Real.pi)) ^ (1 / 2 - σ) : ℝ) : ℂ) ^ m₂) *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
              ((Complex.exp (-I * (t : ℂ) *
                (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ m₁ *
               (Complex.exp (-I * (t : ℂ) *
                (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) ^ m₂)) *
            ((1 + E_p1 s) * (1 + E_p2 s)) := by dsimp [c₀]; ring
      _ = c₀ * (((t / (2 * Real.pi)) ^ ((d : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            (((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
              stdExp (landauGammaPhase d
                (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t)) *
            (1 + E_tot s) := by
          rw [ht_rpow, hexp_pow, hphase, hE_tot_eq s]
      _ = _ := by ring

private lemma feFactor_rayClass_conj_eq (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    (rayClassLFunctionData ψ).feFactor (conj s) =
      (rayClassLFunctionData ψ).rootNumber *
        conj ((rayClassLFunctionData ψ).rootNumber⁻¹ * (rayClassLFunctionData ψ).feFactor s) := by
  have hroot : (rayClassLFunctionData ψ).rootNumber ≠ 0 := by
    intro h0
    have hn := (rayClassLFunctionData_hasFunctionalEquation ψ).norm_rootNumber
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hinvγ : (rayClassLFunctionData ψ).invGammaFactor (conj s) =
      conj ((rayClassLFunctionData ψ).invGammaFactor s) := by
    have hd := (rayClassLFunctionData ψ).invGammaFactor_dual (conj s)
    rw [dual_invGammaFactor_rayClass, Complex.star_def, Complex.conj_conj] at hd
    exact hd
  have hdualγ : (rayClassLFunctionData ψ).dual.gammaFactor (1 - conj s) =
      conj ((rayClassLFunctionData ψ).dual.gammaFactor (1 - s)) := by
    have hd := (rayClassLFunctionData ψ).gammaFactor_dual (1 - conj s)
    rw [map_sub, map_one, Complex.conj_conj, ← dual_gammaFactor_rayClass ψ (1 - s)] at hd
    exact hd
  have hN : (((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - conj s) =
      conj ((((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s)) := by
    have hpow := TauCeti.ofReal_cpow_conj
      (Nat.cast_nonneg ((rayClassLFunctionData ψ).conductor : ℕ)) ((1 : ℂ) / 2 - s)
    rw [Complex.ofReal_natCast, map_sub, map_div₀, map_one, map_ofNat] at hpow
    exact hpow
  rw [AnalyticLFunctionData.feFactor_def, AnalyticLFunctionData.feFactor_def, hN, hinvγ, hdualγ]
  simp only [map_mul]
  calc (rayClassLFunctionData ψ).rootNumber *
        conj ((((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s)) *
        conj ((rayClassLFunctionData ψ).invGammaFactor s) *
        conj ((rayClassLFunctionData ψ).dual.gammaFactor (1 - s))
      = (rayClassLFunctionData ψ).rootNumber *
          (conj ((rayClassLFunctionData ψ).rootNumber⁻¹) *
            conj ((rayClassLFunctionData ψ).rootNumber)) *
          conj ((((rayClassLFunctionData ψ).conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s)) *
          conj ((rayClassLFunctionData ψ).invGammaFactor s) *
          conj ((rayClassLFunctionData ψ).dual.gammaFactor (1 - s)) := by
          rw [← map_mul, inv_mul_cancel₀ hroot, map_one, mul_one]
    _ = _ := by ring

/-- **Uniform Stirling phase asymptotic for $W_\psi(\sigma - i t)$** in the lower half-plane on
compact vertical strips $\sigma \in [a_0, b_0]$. -/
theorem exists_rayClassFeFactor_asymp_neg (ψ : PrimitiveRayClassCharacter K) (a₀ b₀ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t → ‖E ((σ : ℂ) - (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) - (t : ℂ) * I) =
          c₀ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            stdExp (-landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E ((σ : ℂ) - (t : ℂ) * I)) := by
  obtain ⟨T₀, hT₀, C, hC, cPos, hcPos, EPos, hEPos_bd, hEPos_eq⟩ :=
    exists_rayClassFeFactor_asymp_pos ψ a₀ b₀
  set ε : ℂ := (rayClassLFunctionData ψ).rootNumber
  have hε : ‖ε‖ = 1 := (rayClassLFunctionData_hasFunctionalEquation ψ).norm_rootNumber
  set cNeg : ℂ := ε * conj (ε⁻¹ * cPos)
  have hcNeg : ‖cNeg‖ = 1 := by
    dsimp [cNeg]
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_inv, hε, hcPos, inv_one, mul_one, mul_one]
  refine ⟨T₀, hT₀, C, hC, cNeg, hcNeg, fun s ↦ conj (EPos (conj s)), fun σ hσ t ht ↦ ?_,
    fun σ hσ t ht ↦ ?_⟩
  · have hconj : conj ((σ : ℂ) - (t : ℂ) * I) = (σ : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [Complex.norm_conj, hconj]
    exact hEPos_bd σ hσ t ht
  · have hconj_s : conj ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) - (t : ℂ) * I := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    have hconj_s' : conj ((σ : ℂ) - (t : ℂ) * I) = (σ : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [← hconj_s, feFactor_rayClass_conj_eq, hEPos_eq σ hσ t ht]
    have h1 : conj (ε⁻¹ * (cPos *
          ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
          (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
          stdExp (landauGammaPhase (Module.finrank ℚ K)
            (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
          (1 + EPos ((σ : ℂ) + (t : ℂ) * I)))) =
        conj (ε⁻¹ * cPos) *
          ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
          (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
          stdExp (-landauGammaPhase (Module.finrank ℚ K)
            (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
          (1 + conj (EPos (conj ((σ : ℂ) - (t : ℂ) * I)))) := by
      rw [show ε⁻¹ * (cPos *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            stdExp (landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + EPos ((σ : ℂ) + (t : ℂ) * I))) =
          (ε⁻¹ * cPos) *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            stdExp (landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + EPos ((σ : ℂ) + (t : ℂ) * I)) by ring]
      simp only [map_mul, map_add, map_one, Complex.conj_ofReal, ← Complex.star_def, star_stdExp,
        hconj_s']
    rw [h1, hconj_s']
    dsimp only [cNeg, ε]
    rw [Complex.conj_conj]
    ring

private lemma inv_shift_eq_inv_im_mul {a t s₀ : ℝ} (hs₀ : |s₀| = 1) (ht : 0 < t) :
    ((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)⁻¹ =
      ((s₀ : ℂ) * I)⁻¹ * (t : ℂ)⁻¹ *
        (1 + (-(a : ℂ) / ((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs₀_ne : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    intro h0; rw [h0, abs_zero] at hs₀; norm_num at hs₀)
  have hz_ne : (a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
      add_zero, zero_im] at him
    rcases abs_eq zero_le_one |>.mp hs₀ with rfl | rfl <;> linarith
  have h1 : 1 + (-(a : ℂ) / ((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) =
      (((s₀ * t : ℝ) : ℂ) * I) / ((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) := by
    field_simp [hz_ne]
    ring
  rw [h1]
  push_cast
  field_simp [hs₀_ne, ht_ne, hz_ne]

private lemma norm_neg_div_shift_le {a t s₀ : ℝ} (hs₀ : |s₀| = 1) (ht : 0 < t) :
    ‖-(a : ℂ) / ((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ |a| / t := by
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have him : t ≤ ‖(a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I‖ := by
    have h1 := Complex.abs_im_le_norm ((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)
    have h2 : |((a : ℂ) + ((s₀ * t : ℝ) : ℂ) * I).im| = t := by
      simp [abs_mul, hs₀, abs_of_pos ht]
    rwa [h2] at h1
  exact div_le_div_of_nonneg_left (abs_nonneg _) ht him

private lemma inv_rieszDenom_asymp (m : ℕ) (a₀ b₀ s₀ : ℝ) (hs₀ : |s₀| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 1 ≤ t →
        ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 1 ≤ t →
        (rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))⁻¹ =
          ((s₀ : ℂ) * I)⁻¹ ^ (m + 1) * ((t ^ (-(m + 1 : ℝ)) : ℝ) : ℂ) *
            (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) := by
  let B : ℝ := max |a₀| |b₀| + (m : ℝ)
  have hB : 0 ≤ B := add_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (Nat.cast_nonneg _)
  let S : Set ℂ := {z : ℂ | z.re ∈ Set.Icc a₀ b₀ ∧ 1 ≤ s₀ * z.im}
  have hS_im : ∀ z ∈ S, (1 : ℝ) ≤ |z.im| := fun z hz ↦ by
    have hle : (1 : ℝ) ≤ |s₀ * z.im| := hz.2.trans (le_abs_self _)
    rwa [abs_mul, hs₀, one_mul] at hle
  have hstep : ∀ j ∈ Finset.range (m + 1),
      ∃ Eⱼ : ℂ → ℂ, (∀ z ∈ S, ‖Eⱼ z‖ ≤ B / |z.im|) ∧
        ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 1 ≤ t →
          ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I + (j : ℂ))⁻¹ =
            ((s₀ : ℂ) * I)⁻¹ * (t : ℂ)⁻¹ *
              (1 + Eⱼ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) := fun j hj ↦ by
    let Eⱼ : ℂ → ℂ := fun z ↦ -((z.re + (j : ℝ) : ℝ) : ℂ) / (z + (j : ℂ))
    refine ⟨Eⱼ, fun z hz ↦ ?_, fun σ _ t ht ↦ ?_⟩
    · have ht_pos : 0 < s₀ * z.im := lt_of_lt_of_le zero_lt_one hz.2
      have hre_abs : |z.re| ≤ max |a₀| |b₀| := abs_le.mpr
        ⟨by linarith [neg_abs_le a₀, le_max_left |a₀| |b₀|, hz.1.1],
         by linarith [le_abs_self b₀, le_max_right |a₀| |b₀|, hz.1.2]⟩
      have hj_le : (j : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
      have habs_le : |z.re + (j : ℝ)| ≤ B :=
        (abs_add_le z.re j).trans (by rw [hj_abs]; linarith)
      have hz_eq : ((z.re + (j : ℝ) : ℝ) : ℂ) + ((s₀ * (s₀ * z.im) : ℝ) : ℂ) * I =
          z + (j : ℂ) := by
        have hs₀_sq : s₀ * s₀ = 1 := by
          rcases abs_eq zero_le_one |>.mp hs₀ with rfl | rfl <;> norm_num
        apply Complex.ext
        · simp
        · simp [← mul_assoc, hs₀_sq]
      have hbd := norm_neg_div_shift_le (a := z.re + (j : ℝ)) (t := s₀ * z.im) hs₀ ht_pos
      have him_eq : s₀ * z.im = |z.im| := by
        rw [← abs_of_pos ht_pos, abs_mul, hs₀, one_mul]
      rw [hz_eq, him_eq] at hbd
      exact hbd.trans (div_le_div_of_nonneg_right habs_le (abs_nonneg _))
    · have hz_add : (σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I + (j : ℂ) =
          ((σ + (j : ℝ) : ℝ) : ℂ) + ((s₀ * t : ℝ) : ℂ) * I := by
        push_cast; ring
      have hre_eq : (((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I).re + (j : ℝ) : ℝ) = σ + (j : ℝ) := by
        simp
      have hinv := inv_shift_eq_inv_im_mul (a := σ + (j : ℝ)) hs₀ (lt_of_lt_of_le zero_lt_one ht)
      rw [← hz_add] at hinv
      simpa [Eⱼ, hre_eq] using hinv
  have hprod_aux : ∀ k : ℕ, k ≤ m + 1 →
      ∃ Cₖ : ℝ, 0 ≤ Cₖ ∧ ∃ Eₖ : ℂ → ℂ,
        (∀ z ∈ S, ‖Eₖ z‖ ≤ Cₖ / |z.im|) ∧
        ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 1 ≤ t →
          (∏ j ∈ Finset.range k, ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I + (j : ℂ)))⁻¹ =
            ((s₀ : ℂ) * I)⁻¹ ^ k * ((t : ℂ)⁻¹) ^ k *
              (1 + Eₖ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, le_rfl, fun _ ↦ 0, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨Cₖ, hCₖ, Eₖ, hEₖ_bd, hEₖ_eq⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Eⱼ, hEⱼ_bd, hEⱼ_eq⟩ := hstep k (Finset.mem_range.mpr hk)
      obtain ⟨E', hE'_bd, hE'_eq⟩ := exists_relError_prod le_rfl hCₖ hB hS_im hEₖ_bd hEⱼ_bd
      refine ⟨Cₖ + B + Cₖ * B / 1, by positivity, E', hE'_bd, fun σ hσ t ht ↦ ?_⟩
      rw [Finset.prod_range_succ, mul_inv, hEₖ_eq σ hσ t ht, hEⱼ_eq σ hσ t ht, pow_succ, pow_succ]
      calc (((s₀ : ℂ) * I)⁻¹ ^ k * ((t : ℂ)⁻¹) ^ k *
              (1 + Eₖ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) *
            (((s₀ : ℂ) * I)⁻¹ * (t : ℂ)⁻¹ *
              (1 + Eⱼ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)))
          = (((s₀ : ℂ) * I)⁻¹ ^ k * ((s₀ : ℂ) * I)⁻¹) * (((t : ℂ)⁻¹) ^ k * (t : ℂ)⁻¹) *
              ((1 + Eₖ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) *
                (1 + Eⱼ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) := by ring
        _ = _ := by rw [hE'_eq]
  obtain ⟨C, hC, E, hE_bd, hE_eq⟩ := hprod_aux (m + 1) le_rfl
  refine ⟨C, hC, E, fun σ hσ t ht ↦ ?_, fun σ hσ t ht ↦ ?_⟩
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hs₀_sq : s₀ * s₀ = 1 := by
      rcases abs_eq zero_le_one |>.mp hs₀ with rfl | rfl <;> norm_num
    have hz_mem : (σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I ∈ S := by
      refine ⟨?_, ?_⟩
      · simpa using hσ
      · simpa [← mul_assoc, hs₀_sq] using ht
    have him : |((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I).im| = t := by
      simp [abs_mul, hs₀, abs_of_pos ht_pos]
    have hbd := hE_bd _ hz_mem
    rw [him] at hbd
    exact hbd
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [rieszDenom_def, hE_eq σ hσ t ht]
    congr 1
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
    simp [Nat.cast_add, Nat.cast_one]

private lemma inv_rieszDenom_asymp_real (m : ℕ) (a₀ b₀ s₀ : ℝ) (hs₀ : |s₀| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 1 ≤ t →
        ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 1 ≤ t →
        (rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))⁻¹ =
          ((s₀ : ℂ) * I)⁻¹ ^ (m + 1) * ((t ^ (-(m + 1 : ℝ)) : ℝ) : ℂ) *
            (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) :=
  inv_rieszDenom_asymp m a₀ b₀ s₀ hs₀

private lemma exists_rayClassFeFactor_div_rieszDenom_asymp_aux (ψ : PrimitiveRayClassCharacter K)
    (m : ℕ) (a₀ b₀ : ℝ) (s₀ : ℝ) (hs₀ : |s₀| = 1)
    (h_fe : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
          c₀ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        ‖E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) /
            rieszDenom m ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I) =
          c₀ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((2 * Real.pi) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)) : ℝ) : ℂ) *
            stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) := by
  obtain ⟨T₀, hT₀, C₁, hC₁, c₁, hc₁, E₁, hE₁_bd, hE₁_eq⟩ := h_fe
  obtain ⟨C₂, hC₂, E₂, hE₂_bd, hE₂_eq⟩ := inv_rieszDenom_asymp_real m a₀ b₀ s₀ hs₀
  let S : Set ℂ := {z : ℂ | z.re ∈ Set.Icc a₀ b₀ ∧ T₀ ≤ s₀ * z.im}
  have hs₀_sq : s₀ * s₀ = 1 := by
    rcases abs_eq zero_le_one |>.mp hs₀ with rfl | rfl <;> norm_num
  have hS_im : ∀ z ∈ S, T₀ ≤ |z.im| := fun z hz ↦ by
    have hle : T₀ ≤ |s₀ * z.im| := hz.2.trans (le_abs_self _)
    rwa [abs_mul, hs₀, one_mul] at hle
  have hE₁_S : ∀ z ∈ S, ‖E₁ z‖ ≤ C₁ / |z.im| := fun z hz ↦ by
    have hz_eq : ((z.re : ℂ) + ((s₀ * (s₀ * z.im) : ℝ) : ℂ) * I) = z := by
      apply Complex.ext
      · simp
      · simp [← mul_assoc, hs₀_sq]
    have him : s₀ * z.im = |z.im| := by
      have hpos : 0 < s₀ * z.im := lt_of_lt_of_le zero_lt_one (hT₀.trans hz.2)
      rw [← abs_of_pos hpos, abs_mul, hs₀, one_mul]
    have hbd := hE₁_bd z.re hz.1 (s₀ * z.im) hz.2
    rwa [hz_eq, him] at hbd
  have hE₂_S : ∀ z ∈ S, ‖E₂ z‖ ≤ C₂ / |z.im| := fun z hz ↦ by
    have hz_eq : ((z.re : ℂ) + ((s₀ * (s₀ * z.im) : ℝ) : ℂ) * I) = z := by
      apply Complex.ext
      · simp
      · simp [← mul_assoc, hs₀_sq]
    have him : s₀ * z.im = |z.im| := by
      have hpos : 0 < s₀ * z.im := lt_of_lt_of_le zero_lt_one (hT₀.trans hz.2)
      rw [← abs_of_pos hpos, abs_mul, hs₀, one_mul]
    have hbd := hE₂_bd z.re hz.1 (s₀ * z.im) (hT₀.trans hz.2)
    rwa [hz_eq, him] at hbd
  obtain ⟨E, hE_bd, hE_eq⟩ := exists_relError_prod hT₀ hC₁.le hC₂ hS_im hE₁_S hE₂_S
  let C : ℝ := C₁ + C₂ + C₁ * C₂ / T₀ + 1
  have hC : 0 < C := by positivity
  let c₀ : ℂ := c₁ * ((s₀ : ℂ) * I)⁻¹ ^ (m + 1)
  have hc₀ : ‖c₀‖ = 1 := by
    have hsI : ‖((s₀ : ℂ) * I)‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, hs₀, mul_one]
    dsimp [c₀]
    rw [norm_mul, norm_pow, norm_inv, hc₁, hsI, inv_one, one_pow, mul_one]
  refine ⟨T₀, hT₀, C, hC, c₀, hc₀, E, fun σ hσ t ht ↦ ?_, fun σ hσ t ht ↦ ?_⟩
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT₀.trans ht)
    have hz_mem : (σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I ∈ S := by
      refine ⟨?_, ?_⟩
      · simpa using hσ
      · simpa [← mul_assoc, hs₀_sq] using ht
    have him : |((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I).im| = t := by
      simp [abs_mul, hs₀, abs_of_pos ht_pos]
    have hbd := hE_bd _ hz_mem
    rw [him] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (by dsimp [C]; linarith) ht_pos.le)
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT₀.trans ht)
    have ht1 : 1 ≤ t := hT₀.trans ht
    rw [div_eq_mul_inv, hE₁_eq σ hσ t ht, hE₂_eq σ hσ t ht1]
    have ht_split : (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
          ((t ^ (-(m + 1 : ℝ)) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
          ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      rw [Real.div_rpow ht_pos.le h2pi_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg h2pi_pos.le, neg_mul, mul_comm (t ^ _), mul_assoc,
        ← Real.rpow_add ht_pos, ← sub_eq_add_neg]
    calc (c₁ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E₁ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) *
          (((s₀ : ℂ) * I)⁻¹ ^ (m + 1) * ((t ^ (-(m + 1 : ℝ)) : ℝ) : ℂ) *
            (1 + E₂ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)))
        = (c₁ * ((s₀ : ℂ) * I)⁻¹ ^ (m + 1)) *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            ((((t / (2 * Real.pi)) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
              ((t ^ (-(m + 1 : ℝ)) : ℝ) : ℂ)) *
            stdExp (s₀ * landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            ((1 + E₁ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I)) *
              (1 + E₂ ((σ : ℂ) + ((s₀ * t : ℝ) : ℂ) * I))) := by ring
      _ = _ := by
          rw [ht_split, hE_eq]
          dsimp [c₀]
          ring

/-- **Uniform Stirling phase asymptotic for $W_\psi(\sigma + i t) / P_m(\sigma + i t)$** in the
upper half-plane on compact vertical strips $\sigma \in [a_0, b_0]$. -/
theorem exists_rayClassFeFactor_div_rieszDenom_asymp_pos
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) (a₀ b₀ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t → ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I) /
            rieszDenom m ((σ : ℂ) + (t : ℂ) * I) =
          c₀ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((2 * Real.pi) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)) : ℝ) : ℂ) *
            stdExp (landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E ((σ : ℂ) + (t : ℂ) * I)) := by
  simpa using exists_rayClassFeFactor_div_rieszDenom_asymp_aux ψ m a₀ b₀ 1 (by norm_num)
    (by simpa using exists_rayClassFeFactor_asymp_pos ψ a₀ b₀)

/-- **Uniform Stirling phase asymptotic for $W_\psi(\sigma - i t) / P_m(\sigma - i t)$** in the
lower half-plane on compact vertical strips $\sigma \in [a_0, b_0]$. -/
theorem exists_rayClassFeFactor_div_rieszDenom_asymp_neg
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) (a₀ b₀ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ E : ℂ → ℂ,
      (∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t → ‖E ((σ : ℂ) - (t : ℂ) * I)‖ ≤ C / t) ∧
      ∀ σ ∈ Set.Icc a₀ b₀, ∀ t : ℝ, T₀ ≤ t →
        (rayClassLFunctionData ψ).feFactor ((σ : ℂ) - (t : ℂ) * I) /
            rieszDenom m ((σ : ℂ) - (t : ℂ) * I) =
          c₀ *
            ((((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) ^ (1 / 2 - σ) : ℝ) *
            (((2 * Real.pi) ^ (-(Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) : ℝ) : ℂ) *
            ((t ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ) - (m + 1 : ℝ)) : ℝ) : ℂ) *
            stdExp (-landauGammaPhase (Module.finrank ℚ K)
              (((rayClassLFunctionData ψ).conductor : ℕ) : ℝ) 1 t) *
            (1 + E ((σ : ℂ) - (t : ℂ) * I)) := by
  simpa [sub_eq_add_neg, neg_mul] using
    exists_rayClassFeFactor_div_rieszDenom_asymp_aux ψ m a₀ b₀ (-1) (by norm_num)
      (by simpa [sub_eq_add_neg, neg_mul] using exists_rayClassFeFactor_asymp_neg ψ a₀ b₀)

end Asymptotic

end PaperLib.LSeries
