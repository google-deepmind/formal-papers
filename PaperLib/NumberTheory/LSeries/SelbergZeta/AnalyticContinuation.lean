/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Basic
public import PaperLib.NumberTheory.SelbergZeta.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
import PaperLib.NumberTheory.LSeries.SelbergZeta.TraceFormula
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Entire Continuation and Functional Equation of the Selberg Zeta Function

Starting from the real-axis Selberg resolvent trace formula
(`PaperLib.NumberTheory.SelbergZeta.selberg_resolvent_trace_formula`) and the discrete Laplacian
spectrum (`AutomorphicSpectrum Γ`), this module constructs an explicit entire candidate for the
Selberg zeta function `selbergZeta Γ` of a cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`
as the product of:
1. a quadratic exponential factor `exp (c * s * (s - 1))`,
2. the Barnes double-gamma archimedean factor `selbergGammaFactor s ^ (2 * (g - 1))`,
3. the simple zero factor `s * (s - 1)` corresponding to the constant eigenfunction `λ₀ = 0`, and
4. a Weierstrass canonical product of genus `1` over all positive Laplace eigenvalues `λ_i > 0`.

Comparing logarithmic derivatives on `(1, ∞)` via the resolvent trace formula and applying the
identity theorem on `{s : ℂ | 1 < s.re}` identifies `selbergZeta Γ` with this entire product,
yielding entire continuation, Euler-product agreement, simplicity of the zero at `s = 1`, and
Selberg's phase-integral functional equation on `0 < Re(s) < 1`.

## Main results

- `selbergZeta_entire_continuation_and_functionalEquation`: for every cocompact torsion-free
  Fuchsian group `Γ ≤ PSL(2, ℝ)`, proves simultaneously that `selbergZeta Γ` is entire, equals
  `selbergEulerProduct Γ` on `{1 < s.re}`, has `analyticOrderAt (selbergZeta Γ) 1 = 1`, and
  satisfies `selbergZeta Γ (1 - s) = selbergZeta Γ s * exp ((4 - 4g) * selbergPhaseIntegral s)`
  on `{0 < s.re < 1}`.

## References

- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87,
  DOI `10.18311/jims/1956/16985`.
- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 2, Theorems 4.11–4.12.
- M. Kurokawa and S. Koyama, *Multiple sine functions*, Forum Math. **15** (2003), 839–876.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Set TauCeti.Fuchsian
open scoped MatrixGroups

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Archimedean Barnes Double-Gamma Factor -/

private noncomputable def selbergGammaFactor (s : ℂ) : ℂ :=
  Complex.exp (-(s - 1 / 2) * Complex.log (2 * (Real.pi : ℂ))) *
    AutomorphicForm.barnesG s * AutomorphicForm.barnesG (s + 1)

private theorem differentiable_selbergGammaFactor : Differentiable ℂ selbergGammaFactor := by
  unfold selbergGammaFactor
  have h1 : Differentiable ℂ
      (fun s : ℂ ↦ Complex.exp (-(s - 1 / 2) * Complex.log (2 * (Real.pi : ℂ)))) :=
    Complex.differentiable_exp.comp
      (((differentiable_id.sub_const (1 / 2 : ℂ)).neg).mul_const _)
  have h2 : Differentiable ℂ (fun s : ℂ ↦ AutomorphicForm.barnesG (s + 1)) :=
    AutomorphicForm.differentiable_barnesG.comp (differentiable_id.add_const (1 : ℂ))
  exact (h1.mul AutomorphicForm.differentiable_barnesG).mul h2

private theorem selbergGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    selbergGammaFactor s ≠ 0 := by
  unfold selbergGammaFactor
  have hs1 : 0 < (s + 1).re := by simp; linarith
  exact mul_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (AutomorphicForm.barnesG_ne_zero_of_re_pos hs))
    (AutomorphicForm.barnesG_ne_zero_of_re_pos hs1)

private theorem logDeriv_selbergGammaFactor {s : ℂ} (hs : 0 < s.re) :
    logDeriv selbergGammaFactor s = (2 * s - 1) * (Complex.digamma s - 1) := by
  set c : ℂ := Complex.log (2 * (Real.pi : ℂ))
  set f₁ : ℂ → ℂ := fun z ↦ Complex.exp (-(z - 1 / 2) * c)
  set f₂ : ℂ → ℂ := AutomorphicForm.barnesG
  set f₃ : ℂ → ℂ := fun z ↦ AutomorphicForm.barnesG (z + 1)
  have hf₁ : DifferentiableAt ℂ f₁ s :=
    (Complex.differentiable_exp.comp
      (((differentiable_id.sub_const (1 / 2 : ℂ)).neg).mul_const c)) s
  have hf₂ : DifferentiableAt ℂ f₂ s := AutomorphicForm.differentiable_barnesG s
  have hf₃ : DifferentiableAt ℂ f₃ s :=
    (AutomorphicForm.differentiable_barnesG.comp (differentiable_id.add_const (1 : ℂ))) s
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hne₁ : f₁ s ≠ 0 := Complex.exp_ne_zero _
  have hne₂ : f₂ s ≠ 0 := AutomorphicForm.barnesG_ne_zero_of_re_pos hs
  have hne₃ : f₃ s ≠ 0 := AutomorphicForm.barnesG_ne_zero_of_re_pos hs1
  have hdef : selbergGammaFactor = fun z ↦ (f₁ z * f₂ z) * f₃ z := rfl
  rw [hdef,
    logDeriv_fun_mul (f := fun z ↦ f₁ z * f₂ z) (g := f₃) s
      (mul_ne_zero hne₁ hne₂) hne₃ (hf₁.fun_mul hf₂) hf₃,
    logDeriv_fun_mul (f := f₁) (g := f₂) s hne₁ hne₂ hf₁ hf₂]
  have hld₁ : logDeriv f₁ s = -c := by
    have hd : HasDerivAt f₁ (f₁ s * (-c)) s := by
      have hlin : HasDerivAt (fun z : ℂ ↦ -(z - 1 / 2) * c) (-c) s := by
        simpa using (((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).neg).mul_const c
      simpa only [f₁] using hlin.cexp
    rw [logDeriv_apply, hd.deriv]
    field_simp [hne₁]
  have hld₃ : logDeriv f₃ s = logDeriv AutomorphicForm.barnesG (1 + s) := by
    have hcomp := logDeriv_fun_comp (f := AutomorphicForm.barnesG) (g := fun z : ℂ ↦ z + 1)
      (AutomorphicForm.differentiable_barnesG (s + 1)) (differentiableAt_fun_id.add_const (1 : ℂ))
    simp only [deriv_add_const', deriv_id'', mul_one, add_comm s 1] at hcomp
    exact hcomp
  have hnonpole : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hld₁, hld₃, add_assoc, AutomorphicForm.logDeriv_barnesG_add_shift hnonpole]
  dsimp only [c]
  ring

private theorem normGammaTwo_mul_add_one_eq (s : ℂ) :
    Complex.normGammaTwo s * Complex.normGammaTwo (s + 1) =
      Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) / selbergGammaFactor s := by
  rw [Complex.normGammaTwo_def s, Complex.normGammaTwo_def (s + 1), add_sub_cancel_right]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  rw [Complex.cpow_def_of_ne_zero h2pi, Complex.cpow_def_of_ne_zero h2pi]
  unfold selbergGammaFactor
  have hexp_mul :
      Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * ((s - 1) / 2)) *
        Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (s / 2)) =
      (Complex.exp (-(s - 1 / 2) * Complex.log (2 * (Real.pi : ℂ))))⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    ring
  have hzeta :
      Complex.exp (deriv riemannZeta (-1 : ℂ)) * Complex.exp (deriv riemannZeta (-1 : ℂ)) =
        Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc Complex.exp (deriv riemannZeta (-1 : ℂ)) *
          (Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * ((s - 1) / 2)) /
            AutomorphicForm.barnesG s) *
        (Complex.exp (deriv riemannZeta (-1 : ℂ)) *
          (Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (s / 2)) /
            AutomorphicForm.barnesG (s + 1)))
      = (Complex.exp (deriv riemannZeta (-1 : ℂ)) * Complex.exp (deriv riemannZeta (-1 : ℂ))) *
          ((Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * ((s - 1) / 2)) *
            Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (s / 2))) /
            (AutomorphicForm.barnesG s * AutomorphicForm.barnesG (s + 1))) := by ring
    _ = Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) *
          ((Complex.exp (-(s - 1 / 2) * Complex.log (2 * (Real.pi : ℂ))))⁻¹ /
            (AutomorphicForm.barnesG s * AutomorphicForm.barnesG (s + 1))) := by
        rw [hzeta, hexp_mul]
    _ = Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) /
          (Complex.exp (-(s - 1 / 2) * Complex.log (2 * (Real.pi : ℂ))) *
            AutomorphicForm.barnesG s * AutomorphicForm.barnesG (s + 1)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

private theorem selbergGammaFactor_one_sub_pow (n : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    selbergGammaFactor (1 - s) ^ n =
      selbergGammaFactor s ^ n * Complex.exp ((-2 * (n : ℂ)) * Complex.selbergPhaseIntegral s) := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hFs : selbergGammaFactor s ≠ 0 := selbergGammaFactor_ne_zero_of_re_pos h0
  have hF1s : selbergGammaFactor (1 - s) ≠ 0 := selbergGammaFactor_ne_zero_of_re_pos h1s
  have hratio := Complex.exp_mul_selbergPhaseIntegral_eq_normGammaTwo_ratio (n : ℤ) h0 h1
  simp only [Int.cast_natCast, zpow_natCast] at hratio
  rw [hratio, normGammaTwo_mul_add_one_eq s,
    show (2 : ℂ) - s = (1 - s) + 1 by ring, normGammaTwo_mul_add_one_eq (1 - s)]
  have hexp_ne : Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hdiv :
      (Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) / selbergGammaFactor s) ^ n /
        (Complex.exp (2 * deriv riemannZeta (-1 : ℂ)) / selbergGammaFactor (1 - s)) ^ n =
      selbergGammaFactor (1 - s) ^ n / selbergGammaFactor s ^ n := by
    rw [div_pow, div_pow]
    field_simp [pow_ne_zero n hexp_ne, pow_ne_zero n hFs, pow_ne_zero n hF1s]
  rw [hdiv]
  field_simp [pow_ne_zero n hFs]

/-! ### 2. Spectral Weierstrass Product -/

private noncomputable def spectralFactor (lam : ℝ) (s : ℂ) : ℂ :=
  (1 + s * (s - 1) / (lam : ℂ)) * Complex.exp (-(s * (s - 1)) / (lam : ℂ))

private theorem differentiable_spectralFactor (lam : ℝ) :
    Differentiable ℂ (spectralFactor lam) := by
  unfold spectralFactor
  have hq : Differentiable ℂ (fun s : ℂ ↦ s * (s - 1)) :=
    differentiable_id.mul (differentiable_id.sub_const 1)
  exact ((differentiable_const 1).add (hq.div_const _)).mul
    (Complex.differentiable_exp.comp (hq.neg.div_const _))

private theorem spectralFactor_one_sub (lam : ℝ) (s : ℂ) :
    spectralFactor lam (1 - s) = spectralFactor lam s := by
  unfold spectralFactor
  have h : (1 - s) * (1 - s - 1) = s * (s - 1) := by ring
  rw [h]

private theorem norm_one_add_mul_exp_neg_sub_one_le (w : ℂ) :
    ‖(1 + w) * Complex.exp (-w) - 1‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  let h : ℝ → ℂ := fun t ↦ (1 + (t : ℂ) * w) * Complex.exp (-((t : ℂ) * w))
  let h' : ℝ → ℂ := fun t ↦ -(t : ℂ) * w ^ 2 * Complex.exp (-((t : ℂ) * w))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t _ ↦ by
    have hd_tw : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w) w t := hd_tw.const_add (1 : ℂ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) * w)))
        (Complex.exp (-((t : ℂ) * w)) * (-w)) t := hd_tw.neg.cexp
    convert hd1.mul hd2 using 1
    dsimp only [h']
    ring
  have hcont : ContinuousOn h' (Set.uIcc (0 : ℝ) 1) := by
    have hc : Continuous h' :=
      ((Complex.continuous_ofReal.neg.mul continuous_const).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg))
    exact hc.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hh1 : h 1 = (1 + w) * Complex.exp (-w) := by simp [h]
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh1, hh0] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖h' t‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only [h']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      norm_pow, Complex.norm_exp]
    have hre_le : (-((t : ℂ) * w)).re ≤ ‖w‖ := by
      calc (-((t : ℂ) * w)).re ≤ ‖-((t : ℂ) * w)‖ := Complex.re_le_norm _
        _ = t * ‖w‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    have hexp_le : Real.exp (-((t : ℂ) * w)).re ≤ Real.exp ‖w‖ := Real.exp_le_exp.2 hre_le
    have htw2 : t * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg ‖w‖]
    calc t * ‖w‖ ^ 2 * Real.exp (-((t : ℂ) * w)).re
        ≤ ‖w‖ ^ 2 * Real.exp (-((t : ℂ) * w)).re :=
          mul_le_mul_of_nonneg_right htw2 (Real.exp_pos _).le
      _ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg ‖w‖)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbd
  simpa only [sub_zero, abs_one, mul_one] using hint

private noncomputable def spectralIdxEmb {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) :
    {i : spec.Index // i ≠ spec.zeroIdx} → ℕ :=
  (@exists_injective_nat {i : spec.Index // i ≠ spec.zeroIdx}
    (@Subtype.countable spec.Index spec.countable (· ≠ spec.zeroIdx))).choose

private theorem spectralIdxEmb_injective {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) :
    Function.Injective (spectralIdxEmb spec) :=
  (@exists_injective_nat {i : spec.Index // i ≠ spec.zeroIdx}
    (@Subtype.countable spec.Index spec.countable (· ≠ spec.zeroIdx))).choose_spec

private noncomputable def spectralEigenOpt {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (n : ℕ) : Option {i : spec.Index // i ≠ spec.zeroIdx} :=
  @dite _ (∃ j : {i : spec.Index // i ≠ spec.zeroIdx}, spectralIdxEmb spec j = n)
    (Classical.propDecidable _)
    (fun h ↦ some h.choose)
    (fun _ ↦ none)

private theorem spectralEigenOpt_apply_emb {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (j : {i : spec.Index // i ≠ spec.zeroIdx}) :
    spectralEigenOpt spec (spectralIdxEmb spec j) = some j := by
  unfold spectralEigenOpt
  have hex : ∃ k : {i : spec.Index // i ≠ spec.zeroIdx},
      spectralIdxEmb spec k = spectralIdxEmb spec j := ⟨j, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex), spectralIdxEmb_injective spec hex.choose_spec]

private theorem spectralEigenOpt_eq_none {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {n : ℕ} (hn : n ∉ Set.range (spectralIdxEmb spec)) :
    spectralEigenOpt spec n = none := by
  unfold spectralEigenOpt
  have hneg : ¬ ∃ j : {i : spec.Index // i ≠ spec.zeroIdx}, spectralIdxEmb spec j = n :=
    fun ⟨j, hj⟩ ↦ hn ⟨j, hj⟩
  rw [dite_eq_right_of_eq_false (eq_false hneg)]

private noncomputable def spectralTerm {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (n : ℕ) (s : ℂ) : ℂ :=
  match spectralEigenOpt spec n with
  | some j => spectralFactor (spec.eigenvalue j.val) s
  | none => 1

private theorem differentiable_spectralTerm {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (n : ℕ) :
    Differentiable ℂ (spectralTerm spec n) := by
  unfold spectralTerm
  cases spectralEigenOpt spec n with
  | some j => exact differentiable_spectralFactor (spec.eigenvalue j.val)
  | none => exact differentiable_const 1

private theorem spectralTerm_one_sub {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (n : ℕ) (s : ℂ) :
    spectralTerm spec n (1 - s) = spectralTerm spec n s := by
  unfold spectralTerm
  cases spectralEigenOpt spec n with
  | some j => exact spectralFactor_one_sub (spec.eigenvalue j.val) s
  | none => rfl

private theorem spectralTerm_locally_summable {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖spectralTerm spec n z - 1‖ ≤ u n := by
  intro R hR
  obtain ⟨δ, hδ_pos, hδ⟩ := spec.exists_spectral_gap
  set M : ℝ := R * (R + 1)
  have hM_nonneg : 0 ≤ M := by positivity
  set C : ℝ := M ^ 2 * Real.exp (M / δ)
  let uBase : ℕ → ℝ := fun n ↦
    match spectralEigenOpt spec n with
    | some j => (spec.eigenvalue j.val)⁻¹ ^ 2
    | none => 0
  have huBase_sum : Summable uBase := by
    have hcomp : (uBase ∘ spectralIdxEmb spec) =
        fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦ (spec.eigenvalue j.val)⁻¹ ^ 2 := by
      funext j
      dsimp only [Function.comp_apply, uBase]
      rw [spectralEigenOpt_apply_emb spec j]
    have hzero : ∀ n ∉ Set.range (spectralIdxEmb spec), uBase n = 0 := fun n hn ↦ by
      dsimp only [uBase]
      rw [spectralEigenOpt_eq_none spec hn]
    rw [← (spectralIdxEmb_injective spec).summable_iff hzero, hcomp]
    exact spec.summable_inv_sq_ne
  refine ⟨fun n ↦ C * uBase n, huBase_sum.mul_left C, Eventually.of_forall fun n z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  unfold spectralTerm
  dsimp only [uBase]
  cases h : spectralEigenOpt spec n with
  | none => simp
  | some j =>
    set lam : ℝ := spec.eigenvalue j.val
    have hlam_ge : δ ≤ lam := hδ j.val j.property
    have hlam_pos : 0 < lam := lt_of_lt_of_le hδ_pos hlam_ge
    have hq_le : ‖z * (z - 1)‖ ≤ M := by
      have hz1 : ‖z - 1‖ ≤ R + 1 := by
        calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
          _ = ‖z‖ + 1 := by rw [norm_one]
          _ ≤ R + 1 := by linarith
      calc ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul _ _
        _ ≤ R * (R + 1) := mul_le_mul hz hz1 (norm_nonneg _) hR.le
    set w : ℂ := z * (z - 1) / (lam : ℂ)
    have hw_norm : ‖w‖ = ‖z * (z - 1)‖ * lam⁻¹ := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, div_eq_mul_inv]
    have hw_le : ‖w‖ ≤ M / δ := by
      rw [hw_norm, div_eq_mul_inv]
      exact mul_le_mul hq_le (inv_anti₀ hδ_pos hlam_ge) (inv_nonneg.2 hlam_pos.le) hM_nonneg
    have hmain : ‖spectralFactor lam z - 1‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
      have hsf : spectralFactor lam z = (1 + w) * Complex.exp (-w) := by
        unfold spectralFactor
        dsimp only [w]
        rw [neg_div]
      rw [hsf]
      exact norm_one_add_mul_exp_neg_sub_one_le w
    calc ‖spectralFactor lam z - 1‖
        ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := hmain
      _ ≤ (M * lam⁻¹) ^ 2 * Real.exp (M / δ) := by
          have hw1 : ‖w‖ ≤ M * lam⁻¹ := by
            rw [hw_norm]
            exact mul_le_mul_of_nonneg_right hq_le (inv_nonneg.2 hlam_pos.le)
          have hw2 : ‖w‖ ^ 2 ≤ (M * lam⁻¹) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg w) hw1 2
          exact mul_le_mul hw2 (Real.exp_le_exp.2 hw_le) (Real.exp_pos _).le (sq_nonneg _)
      _ = C * (lam⁻¹ ^ 2) := by dsimp only [C]; ring

private noncomputable def spectralProduct {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (s : ℂ) : ℂ :=
  ∏' n : ℕ, spectralTerm spec n s

private theorem differentiable_spectralProduct {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) :
    Differentiable ℂ (spectralProduct spec) :=
  AutomorphicForm.differentiable_tprod_of_locally_summable
    (differentiable_spectralTerm spec) (spectralTerm_locally_summable spec)

private theorem spectralProduct_one_sub {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (s : ℂ) :
    spectralProduct spec (1 - s) = spectralProduct spec s := by
  unfold spectralProduct
  exact tprod_congr fun n ↦ spectralTerm_one_sub spec n s

private theorem spectralTerm_ne_zero_ofReal {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 ≤ s) (n : ℕ) :
    spectralTerm spec n (s : ℂ) ≠ 0 := by
  unfold spectralTerm
  cases spectralEigenOpt spec n with
  | none => exact one_ne_zero
  | some j =>
    unfold spectralFactor
    set lam : ℝ := spec.eigenvalue j.val
    have hlam : 0 < lam := spec.eigenvalue_pos_of_ne j.property
    have hpos : 0 < 1 + s * (s - 1) / lam := by
      have h1 : 0 ≤ s * (s - 1) / lam := div_nonneg (mul_nonneg (by linarith) (by linarith)) hlam.le
      linarith
    have hne1 : (1 : ℂ) + (s : ℂ) * ((s : ℂ) - 1) / (lam : ℂ) ≠ 0 := by
      have heq : ((1 + s * (s - 1) / lam : ℝ) : ℂ) =
          (1 : ℂ) + (s : ℂ) * ((s : ℂ) - 1) / (lam : ℂ) := by push_cast; rfl
      rw [← heq]
      exact Complex.ofReal_ne_zero.2 hpos.ne'
    exact mul_ne_zero hne1 (Complex.exp_ne_zero _)

private theorem spectralProduct_ne_zero_ofReal {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 ≤ s) :
    spectralProduct spec (s : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ :=
    (AutomorphicForm.tprod_eq_zero_iff_of_locally_summable
      (spectralTerm_locally_summable spec) (s : ℂ)).1 h0
  exact spectralTerm_ne_zero_ofReal spec hs n hn

private theorem logDeriv_spectralFactor_ofReal {lam s : ℝ} (hlam : 0 < lam) (hs : 1 ≤ s) :
    logDeriv (spectralFactor lam) (s : ℂ) =
      (((2 * s - 1) * ((lam + s * (s - 1))⁻¹ - lam⁻¹) : ℝ) : ℂ) := by
  set f₁ : ℂ → ℂ := fun z ↦ 1 + z * (z - 1) / (lam : ℂ)
  set f₂ : ℂ → ℂ := fun z ↦ Complex.exp (-(z * (z - 1)) / (lam : ℂ))
  have hd_id : HasDerivAt (fun z : ℂ ↦ z) 1 (s : ℂ) := hasDerivAt_id (s : ℂ)
  have hq : HasDerivAt (fun z : ℂ ↦ z * (z - 1)) (2 * (s : ℂ) - 1) (s : ℂ) := by
    have h := hd_id.fun_mul (hd_id.sub_const 1)
    convert h using 1
    ring
  have hd₁ : HasDerivAt f₁ ((2 * (s : ℂ) - 1) / (lam : ℂ)) (s : ℂ) :=
    (hq.div_const (lam : ℂ)).const_add 1
  have hd₂ : HasDerivAt f₂ (f₂ (s : ℂ) * (-(2 * (s : ℂ) - 1) / (lam : ℂ))) (s : ℂ) := by
    simpa only [f₂] using (hq.fun_neg.div_const (lam : ℂ)).cexp
  have hden_pos : 0 < lam + s * (s - 1) := by nlinarith
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
  have hden_c : (lam : ℂ) + (s : ℂ) * ((s : ℂ) - 1) ≠ 0 := by
    have heq : ((lam + s * (s - 1) : ℝ) : ℂ) = (lam : ℂ) + (s : ℂ) * ((s : ℂ) - 1) := by
      push_cast; rfl
    rw [← heq]
    exact Complex.ofReal_ne_zero.2 hden_pos.ne'
  have hne₁ : f₁ (s : ℂ) ≠ 0 := by
    dsimp only [f₁]
    have h : (1 : ℂ) + (s : ℂ) * ((s : ℂ) - 1) / (lam : ℂ) =
        ((lam : ℂ) + (s : ℂ) * ((s : ℂ) - 1)) / (lam : ℂ) := by
      field_simp [hlam_c]
    rw [h]
    exact div_ne_zero hden_c hlam_c
  have hne₂ : f₂ (s : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hdef : spectralFactor lam = fun z ↦ f₁ z * f₂ z := rfl
  rw [hdef, logDeriv_fun_mul (f := f₁) (g := f₂) (s : ℂ) hne₁ hne₂
    hd₁.differentiableAt hd₂.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd₁.deriv, hd₂.deriv]
  dsimp only [f₁]
  push_cast
  field_simp [hlam_c, hden_c, hne₂]
  ring

private theorem summable_inv_add_sub_inv_ne {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 ≤ s) :
    Summable fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦
      (spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹ := by
  refine (spec.summable_inv_sq_ne.mul_left (s * (s - 1))).of_norm_bounded fun j ↦ ?_
  set lam : ℝ := spec.eigenvalue j.val
  have hlam : 0 < lam := spec.eigenvalue_pos_of_ne j.property
  have hq : 0 ≤ s * (s - 1) := mul_nonneg (by linarith) (by linarith)
  have hden : 0 < lam + s * (s - 1) := by linarith
  have hsub : (lam + s * (s - 1))⁻¹ - lam⁻¹ = -(s * (s - 1)) / (lam * (lam + s * (s - 1))) := by
    field_simp [hlam.ne', hden.ne']
    ring
  rw [Real.norm_eq_abs, hsub, abs_div, abs_neg, abs_of_nonneg hq,
    abs_of_pos (mul_pos hlam hden)]
  have hle : lam * lam ≤ lam * (lam + s * (s - 1)) := by nlinarith
  calc s * (s - 1) / (lam * (lam + s * (s - 1)))
      ≤ s * (s - 1) / (lam * lam) :=
        div_le_div_of_nonneg_left hq (mul_pos hlam hlam) hle
    _ = s * (s - 1) * lam⁻¹ ^ 2 := by
        field_simp [hlam.ne']

private theorem logDeriv_spectralProduct_ofReal {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 < s) :
    logDeriv (spectralProduct spec) (s : ℂ) =
      (((2 * s - 1) *
        ∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
          ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) : ℝ) : ℂ) := by
  have hs1 : 1 ≤ s := hs.le
  have hterm_ld : ∀ n : ℕ, logDeriv (spectralTerm spec n) (s : ℂ) =
      match spectralEigenOpt spec n with
      | some j =>
        (((2 * s - 1) *
          ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) : ℝ) : ℂ)
      | none => 0 := fun n ↦ by
    unfold spectralTerm
    cases spectralEigenOpt spec n with
    | none => simp only [logDeriv_const, Pi.zero_apply]
    | some j => exact logDeriv_spectralFactor_ofReal (spec.eigenvalue_pos_of_ne j.property) hs1
  have hsum_j : Summable fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦
      (((2 * s - 1) *
        ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable ((summable_inv_add_sub_inv_ne spec hs1).mul_left (2 * s - 1))
  have hzero : ∀ n ∉ Set.range (spectralIdxEmb spec),
      logDeriv (spectralTerm spec n) (s : ℂ) = 0 := fun n hn ↦ by
    rw [hterm_ld, spectralEigenOpt_eq_none spec hn]
  have hcomp : (fun n ↦ logDeriv (spectralTerm spec n) (s : ℂ)) ∘ spectralIdxEmb spec =
      fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦
        (((2 * s - 1) *
          ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) : ℝ) : ℂ) := by
    funext j
    dsimp only [Function.comp_apply]
    rw [hterm_ld, spectralEigenOpt_apply_emb spec j]
  have hsum_n : Summable fun n : ℕ ↦ logDeriv (spectralTerm spec n) (s : ℂ) := by
    rw [← (spectralIdxEmb_injective spec).summable_iff hzero, hcomp]
    exact hsum_j
  unfold spectralProduct
  rw [AutomorphicForm.logDeriv_tprod_of_locally_summable
    (differentiable_spectralTerm spec) (spectralTerm_locally_summable spec)
    (spectralTerm_ne_zero_ofReal spec hs1) hsum_n]
  have hsupp : Function.support (fun n : ℕ ↦ logDeriv (spectralTerm spec n) (s : ℂ)) ⊆
      Set.range (spectralIdxEmb spec) := fun n hn ↦ by
    by_contra hnot
    exact hn (hzero n hnot)
  rw [← (spectralIdxEmb_injective spec).tsum_eq hsupp]
  change (∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
      ((fun n ↦ logDeriv (spectralTerm spec n) (s : ℂ)) ∘ spectralIdxEmb spec) j) = _
  rw [hcomp, ← Complex.ofReal_tsum, tsum_mul_left]

/-! ### 3. Entire Candidate, Logarithmic-Derivative Matching, and Identity Theorem -/

private noncomputable def selbergQuadConst (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) : ℝ :=
  (3 : ℝ)⁻¹ * (logDeriv (selbergEulerProduct Γ) (2 : ℂ)).re +
    (2 * (surfaceGenus Γ : ℝ) - 2) * (1 - Real.digamma 2) - (2 : ℝ)⁻¹ -
    ∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
      ((spec.eigenvalue j.val + 2)⁻¹ - (spec.eigenvalue j.val)⁻¹)

private noncomputable def selbergRawCandidate (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (s : ℂ) : ℂ :=
  Complex.exp ((selbergQuadConst Γ spec : ℂ) * (s * (s - 1))) *
    selbergGammaFactor s ^ (2 * (surfaceGenus Γ - 1)) *
    (s * (s - 1)) *
    spectralProduct spec s

private noncomputable def selbergCandidate (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) (s : ℂ) : ℂ :=
  (selbergEulerProduct Γ 2 / selbergRawCandidate Γ spec 2) * selbergRawCandidate Γ spec s

private theorem differentiable_selbergRawCandidate (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ) :
    Differentiable ℂ (selbergRawCandidate Γ spec) := by
  unfold selbergRawCandidate
  have hq : Differentiable ℂ (fun s : ℂ ↦ s * (s - 1)) :=
    differentiable_id.mul (differentiable_id.sub_const 1)
  exact (((Complex.differentiable_exp.comp (hq.const_mul _)).mul
    (differentiable_selbergGammaFactor.pow _)).mul hq).mul
    (differentiable_spectralProduct spec)

private theorem differentiable_selbergCandidate (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ) :
    Differentiable ℂ (selbergCandidate Γ spec) :=
  (differentiable_selbergRawCandidate Γ spec).const_mul _

private theorem selbergRawCandidate_ne_zero_ofReal (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 < s) :
    selbergRawCandidate Γ spec (s : ℂ) ≠ 0 := by
  unfold selbergRawCandidate
  have hs0 : 0 < (s : ℂ).re := by simp; linarith
  have hq : (s : ℂ) * ((s : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith))
      (sub_ne_zero.2 (by exact_mod_cast hs.ne'))
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (Complex.exp_ne_zero _)
        (pow_ne_zero _ (selbergGammaFactor_ne_zero_of_re_pos hs0)))
      hq)
    (spectralProduct_ne_zero_ofReal spec hs.le)

private theorem tsum_resolvent_diff_split {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 < s) :
    (∑' i : spec.Index, ((spec.eigenvalue i + s * (s - 1))⁻¹ - (spec.eigenvalue i + 2)⁻¹)) =
      ((s * (s - 1))⁻¹ - (2 : ℝ)⁻¹) +
        (∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
          ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹)) -
        (∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
          ((spec.eigenvalue j.val + 2)⁻¹ - (spec.eigenvalue j.val)⁻¹)) := by
  set f : spec.Index → ℝ := fun i ↦
    (spec.eigenvalue i + s * (s - 1))⁻¹ - (spec.eigenvalue i + 2)⁻¹
  have hf_sum : Summable f := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    rcases lt_trichotomy s 2 with hlt | rfl | hgt
    · refine (spec.summable_resolvent_diff hs h2 hlt).congr fun i ↦ ?_
      dsimp only [f]
      norm_num
    · have : f = fun _ ↦ 0 := funext fun i ↦ by dsimp only [f]; norm_num
      rw [this]
      exact summable_zero
    · have h := (spec.summable_resolvent_diff h2 hs hgt).neg
      refine h.congr fun i ↦ ?_
      dsimp only [f]
      norm_num
  have hs1 : Summable (f ∘ (↑) : ({spec.zeroIdx} : Set spec.Index) → ℝ) := hf_sum.subtype _
  have hs2 : Summable (f ∘ (↑) : ↑({spec.zeroIdx} : Set spec.Index)ᶜ → ℝ) := hf_sum.subtype _
  have hsplit : (∑' i : spec.Index, f i) =
      f spec.zeroIdx + ∑' j : {i : spec.Index // i ≠ spec.zeroIdx}, f j.val := by
    have hadd := hs1.tsum_add_tsum_compl hs2
    rw [← hadd]
    congr 1
    exact tsum_singleton spec.zeroIdx f
  have hf0 : f spec.zeroIdx = (s * (s - 1))⁻¹ - (2 : ℝ)⁻¹ := by
    dsimp only [f]
    rw [spec.eigenvalue_zeroIdx, zero_add, zero_add]
  have hne_congr : (fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦ f j.val) =
      fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦
        ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) -
          ((spec.eigenvalue j.val + 2)⁻¹ - (spec.eigenvalue j.val)⁻¹) := funext fun j ↦ by
    dsimp only [f]; ring
  have h2_sum : Summable (fun j : {i : spec.Index // i ≠ spec.zeroIdx} ↦
      (spec.eigenvalue j.val + 2)⁻¹ - (spec.eigenvalue j.val)⁻¹) :=
    (summable_inv_add_sub_inv_ne spec (by norm_num : (1 : ℝ) ≤ 2)).congr fun j ↦ by norm_num
  rw [hsplit, hf0, hne_congr,
    Summable.tsum_sub (summable_inv_add_sub_inv_ne spec hs.le) h2_sum]
  ring

private theorem logDeriv_selbergCandidate_ofReal (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 < s) :
    logDeriv (selbergCandidate Γ spec) (s : ℂ) = logDeriv (selbergEulerProduct Γ) (s : ℂ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h2_re : (1 : ℝ) < (2 : ℂ).re := by simp
  have hC_ne : selbergEulerProduct Γ 2 / selbergRawCandidate Γ spec 2 ≠ 0 :=
    div_ne_zero
      (selbergEulerProduct_ne_zero
        (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ) h2_re)
      (selbergRawCandidate_ne_zero_ofReal Γ spec h2)
  have hcand_ld : logDeriv (selbergCandidate Γ spec) (s : ℂ) =
      logDeriv (selbergRawCandidate Γ spec) (s : ℂ) := by
    unfold selbergCandidate
    exact logDeriv_const_mul (s : ℂ) _ hC_ne
  rw [hcand_ld]
  set c : ℂ := (selbergQuadConst Γ spec : ℂ)
  set n : ℕ := 2 * (surfaceGenus Γ - 1)
  set f₁ : ℂ → ℂ := fun z ↦ Complex.exp (c * (z * (z - 1)))
  set f₂ : ℂ → ℂ := fun z ↦ selbergGammaFactor z ^ n
  set f₃ : ℂ → ℂ := fun z ↦ z * (z - 1)
  set f₄ : ℂ → ℂ := spectralProduct spec
  have hd_id : HasDerivAt (fun z : ℂ ↦ z) 1 (s : ℂ) := hasDerivAt_id (s : ℂ)
  have hq_d : HasDerivAt (fun z : ℂ ↦ z * (z - 1)) (2 * (s : ℂ) - 1) (s : ℂ) := by
    have h := hd_id.fun_mul (hd_id.sub_const 1)
    convert h using 1
    ring
  have hf₁ : DifferentiableAt ℂ f₁ (s : ℂ) := (hq_d.const_mul c).cexp.differentiableAt
  have hf₂ : DifferentiableAt ℂ f₂ (s : ℂ) := (differentiable_selbergGammaFactor.pow n) (s : ℂ)
  have hf₃ : DifferentiableAt ℂ f₃ (s : ℂ) := hq_d.differentiableAt
  have hf₄ : DifferentiableAt ℂ f₄ (s : ℂ) := differentiable_spectralProduct spec (s : ℂ)
  have hs0 : 0 < (s : ℂ).re := by simp; linarith
  have hne₁ : f₁ (s : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hne₂ : f₂ (s : ℂ) ≠ 0 := pow_ne_zero n (selbergGammaFactor_ne_zero_of_re_pos hs0)
  have hne₃ : f₃ (s : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith))
      (sub_ne_zero.2 (by exact_mod_cast hs.ne'))
  have hne₄ : f₄ (s : ℂ) ≠ 0 := spectralProduct_ne_zero_ofReal spec hs.le
  have hdef : selbergRawCandidate Γ spec = fun z ↦ ((f₁ z * f₂ z) * f₃ z) * f₄ z := rfl
  rw [hdef,
    logDeriv_fun_mul (f := fun z ↦ (f₁ z * f₂ z) * f₃ z) (g := f₄) (s : ℂ)
      (mul_ne_zero (mul_ne_zero hne₁ hne₂) hne₃) hne₄
      ((hf₁.fun_mul hf₂).fun_mul hf₃) hf₄,
    logDeriv_fun_mul (f := fun z ↦ f₁ z * f₂ z) (g := f₃) (s : ℂ)
      (mul_ne_zero hne₁ hne₂) hne₃ (hf₁.fun_mul hf₂) hf₃,
    logDeriv_fun_mul (f := f₁) (g := f₂) (s : ℂ) hne₁ hne₂ hf₁ hf₂]
  have hld₁ : logDeriv f₁ (s : ℂ) = c * (2 * (s : ℂ) - 1) := by
    have hd : HasDerivAt f₁ (f₁ (s : ℂ) * (c * (2 * (s : ℂ) - 1))) (s : ℂ) := by
      simpa only [f₁] using (hq_d.const_mul c).cexp
    rw [logDeriv_apply, hd.deriv]
    field_simp [hne₁]
  have hld₂ : logDeriv f₂ (s : ℂ) =
      (n : ℂ) * ((2 * (s : ℂ) - 1) * (Complex.digamma (s : ℂ) - 1)) := by
    have hd : HasDerivAt f₂
        ((n : ℂ) * selbergGammaFactor (s : ℂ) ^ (n - 1) * deriv selbergGammaFactor (s : ℂ))
        (s : ℂ) := by
      simpa only [f₂] using (differentiable_selbergGammaFactor (s : ℂ)).hasDerivAt.fun_pow n
    rw [logDeriv_apply, hd.deriv, ← logDeriv_selbergGammaFactor hs0, logDeriv_apply]
    dsimp only [f₂]
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp [hn0]
    · have hpow : selbergGammaFactor (s : ℂ) ^ n =
          selbergGammaFactor (s : ℂ) ^ (n - 1) * selbergGammaFactor (s : ℂ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
      have hFs : selbergGammaFactor (s : ℂ) ≠ 0 := selbergGammaFactor_ne_zero_of_re_pos hs0
      rw [hpow]
      field_simp [pow_ne_zero (n - 1) hFs, hFs]
  have hld₃ : logDeriv f₃ (s : ℂ) = (2 * (s : ℂ) - 1) * ((s : ℂ) * ((s : ℂ) - 1))⁻¹ := by
    rw [logDeriv_apply, hq_d.deriv]
    dsimp only [f₃]
    rw [div_eq_mul_inv]
  have hld₄ : logDeriv f₄ (s : ℂ) =
      (((2 * s - 1) *
        ∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
          ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) : ℝ) : ℂ) :=
    logDeriv_spectralProduct_ofReal spec hs
  rw [hld₁, hld₂, hld₃, hld₄, Complex.digamma_ofReal]
  have hg2 : 2 ≤ surfaceGenus Γ := two_le_surfaceGenus_of_isCocompactTorsionFree Γ
  have hn_cast : (n : ℂ) = ((2 * (surfaceGenus Γ : ℝ) - 2 : ℝ) : ℂ) := by
    dsimp only [n]
    have h1 : (2 * (surfaceGenus Γ - 1) : ℕ) = 2 * surfaceGenus Γ - 2 := by omega
    rw [h1, Nat.cast_sub (by omega : 2 ≤ 2 * surfaceGenus Γ)]
    push_cast
    rfl
  have htrace := selberg_resolvent_trace_formula Γ spec hs
  have hsplit := tsum_resolvent_diff_split spec hs
  have h2s1_ne : (2 * s - 1 : ℝ) ≠ 0 := by linarith
  have hreal :
      (logDeriv (selbergEulerProduct Γ) (s : ℂ)).re =
        (2 * s - 1) *
          (selbergQuadConst Γ spec +
            (2 * (surfaceGenus Γ : ℝ) - 2) * (Real.digamma s - 1) +
            (s * (s - 1))⁻¹ +
            ∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
              ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹)) := by
    have h1 : (2 * s - 1)⁻¹ * (logDeriv (selbergEulerProduct Γ) (s : ℂ)).re =
        selbergQuadConst Γ spec +
          (2 * (surfaceGenus Γ : ℝ) - 2) * (Real.digamma s - 1) +
          (s * (s - 1))⁻¹ +
          ∑' j : {i : spec.Index // i ≠ spec.zeroIdx},
            ((spec.eigenvalue j.val + s * (s - 1))⁻¹ - (spec.eigenvalue j.val)⁻¹) := by
      unfold selbergQuadConst
      rw [hsplit] at htrace
      linarith
    have h2' := congrArg ((2 * s - 1) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ h2s1_ne, one_mul] at h2'
    exact h2'
  have heul_real : logDeriv (selbergEulerProduct Γ) (s : ℂ) =
      ((logDeriv (selbergEulerProduct Γ) (s : ℂ)).re : ℂ) := by
    rw [logDeriv_selbergEulerProduct_ofReal Γ hs, Complex.ofReal_re]
  rw [heul_real, hreal, hn_cast]
  dsimp only [c]
  push_cast
  ring

private theorem selbergCandidate_eq_selbergEulerProduct_ofReal (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ) {s : ℝ} (hs : 1 < s) :
    selbergCandidate Γ spec (s : ℂ) = selbergEulerProduct Γ (s : ℂ) := by
  set q : ℝ → ℂ := fun t ↦ selbergCandidate Γ spec (t : ℂ) / selbergEulerProduct Γ (t : ℂ)
  have hq_deriv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt q 0 t := fun t ht ↦ by
    have ht1 : 1 < t := ht
    have ht_re : 1 < (t : ℂ).re := by simp [ht1]
    have hZ_d : HasDerivAt (fun x : ℝ ↦ selbergCandidate Γ spec (x : ℂ))
        (deriv (selbergCandidate Γ spec) (t : ℂ)) t := by
      simpa using (differentiable_selbergCandidate Γ spec (t : ℂ)).hasDerivAt.comp_ofReal
    have hE_d : HasDerivAt (fun x : ℝ ↦ selbergEulerProduct Γ (x : ℂ))
        (deriv (selbergEulerProduct Γ) (t : ℂ)) t := by
      simpa using (hasDerivAt_selbergEulerProduct Γ ht_re).differentiableAt.hasDerivAt.comp_ofReal
    have hE_ne : selbergEulerProduct Γ (t : ℂ) ≠ 0 :=
      selbergEulerProduct_ne_zero
        (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ) ht_re
    have hld := logDeriv_selbergCandidate_ofReal Γ spec ht1
    rw [logDeriv_apply, logDeriv_apply] at hld
    have hZ_ne : selbergCandidate Γ spec (t : ℂ) ≠ 0 := by
      unfold selbergCandidate
      have h2 : (1 : ℝ) < 2 := by norm_num
      have h2_re : (1 : ℝ) < (2 : ℂ).re := by simp
      exact mul_ne_zero
        (div_ne_zero
          (selbergEulerProduct_ne_zero
            (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ)
            h2_re)
          (selbergRawCandidate_ne_zero_ofReal Γ spec h2))
        (selbergRawCandidate_ne_zero_ofReal Γ spec ht1)
    have hcross : deriv (selbergCandidate Γ spec) (t : ℂ) * selbergEulerProduct Γ (t : ℂ) -
        selbergCandidate Γ spec (t : ℂ) * deriv (selbergEulerProduct Γ) (t : ℂ) = 0 := by
      have h1 : deriv (selbergCandidate Γ spec) (t : ℂ) * selbergEulerProduct Γ (t : ℂ) =
          selbergCandidate Γ spec (t : ℂ) * deriv (selbergEulerProduct Γ) (t : ℂ) := by
        have := (div_eq_div_iff hZ_ne hE_ne).1 hld
        linear_combination this
      exact sub_eq_zero.2 h1
    have hq_d := hZ_d.div hE_d hE_ne
    rw [hcross, zero_div] at hq_d
    exact hq_d
  have hconst : q s = q 2 :=
    (convex_Ioi (1 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hq_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hq_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Ioi (1 : ℝ) t ht)]
        simp)
      hs (by norm_num : (2 : ℝ) ∈ Set.Ioi (1 : ℝ))
  have hq2 : q 2 = 1 := by
    dsimp only [q]
    unfold selbergCandidate
    have h2 : (1 : ℝ) < 2 := by norm_num
    have h2_re : (1 : ℝ) < (2 : ℂ).re := by simp
    have hE2 : selbergEulerProduct Γ 2 ≠ 0 :=
      selbergEulerProduct_ne_zero
        (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ) h2_re
    have hR2 : selbergRawCandidate Γ spec 2 ≠ 0 := by
      simpa using selbergRawCandidate_ne_zero_ofReal Γ spec h2
    simp only [Complex.ofReal_ofNat]
    field_simp [hE2, hR2]
  rw [hq2] at hconst
  have hs_re : 1 < (s : ℂ).re := by simp [hs]
  have hEs : selbergEulerProduct Γ (s : ℂ) ≠ 0 :=
    selbergEulerProduct_ne_zero
      (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ) hs_re
  exact (div_eq_one_iff_eq hEs).1 hconst

private theorem selbergCandidate_eq_selbergEulerProduct (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (spec : AutomorphicSpectrum Γ) {s : ℂ} (hs : 1 < s.re) :
    selbergCandidate Γ spec s = selbergEulerProduct Γ s := by
  set U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change 1 < x.re at hx
      change 1 < y.re at hy
      change 1 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · nlinarith
    exact hconv.isPreconnected
  have hf_an : AnalyticOnNhd ℂ (selbergCandidate Γ spec) U :=
    (differentiable_selbergCandidate Γ spec).differentiableOn.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (selbergEulerProduct Γ) U :=
    (differentiableOn_selbergEulerProduct Γ).analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := by change 1 < (2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), selbergCandidate Γ spec z = selbergEulerProduct Γ z := by
    have htend : Tendsto (fun n : ℕ ↦ ((2 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2' : Tendsto (fun n : ℕ ↦ (2 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 2) := by
          simpa using tendsto_const_nhds.add h0
        have hc : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ (2 : ℝ) + ((n : ℝ) + 1)⁻¹)
            atTop (𝓝 ((2 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 2).comp h2'
        simpa only [Function.comp_def, Complex.ofReal_ofNat] using hc
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦
      selbergCandidate_eq_selbergEulerProduct_ofReal Γ spec (by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith))
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_pre h2U hfreq hs

/-- **Entire continuation, Euler-product identity, simple zero at `s = 1`, and functional equation
for the Selberg zeta function of a compact hyperbolic surface.** -/
theorem selbergZeta_entire_continuation_and_functionalEquation (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    Differentiable ℂ (selbergZeta Γ) ∧
    (∀ s : ℂ, 1 < s.re → selbergZeta Γ s = selbergEulerProduct Γ s) ∧
    analyticOrderAt (selbergZeta Γ) 1 = 1 ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      selbergZeta Γ (1 - s) =
        selbergZeta Γ s *
          Complex.exp ((4 - 4 * (surfaceGenus Γ : ℂ)) *
            Complex.selbergPhaseIntegral s)) := by
  obtain ⟨spec⟩ := exists_automorphicSpectrum Γ
  have hZ_eq : selbergZeta Γ = selbergCandidate Γ spec :=
    selbergZeta_eq_of_differentiable
      (differentiable_selbergCandidate Γ spec)
      (fun s hs ↦ selbergCandidate_eq_selbergEulerProduct Γ spec hs)
  rw [hZ_eq]
  refine ⟨differentiable_selbergCandidate Γ spec,
    fun s hs ↦ selbergCandidate_eq_selbergEulerProduct Γ spec hs, ?_, ?_⟩
  · -- Simple zero at `s = 1`: factor out `(s - 1)` from `selbergCandidate Γ spec`.
    set C₀ : ℂ := selbergEulerProduct Γ 2 / selbergRawCandidate Γ spec 2
    let G : ℂ → ℂ := fun s ↦
      C₀ * (Complex.exp ((selbergQuadConst Γ spec : ℂ) * (s * (s - 1))) *
        selbergGammaFactor s ^ (2 * (surfaceGenus Γ - 1)) * s * spectralProduct spec s)
    have hfac : selbergCandidate Γ spec = (fun s : ℂ ↦ s - 1) * G := funext fun s ↦ by
      dsimp only [G, C₀, Pi.mul_apply]
      unfold selbergCandidate selbergRawCandidate
      ring
    have hG_diff : Differentiable ℂ G := by
      dsimp only [G]
      have hq : Differentiable ℂ (fun s : ℂ ↦ s * (s - 1)) :=
        differentiable_id.mul (differentiable_id.sub_const 1)
      exact ((((Complex.differentiable_exp.comp (hq.const_mul _)).mul
        (differentiable_selbergGammaFactor.pow _)).mul differentiable_id).mul
        (differentiable_spectralProduct spec)).const_mul C₀
    have hG1_ne : G 1 ≠ 0 := by
      dsimp only [G, C₀]
      have h2 : (1 : ℝ) < 2 := by norm_num
      have h2_re : (1 : ℝ) < (2 : ℂ).re := by simp
      have hC₀_ne : selbergEulerProduct Γ 2 / selbergRawCandidate Γ spec 2 ≠ 0 :=
        div_ne_zero
          (selbergEulerProduct_ne_zero
            (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ)
            h2_re)
          (selbergRawCandidate_ne_zero_ofReal Γ spec h2)
      have h1_re : (0 : ℝ) < (1 : ℂ).re := by simp
      have hP1 : spectralProduct spec 1 ≠ 0 := by
        simpa using spectralProduct_ne_zero_ofReal spec (le_refl (1 : ℝ))
      exact mul_ne_zero hC₀_ne
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (Complex.exp_ne_zero _)
              (pow_ne_zero _ (selbergGammaFactor_ne_zero_of_re_pos h1_re)))
            one_ne_zero)
          hP1)
    have hlin_an : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 :=
      (differentiable_id.sub_const (1 : ℂ)).analyticAt 1
    have hG_an : AnalyticAt ℂ G 1 := hG_diff.analyticAt 1
    rw [hfac, analyticOrderAt_mul hlin_an hG_an,
      analyticOrderAt_id_sub_const_self, hG_an.analyticOrderAt_eq_zero.2 hG1_ne, add_zero]
  · -- Functional equation on `0 < Re(s) < 1`.
    intro s h0 h1
    unfold selbergCandidate selbergRawCandidate
    have hq : (1 - s) * (1 - s - 1) = s * (s - 1) := by ring
    rw [hq, spectralProduct_one_sub spec s,
      selbergGammaFactor_one_sub_pow (2 * (surfaceGenus Γ - 1)) h0 h1]
    have hg2 : 2 ≤ surfaceGenus Γ := two_le_surfaceGenus_of_isCocompactTorsionFree Γ
    have hcoeff : -2 * ((2 * (surfaceGenus Γ - 1) : ℕ) : ℂ) =
        4 - 4 * (surfaceGenus Γ : ℂ) := by
      have h1' : 2 * (surfaceGenus Γ - 1) = 2 * surfaceGenus Γ - 2 := by omega
      rw [h1', Nat.cast_sub (by omega : 2 ≤ 2 * surfaceGenus Γ)]
      push_cast
      ring
    rw [hcoeff]
    ring

end PaperLib.NumberTheory.SelbergZeta
