module

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.Algebra.OreExtension.Degree

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Polynomial.Order
import TauCeti.FieldTheory.RatFunc.NumDenom


/-!
# Sectorial Nilsson-Class Infrastructure and Rational Differential Operators

This module develops the complex-analytic sectorial Nilsson-class infrastructure on the Riemann
sphere `OnePoint ℂ` and the Ore-extension calculus of scalar differential operators with rational
coefficients over `ℂ`:

1. **Logarithmic sector strips and punctured sector charts on `OnePoint ℂ`**:
   `sectorStrip`, `sectorMap`, and `sectorSet` parametrize open angular sectors near finite points
   `σ₀ ∈ ℂ` via `w ↦ σ₀ + exp(w)` and near `∞` (`none : OnePoint ℂ`) via `w ↦ exp(-w)`, with
   openness, convexity, connectedness, and injectivity for angular opening `θ₂ - θ₁ ≤ 2π`.
2. **Sectorial Nilsson class and asymptotic growth order**:
   `IsNilssonSector`, `nilssonGrowthSet`, and `nilssonOrder` formalize convergent Nilsson
   expansions and the supremum growth exponent along `Re(w) → -∞`, together with nonemptiness,
   boundedness, two-sided comparison criteria, and exact order evaluations under standard Lean
   axioms for analytic germs at finite points (`nilssonOrder = d` when
   `analyticOrderAt f σ₀ = d`) and nonzero polynomials at finite points (`rootMultiplicity`)
   and at `∞` (`-P.natDegree`).
3. **Rational differential systems and Ore differential operators**:
   `evalRatFunc`, `IsAnalyticVecSolution`, `remFn`, `ratFuncSigmaDeriv`, `ComplexRatDiffOp`,
   `evalComplexRatDiffOp`, and `AnnihilatesOn` represent first-order rational differential systems
   `Y' = A Y`, linear-form remainders `∑ i, S_i(z) Y_i(z)`, and annihilating scalar differential
   operators in `ℂ(z)[∂]`.
-/

public section

open scoped Polynomial nonZeroDivisors

namespace PaperLib.SiegelShidlovsky.Sector

/-! ### 1. Logarithmic Sector Strips and Charts on `OnePoint ℂ` -/

/-- The open left logarithmic half-strip `{w ∈ ℂ | Re(w) < R ∧ θ₁ < Im(w) < θ₂}` parametrizing
angular sectors of logarithmic radius `R` and angular bounds `(θ₁, θ₂)`. -/
def sectorStrip (R θ₁ θ₂ : ℝ) : Set ℂ :=
  {w : ℂ | w.re < R ∧ θ₁ < w.im ∧ w.im < θ₂}

/-- Definitional equality for `sectorStrip`. -/
theorem sectorStrip_def (R θ₁ θ₂ : ℝ) :
    sectorStrip R θ₁ θ₂ = {w : ℂ | w.re < R ∧ θ₁ < w.im ∧ w.im < θ₂} := by
  rfl

@[simp, grind =]
theorem mem_sectorStrip {R θ₁ θ₂ : ℝ} {w : ℂ} :
    w ∈ sectorStrip R θ₁ θ₂ ↔ w.re < R ∧ θ₁ < w.im ∧ w.im < θ₂ := by
  rfl

/-- Monotonicity of `sectorStrip` in the logarithmic radius bound `R`. -/
theorem sectorStrip_mono {R' R θ₁ θ₂ : ℝ} (hR : R' ≤ R) :
    sectorStrip R' θ₁ θ₂ ⊆ sectorStrip R θ₁ θ₂ :=
  fun _ hw ↦ ⟨lt_of_lt_of_le hw.1 hR, hw.2.1, hw.2.2⟩

/-- Every logarithmic sector strip `sectorStrip R θ₁ θ₂` is open in `ℂ`. -/
theorem isOpen_sectorStrip (R θ₁ θ₂ : ℝ) : IsOpen (sectorStrip R θ₁ θ₂) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-- Whenever `θ₁ < θ₂`, `sectorStrip R θ₁ θ₂` is nonempty. -/
theorem sectorStrip_nonempty {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    (sectorStrip R θ₁ θ₂).Nonempty :=
  ⟨⟨R - 1, (θ₁ + θ₂) / 2⟩, by
    simp only [mem_sectorStrip]
    exact ⟨by linarith, by linarith, by linarith⟩⟩

/-- Every logarithmic sector strip `sectorStrip R θ₁ θ₂` is `ℝ`-convex in `ℂ`. -/
theorem convex_sectorStrip (R θ₁ θ₂ : ℝ) : Convex ℝ (sectorStrip R θ₁ θ₂) := by
  rw [convex_iff_forall_pos]
  intro u hu v hv a b ha hb hab
  simp only [mem_sectorStrip] at hu hv ⊢
  have hre : (a • u + b • v).re = a * u.re + b * v.re := by simp [Complex.real_smul]
  have him : (a • u + b • v).im = a * u.im + b * v.im := by simp [Complex.real_smul]
  rw [hre, him]
  refine ⟨?_, ?_, ?_⟩
  · calc a * u.re + b * v.re < a * R + b * R :=
        add_lt_add (mul_lt_mul_of_pos_left hu.1 ha) (mul_lt_mul_of_pos_left hv.1 hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  · calc θ₁ = a * θ₁ + b * θ₁ := by rw [← add_mul, hab, one_mul]
      _ < a * u.im + b * v.im :=
        add_lt_add (mul_lt_mul_of_pos_left hu.2.1 ha) (mul_lt_mul_of_pos_left hv.2.1 hb)
  · calc a * u.im + b * v.im < a * θ₂ + b * θ₂ :=
        add_lt_add (mul_lt_mul_of_pos_left hu.2.2 ha) (mul_lt_mul_of_pos_left hv.2.2 hb)
      _ = θ₂ := by rw [← add_mul, hab, one_mul]

/-- Whenever `θ₁ < θ₂`, `sectorStrip R θ₁ θ₂` is connected. -/
theorem isConnected_sectorStrip {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    IsConnected (sectorStrip R θ₁ θ₂) :=
  ⟨sectorStrip_nonempty hθ, (convex_sectorStrip R θ₁ θ₂).isPreconnected⟩

/-- Exponential sector chart centered at `σ ∈ OnePoint ℂ`, mapping `w` to `σ₀ + exp(w)` for a
finite point `σ = some σ₀` and to `exp(-w)` for `σ = none` (`∞`). -/
noncomputable def sectorMap (σ : OnePoint ℂ) (w : ℂ) : ℂ :=
  match σ with
  | some σ₀ => σ₀ + Complex.exp w
  | none => Complex.exp (-w)

/-- Definitional equality for `sectorMap`. -/
theorem sectorMap_def (σ : OnePoint ℂ) (w : ℂ) :
    sectorMap σ w =
      match σ with
      | some σ₀ => σ₀ + Complex.exp w
      | none => Complex.exp (-w) := by
  rfl

@[simp, grind =]
theorem sectorMap_some (σ₀ : ℂ) (w : ℂ) :
    sectorMap (some σ₀) w = σ₀ + Complex.exp w := by
  rfl

@[simp, grind =]
theorem sectorMap_none (w : ℂ) :
    sectorMap (none : OnePoint ℂ) w = Complex.exp (-w) := by
  rfl

/-- The open punctured sector in `ℂ` near `σ ∈ OnePoint ℂ` obtained as the image of
`sectorStrip R θ₁ θ₂` under `sectorMap σ`. -/
noncomputable def sectorSet (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) : Set ℂ :=
  sectorMap σ '' sectorStrip R θ₁ θ₂

/-- Definitional equality for `sectorSet`. -/
theorem sectorSet_def (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) :
    sectorSet σ R θ₁ θ₂ = sectorMap σ '' sectorStrip R θ₁ θ₂ := by
  rfl

@[simp, grind =]
theorem mem_sectorSet {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ sectorSet σ R θ₁ θ₂ ↔ ∃ w ∈ sectorStrip R θ₁ θ₂, sectorMap σ w = z := by
  rfl

/-- Monotonicity of `sectorSet` in the logarithmic radius bound `R`. -/
theorem sectorSet_mono (σ : OnePoint ℂ) {R' R θ₁ θ₂ : ℝ} (hR : R' ≤ R) :
    sectorSet σ R' θ₁ θ₂ ⊆ sectorSet σ R θ₁ θ₂ :=
  Set.image_mono (sectorStrip_mono hR)

/-- Continuity of `sectorMap σ` on `ℂ`. -/
theorem continuous_sectorMap (σ : OnePoint ℂ) : Continuous (sectorMap σ) := by
  cases σ with
  | infty => exact Complex.continuous_exp.comp continuous_neg
  | coe σ₀ => exact continuous_const.add Complex.continuous_exp

/-- Complex analyticity of `sectorMap σ` on all of `ℂ`. -/
theorem analyticOnNhd_sectorMap (σ : OnePoint ℂ) :
    AnalyticOnNhd ℂ (sectorMap σ) Set.univ := by
  intro w _
  cases σ with
  | infty => exact analyticAt_id.neg.cexp
  | coe σ₀ => exact analyticAt_const.add analyticAt_id.cexp

/-- Openness of the exponential sector chart `sectorMap σ : ℂ → ℂ`. -/
theorem isOpenMap_sectorMap (σ : OnePoint ℂ) : IsOpenMap (sectorMap σ) := by
  cases σ with
  | infty =>
    change IsOpenMap (Complex.exp ∘ ⇑(Homeomorph.neg ℂ))
    exact Complex.isOpenMap_exp.comp (Homeomorph.neg ℂ).isOpenMap
  | coe σ₀ =>
    change IsOpenMap (⇑(Homeomorph.addLeft σ₀) ∘ Complex.exp)
    exact (Homeomorph.addLeft σ₀).isOpenMap.comp Complex.isOpenMap_exp

/-- Injectivity of `sectorMap σ` on `sectorStrip R θ₁ θ₂` whenever the angular opening satisfies
`θ₂ - θ₁ ≤ 2π`. -/
theorem injOn_sectorMap_sectorStrip (σ : OnePoint ℂ) {R θ₁ θ₂ : ℝ}
    (h2pi : θ₂ - θ₁ ≤ 2 * Real.pi) :
    Set.InjOn (sectorMap σ) (sectorStrip R θ₁ θ₂) := by
  intro w₁ hw₁ w₂ hw₂ heq
  simp only [mem_sectorStrip] at hw₁ hw₂
  have hpi : 0 < 2 * Real.pi := by positivity
  cases σ with
  | coe σ₀ =>
    change σ₀ + Complex.exp w₁ = σ₀ + Complex.exp w₂ at heq
    simp only [add_right_inj, Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have him : w₁.im - w₂.im = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.mul_re,
        Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.I_im, mul_one, zero_mul, add_zero, Complex.I_re, Complex.intCast_im,
        sub_self] at h
      linarith
    have hn1_real : (n : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (show (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) by linarith) hpi.le
    have hn2_real : (-1 : ℝ) < (n : ℝ) :=
      lt_of_mul_lt_mul_right
        (show (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) by linarith) hpi.le
    have hn1 : n < 1 := by exact_mod_cast hn1_real
    have hn2 : -1 < n := by exact_mod_cast hn2_real
    obtain rfl : n = 0 := by omega
    simpa using hn
  | infty =>
    change Complex.exp (-w₁) = Complex.exp (-w₂) at heq
    simp only [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have him : w₂.im - w₁.im = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.I_im, mul_one, zero_mul, add_zero, Complex.I_re,
        Complex.intCast_im, sub_self] at h
      linarith
    have hn1_real : (n : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (show (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) by linarith) hpi.le
    have hn2_real : (-1 : ℝ) < (n : ℝ) :=
      lt_of_mul_lt_mul_right
        (show (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) by linarith) hpi.le
    have hn1 : n < 1 := by exact_mod_cast hn1_real
    have hn2 : -1 < n := by exact_mod_cast hn2_real
    obtain rfl : n = 0 := by omega
    simp only [Int.cast_zero, zero_mul, add_zero, neg_inj] at hn
    exact hn

/-- Whenever `θ₁ < θ₂`, `sectorSet σ R θ₁ θ₂` is nonempty. -/
theorem sectorSet_nonempty (σ : OnePoint ℂ) {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    (sectorSet σ R θ₁ θ₂).Nonempty :=
  (sectorStrip_nonempty hθ).image (sectorMap σ)

/-- Whenever `θ₁ < θ₂`, `sectorSet σ R θ₁ θ₂` is connected. -/
theorem isConnected_sectorSet (σ : OnePoint ℂ) {R θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    IsConnected (sectorSet σ R θ₁ θ₂) :=
  (isConnected_sectorStrip hθ).image (sectorMap σ) (continuous_sectorMap σ).continuousOn

/-- Every punctured sector `sectorSet σ R θ₁ θ₂` is open in `ℂ`. -/
theorem isOpen_sectorSet (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) :
    IsOpen (sectorSet σ R θ₁ θ₂) :=
  isOpenMap_sectorMap σ _ (isOpen_sectorStrip R θ₁ θ₂)

/-- At a finite point `σ₀ ∈ ℂ`, `sectorSet (some σ₀) R θ₁ θ₂` lies inside the open disk
`Metric.ball σ₀ (Real.exp R)`. -/
theorem sectorSet_subset_ball (σ₀ : ℂ) (R θ₁ θ₂ : ℝ) :
    sectorSet (some σ₀) R θ₁ θ₂ ⊆ Metric.ball σ₀ (Real.exp R) := by
  rintro z ⟨w, hw, rfl⟩
  rw [sectorMap_some, Metric.mem_ball, dist_self_add_left, Complex.norm_exp]
  exact Real.exp_lt_exp.mpr hw.1

/-- Every point of `sectorSet (some σ₀) R θ₁ θ₂` is distinct from the vertex `σ₀`. -/
theorem ne_of_mem_sectorSet_some {σ₀ : ℂ} {R θ₁ θ₂ : ℝ} {z : ℂ}
    (hz : z ∈ sectorSet (some σ₀) R θ₁ θ₂) : z ≠ σ₀ := by
  rcases hz with ⟨w, _, rfl⟩
  simp [Complex.exp_ne_zero w]

/-- Every point of `sectorSet none R θ₁ θ₂` is nonzero. -/
theorem ne_zero_of_mem_sectorSet_none {R θ₁ θ₂ : ℝ} {z : ℂ}
    (hz : z ∈ sectorSet (none : OnePoint ℂ) R θ₁ θ₂) : z ≠ 0 := by
  rcases hz with ⟨w, _, rfl⟩
  exact Complex.exp_ne_zero (-w)

private lemma norm_exp_lt_of_mem_sectorStrip {R' θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw : w ∈ sectorStrip (min R' (Real.log (δ / 2))) θ₁ θ₂) :
    ‖Complex.exp w‖ < δ := by
  rw [Complex.norm_exp]
  have h1 : Real.exp w.re < Real.exp (Real.log (δ / 2)) :=
    Real.exp_lt_exp.mpr (lt_of_lt_of_le hw.1 (min_le_right _ _))
  rw [Real.exp_log (by positivity)] at h1
  linarith

/-! ### 2. Sectorial Nilsson Class and Asymptotic Growth Order -/

/-- A function `f : ℂ → ℂ` belongs to the sectorial Nilsson class on `sectorSet σ R θ₁ θ₂` if `f`
is complex-analytic on `sectorSet σ R θ₁ θ₂` and admits on some sub-strip `sectorStrip R' θ₁ θ₂`
(`R' ≤ R`) a finite representation `∑ l, g_l(exp w) * exp(α_l * w) * w ^ k_l` with each `g_l`
complex-analytic at `0`. -/
def IsNilssonSector (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f (sectorSet σ R θ₁ θ₂) ∧
    ∃ (m : ℕ) (α : Fin m → ℂ) (k : Fin m → ℕ) (g : Fin m → ℂ → ℂ) (R' : ℝ),
      R' ≤ R ∧ (∀ l, AnalyticAt ℂ (g l) 0) ∧
      ∀ w ∈ sectorStrip R' θ₁ θ₂,
        f (sectorMap σ w) =
          ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l

/-- Definitional equality for `IsNilssonSector`. -/
theorem isNilssonSector_def (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ) :
    IsNilssonSector σ R θ₁ θ₂ f =
      (AnalyticOnNhd ℂ f (sectorSet σ R θ₁ θ₂) ∧
        ∃ (m : ℕ) (α : Fin m → ℂ) (k : Fin m → ℕ) (g : Fin m → ℂ → ℂ) (R' : ℝ),
          R' ≤ R ∧ (∀ l, AnalyticAt ℂ (g l) 0) ∧
          ∀ w ∈ sectorStrip R' θ₁ θ₂,
            f (sectorMap σ w) =
              ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l) := by
  rfl

@[grind =]
theorem isNilssonSector_iff {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ} :
    IsNilssonSector σ R θ₁ θ₂ f ↔
      AnalyticOnNhd ℂ f (sectorSet σ R θ₁ θ₂) ∧
        ∃ (m : ℕ) (α : Fin m → ℂ) (k : Fin m → ℕ) (g : Fin m → ℂ → ℂ) (R' : ℝ),
          R' ≤ R ∧ (∀ l, AnalyticAt ℂ (g l) 0) ∧
          ∀ w ∈ sectorStrip R' θ₁ θ₂,
            f (sectorMap σ w) =
              ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l := by
  rfl

/-- Every function in `IsNilssonSector σ R θ₁ θ₂` is analytic on `sectorSet σ R θ₁ θ₂`. -/
theorem IsNilssonSector.analyticOnNhd {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) :
    AnalyticOnNhd ℂ f (sectorSet σ R θ₁ θ₂) :=
  hf.1

/-- Set of admissible growth exponents `ν ∈ ℝ` for `f` on `sectorSet σ R θ₁ θ₂` as
`Re(w) → -∞`, characterized by `‖f(sectorMap σ w)‖ ≤ C * exp(ν * Re(w))` on a sub-strip
`sectorStrip R' θ₁ θ₂` with `R' ≤ R` and `C > 0`. -/
def nilssonGrowthSet (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ) : Set ℝ :=
  {ν : ℝ | ∃ R' ≤ R, ∃ C > 0, ∀ w ∈ sectorStrip R' θ₁ θ₂,
    ‖f (sectorMap σ w)‖ ≤ C * Real.exp (ν * w.re)}

/-- Definitional equality for `nilssonGrowthSet`. -/
theorem nilssonGrowthSet_def (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ) :
    nilssonGrowthSet σ R θ₁ θ₂ f =
      {ν : ℝ | ∃ R' ≤ R, ∃ C > 0, ∀ w ∈ sectorStrip R' θ₁ θ₂,
        ‖f (sectorMap σ w)‖ ≤ C * Real.exp (ν * w.re)} := by
  rfl

@[simp, grind =]
theorem mem_nilssonGrowthSet {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ} {ν : ℝ} :
    ν ∈ nilssonGrowthSet σ R θ₁ θ₂ f ↔
      ∃ R' ≤ R, ∃ C > 0, ∀ w ∈ sectorStrip R' θ₁ θ₂,
        ‖f (sectorMap σ w)‖ ≤ C * Real.exp (ν * w.re) := by
  rfl

/-- The sectorial Nilsson growth order `sup (nilssonGrowthSet σ R θ₁ θ₂ f)` measuring the exact
leading power exponent of `f` along `sectorSet σ R θ₁ θ₂`. -/
noncomputable def nilssonOrder (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ) : ℝ :=
  sSup (nilssonGrowthSet σ R θ₁ θ₂ f)

/-- Definitional equality for `nilssonOrder`. -/
theorem nilssonOrder_def (σ : OnePoint ℂ) (R θ₁ θ₂ : ℝ) (f : ℂ → ℂ) :
    nilssonOrder σ R θ₁ θ₂ f = sSup (nilssonGrowthSet σ R θ₁ θ₂ f) := by
  rfl

/-- Downward closure of `nilssonGrowthSet`: if `ν₂` is an admissible growth exponent and
`ν₁ ≤ ν₂`, then `ν₁` is also an admissible growth exponent. -/
theorem nilssonGrowthSet_mono_exponent {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ}
    {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) (h₂ : ν₂ ∈ nilssonGrowthSet σ R θ₁ θ₂ f) :
    ν₁ ∈ nilssonGrowthSet σ R θ₁ θ₂ f := by
  rcases h₂ with ⟨R', hR', C, hC, hbound⟩
  refine ⟨min R' 0, le_trans (min_le_left _ _) hR', C, hC, fun w hw ↦ ?_⟩
  have hw' : w ∈ sectorStrip R' θ₁ θ₂ := sectorStrip_mono (min_le_left _ _) hw
  have hre : w.re < 0 := lt_of_lt_of_le hw.1 (min_le_right _ _)
  have hexp : Real.exp (ν₂ * w.re) ≤ Real.exp (ν₁ * w.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hν hre.le)
  exact (hbound w hw').trans (mul_le_mul_of_nonneg_left hexp hC.le)

private lemma exists_growth_bound_nilsson_term {R' θ₁ θ₂ : ℝ} {α : ℂ} {k : ℕ}
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ ν : ℝ, ∃ R₁ ≤ R', ∃ C > 0, ∀ w ∈ sectorStrip R₁ θ₁ θ₂,
      ‖g (Complex.exp w) * Complex.exp (α * w) * w ^ k‖ ≤ C * Real.exp (ν * w.re) := by
  have hball : ∀ᶠ u in nhds (0 : ℂ), dist (g u) (g 0) < 1 :=
    hg.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (g 0) zero_lt_one)
  rcases Metric.eventually_nhds_iff.mp hball with ⟨δ, hδ, hδ_bound⟩
  let Θ : ℝ := max |θ₁| |θ₂|
  have hΘ_nonneg : 0 ≤ Θ := le_max_of_le_left (abs_nonneg θ₁)
  let R₁ : ℝ := min (min R' 0) (Real.log (δ / 2))
  let M : ℝ := (‖g 0‖ + 1) * Real.exp (|α.im| * Θ) * ((k.factorial : ℝ) * Real.exp Θ)
  refine ⟨α.re - 1, R₁, le_trans (min_le_left _ _) (min_le_left _ _), M, by dsimp [M]; positivity,
    fun w hw ↦ ?_⟩
  have hw_re_neg : w.re < 0 :=
    lt_of_lt_of_le hw.1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hw_exp_lt : ‖Complex.exp w‖ < δ := norm_exp_lt_of_mem_sectorStrip hδ hw
  have hg_le : ‖g (Complex.exp w)‖ ≤ ‖g 0‖ + 1 := by
    have hlt := hδ_bound (y := Complex.exp w) (by simpa [dist_zero_right] using hw_exp_lt)
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (g (Complex.exp w)) (g 0)]
  have him_abs : |w.im| ≤ Θ := by
    rw [abs_le]
    exact ⟨by linarith [neg_le_neg (le_max_left |θ₁| |θ₂|), neg_abs_le θ₁, hw.2.1],
      by linarith [le_max_right |θ₁| |θ₂|, le_abs_self θ₂, hw.2.2]⟩
  have hexp_bound : ‖Complex.exp (α * w)‖ ≤ Real.exp (|α.im| * Θ) * Real.exp (α.re * w.re) := by
    rw [Complex.norm_exp, Complex.mul_re, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -(α.im * w.im) ≤ |α.im| * |w.im| := by
      simpa [abs_mul] using neg_le_abs (α.im * w.im)
    linarith [mul_le_mul_of_nonneg_left him_abs (abs_nonneg α.im)]
  have hw_pow_bound : ‖w‖ ^ k ≤ ((k.factorial : ℝ) * Real.exp Θ) * Real.exp (-w.re) := by
    have hnorm_w : ‖w‖ ≤ -w.re + Θ := by
      linarith [Complex.norm_le_abs_re_add_abs_im w, abs_of_neg hw_re_neg]
    have hfact := Real.pow_div_factorial_le_exp (-w.re + Θ) (by linarith) k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hfac_pos] at hfact
    calc ‖w‖ ^ k ≤ (-w.re + Θ) ^ k := pow_le_pow_left₀ (norm_nonneg w) hnorm_w k
      _ ≤ Real.exp (-w.re + Θ) * (k.factorial : ℝ) := hfact
      _ = ((k.factorial : ℝ) * Real.exp Θ) * Real.exp (-w.re) := by rw [Real.exp_add]; ring
  calc ‖g (Complex.exp w) * Complex.exp (α * w) * w ^ k‖
      = ‖g (Complex.exp w)‖ * ‖Complex.exp (α * w)‖ * ‖w‖ ^ k := by
        rw [norm_mul, norm_mul, norm_pow]
    _ ≤ (‖g 0‖ + 1) * (Real.exp (|α.im| * Θ) * Real.exp (α.re * w.re)) *
          (((k.factorial : ℝ) * Real.exp Θ) * Real.exp (-w.re)) := by gcongr
    _ = M * Real.exp ((α.re - 1) * w.re) := by
        have : M * (Real.exp (α.re * w.re) * Real.exp (-w.re)) =
            M * Real.exp ((α.re - 1) * w.re) := by
          rw [← Real.exp_add]; congr 2; ring
        rw [← this]; dsimp [M]; ring

/-- Every function `f` in `IsNilssonSector σ R θ₁ θ₂` has a nonempty `nilssonGrowthSet`
(guarding `nilssonOrder` against the empty-supremum junk default). -/
theorem nilssonGrowthSet_nonempty {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ} {f : ℂ → ℂ}
    (hf : IsNilssonSector σ R θ₁ θ₂ f) :
    (nilssonGrowthSet σ R θ₁ θ₂ f).Nonempty := by
  rcases hf with ⟨_, m, α, k, g, R', hR', hg, hrep⟩
  have hsum : ∀ s : Finset (Fin m), ∃ ν : ℝ, ∃ R₁ ≤ R', ∃ C > 0,
      ∀ w ∈ sectorStrip R₁ θ₁ θ₂,
        ‖∑ l ∈ s, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l‖ ≤
          C * Real.exp (ν * w.re) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, R', le_rfl, 1, zero_lt_one, fun w _ ↦ by simp⟩
    | insert a s ha ih =>
      rcases exists_growth_bound_nilsson_term (R' := R') (θ₁ := θ₁) (θ₂ := θ₂)
        (α := α a) (k := k a) (hg a) with ⟨ν₁, R₁, hR₁, C₁, hC₁, hb₁⟩
      rcases ih with ⟨ν₂, R₂, _, C₂, hC₂, hb₂⟩
      let ν := min ν₁ ν₂
      refine ⟨ν, min (min R₁ R₂) 0, le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hR₁,
        C₁ + C₂, add_pos hC₁ hC₂, fun w hw ↦ ?_⟩
      have hw₁ := sectorStrip_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hw
      have hw₂ := sectorStrip_mono (le_trans (min_le_left _ _) (min_le_right _ _)) hw
      have hre : w.re < 0 := lt_of_lt_of_le hw.1 (min_le_right _ _)
      have hexp₁ : Real.exp (ν₁ * w.re) ≤ Real.exp (ν * w.re) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hre.le)
      have hexp₂ : Real.exp (ν₂ * w.re) ≤ Real.exp (ν * w.re) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_right _ _) hre.le)
      rw [Finset.sum_insert ha]
      calc ‖g a (Complex.exp w) * Complex.exp (α a * w) * w ^ k a +
              ∑ l ∈ s, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l‖
          ≤ C₁ * Real.exp (ν₁ * w.re) + C₂ * Real.exp (ν₂ * w.re) :=
            (norm_add_le _ _).trans (add_le_add (hb₁ w hw₁) (hb₂ w hw₂))
        _ ≤ (C₁ + C₂) * Real.exp (ν * w.re) := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hexp₁ hC₁.le)
              (mul_le_mul_of_nonneg_left hexp₂ hC₂.le)
  rcases hsum Finset.univ with ⟨ν, R₁, hR₁, C, hC, hb⟩
  exact ⟨ν, R₁, le_trans hR₁ hR', C, hC,
    fun w hw ↦ by rw [hrep w (sectorStrip_mono hR₁ hw)]; exact hb w hw⟩

/-- Any lower bound `c * exp(μ * Re(w)) ≤ ‖f(sectorMap σ w)‖` (`c > 0`) on a nonempty-angle
strip `sectorStrip R' θ₁ θ₂` (`θ₁ < θ₂`) forces every `ν ∈ nilssonGrowthSet σ R θ₁ θ₂ f` to
satisfy `ν ≤ μ`. -/
theorem nilssonGrowthSet_le_of_lowerBound {σ : OnePoint ℂ} {R θ₁ θ₂ μ : ℝ} {f : ℂ → ℂ}
    (hθ : θ₁ < θ₂) {R' c : ℝ} (hc : 0 < c)
    (hlow : ∀ w ∈ sectorStrip R' θ₁ θ₂, c * Real.exp (μ * w.re) ≤ ‖f (sectorMap σ w)‖)
    {ν : ℝ} (hν : ν ∈ nilssonGrowthSet σ R θ₁ θ₂ f) :
    ν ≤ μ := by
  rcases hν with ⟨R₁, _, C, _, hup⟩
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < ν - μ := sub_pos.mpr hlt
  let R₂ : ℝ := min R' R₁
  let t : ℝ := max (-R₂ + 1) ((C / c + 1) / (ν - μ))
  have ht_R₂ : -t < R₂ := by linarith [le_max_left (-R₂ + 1) ((C / c + 1) / (ν - μ))]
  let w : ℂ := ⟨-t, (θ₁ + θ₂) / 2⟩
  have hw_R' : w ∈ sectorStrip R' θ₁ θ₂ := by
    refine ⟨lt_of_lt_of_le ht_R₂ (min_le_left _ _), ?_, ?_⟩ <;> dsimp [w] <;> linarith
  have hw_R₁ : w ∈ sectorStrip R₁ θ₁ θ₂ := by
    refine ⟨lt_of_lt_of_le ht_R₂ (min_le_right _ _), ?_, ?_⟩ <;> dsimp [w] <;> linarith
  have hineq : c * Real.exp (-μ * t) ≤ C * Real.exp (-ν * t) := by
    have h1 := hlow w hw_R'
    have h2 := hup w hw_R₁
    have hre : w.re = -t := rfl
    rw [hre] at h1 h2
    have h1' : c * Real.exp (-μ * t) = c * Real.exp (μ * -t) := by ring_nf
    have h2' : C * Real.exp (-ν * t) = C * Real.exp (ν * -t) := by ring_nf
    linarith
  have hexp_le : Real.exp ((ν - μ) * t) ≤ C / c := by
    rw [le_div_iff₀ hc]
    have hmul := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (ν * t)).le
    have hleft : c * Real.exp (-μ * t) * Real.exp (ν * t) = c * Real.exp ((ν - μ) * t) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hright : C * Real.exp (-ν * t) * Real.exp (ν * t) = C := by
      rw [mul_assoc, ← Real.exp_add, show -ν * t + ν * t = 0 by ring, Real.exp_zero, mul_one]
    linarith
  have ht_big : C / c + 1 ≤ (ν - μ) * t := by
    have := mul_le_mul_of_nonneg_left (le_max_right (-R₂ + 1) ((C / c + 1) / (ν - μ))) hdiff.le
    rwa [mul_div_cancel₀ _ hdiff.ne'] at this
  linarith [Real.add_one_le_exp ((ν - μ) * t)]

/-- Boundedness above of `nilssonGrowthSet` from a sectorial exponential lower bound
(guarding `nilssonOrder` against the unbounded-supremum junk default). -/
theorem bddAbove_nilssonGrowthSet_of_lowerBound {σ : OnePoint ℂ} {R θ₁ θ₂ μ : ℝ} {f : ℂ → ℂ}
    (hθ : θ₁ < θ₂) {R' c : ℝ} (hc : 0 < c)
    (hlow : ∀ w ∈ sectorStrip R' θ₁ θ₂, c * Real.exp (μ * w.re) ≤ ‖f (sectorMap σ w)‖) :
    BddAbove (nilssonGrowthSet σ R θ₁ θ₂ f) :=
  ⟨μ, fun _ hν ↦ nilssonGrowthSet_le_of_lowerBound hθ hc hlow hν⟩

/-- Two-sided sectorial exponential bounds `c * exp(μ * Re(w)) ≤ ‖f(sectorMap σ w)‖ ≤
C * exp(μ * Re(w))` (`c > 0`, `C > 0`, `R' ≤ R`, `θ₁ < θ₂`) uniquely pin down
`nilssonOrder σ R θ₁ θ₂ f = μ`. -/
theorem nilssonOrder_eq_of_bounds {σ : OnePoint ℂ} {R θ₁ θ₂ μ : ℝ} {f : ℂ → ℂ}
    (hθ : θ₁ < θ₂) {R' c C : ℝ} (hR' : R' ≤ R) (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ w ∈ sectorStrip R' θ₁ θ₂, c * Real.exp (μ * w.re) ≤ ‖f (sectorMap σ w)‖)
    (hup : ∀ w ∈ sectorStrip R' θ₁ θ₂, ‖f (sectorMap σ w)‖ ≤ C * Real.exp (μ * w.re)) :
    nilssonOrder σ R θ₁ θ₂ f = μ := by
  have hmem : μ ∈ nilssonGrowthSet σ R θ₁ θ₂ f := ⟨R', hR', C, hC, hup⟩
  have hub : ∀ ν ∈ nilssonGrowthSet σ R θ₁ θ₂ f, ν ≤ μ :=
    fun _ hν ↦ nilssonGrowthSet_le_of_lowerBound hθ hc hlow hν
  rw [nilssonOrder_def]
  exact le_antisymm (csSup_le ⟨μ, hmem⟩ hub) (le_csSup ⟨μ, hub⟩ hmem)

/-- An analytic function `f` on `Metric.ball σ₀ (Real.exp R)` with finite analytic vanishing
order `analyticOrderAt f σ₀ = (d : ℕ∞)` belongs to `IsNilssonSector (some σ₀) R θ₁ θ₂`. -/
theorem isNilssonSector_of_analyticOrderAt {f : ℂ → ℂ} {σ₀ : ℂ} {R : ℝ} (θ₁ θ₂ : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball σ₀ (Real.exp R)))
    {d : ℕ} (hd : analyticOrderAt f σ₀ = (d : ℕ∞)) :
    IsNilssonSector (some σ₀) R θ₁ θ₂ f := by
  have hf₀ : AnalyticAt ℂ f σ₀ := hf σ₀ (Metric.mem_ball_self (Real.exp_pos R))
  rcases (hf₀.analyticOrderAt_ne_top).mp (by simp [hd]) with ⟨g₀, hg₀, _, heq⟩
  have hnat : analyticOrderNatAt f σ₀ = d := by simp [analyticOrderNatAt, hd]
  rcases Metric.eventually_nhds_iff.mp heq with ⟨δ, hδ, hδ_eq⟩
  refine ⟨hf.mono (sectorSet_subset_ball σ₀ R θ₁ θ₂), 1, fun _ ↦ (d : ℂ), fun _ ↦ 0,
    fun _ u ↦ g₀ (σ₀ + u), min R (Real.log (δ / 2)), min_le_left _ _, ?_, ?_⟩
  · intro _
    have hg₀' : AnalyticAt ℂ g₀ (σ₀ + 0) := by simpa using hg₀
    exact hg₀'.comp (analyticAt_const.add analyticAt_id)
  · intro w hw
    have hw_ball : dist (σ₀ + Complex.exp w) σ₀ < δ := by
      simpa [dist_self_add_left] using norm_exp_lt_of_mem_sectorStrip hδ hw
    have hfz := hδ_eq hw_ball
    rw [hnat] at hfz
    simp only [smul_eq_mul, add_sub_cancel_left] at hfz
    rw [sectorMap_some, Fin.sum_univ_one, pow_zero, mul_one, hfz, mul_comm, Complex.exp_natCast_mul]

/-- Exact evaluation of `nilssonOrder` at a finite point `σ₀ ∈ ℂ`: if `f` is complex-analytic on
`Metric.ball σ₀ (Real.exp R)` with `analyticOrderAt f σ₀ = (d : ℕ∞)` (`d : ℕ`) and `θ₁ < θ₂`,
then `nilssonOrder (some σ₀) R θ₁ θ₂ f = (d : ℝ)`. -/
theorem nilssonOrder_eq_of_analyticOrderAt {f : ℂ → ℂ} {σ₀ : ℂ} {R θ₁ θ₂ : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball σ₀ (Real.exp R)))
    {d : ℕ} (hd : analyticOrderAt f σ₀ = (d : ℕ∞)) (hθ : θ₁ < θ₂) :
    nilssonOrder (some σ₀) R θ₁ θ₂ f = (d : ℝ) := by
  have hf₀ : AnalyticAt ℂ f σ₀ := hf σ₀ (Metric.mem_ball_self (Real.exp_pos R))
  rcases (hf₀.analyticOrderAt_ne_top).mp (by simp [hd]) with ⟨g₀, hg₀, hg₀_ne, heq⟩
  have hnat : analyticOrderNatAt f σ₀ = d := by simp [analyticOrderNatAt, hd]
  have hg₀_pos : 0 < ‖g₀ σ₀‖ := norm_pos_iff.mpr hg₀_ne
  have hnear : ∀ᶠ z in nhds σ₀, dist (g₀ z) (g₀ σ₀) < ‖g₀ σ₀‖ / 2 :=
    hg₀.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (g₀ σ₀) (half_pos hg₀_pos))
  rcases Metric.eventually_nhds_iff.mp (heq.and hnear) with ⟨δ, hδ, hδ_both⟩
  apply nilssonOrder_eq_of_bounds hθ (min_le_left R (Real.log (δ / 2)))
    (half_pos hg₀_pos) (mul_pos zero_lt_two hg₀_pos)
  · intro w hw
    have hw_ball : dist (σ₀ + Complex.exp w) σ₀ < δ := by
      simpa [dist_self_add_left] using norm_exp_lt_of_mem_sectorStrip hδ hw
    obtain ⟨hfz, hgz⟩ := hδ_both hw_ball
    rw [hnat] at hfz
    simp only [smul_eq_mul, add_sub_cancel_left] at hfz
    rw [dist_eq_norm] at hgz
    have hglow : ‖g₀ σ₀‖ / 2 ≤ ‖g₀ (σ₀ + Complex.exp w)‖ := by
      have hsub := norm_sub_norm_le (g₀ σ₀) (g₀ (σ₀ + Complex.exp w))
      rw [norm_sub_rev] at hsub
      linarith
    rw [sectorMap_some, hfz, norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_natCast_mul]
    calc ‖g₀ σ₀‖ / 2 * Real.exp ((d : ℝ) * w.re)
        = Real.exp ((d : ℝ) * w.re) * (‖g₀ σ₀‖ / 2) := mul_comm _ _
      _ ≤ Real.exp ((d : ℝ) * w.re) * ‖g₀ (σ₀ + Complex.exp w)‖ :=
        mul_le_mul_of_nonneg_left hglow (Real.exp_pos _).le
  · intro w hw
    have hw_ball : dist (σ₀ + Complex.exp w) σ₀ < δ := by
      simpa [dist_self_add_left] using norm_exp_lt_of_mem_sectorStrip hδ hw
    obtain ⟨hfz, hgz⟩ := hδ_both hw_ball
    rw [hnat] at hfz
    simp only [smul_eq_mul, add_sub_cancel_left] at hfz
    rw [dist_eq_norm] at hgz
    have hgup : ‖g₀ (σ₀ + Complex.exp w)‖ ≤ 2 * ‖g₀ σ₀‖ := by
      linarith [norm_sub_norm_le (g₀ (σ₀ + Complex.exp w)) (g₀ σ₀)]
    rw [sectorMap_some, hfz, norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_natCast_mul]
    calc Real.exp ((d : ℝ) * w.re) * ‖g₀ (σ₀ + Complex.exp w)‖
        ≤ Real.exp ((d : ℝ) * w.re) * (2 * ‖g₀ σ₀‖) :=
          mul_le_mul_of_nonneg_left hgup (Real.exp_pos _).le
      _ = 2 * ‖g₀ σ₀‖ * Real.exp ((d : ℝ) * w.re) := mul_comm _ _

/-- Every nonzero polynomial `P : Polynomial ℂ` belongs to `IsNilssonSector (some σ₀) R θ₁ θ₂`
at every finite point `σ₀ ∈ ℂ`. -/
theorem isNilssonSector_eval_polynomial_some {P : Polynomial ℂ} (hP : P ≠ 0)
    (σ₀ : ℂ) (R θ₁ θ₂ : ℝ) :
    IsNilssonSector (some σ₀) R θ₁ θ₂ (fun z ↦ P.eval z) :=
  isNilssonSector_of_analyticOrderAt θ₁ θ₂
    ((AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _))
    (Polynomial.analyticOrderAt_eval hP σ₀)

/-- Exact Nilsson order of a nonzero polynomial `P : Polynomial ℂ` at a finite point `σ₀ ∈ ℂ`:
`nilssonOrder (some σ₀) R θ₁ θ₂ (fun z ↦ P.eval z) = (P.rootMultiplicity σ₀ : ℝ)`. -/
theorem nilssonOrder_eval_polynomial_some {P : Polynomial ℂ} (hP : P ≠ 0)
    (σ₀ : ℂ) (R : ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    nilssonOrder (some σ₀) R θ₁ θ₂ (fun z ↦ P.eval z) = (P.rootMultiplicity σ₀ : ℝ) :=
  nilssonOrder_eq_of_analyticOrderAt
    ((AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _))
    (Polynomial.analyticOrderAt_eval hP σ₀) hθ

/-- Every complex polynomial `P : Polynomial ℂ` belongs to `IsNilssonSector none R θ₁ θ₂` at
`∞` (`none : OnePoint ℂ`). -/
theorem isNilssonSector_eval_polynomial_none (P : Polynomial ℂ) (R θ₁ θ₂ : ℝ) :
    IsNilssonSector (none : OnePoint ℂ) R θ₁ θ₂ (fun z ↦ P.eval z) := by
  refine ⟨(AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _), P.natDegree + 1,
    fun l ↦ -(l.val : ℂ), fun _ ↦ 0, fun l _ ↦ P.coeff l.val, R, le_rfl,
    fun _ ↦ analyticAt_const, fun w _ ↦ ?_⟩
  rw [sectorMap_none]
  dsimp only
  rw [Polynomial.eval_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ P.coeff i * Complex.exp (-(i : ℂ) * w) * w ^ 0)
      (P.natDegree + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : Complex.exp (-(i : ℂ) * w) = Complex.exp (-w) ^ i := by
    rw [show -(i : ℂ) * w = (i : ℂ) * (-w) by ring, Complex.exp_natCast_mul]
  rw [pow_zero, mul_one, hexp]

/-- Exact Nilsson order of a nonzero complex polynomial `P : Polynomial ℂ` at `∞`:
`nilssonOrder none R θ₁ θ₂ (fun z ↦ P.eval z) = -(P.natDegree : ℝ)`. -/
theorem nilssonOrder_eval_polynomial_none {P : Polynomial ℂ} (hP : P ≠ 0)
    (R : ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    nilssonOrder (none : OnePoint ℂ) R θ₁ θ₂ (fun z ↦ P.eval z) = -(P.natDegree : ℝ) := by
  let d : ℕ := P.natDegree
  let q : ℂ → ℂ := fun u ↦ ∑ i ∈ Finset.range (d + 1), P.coeff i * u ^ (d - i)
  have hq_cont : Continuous q := by fun_prop
  have hq_zero : q 0 = P.leadingCoeff := by
    dsimp [q]
    rw [Finset.sum_range_succ]
    have htail : ∑ x ∈ Finset.range d, P.coeff x * (0 : ℂ) ^ (d - x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hx)), mul_zero]
    rw [htail, zero_add, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
  have hlead_pos : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hnear : ∀ᶠ u in nhds (0 : ℂ), dist (q u) P.leadingCoeff < ‖P.leadingCoeff‖ / 2 := by
    have h0 := hq_cont.continuousAt (x := 0)
    rw [ContinuousAt, hq_zero] at h0
    exact h0.eventually (Metric.ball_mem_nhds P.leadingCoeff (half_pos hlead_pos))
  rcases Metric.eventually_nhds_iff.mp hnear with ⟨δ, hδ, hδ_bound⟩
  have hfact : ∀ w : ℂ, P.eval (sectorMap (none : OnePoint ℂ) w) =
      Complex.exp (-w) ^ d * q (Complex.exp w) := by
    intro w
    rw [sectorMap_none, Polynomial.eval_eq_sum_range]
    change ∑ i ∈ Finset.range (d + 1), P.coeff i * Complex.exp (-w) ^ i =
      Complex.exp (-w) ^ d * ∑ i ∈ Finset.range (d + 1), P.coeff i * Complex.exp w ^ (d - i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hd_pow : Complex.exp (-w) ^ d = Complex.exp (-w) ^ i * Complex.exp (-w) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hcancel : Complex.exp (-w) ^ d * Complex.exp w ^ (d - i) = Complex.exp (-w) ^ i := by
      rw [hd_pow, mul_assoc, ← mul_pow, Complex.exp_neg,
        inv_mul_cancel₀ (Complex.exp_ne_zero w), one_pow, mul_one]
    rw [← hcancel]
    ring
  have hexp_norm : ∀ w : ℂ, ‖Complex.exp (-w) ^ d‖ = Real.exp (-(P.natDegree : ℝ) * w.re) := by
    intro w
    dsimp [d]
    rw [norm_pow, Complex.norm_exp, Complex.neg_re, ← Real.exp_natCast_mul]
    ring_nf
  apply nilssonOrder_eq_of_bounds hθ (min_le_left R (Real.log (δ / 2)))
    (half_pos hlead_pos) (mul_pos zero_lt_two hlead_pos)
  · intro w hw
    have hlt := hδ_bound (y := Complex.exp w)
      (by simpa [dist_zero_right] using norm_exp_lt_of_mem_sectorStrip hδ hw)
    rw [dist_eq_norm] at hlt
    have hq_low : ‖P.leadingCoeff‖ / 2 ≤ ‖q (Complex.exp w)‖ := by
      have hsub := norm_sub_norm_le P.leadingCoeff (q (Complex.exp w))
      rw [norm_sub_rev] at hsub
      linarith
    rw [hfact w, norm_mul, hexp_norm w]
    calc ‖P.leadingCoeff‖ / 2 * Real.exp (-(P.natDegree : ℝ) * w.re)
        = Real.exp (-(P.natDegree : ℝ) * w.re) * (‖P.leadingCoeff‖ / 2) := mul_comm _ _
      _ ≤ Real.exp (-(P.natDegree : ℝ) * w.re) * ‖q (Complex.exp w)‖ :=
        mul_le_mul_of_nonneg_left hq_low (Real.exp_pos _).le
  · intro w hw
    have hlt := hδ_bound (y := Complex.exp w)
      (by simpa [dist_zero_right] using norm_exp_lt_of_mem_sectorStrip hδ hw)
    rw [dist_eq_norm] at hlt
    have hq_up : ‖q (Complex.exp w)‖ ≤ 2 * ‖P.leadingCoeff‖ := by
      linarith [norm_sub_norm_le (q (Complex.exp w)) P.leadingCoeff]
    rw [hfact w, norm_mul, hexp_norm w]
    calc Real.exp (-(P.natDegree : ℝ) * w.re) * ‖q (Complex.exp w)‖
        ≤ Real.exp (-(P.natDegree : ℝ) * w.re) * (2 * ‖P.leadingCoeff‖) :=
          mul_le_mul_of_nonneg_left hq_up (Real.exp_pos _).le
      _ = 2 * ‖P.leadingCoeff‖ * Real.exp (-(P.natDegree : ℝ) * w.re) := mul_comm _ _

/-! ### 3. Rational Differential Systems and Scalar Differential Operators -/

/-- Pointwise evaluation `r.num.eval z / r.denom.eval z` of a complex rational function
`r : RatFunc ℂ` at `z ∈ ℂ`. -/
noncomputable def evalRatFunc (r : RatFunc ℂ) (z : ℂ) : ℂ :=
  r.num.eval z / r.denom.eval z

/-- Definitional equality for `evalRatFunc`. -/
theorem evalRatFunc_def (r : RatFunc ℂ) (z : ℂ) :
    evalRatFunc r z = r.num.eval z / r.denom.eval z := by
  rfl

@[simp, grind =]
theorem evalRatFunc_zero (z : ℂ) : evalRatFunc 0 z = 0 := by
  simp [evalRatFunc_def]

@[simp, grind =]
theorem evalRatFunc_one (z : ℂ) : evalRatFunc 1 z = 1 := by
  simp [evalRatFunc_def]

@[simp, grind =]
theorem evalRatFunc_C (c : ℂ) (z : ℂ) : evalRatFunc (RatFunc.C c) z = c := by
  simp [evalRatFunc_def]

@[simp, grind =]
theorem evalRatFunc_X (z : ℂ) : evalRatFunc RatFunc.X z = z := by
  simp [evalRatFunc_def]

@[simp, grind =]
theorem evalRatFunc_algebraMap (P : Polynomial ℂ) (z : ℂ) :
    evalRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) z = P.eval z := by
  simp [evalRatFunc_def]

/-- Evaluation of a reduced fraction `algebraMap p / algebraMap q` (`IsCoprime p q`, `q.Monic`)
via `TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div`. -/
theorem evalRatFunc_div_of_coprime {p q : Polynomial ℂ} (hpq : IsCoprime p q) (hq : q.Monic)
    (z : ℂ) :
    evalRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q) z = p.eval z / q.eval z := by
  obtain ⟨hnum, hdenom⟩ := (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div hpq hq).mpr rfl
  rw [evalRatFunc_def, hnum, hdenom]

/-- Predicate expressing that `Y : ℂ → Fin N → ℂ` is a complex-analytic vector solution on `U`
to the rational first-order linear differential system `Y' = A Y`, guarded against poles of the
entries of `A` on `U`. -/
def IsAnalyticVecSolution {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (U : Set ℂ) (Y : ℂ → Fin N → ℂ) : Prop :=
  (∀ z ∈ U, ∀ i k, (A i k).denom.eval z ≠ 0) ∧
    (∀ i, AnalyticOnNhd ℂ (fun z ↦ Y z i) U) ∧
    (∀ z ∈ U, ∀ i, deriv (fun w ↦ Y w i) z = ∑ k, evalRatFunc (A i k) z * Y z k)

/-- Definitional equality for `IsAnalyticVecSolution`. -/
theorem isAnalyticVecSolution_def {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (U : Set ℂ) (Y : ℂ → Fin N → ℂ) :
    IsAnalyticVecSolution A U Y =
      ((∀ z ∈ U, ∀ i k, (A i k).denom.eval z ≠ 0) ∧
        (∀ i, AnalyticOnNhd ℂ (fun z ↦ Y z i) U) ∧
        (∀ z ∈ U, ∀ i, deriv (fun w ↦ Y w i) z = ∑ k, evalRatFunc (A i k) z * Y z k)) := by
  rfl

@[grind =]
theorem isAnalyticVecSolution_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {U : Set ℂ} {Y : ℂ → Fin N → ℂ} :
    IsAnalyticVecSolution A U Y ↔
      (∀ z ∈ U, ∀ i k, (A i k).denom.eval z ≠ 0) ∧
        (∀ i, AnalyticOnNhd ℂ (fun z ↦ Y z i) U) ∧
        (∀ z ∈ U, ∀ i, deriv (fun w ↦ Y w i) z = ∑ k, evalRatFunc (A i k) z * Y z k) := by
  rfl

/-- Linear-form remainder function `R(z) = ∑ i, S_i(z) Y_i(z)` attached to a polynomial tuple
`S : Fin N → Polynomial ℂ` and a vector function `Y : ℂ → Fin N → ℂ`. -/
noncomputable def remFn {N : ℕ} (S : Fin N → Polynomial ℂ) (Y : ℂ → Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin N, (S i).eval z * Y z i

/-- Unapplied definitional equality for `remFn`. -/
theorem remFn_def {N : ℕ} (S : Fin N → Polynomial ℂ) (Y : ℂ → Fin N → ℂ) :
    remFn S Y = fun z ↦ ∑ i : Fin N, (S i).eval z * Y z i := by
  rfl

@[simp, grind =]
theorem remFn_apply {N : ℕ} (S : Fin N → Polynomial ℂ) (Y : ℂ → Fin N → ℂ) (z : ℂ) :
    remFn S Y z = ∑ i : Fin N, (S i).eval z * Y z i := by
  rfl

/-- Formal `K`-linear derivation `RatFunc.deriv` on `RatFunc K` packaged as a
`TauCeti.SigmaDerivation` for the identity `K`-algebra endomorphism `AlgHom.id K (RatFunc K)`. -/
noncomputable def ratFuncSigmaDeriv (K : Type*) [Field K] :
    TauCeti.SigmaDerivation (AlgHom.id K (RatFunc K)) where
  toFun := RatFunc.deriv
  map_add' := RatFunc.deriv_add
  map_smul' := RatFunc.deriv_smul
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AlgHom.id_apply, RatFunc.deriv_mul]
    ring
  map_one' := RatFunc.deriv_one

/-- Unapplied definitional equality for `ratFuncSigmaDeriv`. -/
theorem ratFuncSigmaDeriv_def (K : Type*) [Field K] :
    ⇑(ratFuncSigmaDeriv K) = RatFunc.deriv := by
  rfl

@[simp, grind =]
theorem ratFuncSigmaDeriv_apply (K : Type*) [Field K] (r : RatFunc K) :
    ratFuncSigmaDeriv K r = RatFunc.deriv r := by
  rfl

/-- The noncommutative Ore ring `ℂ(z)[∂]` of scalar linear differential operators with complex
rational function coefficients. -/
abbrev ComplexRatDiffOp : Type :=
  TauCeti.OreExtension (AlgHom.id ℂ (RatFunc ℂ)) (ratFuncSigmaDeriv ℂ)

/-- Pointwise evaluation `∑ k ≤ L.natDegree, evalRatFunc (L.coeff k) z * iteratedDeriv k f z`
of a scalar differential operator `L : ComplexRatDiffOp` on `f : ℂ → ℂ` at `z ∈ ℂ`. -/
noncomputable def evalComplexRatDiffOp (L : ComplexRatDiffOp) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (L.natDegree + 1), evalRatFunc (L.coeff k) z * iteratedDeriv k f z

/-- Definitional equality for `evalComplexRatDiffOp`. -/
theorem evalComplexRatDiffOp_def (L : ComplexRatDiffOp) (f : ℂ → ℂ) (z : ℂ) :
    evalComplexRatDiffOp L f z =
      ∑ k ∈ Finset.range (L.natDegree + 1), evalRatFunc (L.coeff k) z * iteratedDeriv k f z := by
  rfl

@[simp, grind =]
theorem evalComplexRatDiffOp_zero (f : ℂ → ℂ) (z : ℂ) :
    evalComplexRatDiffOp 0 f z = 0 := by
  simp [evalComplexRatDiffOp_def]

/-- Evaluating a zero-order multiplication operator `TauCeti.OreExtension.C r` at `z` multiplies
`f z` by `evalRatFunc r z`. -/
@[simp, grind =]
theorem evalComplexRatDiffOp_C (r : RatFunc ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalComplexRatDiffOp (TauCeti.OreExtension.C r) f z = evalRatFunc r z * f z := by
  rw [evalComplexRatDiffOp_def, TauCeti.OreExtension.natDegree_C]
  simp [TauCeti.OreExtension.coeff_C]

/-- Predicate expressing that the scalar differential operator `L : ComplexRatDiffOp` annihilates
`f : ℂ → ℂ` at every point `z ∈ U` where none of the coefficient denominators `(L.coeff k).denom`
(`k ≤ L.natDegree`) vanish. -/
def AnnihilatesOn (L : ComplexRatDiffOp) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, (∀ k ≤ L.natDegree, (L.coeff k).denom.eval z ≠ 0) →
    evalComplexRatDiffOp L f z = 0

/-- Definitional equality for `AnnihilatesOn`. -/
theorem annihilatesOn_def (L : ComplexRatDiffOp) (U : Set ℂ) (f : ℂ → ℂ) :
    AnnihilatesOn L U f =
      (∀ z ∈ U, (∀ k ≤ L.natDegree, (L.coeff k).denom.eval z ≠ 0) →
        evalComplexRatDiffOp L f z = 0) := by
  rfl

@[grind =]
theorem annihilatesOn_iff {L : ComplexRatDiffOp} {U : Set ℂ} {f : ℂ → ℂ} :
    AnnihilatesOn L U f ↔
      ∀ z ∈ U, (∀ k ≤ L.natDegree, (L.coeff k).denom.eval z ≠ 0) →
        evalComplexRatDiffOp L f z = 0 := by
  rfl


end PaperLib.SiegelShidlovsky.Sector
