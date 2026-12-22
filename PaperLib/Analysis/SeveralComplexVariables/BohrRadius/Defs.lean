module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Multidimensional Bohr Radii, Carathéodory Classes, and Minkowski $\ell^n_q$ Balls

This module defines the normalized positive-real-part Carathéodory class
`Complex.caratheodoryClass` and its polynomial and $m$-homogeneous subclasses
`Complex.caratheodoryPolynomials` and `Complex.homogCaratheodoryClass`, the open Minkowski
$\ell^n_q$ unit balls `Complex.lpUnitBall`, the $p$-powered Bohr sum `Complex.poweredBohrSum`, the
$p$-powered, classical, and arithmetic Bohr radii (`Complex.poweredBohrRadius`,
`Complex.classicalBohrRadius`, `Complex.arithmeticBohrRadiusClass`, `Complex.arithmeticBohrRadius`),
and the Reinhardt scaling functional `Complex.reinhardtScaling`, establishing functoriality,
convexity, polynomial Cauchy--Taylor identification, $\ell^n_q$-ball geometry, scaling and Hölder
evaluations, and bidisc separation witnesses in $\mathbb{C}^2$.

## Main declarations

* `Complex.caratheodoryClass`, `Complex.caratheodoryPolynomials`, `Complex.homogCaratheodoryClass`,
  `Complex.const_one_mem_caratheodoryClass`, `Complex.comp_mem_caratheodoryClass`,
  `Complex.homogCaratheodoryClass_subset_caratheodoryPolynomials`,
  `Complex.caratheodoryPolynomials_subset_caratheodoryClass`, `Complex.convex_caratheodoryClass`.
* `Complex.poweredBohrSum`, `Complex.poweredBohrRadius`, `Complex.classicalBohrRadius`,
  `Complex.arithmeticBohrRadiusClass`, `Complex.arithmeticBohrRadius`, `Complex.reinhardtScaling`,
  `Complex.poweredBohrSum_eq_tsum`, `Complex.poweredBohrSum_le_one_iff`,
  `Complex.poweredBohrSum_le_one_iff_tsum`, `Complex.holomorphicTaylorCoeff_mvPolynomial_eval`.
* `Complex.lpUnitBall`, `Complex.lpUnitBall_top_eq_pi_ball`, `Complex.mem_lpUnitBall_ofReal_iff`,
  `Complex.mem_lpUnitBall_one_iff`, `Complex.lpUnitBall_fin_one`, `Complex.isOpen_lpUnitBall`,
  `Complex.isBounded_lpUnitBall`, `Complex.isCompleteReinhardt_lpUnitBall`,
  `Complex.isLogConvex_lpUnitBall`, `Complex.lpUnitBall_anti`.
* `Complex.holomorphicTaylorCoeff_comp_smul`, `Complex.poweredBohrSum_comp_smul`,
  `Complex.reinhardtScaling_smul_right`, `Complex.reinhardtScaling_smul_left`,
  `Complex.reinhardtScaling_lpUnitBall_one`, `Complex.reinhardtScaling_lpUnitBall_ofReal_one`,
  `Complex.reinhardtScaling_lpUnitBall_top_one`, `Complex.arithmeticBohrRadiusClass_anti`,
  `Complex.arithmeticBohrRadius_mono`, `Complex.arithmeticBohrRadius_smul`,
  `Complex.exists_nonconst_mem_homogCaratheodoryClass_bidisc`,
  `Complex.exists_differentiableOn_apply_zero_one_notMem_caratheodoryClass_bidisc`,
  `Complex.strictSubset_lpUnitBall_one_two_top`.

## References

* Vasudevarao Allu, Himadri Halder, Subhadip Pal, *Arithmetic Bohr radius for the Minkowski
  space*, arXiv:2309.15550 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Complex

/-! ### Carathéodory Classes and Polynomial Subclasses -/

section Caratheodory

/-- The *normalized Carathéodory class* `ℬ(Ω)` on `Ω ⊆ Fin n → ℂ`: maps `f : (Fin n → ℂ) → ℂ`
complex differentiable on `Ω` satisfying `0 < (f z).re` for all `z ∈ Ω` and `f 0 = 1`. -/
def caratheodoryClass {n : ℕ} (Ω : Set (Fin n → ℂ)) : Set ((Fin n → ℂ) → ℂ) :=
  {f | DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, 0 < (f z).re) ∧ f 0 = 1}

/-- Definitional unfolding of `Complex.caratheodoryClass`. -/
theorem caratheodoryClass_def {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    caratheodoryClass Ω = {f | DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, 0 < (f z).re) ∧ f 0 = 1} := by
  rw [caratheodoryClass]

@[simp, grind =]
theorem mem_caratheodoryClass_iff {n : ℕ} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} :
    f ∈ caratheodoryClass Ω ↔ DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, 0 < (f z).re) ∧ f 0 = 1 := by
  rw [caratheodoryClass]; rfl

/-- The *Carathéodory polynomial subclass* `𝒫(Ω)` of functions in `caratheodoryClass Ω` agreeing on
`Ω` with a multivariate complex polynomial. -/
def caratheodoryPolynomials {n : ℕ} (Ω : Set (Fin n → ℂ)) : Set ((Fin n → ℂ) → ℂ) :=
  {f ∈ caratheodoryClass Ω | ∃ P : MvPolynomial (Fin n) ℂ, ∀ z ∈ Ω, f z = MvPolynomial.eval z P}

/-- Definitional unfolding of `Complex.caratheodoryPolynomials`. -/
theorem caratheodoryPolynomials_def {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    caratheodoryPolynomials Ω = {f ∈ caratheodoryClass Ω |
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z ∈ Ω, f z = MvPolynomial.eval z P} := by
  rw [caratheodoryPolynomials]

@[simp, grind =]
theorem mem_caratheodoryPolynomials_iff {n : ℕ} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} :
    f ∈ caratheodoryPolynomials Ω ↔ f ∈ caratheodoryClass Ω ∧
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z ∈ Ω, f z = MvPolynomial.eval z P := by
  rw [caratheodoryPolynomials]; rfl

/-- The *$m$-homogeneous Carathéodory subclass* `𝒫^m(Ω)` of functions in `caratheodoryClass Ω` of
the form `1 + P_m` on `Ω` for an `m`-homogeneous polynomial `P_m : MvPolynomial (Fin n) ℂ`. -/
def homogCaratheodoryClass {n : ℕ} (Ω : Set (Fin n → ℂ)) (m : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {f ∈ caratheodoryClass Ω |
    ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m ∧ ∀ z ∈ Ω, f z = 1 + MvPolynomial.eval z P}

/-- Definitional unfolding of `Complex.homogCaratheodoryClass`. -/
theorem homogCaratheodoryClass_def {n : ℕ} (Ω : Set (Fin n → ℂ)) (m : ℕ) :
    homogCaratheodoryClass Ω m = {f ∈ caratheodoryClass Ω | ∃ P : MvPolynomial (Fin n) ℂ,
      P.IsHomogeneous m ∧ ∀ z ∈ Ω, f z = 1 + MvPolynomial.eval z P} := by
  rw [homogCaratheodoryClass]

@[simp, grind =]
theorem mem_homogCaratheodoryClass_iff {n : ℕ} {Ω : Set (Fin n → ℂ)} {m : ℕ}
    {f : (Fin n → ℂ) → ℂ} :
    f ∈ homogCaratheodoryClass Ω m ↔ f ∈ caratheodoryClass Ω ∧
      ∃ P : MvPolynomial (Fin n) ℂ,
        P.IsHomogeneous m ∧ ∀ z ∈ Ω, f z = 1 + MvPolynomial.eval z P := by
  rw [homogCaratheodoryClass]; rfl

/-- The constant function `1` belongs to `caratheodoryClass Ω` for every `Ω`. -/
theorem const_one_mem_caratheodoryClass {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    (fun _ ↦ (1 : ℂ)) ∈ caratheodoryClass Ω :=
  ⟨differentiableOn_const 1, fun _ _ ↦ by simp, rfl⟩

/-- `caratheodoryClass Ω` is always nonempty (`1 ∈ caratheodoryClass Ω`). -/
theorem caratheodoryClass_nonempty {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    (caratheodoryClass Ω).Nonempty := ⟨_, const_one_mem_caratheodoryClass Ω⟩

/-- The constant function `1` belongs to `caratheodoryPolynomials Ω`. -/
theorem const_one_mem_caratheodoryPolynomials {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    (fun _ ↦ (1 : ℂ)) ∈ caratheodoryPolynomials Ω :=
  ⟨const_one_mem_caratheodoryClass Ω, 1, fun _ _ ↦ by simp⟩

/-- Every Carathéodory polynomial function on `Ω` belongs to `caratheodoryClass Ω`. -/
theorem caratheodoryPolynomials_subset_caratheodoryClass {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    caratheodoryPolynomials Ω ⊆ caratheodoryClass Ω := fun _ hf ↦ hf.1

/-- Every `m`-homogeneous Carathéodory function on `Ω` belongs to `caratheodoryClass Ω`. -/
theorem homogCaratheodoryClass_subset_caratheodoryClass {n : ℕ} (Ω : Set (Fin n → ℂ)) (m : ℕ) :
    homogCaratheodoryClass Ω m ⊆ caratheodoryClass Ω := fun _ hf ↦ hf.1

/-- Every `m`-homogeneous Carathéodory function on `Ω` belongs to `caratheodoryPolynomials Ω`. -/
theorem homogCaratheodoryClass_subset_caratheodoryPolynomials {n : ℕ} (Ω : Set (Fin n → ℂ))
    (m : ℕ) : homogCaratheodoryClass Ω m ⊆ caratheodoryPolynomials Ω := by
  rintro f ⟨hf, P, _, hP⟩; exact ⟨hf, 1 + P, fun z hz ↦ by simp [hP z hz]⟩

/-- Antitonicity of `caratheodoryClass` with respect to the domain `Ω`. -/
@[gcongr]
theorem caratheodoryClass_anti {n : ℕ} {Ω₁ Ω₂ : Set (Fin n → ℂ)} (h : Ω₁ ⊆ Ω₂) :
    caratheodoryClass Ω₂ ⊆ caratheodoryClass Ω₁ :=
  fun _ hf ↦ ⟨hf.1.mono h, fun z hz ↦ hf.2.1 z (h hz), hf.2.2⟩

/-- Pullback of `caratheodoryClass` along any complex differentiable map `φ` mapping `Ω₁` into `Ω₂`
with `φ 0 = 0`. -/
theorem comp_mem_caratheodoryClass {m n : ℕ} {Ω₁ : Set (Fin m → ℂ)} {Ω₂ : Set (Fin n → ℂ)}
    {φ : (Fin m → ℂ) → (Fin n → ℂ)} (hφ : DifferentiableOn ℂ φ Ω₁) (hmaps : MapsTo φ Ω₁ Ω₂)
    (hφ₀ : φ 0 = 0) {f : (Fin n → ℂ) → ℂ} (hf : f ∈ caratheodoryClass Ω₂) :
    f ∘ φ ∈ caratheodoryClass Ω₁ :=
  ⟨hf.1.comp hφ hmaps, fun z hz ↦ hf.2.1 (φ z) (hmaps hz),
    by simp [Function.comp_apply, hφ₀, hf.2.2]⟩

/-- Real convexity of `caratheodoryClass Ω`. -/
theorem convex_caratheodoryClass {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    Convex ℝ (caratheodoryClass Ω) := by
  rintro f ⟨hf_diff, hf_re, hf₀⟩ g ⟨hg_diff, hg_re, hg₀⟩ a b ha hb hab
  have heq : a • f + b • g = fun z ↦ (a : ℂ) * f z + (b : ℂ) * g z := by ext z; simp [real_smul]
  refine ⟨heq ▸ (hf_diff.const_mul (a : ℂ)).add (hg_diff.const_mul (b : ℂ)), fun z hz ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hg_re z hz
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hf_re z hz)) (mul_nonneg hb (hg_re z hz).le)
  · simp only [Pi.add_apply, Pi.smul_apply, hf₀, hg₀, real_smul, mul_one]; exact_mod_cast hab

end Caratheodory

/-! ### Minkowski $\ell^n_q$ Balls, Multidimensional Bohr Radii, and Reinhardt Scaling -/

section BohrDefs

/-- The open Minkowski `ℓ^n_q` unit ball `{z : Fin n → ℂ | ‖WithLp.toLp q z‖ < 1}` in `ℂ^n`. -/
noncomputable def lpUnitBall (q : ℝ≥0∞) (n : ℕ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | ‖WithLp.toLp q z‖ < 1}

/-- Definitional unfolding of `Complex.lpUnitBall`. -/
theorem lpUnitBall_def (q : ℝ≥0∞) (n : ℕ) :
    lpUnitBall q n = {z : Fin n → ℂ | ‖WithLp.toLp q z‖ < 1} := by rw [lpUnitBall]

@[simp, grind =]
theorem mem_lpUnitBall_iff {q : ℝ≥0∞} {n : ℕ} {z : Fin n → ℂ} :
    z ∈ lpUnitBall q n ↔ ‖WithLp.toLp q z‖ < 1 := by rw [lpUnitBall]; rfl

/-- The *$p$-powered Bohr sum* of `f : (Fin n → ℂ) → ℂ` at polyradius `r : Fin n → ℝ`, evaluated in
`ℝ≥0∞`, grouping nonzero multi-indices by homogeneous degree `∑ j, α j = m + 1` via
`Finset.Nat.antidiagonalTuple n (m + 1)`. -/
noncomputable def poweredBohrSum {n : ℕ} (p : ℝ) (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖holomorphicTaylorCoeff f 0 0‖ ^ p +
    ∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ^ (1 / p) / 2

/-- Definitional unfolding of `Complex.poweredBohrSum`. -/
theorem poweredBohrSum_def {n : ℕ} (p : ℝ) (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) :
    poweredBohrSum p f r = (ENNReal.ofReal ‖holomorphicTaylorCoeff f 0 0‖ ^ p +
      ∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
        (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ^
      (1 / p) / 2 := by rw [poweredBohrSum]

/-- The *$p$-powered Bohr radius* `H^n_p(Ω)` of `Ω ⊆ Fin n → ℂ` with respect to
`caratheodoryClass Ω`, valued in `ℝ≥0∞`. -/
noncomputable def poweredBohrRadius {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℂ)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 ≤ ρ ∧ r = ENNReal.ofReal ρ ∧
    ∀ f ∈ caratheodoryClass Ω, ∀ z ∈ (ρ : ℂ) • Ω, poweredBohrSum p f (fun j ↦ ‖z j‖) ≤ 1}

/-- Definitional unfolding of `Complex.poweredBohrRadius`. -/
theorem poweredBohrRadius_def {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℂ)) :
    poweredBohrRadius p Ω = sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 ≤ ρ ∧ r = ENNReal.ofReal ρ ∧
      ∀ f ∈ caratheodoryClass Ω, ∀ z ∈ (ρ : ℂ) • Ω, poweredBohrSum p f (fun j ↦ ‖z j‖) ≤ 1} := by
  rw [poweredBohrRadius]

/-- The *classical Bohr radius* `K^n(Ω)` of `Ω ⊆ Fin n → ℂ`, valued in `ℝ≥0∞`. -/
noncomputable def classicalBohrRadius {n : ℕ} (Ω : Set (Fin n → ℂ)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ r = ENNReal.ofReal ρ ∧
    ∀ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f Ω → ∀ z ∈ (ρ : ℂ) • Ω,
      (∑' α : Fin n → ℕ, ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, ‖z j‖ ^ α j)) ≤
        sSup ((fun w ↦ ENNReal.ofReal ‖f w‖) '' Ω)}

/-- Definitional unfolding of `Complex.classicalBohrRadius`. -/
theorem classicalBohrRadius_def {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    classicalBohrRadius Ω = sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ r = ENNReal.ofReal ρ ∧
      ∀ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f Ω → ∀ z ∈ (ρ : ℂ) • Ω,
        (∑' α : Fin n → ℕ, ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, ‖z j‖ ^ α j)) ≤
          sSup ((fun w ↦ ENNReal.ofReal ‖f w‖) '' Ω)} := by rw [classicalBohrRadius]

/-- The *arithmetic Bohr radius* `A_p(ℱ)` of a function class `ℱ ⊆ (Fin n → ℂ) → ℂ` in `ℝ≥0∞`. -/
noncomputable def arithmeticBohrRadiusClass {n : ℕ} (p : ℝ) (ℱ : Set ((Fin n → ℂ) → ℂ)) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ | ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
    t = ENNReal.ofReal ((∑ j, r j) / n) ∧ ∀ f ∈ ℱ, poweredBohrSum p f r ≤ 1}

/-- Definitional unfolding of `Complex.arithmeticBohrRadiusClass`. -/
theorem arithmeticBohrRadiusClass_def {n : ℕ} (p : ℝ) (ℱ : Set ((Fin n → ℂ) → ℂ)) :
    arithmeticBohrRadiusClass p ℱ = sSup {t : ℝ≥0∞ | ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
      t = ENNReal.ofReal ((∑ j, r j) / n) ∧ ∀ f ∈ ℱ, poweredBohrSum p f r ≤ 1} := by
  rw [arithmeticBohrRadiusClass]

/-- The *arithmetic Bohr radius* `A_p(Ω) := A_p(ℬ(Ω))` of `Ω ⊆ Fin n → ℂ`. -/
noncomputable def arithmeticBohrRadius {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℂ)) : ℝ≥0∞ :=
  arithmeticBohrRadiusClass p (caratheodoryClass Ω)

/-- Definitional unfolding of `Complex.arithmeticBohrRadius`. -/
theorem arithmeticBohrRadius_def {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℂ)) :
    arithmeticBohrRadius p Ω = arithmeticBohrRadiusClass p (caratheodoryClass Ω) := by
  rw [arithmeticBohrRadius]

/-- The *Reinhardt scaling functional* `S(Ω₁, Ω₂) = inf {t > 0 | Ω₁ ⊆ t Ω₂}` in `ℝ≥0∞`. -/
noncomputable def reinhardtScaling {n : ℕ} (Ω₁ Ω₂ : Set (Fin n → ℂ)) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ s = ENNReal.ofReal t ∧ Ω₁ ⊆ (t : ℂ) • Ω₂}

/-- Definitional unfolding of `Complex.reinhardtScaling`. -/
theorem reinhardtScaling_def {n : ℕ} (Ω₁ Ω₂ : Set (Fin n → ℂ)) :
    reinhardtScaling Ω₁ Ω₂ =
      sInf {s : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ s = ENNReal.ofReal t ∧ Ω₁ ⊆ (t : ℂ) • Ω₂} := by
  rw [reinhardtScaling]

end BohrDefs

/-! ### Grouped vs. Ungrouped Powered Bohr Sums and Polynomial Taylor Identification -/

section BohrSumAndTaylor

private lemma tsum_grouped_eq_tsum {n : ℕ} (g : (Fin n → ℕ) → ℝ≥0∞) :
    g 0 + (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1), g α) =
      ∑' α : Fin n → ℕ, g α := by
  classical
  rw [← sum_add_tsum_compl ({0} : Finset (Fin n → ℕ)) g, Finset.sum_singleton]
  congr 1
  have hsum_pos {α : Fin n → ℕ} (hα : α ∉ ({0} : Set (Fin n → ℕ))) : 0 < ∑ j, α j :=
    Nat.pos_of_ne_zero fun h0 ↦ hα <| mem_singleton_iff.mpr <|
      funext fun j ↦ (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
  let e : (Σ m : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n (m + 1)}) ≃
      ↥({0} : Set (Fin n → ℕ))ᶜ :=
    { toFun := fun ⟨m, α, hα⟩ ↦ ⟨α, fun h0 ↦ by
        have hm := Finset.Nat.mem_antidiagonalTuple.mp hα
        rw [mem_singleton_iff.mp h0] at hm; simp at hm⟩
      invFun := fun ⟨α, hα⟩ ↦ ⟨(∑ j, α j) - 1, α,
        Finset.Nat.mem_antidiagonalTuple.mpr (Nat.sub_add_cancel (hsum_pos hα)).symm⟩
      left_inv := fun ⟨m, α, hα⟩ ↦ by
        have hm : (∑ j, α j) - 1 = m := by
          rw [Finset.Nat.mem_antidiagonalTuple.mp hα, Nat.add_sub_cancel]
        cases hm; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Finset.coe_singleton 0, ← e.tsum_eq, tsum_sigma']
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n (m + 1)) g).symm

/-- Ungrouped monomial `tsum` representation of `Complex.poweredBohrSum`. -/
theorem poweredBohrSum_eq_tsum {n : ℕ} (p : ℝ) (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ) :
    poweredBohrSum p f r = (∑' α : Fin n → ℕ,
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ^ (1 / p) / 2 := by
  rw [poweredBohrSum_def, ← tsum_grouped_eq_tsum]; simp

/-- For `0 < p`, `poweredBohrSum p f r ≤ 1` holds if and only if the homogeneous-degree-grouped
`p`-powered series is at most `2 ^ p`. -/
theorem poweredBohrSum_le_one_iff {n : ℕ} {p : ℝ} (hp : 0 < p) (f : (Fin n → ℂ) → ℂ)
    (r : Fin n → ℝ) :
    poweredBohrSum p f r ≤ 1 ↔
      ENNReal.ofReal ‖holomorphicTaylorCoeff f 0 0‖ ^ p +
        (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ≤
        (2 : ℝ≥0∞) ^ p := by
  rw [poweredBohrSum_def,
    ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    one_mul, ← ENNReal.rpow_le_rpow_iff hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]

/-- For `0 < p`, `poweredBohrSum p f r ≤ 1` holds if and only if the ungrouped multi-indexed
`p`-powered series over `α : Fin n → ℕ` is at most `2 ^ p`. -/
theorem poweredBohrSum_le_one_iff_tsum {n : ℕ} {p : ℝ} (hp : 0 < p) (f : (Fin n → ℂ) → ℂ)
    (r : Fin n → ℝ) :
    poweredBohrSum p f r ≤ 1 ↔
      (∑' α : Fin n → ℕ,
        (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ≤
        (2 : ℝ≥0∞) ^ p := by
  rw [poweredBohrSum_le_one_iff hp, ← tsum_grouped_eq_tsum]; simp

/-- The multivariate Cauchy--Taylor coefficient of polynomial evaluation `z ↦ MvPolynomial.eval z P`
at `0` equals `P.coeff (Finsupp.equivFunOnFinite.symm α)`. -/
@[simp]
theorem holomorphicTaylorCoeff_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (α : Fin n → ℕ) :
    holomorphicTaylorCoeff (fun z ↦ MvPolynomial.eval z P) 0 α =
      P.coeff (Finsupp.equivFunOnFinite.symm α) := by
  have hmon_diff (d : Fin n →₀ ℕ) : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ j, z j ^ d j) := by
    classical
    suffices ∀ s : Finset (Fin n), Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ j ∈ s, z j ^ d j) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.prod_insert hj]; exact ((differentiable_apply j).pow (d j)).fun_mul ih
  have hf_diff : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) univ := by
    classical
    rw [funext fun z ↦ MvPolynomial.eval_eq' z P]
    suffices ∀ s : Finset (Fin n →₀ ℕ),
        Differentiable ℂ (fun z : Fin n → ℂ ↦ ∑ d ∈ s, P.coeff d * ∏ j, z j ^ d j) from
      (this P.support).differentiableOn
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert d s hd ih =>
      simp only [Finset.sum_insert hd]; exact ((hmon_diff d).const_mul (P.coeff d)).fun_add ih
  let c' : (Fin n → ℕ) → ℂ := fun β ↦ P.coeff (Finsupp.equivFunOnFinite.symm β)
  have hc'_sum : ∀ z ∈ (univ : Set (Fin n → ℂ)),
      HasSum (fun β : Fin n → ℕ ↦ (∏ j, z j ^ β j) • c' β) (MvPolynomial.eval z P) := fun z _ ↦ by
    let S : Finset (Fin n → ℕ) := P.support.map Finsupp.equivFunOnFinite.toEmbedding
    have hzero : ∀ β ∉ S, (∏ j, z j ^ β j) • c' β = 0 := fun β hβ ↦ by
      have hnot : Finsupp.equivFunOnFinite.symm β ∉ P.support := fun hmem ↦
        hβ (Finset.mem_map.mpr ⟨Finsupp.equivFunOnFinite.symm β, hmem, by simp⟩)
      simp [c', MvPolynomial.notMem_support_iff.mp hnot]
    have hsum_eq : (∑ β ∈ S, (∏ j, z j ^ β j) • c' β) = MvPolynomial.eval z P := by
      rw [MvPolynomial.eval_eq', Finset.sum_map]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [c', smul_eq_mul, mul_comm]
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hzero
  have huniq := (existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (univ_nonempty (α := Fin n → ℂ)) isOpen_univ isCompleteReinhardt_univ hf_diff).unique
    (fun z hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_univ isCompleteReinhardt_univ hf_diff hz) hc'_sum
  exact congr_fun huniq α

end BohrSumAndTaylor

/-! ### Geometry of Minkowski $\ell^n_q$ Unit Balls -/

section LpUnitBall

private lemma rpow_lt_one_iff_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ y < 1 ↔ x < 1 := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ Real.rpow_lt_one hx hlt hy⟩
  by_contra! hge; exact (Real.one_le_rpow hge hy.le).not_gt hlt

/-- For `q = ⊤`, `lpUnitBall ⊤ n` is the open unit polydisc `∏ j, ball 0 1`. -/
theorem lpUnitBall_top_eq_pi_ball (n : ℕ) :
    lpUnitBall ⊤ n = univ.pi fun _ : Fin n ↦ ball (0 : ℂ) 1 := by
  ext z
  rw [mem_lpUnitBall_iff, PiLp.norm_toLp, ← mem_ball_zero_iff, ball_pi (0 : Fin n → ℂ) zero_lt_one]
  rfl

/-- For real `0 < q`, `z ∈ lpUnitBall (ENNReal.ofReal q) n` if and only if `∑ j, ‖z j‖ ^ q < 1`. -/
theorem mem_lpUnitBall_ofReal_iff {q : ℝ} {n : ℕ} {z : Fin n → ℂ} (hq : 0 < q) :
    z ∈ lpUnitBall (ENNReal.ofReal q) n ↔ ∑ j, ‖z j‖ ^ q < 1 := by
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hpos : 0 < (ENNReal.ofReal q).toReal := by rw [htoReal]; exact hq
  rw [mem_lpUnitBall_iff, PiLp.norm_eq_sum hpos, htoReal]
  exact rpow_lt_one_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) (one_div_pos.mpr hq)

/-- Membership in the `ℓ^n_1` unit ball `lpUnitBall 1 n` is `∑ j, ‖z j‖ < 1`. -/
@[grind =]
theorem mem_lpUnitBall_one_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ lpUnitBall 1 n ↔ ∑ j, ‖z j‖ < 1 := by
  simpa using mem_lpUnitBall_ofReal_iff (q := 1) (z := z) zero_lt_one

/-- In dimension `1`, `lpUnitBall q 1` coincides with `Metric.ball (0 : Fin 1 → ℂ) 1` for every
`1 ≤ q`. -/
theorem lpUnitBall_fin_one {q : ℝ≥0∞} (hq : 1 ≤ q) :
    lpUnitBall q 1 = ball (0 : Fin 1 → ℂ) 1 := by
  ext z; rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp [lpUnitBall_top_eq_pi_ball, ball_pi (0 : Fin 1 → ℂ) zero_lt_one]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    rw [← ENNReal.ofReal_toReal hq_top, mem_lpUnitBall_ofReal_iff hq_pos, Fin.sum_univ_one,
      ball_pi (0 : Fin 1 → ℂ) zero_lt_one]
    simp only [mem_univ_pi, Fin.forall_fin_one, mem_ball_zero_iff, Pi.zero_apply]
    exact rpow_lt_one_iff_of_nonneg (norm_nonneg (z 0)) hq_pos

/-- For `0 < q`, the origin belongs to `lpUnitBall q n`. -/
theorem zero_mem_lpUnitBall {q : ℝ≥0∞} (hq : 0 < q) (n : ℕ) :
    (0 : Fin n → ℂ) ∈ lpUnitBall q n := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp [lpUnitBall_top_eq_pi_ball]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
    rw [← ENNReal.ofReal_toReal hq_top, mem_lpUnitBall_ofReal_iff hq_pos]
    simp [Real.zero_rpow hq_pos.ne']

/-- For `0 < q`, `lpUnitBall q n` is nonempty (`0 ∈ lpUnitBall q n`). -/
theorem nonempty_lpUnitBall {q : ℝ≥0∞} (hq : 0 < q) (n : ℕ) :
    (lpUnitBall q n).Nonempty := ⟨0, zero_mem_lpUnitBall hq n⟩

/-- Every coordinate of a point in `lpUnitBall q n` (`0 < q`) has modulus strictly less than `1`. -/
theorem norm_apply_lt_one_of_mem_lpUnitBall {q : ℝ≥0∞} {n : ℕ} (hq : 0 < q) {z : Fin n → ℂ}
    (hz : z ∈ lpUnitBall q n) (j : Fin n) : ‖z j‖ < 1 := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rw [lpUnitBall_top_eq_pi_ball] at hz; exact mem_ball_zero_iff.mp (hz j trivial)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
    rw [← ENNReal.ofReal_toReal hq_top, mem_lpUnitBall_ofReal_iff hq_pos] at hz
    have hj : ‖z j‖ ^ q.toReal ≤ ∑ i : Fin n, ‖z i‖ ^ q.toReal :=
      Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
    exact (rpow_lt_one_iff_of_nonneg (norm_nonneg _) hq_pos).mp (hj.trans_lt hz)

/-- For `1 ≤ q`, `lpUnitBall q n` is open in the product topology on `Fin n → ℂ`. -/
theorem isOpen_lpUnitBall {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) :
    IsOpen (lpUnitBall q n) := by
  have _ : Fact (1 ≤ q) := Fact.mk hq
  have heq : lpUnitBall q n = (PiLp.homeomorph q (fun _ : Fin n ↦ ℂ)).symm ⁻¹'
      ball (0 : PiLp q (fun _ : Fin n ↦ ℂ)) 1 := by
    ext z; simp [mem_lpUnitBall_iff, PiLp.homeomorph]
  rw [heq]
  exact isOpen_ball.preimage (PiLp.homeomorph q (fun _ : Fin n ↦ ℂ)).symm.continuous

/-- For `1 ≤ q`, `lpUnitBall q n` is bounded in `Fin n → ℂ`. -/
theorem isBounded_lpUnitBall {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) :
    Bornology.IsBounded (lpUnitBall q n) := by
  refine (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)).subset fun z hz ↦ ?_
  rw [ball_pi (0 : Fin n → ℂ) zero_lt_one]
  intro j _; simpa using norm_apply_lt_one_of_mem_lpUnitBall (zero_lt_one.trans_le hq) hz j

/-- For `0 < q`, `lpUnitBall q n` is a complete Reinhardt set. -/
theorem isCompleteReinhardt_lpUnitBall {q : ℝ≥0∞} (hq : 0 < q) (n : ℕ) :
    IsCompleteReinhardt (lpUnitBall q n) := by
  rw [isCompleteReinhardt_iff]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rw [lpUnitBall_top_eq_pi_ball]
    intro z w hz hw j _
    exact mem_ball_zero_iff.mpr ((hw j).trans_lt (mem_ball_zero_iff.mp (hz j trivial)))
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
    intro z w hz hw
    rw [← ENNReal.ofReal_toReal hq_top, mem_lpUnitBall_ofReal_iff hq_pos] at hz ⊢
    exact lt_of_le_of_lt
      (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hw j) hq_pos.le) hz

/-- For `1 ≤ q`, `lpUnitBall q n` is logarithmically convex. -/
theorem isLogConvex_lpUnitBall {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) :
    IsLogConvex (lpUnitBall q n) := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rw [lpUnitBall_top_eq_pi_ball]; exact isLogConvex_pi_ball (fun _ ↦ 1)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    rw [← ENNReal.ofReal_toReal hq_top, isLogConvex_iff]
    intro x hx y hy a b ha hb hab
    simp only [mem_logProfile_iff, mem_lpUnitBall_ofReal_iff hq_pos, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hx hy ⊢
    have hexp_rpow (t : ℝ) : Real.exp t ^ q.toReal = Real.exp (q.toReal * t) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
    have hconv (j : Fin n) : Real.exp (a * x j + b * y j) ^ q.toReal ≤
        a * Real.exp (x j) ^ q.toReal + b * Real.exp (y j) ^ q.toReal := by
      rw [hexp_rpow, hexp_rpow, hexp_rpow,
        show q.toReal * (a * x j + b * y j) = a * (q.toReal * x j) + b * (q.toReal * y j) by ring]
      exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    have hlt : a * (∑ j : Fin n, Real.exp (x j) ^ q.toReal) +
        b * (∑ j : Fin n, Real.exp (y j) ^ q.toReal) < 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
      · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]
    refine (Finset.sum_le_sum fun j _ ↦ hconv j).trans_lt ?_
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Exponent antitonicity of Minkowski unit balls: for `0 < q₁` and `q₁ ≤ q₂`,
`lpUnitBall q₁ n ⊆ lpUnitBall q₂ n`. -/
theorem lpUnitBall_anti {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (n : ℕ) :
    lpUnitBall q₁ n ⊆ lpUnitBall q₂ n := by
  intro z hz; rcases eq_or_ne q₂ ⊤ with rfl | hq₂_top
  · rw [lpUnitBall_top_eq_pi_ball]
    exact fun j _ ↦ mem_ball_zero_iff.mpr (norm_apply_lt_one_of_mem_lpUnitBall hq₁ hz j)
  · have hq₁_top : q₁ ≠ ⊤ := ne_top_of_le_ne_top hq₂_top hle
    have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁.ne' hq₁_top
    have hq₂_pos : 0 < q₂.toReal := ENNReal.toReal_pos (hq₁.trans_le hle).ne' hq₂_top
    have htoReal_le : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂_top hle
    have hz_coord (j : Fin n) : ‖z j‖ ≤ 1 := (norm_apply_lt_one_of_mem_lpUnitBall hq₁ hz j).le
    rw [← ENNReal.ofReal_toReal hq₁_top, mem_lpUnitBall_ofReal_iff hq₁_pos] at hz
    rw [← ENNReal.ofReal_toReal hq₂_top, mem_lpUnitBall_ofReal_iff hq₂_pos]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hz_coord j) hq₁_pos.le htoReal_le) hz

end LpUnitBall

/-! ### Scaling, Monotonicity, and Hölder Evaluations -/

section Scaling

/-- Scaling law for `holomorphicTaylorCoeff` at `0` under nonzero complex scalar dilation `c • z`
(requiring no differentiability assumption on `f`). -/
theorem holomorphicTaylorCoeff_comp_smul {n : ℕ} (f : (Fin n → ℂ) → ℂ) {c : ℂ} (hc : c ≠ 0)
    (α : Fin n → ℕ) :
    holomorphicTaylorCoeff (fun z ↦ f (c • z)) 0 α =
      c ^ (∑ j, α j) * holomorphicTaylorCoeff f 0 α := by
  let e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    { toFun := fun z ↦ c • z
      invFun := fun z ↦ c⁻¹ • z
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun z ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun z ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      continuous_toFun := continuous_id.const_smul c
      continuous_invFun := continuous_id.const_smul c⁻¹ }
  have hiter : iteratedFDeriv ℂ (∑ j, α j) (f ∘ e) 0 =
      (iteratedFDeriv ℂ (∑ j, α j) f 0).compContinuousLinearMap fun _ ↦
        (e : (Fin n → ℂ) →L[ℂ] _) := by
    simpa only [iteratedFDerivWithin_univ, preimage_univ, map_zero] using
      e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e 0)) (∑ j, α j)
  rw [show (fun z ↦ f (c • z)) = f ∘ e from rfl, holomorphicTaylorCoeff_def,
    holomorphicTaylorCoeff_def, hiter]
  simp only [smul_eq_mul]; rw [← mul_left_comm]
  apply congr_arg (((∑ j, α j).factorial : ℂ)⁻¹ * ·); rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he_apply (k : Fin (∑ j, α j)) :
      (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (Pi.single (a k) 1) = c • Pi.single (a k) 1 := rfl
  simp_rw [he_apply]; rw [ContinuousMultilinearMap.map_smul_univ]; simp [Finset.prod_const]

/-- Scaling law for `poweredBohrSum` under positive real dilation `z ↦ (t : ℂ) • z`. -/
theorem poweredBohrSum_comp_smul {n : ℕ} (p : ℝ) (f : (Fin n → ℂ) → ℂ) (r : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    poweredBohrSum p (fun z ↦ f ((t : ℂ) • z)) r = poweredBohrSum p f (t • r) := by
  have hc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hterm (α : Fin n → ℕ) :
      ‖holomorphicTaylorCoeff (fun z ↦ f ((t : ℂ) • z)) 0 α‖ * (∏ j, |r j| ^ α j) =
        ‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |(t • r) j| ^ α j := by
    rw [holomorphicTaylorCoeff_comp_smul f hc α, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg ht.le, mul_comm (t ^ _), mul_assoc,
      ← Finset.prod_pow_eq_pow_sum Finset.univ α t, ← Finset.prod_mul_distrib]
    refine congr_arg (‖holomorphicTaylorCoeff f 0 α‖ * ·) (Finset.prod_congr rfl fun (j : Fin n) _ ↦
      by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, mul_pow])
  simp_rw [poweredBohrSum_eq_tsum, hterm]

private lemma one_le_of_subset_smul {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Fin n → ℂ)}
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hopen : IsOpen Ω)
    {r : ℝ} (hr : 0 < r) (hsub : Ω ⊆ (r : ℂ) • Ω) : 1 ≤ r := by
  have hex_ne : ∃ z₀ ∈ Ω, z₀ ≠ 0 := by
    obtain ⟨w, hw⟩ := hne
    by_cases hw0 : w = 0
    · subst hw0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hw
      let j₀ : Fin n := ⟨0, hn⟩
      let z₀ : Fin n → ℂ := Pi.single j₀ ((ε / 2 : ℝ) : ℂ)
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
        have hj := congr_fun h0 j₀
        simp only [z₀, Pi.single_eq_same, Pi.zero_apply, ofReal_eq_zero] at hj; linarith
      refine ⟨z₀, hball ?_, hz₀_ne⟩
      rw [ball_pi 0 hε]; intro j _; simp only [Pi.zero_apply, mem_ball_zero_iff]
      by_cases hj : j = j₀
      · subst hj
        simp only [z₀, Pi.single_eq_same, norm_real, Real.norm_of_nonneg (half_pos hε).le]; linarith
      · simp [z₀, Pi.single_eq_of_ne hj, hε]
    · exact ⟨w, hw, hw0⟩
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := hex_ne
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
  have hmem_pow : ∀ k : ℕ, ((r⁻¹ : ℝ) : ℂ) ^ k • z₀ ∈ Ω := fun k ↦ by
    induction k with
    | zero => simpa using hz₀
    | succ k ih =>
      obtain ⟨u, hu, hu_eq⟩ := hsub ih
      dsimp only at hu_eq
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hu_val : u = ((r⁻¹ : ℝ) : ℂ) ^ (k + 1) • z₀ := by
        calc
          u = ((r : ℂ)⁻¹ * (r : ℂ)) • u := by rw [inv_mul_cancel₀ hr_ne, one_smul]
          _ = (r : ℂ)⁻¹ • ((r : ℂ) • u) := (smul_smul _ _ _).symm
          _ = ((r⁻¹ : ℝ) : ℂ) • (((r⁻¹ : ℝ) : ℂ) ^ k • z₀) := by rw [hu_eq, ofReal_inv]
          _ = ((r⁻¹ : ℝ) : ℂ) ^ (k + 1) • z₀ := by rw [pow_succ', smul_smul]
      exact hu_val ▸ hu
  by_contra! hr_lt
  have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_inv₀ hr).mpr hr_lt)).eventually_gt_atTop (M / ‖z₀‖)).exists
  have hbound : ‖((r⁻¹ : ℝ) : ℂ) ^ k • z₀‖ ≤ M := by
    simpa [mem_closedBall_zero_iff] using hM (hmem_pow k)
  rw [norm_smul, norm_pow, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hbound
  linarith [(div_lt_iff₀ hnorm_pos).mp hk]

/-- Right scaling law `S(Ω, t Ω) = 1 / t` for a bounded nonempty open set `Ω ⊆ Fin n → ℂ` (`1 ≤ n`)
and `0 < t`. -/
theorem reinhardtScaling_smul_right {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Fin n → ℂ)}
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hopen : IsOpen Ω) {t : ℝ} (ht : 0 < t) :
    reinhardtScaling Ω ((t : ℂ) • Ω) = ENNReal.ofReal (1 / t) := by
  rw [reinhardtScaling_def]; apply le_antisymm
  · refine sInf_le ⟨1 / t, one_div_pos.mpr ht, rfl, ?_⟩
    rw [smul_smul, ← ofReal_mul, one_div_mul_cancel ht.ne', ofReal_one, one_smul]
  · refine le_sInf ?_; rintro _ ⟨u, hu, rfl, hsub⟩; rw [smul_smul, ← ofReal_mul] at hsub
    exact ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ ht).mpr (one_le_of_subset_smul hn hbdd hne hopen (mul_pos hu ht) hsub))

/-- Left scaling law `S(t Ω, Ω) = t` for a bounded nonempty open set `Ω ⊆ Fin n → ℂ` (`1 ≤ n`) and
`0 < t`. -/
theorem reinhardtScaling_smul_left {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Fin n → ℂ)}
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hopen : IsOpen Ω) {t : ℝ} (ht : 0 < t) :
    reinhardtScaling ((t : ℂ) • Ω) Ω = ENNReal.ofReal t := by
  rw [reinhardtScaling_def]; apply le_antisymm
  · exact sInf_le ⟨t, ht, rfl, Subset.rfl⟩
  · refine le_sInf ?_; rintro _ ⟨u, hu, rfl, hsub⟩
    have hsub' : Ω ⊆ ((u / t : ℝ) : ℂ) • Ω := fun z hz ↦ by
      obtain ⟨w, hw, hw_eq⟩ := hsub ⟨z, hz, rfl⟩; dsimp only at hw_eq
      refine ⟨w, hw, ?_⟩; dsimp only
      rw [div_eq_inv_mul, ofReal_mul, ofReal_inv, ← smul_smul, hw_eq, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_smul]
    exact ENNReal.ofReal_le_ofReal
      ((one_le_div ht).mp (one_le_of_subset_smul hn hbdd hne hopen (div_pos hu ht) hsub'))

/-- Supremum formula `S(Ω, B_{ℓ^n_1}) = sup_{z ∈ Ω} ∑ j, ‖z j‖` for the Reinhardt scaling functional
against the `ℓ^n_1` unit ball. -/
theorem reinhardtScaling_lpUnitBall_one {n : ℕ} (Ω : Set (Fin n → ℂ)) :
    reinhardtScaling Ω (lpUnitBall 1 n) =
      sSup ((fun z : Fin n → ℂ ↦ ENNReal.ofReal (∑ j, ‖z j‖)) '' Ω) := by
  rw [reinhardtScaling_def]
  set M : ℝ≥0∞ := sSup ((fun z : Fin n → ℂ ↦ ENNReal.ofReal (∑ j, ‖z j‖)) '' Ω)
  apply le_antisymm
  · rcases eq_or_ne M ⊤ with hM | hM
    · exact hM ▸ le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let m : ℝ := M.toReal
      have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
      have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM).symm
      let t : ℝ := m + ε
      have ht_pos : 0 < t := add_pos_of_nonneg_of_pos hm_nonneg (mod_cast hε)
      have hsub : Ω ⊆ (t : ℂ) • lpUnitBall 1 n := fun z hz ↦ by
        have hz_le : ENNReal.ofReal (∑ j, ‖z j‖) ≤ ENNReal.ofReal m :=
          hM_eq ▸ le_sSup ⟨z, hz, rfl⟩
        have hz_lt : ∑ j, ‖z j‖ < t := ((ENNReal.ofReal_le_ofReal_iff hm_nonneg).mp hz_le).trans_lt
          (lt_add_of_pos_right m (mod_cast hε))
        refine ⟨((t⁻¹ : ℝ) : ℂ) • z, ?_, ?_⟩
        · rw [mem_lpUnitBall_one_iff]
          have hnorm_sum : (∑ j : Fin n, ‖(((t⁻¹ : ℝ) : ℂ) • z) j‖) = t⁻¹ * ∑ j, ‖z j‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
          rw [hnorm_sum]; exact (inv_mul_lt_iff₀ ht_pos).mpr (by linarith)
        · dsimp only
          rw [smul_smul, ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
            one_smul]
      have ht_eq : ENNReal.ofReal t = M + ε := by
        dsimp [t]
        rw [ENNReal.ofReal_add hm_nonneg ε.coe_nonneg, ← hM_eq, ENNReal.ofReal_coe_nnreal]
      exact ht_eq ▸ sInf_le ⟨t, ht_pos, rfl, hsub⟩
  · refine le_sInf ?_; rintro _ ⟨t, ht, rfl, hsub⟩; refine sSup_le ?_; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsub hz; rw [mem_lpUnitBall_one_iff] at hw
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : (∑ j : Fin n, ‖((t : ℂ) • w) j‖) = t * ∑ j, ‖w j‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    rw [hsum]; nlinarith

private lemma ofReal_le_of_forall_Ioo_mul_le {N : ℝ} {M : ℝ≥0∞} (hN : 0 < N)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal (r * N) ≤ M) : ENNReal.ofReal N ≤ M := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := min (1 / 2) ((ε : ℝ) / (2 * N))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mod_cast hε) (mul_pos zero_lt_two hN))
  have hr_pos : 0 < 1 - δ := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hδN : δ * N ≤ (ε : ℝ) / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le).trans_eq
    (by field_simp [hN.ne'])
  have hε_pos : (0 : ℝ) < ε := mod_cast hε
  have hN_le : N ≤ (1 - δ) * N + (ε : ℝ) := by linarith
  refine (ENNReal.ofReal_le_ofReal hN_le).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hr_pos.le hN.le) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  gcongr; exact h (1 - δ) hr_pos (sub_lt_self 1 hδ_pos)

/-- Hölder evaluation `S(B_{ℓ^n_q}, B_{ℓ^n_1}) = n^{1 - 1 / q}` for `1 ≤ n` and `1 ≤ q < ∞`. -/
theorem reinhardtScaling_lpUnitBall_ofReal_one {n : ℕ} {q : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    reinhardtScaling (lpUnitBall (ENNReal.ofReal q) n) (lpUnitBall 1 n) =
      (n : ℝ≥0∞) ^ (1 - 1 / q) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hrhs : (n : ℝ≥0∞) ^ (1 - 1 / q) = ENNReal.ofReal ((n : ℝ) ^ (1 - 1 / q)) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_rpow_of_pos hn_pos]
  rw [reinhardtScaling_lpUnitBall_one, hrhs]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_lpUnitBall_ofReal_iff hq_pos] at hz
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp only [div_one, sub_self, Real.rpow_zero]; simpa only [Real.rpow_one] using hz.le
    · let q' : ℝ := q / (q - 1)
      have hq_sub : 0 < q - 1 := sub_pos.mpr hq_gt
      have hconj : q.HolderConjugate q' := Real.holderConjugate_iff.mpr
        ⟨hq_gt, by dsimp [q']; field_simp [hq_pos.ne', hq_sub.ne']; ring⟩
      have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun j : Fin n ↦ ‖z j‖)
        (fun _ : Fin n ↦ (1 : ℝ)) hconj
      simp only [abs_norm, abs_one, mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hholder
      have h1 : (∑ i : Fin n, ‖z i‖ ^ q) ^ (1 / q) ≤ 1 :=
        Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hz.le (one_div_nonneg.mpr hq_pos.le)
      have hq'_inv : 1 / q' = 1 - 1 / q := by dsimp [q']; field_simp [hq_pos.ne', hq_sub.ne']
      exact hholder.trans ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [one_mul, hq'_inv]))
  · refine ofReal_le_of_forall_Ioo_mul_le (Real.rpow_pos_of_pos hn_pos _) fun r hr_pos hr_lt ↦ ?_
    let c : ℝ := r * (n : ℝ) ^ (-(1 / q))
    have hc_nonneg : 0 ≤ c := mul_nonneg hr_pos.le (Real.rpow_nonneg hn_pos.le _)
    let z : Fin n → ℂ := fun _ ↦ (c : ℂ)
    have hz_mem : z ∈ lpUnitBall (ENNReal.ofReal q) n := by
      rw [mem_lpUnitBall_ofReal_iff hq_pos]
      have hterm : c ^ q = r ^ q * (n : ℝ)⁻¹ := by
        dsimp [c]
        rw [Real.mul_rpow hr_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
          neg_mul, one_div_mul_cancel hq_pos.ne', Real.rpow_neg_one]
      simp only [z, norm_real, Real.norm_of_nonneg hc_nonneg, hterm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, mul_inv_cancel₀ hn_pos.ne', mul_one]
      exact Real.rpow_lt_one hr_pos.le hr_lt hq_pos
    have hz_sum : (∑ j : Fin n, ‖z j‖) = r * (n : ℝ) ^ (1 - 1 / q) := by
      simp only [z, norm_real, Real.norm_of_nonneg hc_nonneg, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, c]
      calc
        (n : ℝ) * (r * (n : ℝ) ^ (-(1 / q)))
            = r * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / q))) := by rw [Real.rpow_one]; ring
        _ = r * (n : ℝ) ^ (1 - 1 / q) := by rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    exact hz_sum ▸ le_sSup ⟨z, hz_mem, rfl⟩

/-- Polydisc scaling evaluation `S(B_{ℓ^n_∞}, B_{ℓ^n_1}) = n`. -/
theorem reinhardtScaling_lpUnitBall_top_one (n : ℕ) :
    reinhardtScaling (lpUnitBall ⊤ n) (lpUnitBall 1 n) = n := by
  rw [reinhardtScaling_lpUnitBall_one]
  apply le_antisymm
  · refine sSup_le ?_; rintro _ ⟨z, hz, rfl⟩
    rw [← ENNReal.ofReal_natCast n]
    exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun j _ ↦
      (norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz j).le).trans_eq (by simp))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← ENNReal.ofReal_natCast n]
      refine ofReal_le_of_forall_Ioo_mul_le (Nat.cast_pos.mpr hn) fun r hr_pos hr_lt ↦ ?_
      let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
      have hz_mem : z ∈ lpUnitBall ⊤ n := by
        rw [lpUnitBall_top_eq_pi_ball]; intro j _; simp [z, Real.norm_of_nonneg hr_pos.le, hr_lt]
      have hz_sum : (∑ j : Fin n, ‖z j‖) = r * n := by
        simp [z, Real.norm_of_nonneg hr_pos.le, mul_comm]
      exact hz_sum ▸ le_sSup ⟨z, hz_mem, rfl⟩

/-- Antitonicity of `arithmeticBohrRadiusClass` with respect to the function class `ℱ`. -/
@[gcongr]
theorem arithmeticBohrRadiusClass_anti {n : ℕ} (p : ℝ) {ℱ₁ ℱ₂ : Set ((Fin n → ℂ) → ℂ)}
    (h : ℱ₁ ⊆ ℱ₂) :
    arithmeticBohrRadiusClass p ℱ₂ ≤ arithmeticBohrRadiusClass p ℱ₁ := by
  rw [arithmeticBohrRadiusClass_def, arithmeticBohrRadiusClass_def]
  exact sSup_le_sSup fun _ ⟨r, hr₀, ht, hℱ₂⟩ ↦ ⟨r, hr₀, ht, fun f hf ↦ hℱ₂ f (h hf)⟩

/-- Monotonicity of `arithmeticBohrRadius`: `Ω₁ ⊆ Ω₂ → A_p(Ω₁) ≤ A_p(Ω₂)`. -/
@[gcongr]
theorem arithmeticBohrRadius_mono {n : ℕ} (p : ℝ) {Ω₁ Ω₂ : Set (Fin n → ℂ)} (h : Ω₁ ⊆ Ω₂) :
    arithmeticBohrRadius p Ω₁ ≤ arithmeticBohrRadius p Ω₂ := by
  rw [arithmeticBohrRadius_def, arithmeticBohrRadius_def]
  exact arithmeticBohrRadiusClass_anti p (caratheodoryClass_anti h)

/-- Homogeneous scaling law `A_p(t Ω) = t A_p(Ω)` for `0 < t`. -/
theorem arithmeticBohrRadius_smul {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℂ)) {t : ℝ} (ht : 0 < t) :
    arithmeticBohrRadius p ((t : ℂ) • Ω) = ENNReal.ofReal t * arithmeticBohrRadius p Ω := by
  rw [arithmeticBohrRadius_def, arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def,
    arithmeticBohrRadiusClass_def]
  set S : Set ℝ≥0∞ := {u : ℝ≥0∞ | ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
    u = ENNReal.ofReal ((∑ j, r j) / n) ∧ ∀ f ∈ caratheodoryClass Ω, poweredBohrSum p f r ≤ 1}
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r', hr'₀, rfl, hadm⟩
    let r : Fin n → ℝ := t⁻¹ • r'
    have hr₀ (j : Fin n) : 0 ≤ r j := mul_nonneg (inv_nonneg.mpr ht.le) (hr'₀ j)
    have htr : t • r = r' := by ext j; simp [r, mul_inv_cancel_left₀ ht.ne']
    have hadm_Ω : ∀ f ∈ caratheodoryClass Ω, poweredBohrSum p f r ≤ 1 := fun f hf ↦ by
      let g : (Fin n → ℂ) → ℂ := fun w ↦ f (((t⁻¹ : ℝ) : ℂ) • w)
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hg_mem : g ∈ caratheodoryClass ((t : ℂ) • Ω) := by
        refine comp_mem_caratheodoryClass (by fun_prop) ?_ (by simp) hf
        rintro _ ⟨z, hz, rfl⟩; dsimp only
        rwa [ofReal_inv, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      have hfg : (fun z ↦ g ((t : ℂ) • z)) = f := by
        ext z; dsimp only [g]; rw [ofReal_inv, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      rw [← hfg, poweredBohrSum_comp_smul p g r ht, htr]
      exact hadm g hg_mem
    have hsum_eq : ENNReal.ofReal ((∑ j, r' j) / n) =
        ENNReal.ofReal t * ENNReal.ofReal ((∑ j, r j) / n) := by
      rw [← htr, ← ENNReal.ofReal_mul ht.le]; simp [← Finset.mul_sum, mul_div_assoc]
    have hmem : ENNReal.ofReal ((∑ j, r j) / n) ∈ S := ⟨r, hr₀, rfl, hadm_Ω⟩
    have hle : ENNReal.ofReal ((∑ j, r j) / n) ≤ sSup S := le_sSup hmem
    rw [hsum_eq]; gcongr
  · rw [ENNReal.mul_sSup]
    refine iSup₂_le ?_; rintro _ ⟨r, hr₀, rfl, hadm⟩
    let r' : Fin n → ℝ := t • r
    have hr'₀ (j : Fin n) : 0 ≤ r' j := mul_nonneg ht.le (hr₀ j)
    have hadm' : ∀ g ∈ caratheodoryClass ((t : ℂ) • Ω), poweredBohrSum p g r' ≤ 1 := fun g hg ↦ by
      have hcomp : (fun z ↦ g ((t : ℂ) • z)) ∈ caratheodoryClass Ω :=
        comp_mem_caratheodoryClass (Ω₂ := (t : ℂ) • Ω) (φ := fun z ↦ (t : ℂ) • z) (by fun_prop)
          (fun z hz ↦ ⟨z, hz, rfl⟩) (by simp) hg
      rw [← poweredBohrSum_comp_smul p g r ht]; exact hadm _ hcomp
    have hsum_eq : ENNReal.ofReal t * ENNReal.ofReal ((∑ j, r j) / n) =
        ENNReal.ofReal ((∑ j, r' j) / n) := by
      rw [← ENNReal.ofReal_mul ht.le]; simp [r', ← Finset.mul_sum, mul_div_assoc]
    rw [hsum_eq]
    exact le_sSup (s := {u : ℝ≥0∞ | ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
      u = ENNReal.ofReal ((∑ j, r j) / n) ∧
      ∀ f ∈ caratheodoryClass ((t : ℂ) • Ω), poweredBohrSum p f r ≤ 1})
      (a := ENNReal.ofReal ((∑ j, r' j) / n)) ⟨r', hr'₀, rfl, hadm'⟩

end Scaling

/-! ### Domain-Authentic Positive and Negative Witnesses on $\mathbb{C}^2$ -/

section Witnesses

/-- Nonconstant `1`-homogeneous Carathéodory witness on the open unit bidisc `lpUnitBall ⊤ 2`:
`f(z₀, z₁) = 1 + (z₀ + z₁) / 2` belongs to `homogCaratheodoryClass (lpUnitBall ⊤ 2) 1` (and hence to
`caratheodoryPolynomials (lpUnitBall ⊤ 2)` and `caratheodoryClass (lpUnitBall ⊤ 2)`), while
`f ![(1 / 2 : ℂ), 0] ≠ f 0`. -/
theorem exists_nonconst_mem_homogCaratheodoryClass_bidisc :
    ∃ f ∈ homogCaratheodoryClass (lpUnitBall ⊤ 2) 1, f ![(1 / 2 : ℂ), 0] ≠ f 0 := by
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1
  let f : (Fin 2 → ℂ) → ℂ := fun z ↦ 1 + MvPolynomial.eval z P
  have hP_hom : P.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ 0)).add
      ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ 1))
  have hf_eval (z : Fin 2 → ℂ) : f z = 1 + (z 0 + z 1) / 2 := by
    simp only [f, P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
  refine ⟨f, ⟨⟨(funext hf_eval) ▸ by fun_prop, fun z hz ↦ ?_, by simp [hf_eval]⟩,
    P, hP_hom, fun _ _ ↦ rfl⟩, ?_⟩
  · have hz0 : ‖z 0‖ < 1 := norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz 0
    have hz1 : ‖z 1‖ < 1 := norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz 1
    have h1 : -‖(z 0 + z 1) / 2‖ ≤ ((z 0 + z 1) / 2).re := neg_le_of_abs_le (abs_re_le_norm _)
    have h2 : ‖(z 0 + z 1) / 2‖ ≤ (‖z 0‖ + ‖z 1‖) / 2 := by
      rw [norm_div, RCLike.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    rw [hf_eval, add_re, one_re]; linarith
  · rw [hf_eval, hf_eval]; intro heq; simp [Matrix.cons_val_zero, Matrix.cons_val_one] at heq

/-- Negative Carathéodory separation witness on the open unit bidisc `lpUnitBall ⊤ 2`:
`h(z₀, z₁) = 1 + 2 z₀` is complex differentiable on `lpUnitBall ⊤ 2` and satisfies `h 0 = 1`, yet
`h ∉ caratheodoryClass (lpUnitBall ⊤ 2)`. -/
theorem exists_differentiableOn_apply_zero_one_notMem_caratheodoryClass_bidisc :
    ∃ h : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ h (lpUnitBall ⊤ 2) ∧ h 0 = 1 ∧ h ∉ caratheodoryClass (lpUnitBall ⊤ 2) := by
  refine ⟨fun z ↦ 1 + 2 * z 0, by fun_prop, by simp, fun hh ↦ ?_⟩
  let z₀ : Fin 2 → ℂ := ![(-3 / 4 : ℂ), 0]
  have hz₀ : z₀ ∈ lpUnitBall ⊤ 2 := by
    rw [lpUnitBall_top_eq_pi_ball]; intro j _; fin_cases j <;> norm_num [z₀]
  have hpos := hh.2.1 z₀ hz₀
  simp only [z₀, Matrix.cons_val_zero] at hpos; norm_num at hpos

/-- Strict Minkowski unit-ball inclusions `B_{ℓ^2_1} ⊂ B_{ℓ^2_2} ⊂ B_{ℓ^2_∞}` in `ℂ^2`. -/
theorem strictSubset_lpUnitBall_one_two_top :
    lpUnitBall 1 2 ⊂ lpUnitBall 2 2 ∧ lpUnitBall 2 2 ⊂ lpUnitBall ⊤ 2 := by
  have h12_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  refine ⟨⟨lpUnitBall_anti zero_lt_one one_le_two 2, fun h21 ↦ ?_⟩,
    ⟨lpUnitBall_anti zero_lt_two le_top 2, fun htop2 ↦ ?_⟩⟩
  · let z₁ : Fin 2 → ℂ := ![(3 / 5 : ℂ), (3 / 5 : ℂ)]
    have hz₁_mem2 : z₁ ∈ lpUnitBall 2 2 := by
      rw [h12_eq, mem_lpUnitBall_ofReal_iff zero_lt_two, Fin.sum_univ_two]; norm_num [z₁]
    have hz₁_mem1 : z₁ ∈ lpUnitBall 1 2 := h21 hz₁_mem2
    rw [mem_lpUnitBall_one_iff, Fin.sum_univ_two] at hz₁_mem1; norm_num [z₁] at hz₁_mem1
  · let z₂ : Fin 2 → ℂ := ![(4 / 5 : ℂ), (4 / 5 : ℂ)]
    have hz₂_mem_top : z₂ ∈ lpUnitBall ⊤ 2 := by
      rw [lpUnitBall_top_eq_pi_ball]; intro j _; fin_cases j <;> norm_num [z₂]
    have hz₂_mem2 : z₂ ∈ lpUnitBall 2 2 := htop2 hz₂_mem_top
    rw [h12_eq, mem_lpUnitBall_ofReal_iff zero_lt_two, Fin.sum_univ_two] at hz₂_mem2
    norm_num [z₂] at hz₂_mem2

end Witnesses

end Complex
