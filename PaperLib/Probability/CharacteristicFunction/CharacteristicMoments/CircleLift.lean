module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous Phase Lifting for Circle-Valued and Hermitian Maps

This module lifts continuous `Circle`-valued functions on `ℝ` normalized at `0` uniquely to
continuous real phase functions vanishing at `0` via Mathlib's covering-space lifting theorem
(`Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts`), preserves oddness under Hermitian
conjugate symmetry `u (-t) = star (u t)`, and applies the lift to characterize continuous
Hermitian maps `φ : ℝ → ℂ` with `φ 0 = 1` solving the functional equation
`φ t * φ (-t) = (φ t + φ (-t)) / 2`.

## Main declarations

* `PaperLib.Complex.existsUnique_continuous_exp_I_mul_eq`: unique continuous real phase lift `ρ`
  with `ρ 0 = 0` and `u t = exp (I * ρ t)` for continuous unit-circle maps with `u 0 = 1`.
* `PaperLib.Complex.existsUnique_odd_continuous_exp_I_mul_eq`: oddness `ρ (-t) = -ρ t` of the
  phase lift under Hermitian symmetry `u (-t) = star (u t)`.
* `PaperLib.Complex.hermitian_mul_neg_eq_mean_iff`: a continuous Hermitian map `φ : ℝ → ℂ` with
  `φ 0 = 1` satisfies `∀ t, φ t * φ (-t) = (φ t + φ (-t)) / 2` if and only if there exists a
  continuous odd real function `ρ` with `ρ 0 = 0` and `φ t = (1 + exp (I * ρ t)) / 2`.
* `PaperLib.Complex.half_one_add_exp_I_mul_mul_neg`: unconditional sufficiency for any odd
  `ρ : ℝ → ℝ`.
* `PaperLib.Complex.half_one_add_exp_I_mul_two_arctan`: exact representation
  `(λ : ℂ) / (λ - I * t)` via `ρ t = 2 * Real.arctan (t / λ)`.
* `PaperLib.Complex.zero_mul_neg_eq_mean_not_half_one_add_exp`: counterexample showing `φ ≡ 0`
  satisfies `φ t * φ (-t) = (φ t + φ (-t)) / 2` without having the phase representation when
  `φ 0 = 1` is dropped.

## References

* Reza Rastegar, Alex Roitershtein, *On a characterization of exponential and double exponential
  distributions*, arXiv:2203.10495 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Complex

open _root_.Complex

/-- Any continuous map `u : ℝ → ℂ` taking values on the unit circle (`‖u t‖ = 1`) with `u 0 = 1`
admits a unique continuous real phase function `ρ : ℝ → ℝ` satisfying `ρ 0 = 0` and
`u t = Complex.exp (Complex.I * ρ t)` for all `t`. -/
theorem existsUnique_continuous_exp_I_mul_eq {u : ℝ → ℂ} (hcont : Continuous u)
    (hu0 : u 0 = 1) (hunorm : ∀ t : ℝ, ‖u t‖ = 1) :
    ∃! ρ : ℝ → ℝ, Continuous ρ ∧ ρ 0 = 0 ∧
      ∀ t : ℝ, u t = Complex.exp (Complex.I * ρ t) := by
  let f : C(ℝ, Circle) := ⟨fun t ↦ ⟨u t, mem_sphere_zero_iff_norm.2 (hunorm t)⟩,
    hcont.subtype_mk _⟩
  have hf0 : Circle.exp 0 = f 0 := Subtype.ext <| by
    change (Circle.exp 0 : ℂ) = u 0
    rw [Circle.coe_exp, hu0]
    simp
  obtain ⟨F, ⟨hF0, hFlift⟩, hFuniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf0
  refine ⟨F, ⟨F.continuous, hF0, fun t ↦ ?_⟩, fun ρ ⟨hρc, hρ0, hρeq⟩ ↦ ?_⟩
  · have ht : Circle.exp (F t) = f t := congrFun hFlift t
    have hval := congrArg Subtype.val ht
    rw [Circle.coe_exp] at hval
    change Complex.exp ((F t : ℂ) * Complex.I) = u t at hval
    rw [← hval, mul_comm]
  · let G : C(ℝ, ℝ) := ⟨ρ, hρc⟩
    have hG : G = F := hFuniq G ⟨hρ0, funext fun t ↦ Subtype.ext <| by
      change (Circle.exp (ρ t) : ℂ) = u t
      rw [Circle.coe_exp, hρeq t, mul_comm]⟩
    exact congrArg DFunLike.coe hG

/-- If `u : ℝ → ℂ` is continuous on the unit circle with `u 0 = 1` and Hermitian conjugate
symmetry `u (-t) = star (u t)`, its unique continuous phase lift `ρ : ℝ → ℝ` with `ρ 0 = 0` is
odd (`ρ (-t) = -ρ t`). -/
theorem existsUnique_odd_continuous_exp_I_mul_eq {u : ℝ → ℂ} (hcont : Continuous u)
    (hu0 : u 0 = 1) (hunorm : ∀ t : ℝ, ‖u t‖ = 1) (hsym : ∀ t : ℝ, u (-t) = star (u t)) :
    ∃! ρ : ℝ → ℝ, Continuous ρ ∧ ρ 0 = 0 ∧ (∀ t : ℝ, ρ (-t) = -ρ t) ∧
      ∀ t : ℝ, u t = Complex.exp (Complex.I * ρ t) := by
  obtain ⟨ρ, ⟨hρc, hρ0, hρeq⟩, huniq⟩ := existsUnique_continuous_exp_I_mul_eq hcont hu0 hunorm
  have hodd : ∀ t : ℝ, ρ (-t) = -ρ t := by
    let ρ' : ℝ → ℝ := fun t ↦ -ρ (-t)
    have hρ'eq : ∀ t : ℝ, u t = Complex.exp (Complex.I * ρ' t) := fun t ↦ by
      have hneg := congrArg star (hρeq (-t))
      rw [hsym t, star_star, star_def, ← Complex.exp_conj] at hneg
      have hconj : starRingEnd ℂ (Complex.I * (ρ (-t) : ℂ)) = Complex.I * (ρ' t : ℂ) := by
        simp only [ρ', map_mul, conj_I, conj_ofReal, ofReal_neg]
        ring
      rwa [hconj] at hneg
    have hEq := huniq ρ' ⟨(hρc.comp continuous_neg).neg, by simp [ρ', hρ0], hρ'eq⟩
    intro t
    have ht := congrFun hEq (-t)
    simp only [ρ', neg_neg] at ht
    linarith
  refine ⟨ρ, ⟨hρc, hρ0, hodd, hρeq⟩, fun ρ₁ ⟨h1c, h10, _, h1eq⟩ ↦ huniq ρ₁ ⟨h1c, h10, h1eq⟩⟩

/-- Unconditional sufficiency: for any odd function `ρ : ℝ → ℝ`, `φ t = (1 + exp (I * ρ t)) / 2`
satisfies `φ t * φ (-t) = (φ t + φ (-t)) / 2`. -/
theorem half_one_add_exp_I_mul_mul_neg {ρ : ℝ → ℝ} (hodd : ∀ t : ℝ, ρ (-t) = -ρ t) (t : ℝ) :
    ((1 + Complex.exp (Complex.I * ρ t)) / 2) *
        ((1 + Complex.exp (Complex.I * ρ (-t))) / 2) =
      ((1 + Complex.exp (Complex.I * ρ t)) / 2 +
        (1 + Complex.exp (Complex.I * ρ (-t))) / 2) / 2 := by
  have hexp : Complex.exp (Complex.I * ρ t) * Complex.exp (Complex.I * ρ (-t)) = 1 := by
    rw [← Complex.exp_add, hodd t, ofReal_neg]
    simp
  linear_combination (1 / 4 : ℂ) * hexp

/-- Characterization of continuous Hermitian maps `φ : ℝ → ℂ` with `φ 0 = 1` solving
`φ t * φ (-t) = (φ t + φ (-t)) / 2`: they are precisely `(1 + exp (I * ρ t)) / 2` for a
continuous odd function `ρ : ℝ → ℝ` with `ρ 0 = 0`. -/
theorem hermitian_mul_neg_eq_mean_iff {φ : ℝ → ℂ} (hcont : Continuous φ) (hφ0 : φ 0 = 1)
    (hsym : ∀ t : ℝ, φ (-t) = star (φ t)) :
    (∀ t : ℝ, φ t * φ (-t) = (φ t + φ (-t)) / 2) ↔
      ∃ ρ : ℝ → ℝ, Continuous ρ ∧ ρ 0 = 0 ∧ (∀ t : ℝ, ρ (-t) = -ρ t) ∧
        ∀ t : ℝ, φ t = (1 + Complex.exp (Complex.I * ρ t)) / 2 := by
  constructor
  · intro heq
    let u : ℝ → ℂ := fun t ↦ 2 * φ t - 1
    have hucont : Continuous u := (continuous_const.mul hcont).sub continuous_const
    have hu0 : u 0 = 1 := by simp [u, hφ0]; norm_num
    have husym : ∀ t : ℝ, u (-t) = star (u t) := fun t ↦ by
      simp [u, hsym t]
    have hunorm : ∀ t : ℝ, ‖u t‖ = 1 := fun t ↦ by
      have hmul : u t * u (-t) = 1 := by
        dsimp [u]
        linear_combination (4 : ℂ) * (heq t)
      have hsqC : ((‖u t‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          ← star_def, ← husym t, mul_comm, hmul]
      have hsq : ‖u t‖ ^ 2 = (1 : ℝ) ^ 2 := by
        have h1 : ((‖u t‖ ^ 2 : ℝ) : ℂ) = (((1 : ℝ) ^ 2 : ℝ) : ℂ) := by simpa using hsqC
        exact Complex.ofReal_injective h1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
    obtain ⟨ρ, ⟨hρc, hρ0, hρodd, hρeq⟩, _⟩ :=
      existsUnique_odd_continuous_exp_I_mul_eq hucont hu0 hunorm husym
    refine ⟨ρ, hρc, hρ0, hρodd, fun t ↦ ?_⟩
    have hut : u t = Complex.exp (Complex.I * ρ t) := hρeq t
    linear_combination (1 / 2 : ℂ) * hut
  · rintro ⟨ρ, _, _, hρodd, hφeq⟩ t
    simp_rw [hφeq]
    exact half_one_add_exp_I_mul_mul_neg hρodd t

/-- Exact odd real phase `ρ t = 2 * Real.arctan (t / λ)` representing the exponential
characteristic function `(λ : ℂ) / (λ - I * t)` for `0 < λ`. -/
theorem half_one_add_exp_I_mul_two_arctan {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (1 + Complex.exp (Complex.I * ((2 * Real.arctan (t / lam) : ℝ) : ℂ))) / 2 =
      (lam : ℂ) / ((lam : ℂ) - Complex.I * t) := by
  set θ : ℝ := Real.arctan (t / lam)
  have hcos : Real.cos θ = lam / Real.sqrt (lam ^ 2 + t ^ 2) := by
    have h1 : 1 + (t / lam) ^ 2 = (lam ^ 2 + t ^ 2) / lam ^ 2 := by
      field_simp [hlam.ne']
    rw [Real.cos_arctan, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
    field_simp [hlam.ne']
  have hsin : Real.sin θ = t / Real.sqrt (lam ^ 2 + t ^ 2) := by
    have h1 : 1 + (t / lam) ^ 2 = (lam ^ 2 + t ^ 2) / lam ^ 2 := by
      field_simp [hlam.ne']
    rw [Real.sin_arctan, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
    field_simp [hlam.ne']
  have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) =
      ((lam : ℂ) + Complex.I * t) / Real.sqrt (lam ^ 2 + t ^ 2) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast
    ring
  have hden : (lam : ℂ) - Complex.I * t ≠ 0 :=
    Complex.ne_zero_of_re_pos (by simpa using hlam)
  have hsq : ((Real.sqrt (lam ^ 2 + t ^ 2) : ℝ) : ℂ) ^ 2 =
      ((lam : ℂ) + Complex.I * t) * ((lam : ℂ) - Complex.I * t) := by
    norm_cast
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
    simp [Complex.I_sq]
  have hsqrt0 : ((Real.sqrt (lam ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < lam ^ 2 + t ^ 2)).ne'
  have hexp2 : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) =
      ((lam : ℂ) + Complex.I * t) / ((lam : ℂ) - Complex.I * t) := by
    have h2 : Complex.I * ((2 * θ : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) := by
      push_cast
      ring
    rw [h2, Complex.exp_add, hexp1, div_mul_div_comm, ← sq, ← sq, hsq]
    field_simp [hden, hsqrt0]
  rw [hexp2]
  field_simp [hden]
  ring

/-- Counterexample showing the normalization `φ 0 = 1` cannot be omitted in
`PaperLib.Complex.hermitian_mul_neg_eq_mean_iff`: the constant zero map `φ ≡ 0` satisfies
`φ t * φ (-t) = (φ t + φ (-t)) / 2`, yet cannot equal `(1 + exp (I * ρ t)) / 2` for any
`ρ : ℝ → ℝ` with `ρ 0 = 0`, since `exp (I * 0) = 1 ≠ -1`. -/
theorem zero_mul_neg_eq_mean_not_half_one_add_exp :
    (∀ _ : ℝ, (0 : ℂ) * 0 = ((0 : ℂ) + 0) / 2) ∧
      ¬ ∃ ρ : ℝ → ℝ, ρ 0 = 0 ∧ ∀ t : ℝ, (0 : ℂ) = (1 + Complex.exp (Complex.I * ρ t)) / 2 := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  rintro ⟨ρ, h0, heq⟩
  have h := heq 0
  rw [h0] at h
  norm_num at h

end PaperLib.Complex
