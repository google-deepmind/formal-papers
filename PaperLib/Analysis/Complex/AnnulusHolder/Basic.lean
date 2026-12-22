module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.Complex.ThreeCircles
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Domain and Annular $C^{\kappa,\alpha}$ Hölder Spaces

This module defines origin-centered open and symmetric annuli in $\mathbb{C}$ (factored onto the
canonical concentric annulus `Complex.openAnnulusAt` from `PaperLib.Analysis.Complex.ThreeCircles`),
polar and Wirtinger differential operators, the polar-to-Wirtinger identities and mixed-partial
commutativity, and the domain and annular $C^{\kappa,\alpha}$ Hölder spaces and norms, building
directly on `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`.

## Main declarations

* `Complex.openAnnulus`, `Complex.openAnnulus_eq_openAnnulusAt`, `Complex.symmAnnulus`:
  origin-centered open annulus `Complex.openAnnulusAt 0 r R` (`{z | r < ‖z‖ ∧ ‖z‖ < R}`) and
  symmetric shrinking annulus `openAnnulus (exp (-δ)) (exp δ)`.
* `Complex.polarAngularDeriv`, `Complex.polarRadialDeriv`, `Complex.wirtingerPartial`,
  `Complex.wirtingerConjPartial`, `Complex.iteratedWirtinger`, `Complex.iteratedPolar`: first-order
  and iterated polar and Wirtinger differential operators.
* `Complex.polarAngularDeriv_eq_wirtinger`, `Complex.polarRadialDeriv_eq_wirtinger`,
  `Complex.wirtingerPartial_eq_polar`, `Complex.wirtingerConjPartial_eq_polar`,
  `Complex.wirtingerConjPartial_eq_zero`, `Complex.wirtingerPartial_eq_deriv`,
  `Complex.polarAngularDeriv_eq_deriv`, `Complex.polarRadialDeriv_eq_deriv`,
  `Complex.wirtingerPartial_wirtingerConjPartial_comm`,
  `Complex.polarRadialDeriv_polarAngularDeriv_comm`: polar-to-Wirtinger identities, inverse
  formulas, holomorphic specializations, and mixed-partial commutativity.
* `Complex.domainSupNorm`, `Complex.domainHolderSeminorm`, `Complex.domainHolderSeminorm_mul_le`,
  `Complex.IsDomainCkHolder`, `Complex.domainCkHolderNorm`, `Complex.IsAnnulusCkHolder`,
  `Complex.annulusCkHolderNorm`: domain and annular $C^{\kappa,\alpha}$ Hölder spaces and norms.

## References

* Lennart Aljoscha Hübner, *Asymptotics of Weighted Bergman Polynomials under Finite
  Regularity*, arXiv:2610.24693 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate Finset Real

namespace Complex

/-! ### 1. Open and Symmetric Annuli -/

/-- The canonical open annulus `{z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}` centered at the origin, defined as
`Complex.openAnnulusAt 0 r R`. -/
@[expose] def openAnnulus (r R : ℝ) : Set ℂ :=
  openAnnulusAt 0 r R

/-- Definitional bridge identifying `Complex.openAnnulus r R` with `Complex.openAnnulusAt 0 r R`. -/
theorem openAnnulus_eq_openAnnulusAt (r R : ℝ) : openAnnulus r R = openAnnulusAt 0 r R := rfl

/-- Set-builder characterization of `Complex.openAnnulus`. -/
theorem openAnnulus_def (r R : ℝ) : openAnnulus r R = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  ext z; simp [openAnnulus]

@[simp, grind =] theorem mem_openAnnulus {r R : ℝ} {z : ℂ} :
    z ∈ openAnnulus r R ↔ r < ‖z‖ ∧ ‖z‖ < R := by
  simp [openAnnulus]

/-- `openAnnulus r R` is open in `ℂ`. -/
theorem isOpen_openAnnulus (r R : ℝ) : IsOpen (openAnnulus r R) :=
  isOpen_openAnnulusAt 0 r R

/-- Points in `openAnnulus r R` (`0 ≤ r`) are nonzero. -/
theorem ne_zero_of_mem_openAnnulus {r R : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ openAnnulus r R) :
    z ≠ 0 :=
  ne_of_mem_openAnnulusAt hr hz

/-- Monotonicity of `openAnnulus` in the inner and outer radii. -/
theorem openAnnulus_mono {r₁ r₂ R₁ R₂ : ℝ} (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    openAnnulus r₁ R₁ ⊆ openAnnulus r₂ R₂ :=
  openAnnulusAt_mono hr hR

/-- `openAnnulus r R` is nonempty whenever `0 ≤ r < R`. -/
theorem openAnnulus_nonempty {r R : ℝ} (hr : 0 ≤ r) (h : r < R) : (openAnnulus r R).Nonempty :=
  openAnnulusAt_nonempty hr h

/-- `openAnnulus r R` is bounded. -/
theorem isBounded_openAnnulus (r R : ℝ) : Bornology.IsBounded (openAnnulus r R) :=
  isBounded_openAnnulusAt 0 r R

/-- The symmetric shrinking annulus `openAnnulus (exp (-δ)) (exp δ)`. -/
@[expose] def symmAnnulus (δ : ℝ) : Set ℂ :=
  openAnnulus (Real.exp (-δ)) (Real.exp δ)

/-- Definitional equation for `Complex.symmAnnulus`. -/
theorem symmAnnulus_def (δ : ℝ) : symmAnnulus δ = openAnnulus (Real.exp (-δ)) (Real.exp δ) := by
  rfl

@[simp, grind =] theorem mem_symmAnnulus {δ : ℝ} {z : ℂ} :
    z ∈ symmAnnulus δ ↔ Real.exp (-δ) < ‖z‖ ∧ ‖z‖ < Real.exp δ := by
  simp [symmAnnulus]

/-- `symmAnnulus δ` is open in `ℂ`. -/
theorem isOpen_symmAnnulus (δ : ℝ) : IsOpen (symmAnnulus δ) :=
  isOpen_openAnnulus (Real.exp (-δ)) (Real.exp δ)

/-- Every point of `symmAnnulus δ` is nonzero. -/
theorem ne_zero_of_mem_symmAnnulus {δ : ℝ} {z : ℂ} (hz : z ∈ symmAnnulus δ) : z ≠ 0 :=
  ne_zero_of_mem_openAnnulus (Real.exp_pos (-δ)).le hz

/-- For `δ > 0`, the unit circle `Metric.sphere 0 1` is contained in `symmAnnulus δ`. -/
theorem sphere_one_subset_symmAnnulus {δ : ℝ} (hδ : 0 < δ) :
    Metric.sphere (0 : ℂ) 1 ⊆ symmAnnulus δ :=
  sphere_subset_openAnnulusAt
    ⟨Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ), Real.one_lt_exp_iff.mpr hδ⟩

/-- For `δ > 0`, `symmAnnulus δ` is nonempty (contains `1`). -/
theorem symmAnnulus_nonempty {δ : ℝ} (hδ : 0 < δ) : (symmAnnulus δ).Nonempty :=
  ⟨1, sphere_one_subset_symmAnnulus hδ (by simp)⟩

/-- Monotonicity of `symmAnnulus` in `δ`. -/
theorem symmAnnulus_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : symmAnnulus δ₁ ⊆ symmAnnulus δ₂ :=
  openAnnulus_mono (Real.exp_le_exp.mpr (neg_le_neg h)) (Real.exp_le_exp.mpr h)

/-! ### 2. Polar and Wirtinger Derivatives -/

/-- Polar angular derivative `D_τ f (z) = d/dθ |_{θ = 0} f (z * exp (I * θ))`. -/
@[expose] def polarAngularDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun θ : ℝ ↦ f (z * Complex.exp (Complex.I * θ))) 0

/-- Function-level definitional equation for `Complex.polarAngularDeriv`. -/
theorem polarAngularDeriv_def (f : ℂ → ℂ) :
    polarAngularDeriv f = fun z ↦ deriv (fun θ : ℝ ↦ f (z * Complex.exp (Complex.I * θ))) 0 := by
  rfl

@[simp, grind =] theorem polarAngularDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    polarAngularDeriv f z = deriv (fun θ : ℝ ↦ f (z * Complex.exp (Complex.I * θ))) 0 := by rfl

/-- Polar radial derivative `D_ρ f (z) = d/dt |_{t = 0} f ((‖z‖ + t) * (z / ‖z‖))`. -/
@[expose] def polarRadialDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ ↦ f (((‖z‖ + t : ℝ) : ℂ) * (z / (‖z‖ : ℂ)))) 0

/-- Function-level definitional equation for `Complex.polarRadialDeriv`. -/
theorem polarRadialDeriv_def (f : ℂ → ℂ) :
    polarRadialDeriv f =
      fun z ↦ deriv (fun t : ℝ ↦ f (((‖z‖ + t : ℝ) : ℂ) * (z / (‖z‖ : ℂ)))) 0 := by rfl

@[simp, grind =] theorem polarRadialDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    polarRadialDeriv f z = deriv (fun t : ℝ ↦ f (((‖z‖ + t : ℝ) : ℂ) * (z / (‖z‖ : ℂ)))) 0 := by
  rfl

/-- Scalar holomorphic Wirtinger derivative `∂f(z) = TauCeti.wirtingerDeriv f z 1`. -/
@[expose] def wirtingerPartial (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f z 1

/-- Function-level definitional equation for `Complex.wirtingerPartial`. -/
theorem wirtingerPartial_def (f : ℂ → ℂ) :
    wirtingerPartial f = fun z ↦ TauCeti.wirtingerDeriv f z 1 := by rfl

@[simp, grind =] theorem wirtingerPartial_apply (f : ℂ → ℂ) (z : ℂ) :
    wirtingerPartial f z = TauCeti.wirtingerDeriv f z 1 := by rfl

/-- Scalar antiholomorphic Wirtinger derivative `∂̄f(z) = TauCeti.conjWirtingerDeriv f z 1`. -/
@[expose] def wirtingerConjPartial (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f z 1

/-- Function-level definitional equation for `Complex.wirtingerConjPartial`. -/
theorem wirtingerConjPartial_def (f : ℂ → ℂ) :
    wirtingerConjPartial f = fun z ↦ TauCeti.conjWirtingerDeriv f z 1 := by rfl

@[simp, grind =] theorem wirtingerConjPartial_apply (f : ℂ → ℂ) (z : ℂ) :
    wirtingerConjPartial f z = TauCeti.conjWirtingerDeriv f z 1 := by rfl

/-- Iterated Wirtinger differential operator `∂^m ∂̄^n f`. -/
@[expose] def iteratedWirtinger (m n : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (wirtingerPartial^[m]) ((wirtingerConjPartial^[n]) f)

/-- Definitional equation for `Complex.iteratedWirtinger`. -/
theorem iteratedWirtinger_def (m n : ℕ) (f : ℂ → ℂ) :
    iteratedWirtinger m n f = (wirtingerPartial^[m]) ((wirtingerConjPartial^[n]) f) := by rfl

@[simp, grind =] theorem iteratedWirtinger_zero_zero (f : ℂ → ℂ) :
    iteratedWirtinger 0 0 f = f := by rfl

theorem iteratedWirtinger_succ_left (m n : ℕ) (f : ℂ → ℂ) :
    iteratedWirtinger (m + 1) n f = wirtingerPartial (iteratedWirtinger m n f) := by
  rw [iteratedWirtinger_def, iteratedWirtinger_def, Function.iterate_succ_apply']

theorem iteratedWirtinger_zero_succ (n : ℕ) (f : ℂ → ℂ) :
    iteratedWirtinger 0 (n + 1) f = wirtingerConjPartial (iteratedWirtinger 0 n f) := by
  rw [iteratedWirtinger_def, iteratedWirtinger_def]; simp [Function.iterate_succ_apply']

/-- Iterated polar differential operator `D_ρ^m D_τ^n f`. -/
@[expose] def iteratedPolar (m n : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (polarRadialDeriv^[m]) ((polarAngularDeriv^[n]) f)

/-- Definitional equation for `Complex.iteratedPolar`. -/
theorem iteratedPolar_def (m n : ℕ) (f : ℂ → ℂ) :
    iteratedPolar m n f = (polarRadialDeriv^[m]) ((polarAngularDeriv^[n]) f) := by rfl

@[simp, grind =] theorem iteratedPolar_zero_zero (f : ℂ → ℂ) :
    iteratedPolar 0 0 f = f := by rfl

theorem iteratedPolar_succ_left (m n : ℕ) (f : ℂ → ℂ) :
    iteratedPolar (m + 1) n f = polarRadialDeriv (iteratedPolar m n f) := by
  rw [iteratedPolar_def, iteratedPolar_def, Function.iterate_succ_apply']

theorem iteratedPolar_zero_succ (n : ℕ) (f : ℂ → ℂ) :
    iteratedPolar 0 (n + 1) f = polarAngularDeriv (iteratedPolar 0 n f) := by
  rw [iteratedPolar_def, iteratedPolar_def]; simp [Function.iterate_succ_apply']

/-- **Polar-to-Wirtinger angular identity**: for `DifferentiableAt ℝ f z`,
`D_τ f (z) = i z ∂f(z) - i conj(z) ∂̄f(z)`. -/
theorem polarAngularDeriv_eq_wirtinger {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    polarAngularDeriv f z =
      Complex.I * z * wirtingerPartial f z - Complex.I * conj z * wirtingerConjPartial f z := by
  rw [polarAngularDeriv_apply]
  have hγ : HasDerivAt (fun θ : ℝ ↦ z * Complex.exp (Complex.I * θ)) (Complex.I * z) 0 := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I
    simpa [mul_comm] using hlin.cexp.const_mul z
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun θ : ℝ ↦ f (z * Complex.exp (Complex.I * θ)))
      (fderiv ℝ f z (Complex.I * z)) 0 := hf0.comp_hasDerivAt (0 : ℝ) hγ
  rw [hcomp.deriv, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_I,
    wirtingerPartial_apply, wirtingerConjPartial_apply]; ring

/-- **Polar-to-Wirtinger radial identity**: for `DifferentiableAt ℝ f z` with `z ≠ 0`,
`D_ρ f (z) = (z / ‖z‖) ∂f(z) + (conj(z) / ‖z‖) ∂̄f(z)`. -/
theorem polarRadialDeriv_eq_wirtinger {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : z ≠ 0) :
    polarRadialDeriv f z =
      (z / (‖z‖ : ℂ)) * wirtingerPartial f z +
        (conj z / (‖z‖ : ℂ)) * wirtingerConjPartial f z := by
  rw [polarRadialDeriv_apply]
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hγ : HasDerivAt (fun t : ℝ ↦ ((‖z‖ + t : ℝ) : ℂ) * (z / (‖z‖ : ℂ))) (z / (‖z‖ : ℂ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ((‖z‖ + t : ℝ) : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add ‖z‖).ofReal_comp
    simpa using hlin.mul_const (z / (‖z‖ : ℂ))
  have hγ0 : (((‖z‖ + (0 : ℝ) : ℝ) : ℂ) * (z / (‖z‖ : ℂ))) = z := by
    simp [mul_div_cancel₀ _ hnorm_ne]
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (((‖z‖ + (0 : ℝ) : ℝ) : ℂ) * (z / (‖z‖ : ℂ))) := by
    rw [hγ0]; exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (((‖z‖ + t : ℝ) : ℂ) * (z / (‖z‖ : ℂ))))
      (fderiv ℝ f z (z / (‖z‖ : ℂ))) 0 := hf0.comp_hasDerivAt (0 : ℝ) hγ
  rw [hcomp.deriv, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    smul_eq_mul, smul_eq_mul, map_div₀, Complex.conj_ofReal,
    wirtingerPartial_apply, wirtingerConjPartial_apply]

/-- **Inverse Wirtinger-to-polar identity** for `∂f`: for `DifferentiableAt ℝ f z` with `z ≠ 0`,
`∂f(z) = (‖z‖ / (2 z)) D_ρ f(z) - (i / (2 z)) D_τ f(z)`. -/
theorem wirtingerPartial_eq_polar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : z ≠ 0) :
    wirtingerPartial f z =
      ((‖z‖ : ℂ) / (2 * z)) * polarRadialDeriv f z -
        (Complex.I / (2 * z)) * polarAngularDeriv f z := by
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [polarRadialDeriv_eq_wirtinger hf hz, polarAngularDeriv_eq_wirtinger hf]
  field_simp [hz, hnorm_ne]; ring_nf; simp [Complex.I_sq]; ring

/-- **Inverse Wirtinger-to-polar identity** for `∂̄f`: for `DifferentiableAt ℝ f z` with `z ≠ 0`,
`∂̄f(z) = (‖z‖ / (2 conj z)) D_ρ f(z) + (i / (2 conj z)) D_τ f(z)`. -/
theorem wirtingerConjPartial_eq_polar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : z ≠ 0) :
    wirtingerConjPartial f z =
      ((‖z‖ : ℂ) / (2 * conj z)) * polarRadialDeriv f z +
        (Complex.I / (2 * conj z)) * polarAngularDeriv f z := by
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hconj_ne : conj z ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz
  rw [polarRadialDeriv_eq_wirtinger hf hz, polarAngularDeriv_eq_wirtinger hf]
  field_simp [hconj_ne, hnorm_ne]; ring_nf; simp [Complex.I_sq]; ring

/-- For complex differentiable `f` at `z`, `∂̄f(z) = 0`. -/
theorem wirtingerConjPartial_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    wirtingerConjPartial f z = 0 := by
  rw [wirtingerConjPartial_apply, hf.conjWirtingerDeriv_eq_zero]; rfl

/-- For complex differentiable `f` at `z`, `∂f(z) = deriv f z`. -/
theorem wirtingerPartial_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    wirtingerPartial f z = deriv f z := by
  rw [wirtingerPartial_apply, hf.wirtingerDeriv_eq_fderiv, hf.hasDerivAt.hasFDerivAt.fderiv]
  simp

/-- For complex differentiable `f` at `z`, `D_τ f(z) = i z f'(z)`. -/
theorem polarAngularDeriv_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    polarAngularDeriv f z = Complex.I * z * deriv f z := by
  rw [polarAngularDeriv_eq_wirtinger (hf.restrictScalars ℝ), wirtingerPartial_eq_deriv hf,
    wirtingerConjPartial_eq_zero hf, mul_zero, sub_zero]

/-- For complex differentiable `f` at `z ≠ 0`, `D_ρ f(z) = (z / ‖z‖) f'(z)`. -/
theorem polarRadialDeriv_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hz : z ≠ 0) :
    polarRadialDeriv f z = (z / (‖z‖ : ℂ)) * deriv f z := by
  rw [polarRadialDeriv_eq_wirtinger (hf.restrictScalars ℝ) hz, wirtingerPartial_eq_deriv hf,
    wirtingerConjPartial_eq_zero hf, mul_zero, add_zero]

/-- For a `C^{m+1}` function at `z`, `∂f` is `C^m` at `z`. -/
theorem contDiffAt_wirtingerPartial {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (wirtingerPartial f) z := by
  have h (w : ℂ) : ContDiffAt ℝ m (fun y ↦ fderiv ℝ f y w) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  have heq : wirtingerPartial f =
      fun y ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f y 1 - Complex.I • fderiv ℝ f y (Complex.I • 1)) := by
    ext y; exact TauCeti.wirtingerDeriv_apply f y 1
  rw [heq]
  exact ((h 1).sub ((h (Complex.I • 1)).const_smul Complex.I)).const_smul _

/-- For a `C^{m+1}` function at `z`, `∂̄f` is `C^m` at `z`. -/
theorem contDiffAt_wirtingerConjPartial {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (wirtingerConjPartial f) z :=
  hf.conjWirtingerDeriv_apply hmn 1

/-- For a `C^k` function on an open set `U`, `iteratedWirtinger m n f` is `C^{k - (m + n)}`
on `U`. -/
theorem contDiffOn_iteratedWirtinger {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {k m n : ℕ}
    (hf : ContDiffOn ℝ k f U) (hmn : m + n ≤ k) :
    ContDiffOn ℝ (k - (m + n) : ℕ) (iteratedWirtinger m n f) U := by
  induction m with
  | zero =>
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [iteratedWirtinger_zero_succ]
      intro z hz
      have hprev := (ih (by omega)).contDiffAt (hU.mem_nhds hz)
      have hle : ((k - (0 + (n + 1)) : ℕ) : WithTop ℕ∞) + 1 ≤ ((k - (0 + n) : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show k - (0 + (n + 1)) + 1 ≤ k - (0 + n) by omega)
      exact (contDiffAt_wirtingerConjPartial hprev hle).contDiffWithinAt
  | succ m ih =>
    rw [iteratedWirtinger_succ_left]
    intro z hz
    have hprev := (ih (by omega)).contDiffAt (hU.mem_nhds hz)
    have hle : ((k - (m + 1 + n) : ℕ) : WithTop ℕ∞) + 1 ≤ ((k - (m + n) : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show k - (m + 1 + n) + 1 ≤ k - (m + n) by omega)
    exact (contDiffAt_wirtingerPartial hprev hle).contDiffWithinAt

/-- **Mixed-partial commutativity of Wirtinger derivatives**: for `ContDiffAt ℝ 2 f z`,
`∂(∂̄f)(z) = ∂̄(∂f)(z)`. -/
theorem wirtingerPartial_wirtingerConjPartial_comm {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    wirtingerPartial (wirtingerConjPartial f) z = wirtingerConjPartial (wirtingerPartial f) z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_w : HasFDerivAt (wirtingerPartial f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
        Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip (Complex.I • 1))) z := by
    refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const 1 z)).sub
      ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • 1) z)).const_smul
        Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply f y 1) |>.congr_fderiv ?_
    ext a; simp
  have hd_cw : HasFDerivAt (wirtingerConjPartial f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
        Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip (Complex.I • 1))) z :=
    hf.hasFDerivAt_conjWirtingerDeriv_apply 1
  rw [wirtingerPartial_apply, wirtingerConjPartial_apply,
    TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    hd_w.fderiv, hd_cw.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.flip_apply, Pi.smul_apply,
    add_apply, sub_apply, smul_eq_mul, mul_one, hsymm 1 Complex.I]
  ring

theorem wirtingerPartial_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerPartial (fun w ↦ f w * g w) z =
      f z * wirtingerPartial g z + g z * wirtingerPartial f z := by
  simpa [wirtingerPartial_apply, smul_eq_mul, add_comm, mul_comm] using
    TauCeti.wirtingerDeriv_smul_apply hf hg 1

theorem wirtingerConjPartial_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerConjPartial (fun w ↦ f w * g w) z =
      f z * wirtingerConjPartial g z + g z * wirtingerConjPartial f z := by
  simpa [wirtingerConjPartial_apply, smul_eq_mul] using
    congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_mul hf hg)

theorem wirtingerPartial_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerPartial (fun w ↦ f w + g w) z = wirtingerPartial f z + wirtingerPartial g z := by
  have h : (fun w ↦ f w + g w) = f + g := rfl
  rw [wirtingerPartial_apply, h, TauCeti.wirtingerDeriv_add hf hg]; rfl

theorem wirtingerConjPartial_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerConjPartial (fun w ↦ f w + g w) z =
      wirtingerConjPartial f z + wirtingerConjPartial g z := by
  have h : (fun w ↦ f w + g w) = f + g := rfl
  rw [wirtingerConjPartial_apply, h, TauCeti.conjWirtingerDeriv_add hf hg]; rfl

theorem wirtingerPartial_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerPartial (fun w ↦ c * f w) z = c * wirtingerPartial f z := by
  rw [wirtingerPartial_mul (differentiableAt_const c) hf,
    show wirtingerPartial (fun _ ↦ c) z = 0 by
      rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
        (hasFDerivAt_const c z).fderiv]; simp,
    mul_zero, add_zero]

theorem wirtingerConjPartial_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    wirtingerConjPartial (fun w ↦ c * f w) z = c * wirtingerConjPartial f z := by
  have h : (fun w ↦ c * f w) = c • f := rfl
  rw [wirtingerConjPartial_apply, h, TauCeti.conjWirtingerDeriv_const_smul]; rfl

theorem wirtingerPartial_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerPartial (fun w ↦ conj (f w)) z = conj (wirtingerConjPartial f z) := by
  have hcomp : HasFDerivAt (fun w ↦ conj (f w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt
  rw [wirtingerPartial_apply, wirtingerConjPartial_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_add, Complex.conj_I]
  ring

theorem wirtingerConjPartial_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerConjPartial (fun w ↦ conj (f w)) z = conj (wirtingerPartial f z) := by
  have hcomp : HasFDerivAt (fun w ↦ conj (f w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt
  rw [wirtingerPartial_apply, wirtingerConjPartial_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_sub, Complex.conj_I]
  ring

/-- `iteratedWirtinger m (n + 1) f z = ∂̄ (iteratedWirtinger m n f) z` on open `U` for
`C^{m+n+1}`. -/
theorem iteratedWirtinger_succ_right {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {m n : ℕ}
    (hf : ContDiffOn ℝ (m + n + 1 : ℕ) f U) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m (n + 1) f z = wirtingerConjPartial (iteratedWirtinger m n f) z := by
  induction m generalizing z with
  | zero => rw [iteratedWirtinger_zero_succ]
  | succ m ih =>
    have hf' : ContDiffOn ℝ (m + n + 1 : ℕ) f U :=
      hf.of_le (by exact_mod_cast (show m + n + 1 ≤ m + 1 + n + 1 by omega))
    have hmn2 : ContDiffAt ℝ 2 (iteratedWirtinger m n f) z := by
      have hcd := contDiffOn_iteratedWirtinger hU hf (show m + n ≤ m + 1 + n + 1 by omega)
      have h2 : (2 : WithTop ℕ∞) ≤ ((m + 1 + n + 1 - (m + n) : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 2 ≤ m + 1 + n + 1 - (m + n) by omega)
      exact (hcd.contDiffAt (hU.mem_nhds hz)).of_le h2
    have hev : iteratedWirtinger m (n + 1) f =ᶠ[𝓝 z]
        wirtingerConjPartial (iteratedWirtinger m n f) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf' hw
    rw [iteratedWirtinger_succ_left, iteratedWirtinger_succ_left, wirtingerPartial_apply,
      hev.wirtingerDeriv_eq, ← wirtingerPartial_apply,
      wirtingerPartial_wirtingerConjPartial_comm hmn2]

private lemma wirtingerPartial_norm_coe {z : ℂ} (hz : z ≠ 0) :
    wirtingerPartial (fun w : ℂ ↦ (‖w‖ : ℂ)) z = conj z / (2 * (‖z‖ : ℂ)) := by
  have hsq : HasFDerivAt (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hns : HasFDerivAt (fun w : ℂ ↦ (‖w‖ : ℂ))
      ((2 * (‖z‖ : ℂ))⁻¹ • (Complex.ofRealCLM.comp (2 • innerSL ℝ z))) z := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) :=
      Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hz) 2).ne'
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z (hsqrt.comp_hasFDerivAt z hsq)
    refine hcomp.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [Real.sqrt_sq (norm_nonneg w)])
      |>.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.ofRealCLM_apply, Real.sqrt_sq (norm_nonneg z), smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]
  rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply, hns.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_ofReal] <;>
    field_simp [norm_ne_zero_iff.mpr hz]

private lemma wirtingerConjPartial_norm_coe {z : ℂ} (hz : z ≠ 0) :
    wirtingerConjPartial (fun w : ℂ ↦ (‖w‖ : ℂ)) z = z / (2 * (‖z‖ : ℂ)) := by
  have := TauCeti.conjWirtingerDeriv_ofReal_comp_apply (fun w : ℂ ↦ ‖w‖) z 1
  rw [wirtingerConjPartial_apply, this, ← wirtingerPartial_apply, wirtingerPartial_norm_coe hz,
    map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]

private lemma wirtingerPartial_div_norm {z : ℂ} (hz : z ≠ 0) :
    wirtingerPartial (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z = 1 / (2 * (‖z‖ : ℂ)) := by
  have hnorm_d : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).differentiableAt
      one_ne_zero
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hinv_d : DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z := hnorm_d.fun_inv hnorm_ne
  have hmul := wirtingerPartial_mul (differentiableAt_fun_id (𝕜 := ℝ)) hinv_d
  have hinv : wirtingerPartial (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z =
      -(conj z / (2 * (‖z‖ : ℂ) ^ 3)) := by
    have hd := wirtingerPartial_mul hnorm_d hinv_d
    have h1_ev : (fun w : ℂ ↦ (‖w‖ : ℂ) * ((‖w‖ : ℂ))⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    have h0 : wirtingerPartial (fun w : ℂ ↦ (‖w‖ : ℂ) * ((‖w‖ : ℂ))⁻¹) z = 0 := by
      rw [wirtingerPartial_apply, h1_ev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply,
        (hasFDerivAt_const (1 : ℂ) z).fderiv]; simp
    rw [h0, wirtingerPartial_norm_coe hz] at hd
    have hlin := eq_neg_of_add_eq_zero_left hd.symm
    calc wirtingerPartial (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z
        = ((‖z‖ : ℂ))⁻¹ * ((‖z‖ : ℂ) * wirtingerPartial (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z) := by
          field_simp [hnorm_ne]
      _ = ((‖z‖ : ℂ))⁻¹ * -(((‖z‖ : ℂ))⁻¹ * (conj z / (2 * (‖z‖ : ℂ)))) := by rw [hlin]
      _ = -(conj z / (2 * (‖z‖ : ℂ) ^ 3)) := by field_simp [hnorm_ne]
  have hid : wirtingerPartial (fun w : ℂ ↦ w) z = 1 := by
    rw [wirtingerPartial_apply, show (fun w : ℂ ↦ w) = id from rfl, TauCeti.wirtingerDeriv_id]; rfl
  have hzz : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  change wirtingerPartial (fun w : ℂ ↦ w * ((‖w‖ : ℂ))⁻¹) z = _
  rw [hmul, hinv, hid]; field_simp [hnorm_ne]; linear_combination -hzz

private lemma wirtingerConjPartial_div_norm {z : ℂ} (hz : z ≠ 0) :
    wirtingerConjPartial (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z = -(z ^ 2 / (2 * (‖z‖ : ℂ) ^ 3)) := by
  have hnorm_d : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).differentiableAt
      one_ne_zero
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hinv_d : DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z := hnorm_d.fun_inv hnorm_ne
  have hmul := wirtingerConjPartial_mul (differentiableAt_fun_id (𝕜 := ℝ)) hinv_d
  have hinv : wirtingerConjPartial (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z =
      -(z / (2 * (‖z‖ : ℂ) ^ 3)) := by
    have hd := wirtingerConjPartial_mul hnorm_d hinv_d
    have h1_ev : (fun w : ℂ ↦ (‖w‖ : ℂ) * ((‖w‖ : ℂ))⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    have h0 : wirtingerConjPartial (fun w : ℂ ↦ (‖w‖ : ℂ) * ((‖w‖ : ℂ))⁻¹) z = 0 := by
      rw [wirtingerConjPartial_apply, h1_ev.conjWirtingerDeriv_eq,
        TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_const (1 : ℂ) z).fderiv]; simp
    rw [h0, wirtingerConjPartial_norm_coe hz] at hd
    have hlin := eq_neg_of_add_eq_zero_left hd.symm
    calc wirtingerConjPartial (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z
        = ((‖z‖ : ℂ))⁻¹ * ((‖z‖ : ℂ) * wirtingerConjPartial (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z) := by
          field_simp [hnorm_ne]
      _ = ((‖z‖ : ℂ))⁻¹ * -(((‖z‖ : ℂ))⁻¹ * (z / (2 * (‖z‖ : ℂ)))) := by rw [hlin]
      _ = -(z / (2 * (‖z‖ : ℂ) ^ 3)) := by field_simp [hnorm_ne]
  have hid : wirtingerConjPartial (fun w : ℂ ↦ w) z = 0 := by
    rw [wirtingerConjPartial_apply, show (fun w : ℂ ↦ w) = id from rfl,
      TauCeti.conjWirtingerDeriv_id]; rfl
  change wirtingerConjPartial (fun w : ℂ ↦ w * ((‖w‖ : ℂ))⁻¹) z = _
  rw [hmul, hinv, hid, mul_zero, add_zero]; field_simp [hnorm_ne]

/-- Polar radial and angular derivatives commute on `C^2` functions at `z ≠ 0`. -/
theorem polarRadialDeriv_polarAngularDeriv_comm {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hz : z ≠ 0) :
    polarRadialDeriv (polarAngularDeriv f) z = polarAngularDeriv (polarRadialDeriv f) z := by
  have hU_mem : {w : ℂ | DifferentiableAt ℝ f w ∧ w ≠ 0} ∈ 𝓝 z :=
    (hf.eventually (by simp)).and (isOpen_ne.mem_nhds hz) |>.mono fun w hw ↦
      ⟨hw.1.differentiableAt (by norm_num), hw.2⟩
  have hDτ_ev : polarAngularDeriv f =ᶠ[𝓝 z]
      fun w ↦ Complex.I * w * wirtingerPartial f w -
        Complex.I * conj w * wirtingerConjPartial f w :=
    Filter.eventually_of_mem hU_mem fun w hw ↦ polarAngularDeriv_eq_wirtinger hw.1
  have hDρ_ev : polarRadialDeriv f =ᶠ[𝓝 z]
      fun w ↦ (w / (‖w‖ : ℂ)) * wirtingerPartial f w +
        (conj w / (‖w‖ : ℂ)) * wirtingerConjPartial f w :=
    Filter.eventually_of_mem hU_mem fun w hw ↦ polarRadialDeriv_eq_wirtinger hw.1 hw.2
  have h1 : DifferentiableAt ℝ (wirtingerPartial f) z :=
    (contDiffAt_wirtingerPartial hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (wirtingerConjPartial f) z :=
    (contDiffAt_wirtingerConjPartial hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnorm_d : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).differentiableAt
      one_ne_zero
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hinv_d : DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ))⁻¹) z := hnorm_d.fun_inv hnorm_ne
  have hconj_d : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := Complex.conjCLE.differentiableAt
  have hdiv_d : DifferentiableAt ℝ (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z := by
    simpa only [div_eq_mul_inv] using (differentiableAt_fun_id (𝕜 := ℝ)).fun_mul hinv_d
  have hcdiv_d : DifferentiableAt ℝ (fun w : ℂ ↦ conj w / (‖w‖ : ℂ)) z := by
    simpa only [div_eq_mul_inv] using hconj_d.fun_mul hinv_d
  have hw_cdiv : wirtingerPartial (fun w : ℂ ↦ conj w / (‖w‖ : ℂ)) z =
      -(conj z ^ 2 / (2 * (‖z‖ : ℂ) ^ 3)) := by
    have hconj : (fun w : ℂ ↦ conj w / (‖w‖ : ℂ)) = fun w ↦ conj (w / (‖w‖ : ℂ)) := by
      ext w; rw [map_div₀, Complex.conj_ofReal]
    rw [hconj, wirtingerPartial_conj hdiv_d, wirtingerConjPartial_div_norm hz]
    simp [map_div₀, map_pow, map_ofNat, Complex.conj_ofReal]
  have hcw_cdiv : wirtingerConjPartial (fun w : ℂ ↦ conj w / (‖w‖ : ℂ)) z =
      1 / (2 * (‖z‖ : ℂ)) := by
    have hconj : (fun w : ℂ ↦ conj w / (‖w‖ : ℂ)) = fun w ↦ conj (w / (‖w‖ : ℂ)) := by
      ext w; rw [map_div₀, Complex.conj_ofReal]
    rw [hconj, wirtingerConjPartial_conj hdiv_d, wirtingerPartial_div_norm hz]
    simp [map_ofNat, Complex.conj_ofReal]
  have hd_Dτ : DifferentiableAt ℝ (polarAngularDeriv f) z :=
    ((((differentiableAt_const _).fun_mul differentiableAt_fun_id).fun_mul h1).fun_sub
      (((differentiableAt_const _).fun_mul hconj_d).fun_mul h2)).congr_of_eventuallyEq hDτ_ev
  have hd_Dρ : DifferentiableAt ℝ (polarRadialDeriv f) z :=
    ((hdiv_d.fun_mul h1).fun_add (hcdiv_d.fun_mul h2)).congr_of_eventuallyEq hDρ_ev
  have hd_t1 : DifferentiableAt ℝ (fun w ↦ w * wirtingerPartial f w) z :=
    (differentiableAt_fun_id (𝕜 := ℝ)).fun_mul h1
  have hd_t2 : DifferentiableAt ℝ (fun w ↦ conj w * wirtingerConjPartial f w) z :=
    hconj_d.fun_mul h2
  have hDτ_w : wirtingerPartial (polarAngularDeriv f) z =
      Complex.I * wirtingerPartial f z + Complex.I * z * wirtingerPartial (wirtingerPartial f) z -
        Complex.I * conj z * wirtingerPartial (wirtingerConjPartial f) z := by
    rw [wirtingerPartial_apply, hDτ_ev.wirtingerDeriv_eq, ← wirtingerPartial_apply]
    have hsub : (fun w ↦ Complex.I * w * wirtingerPartial f w -
        Complex.I * conj w * wirtingerConjPartial f w) =
        fun w ↦ Complex.I * (w * wirtingerPartial f w) +
          (-Complex.I) * (conj w * wirtingerConjPartial f w) := by ext w; ring
    rw [hsub, wirtingerPartial_add ((differentiableAt_const _).fun_mul hd_t1)
      ((differentiableAt_const _).fun_mul hd_t2), wirtingerPartial_const_mul Complex.I hd_t1,
      wirtingerPartial_const_mul (-Complex.I) hd_t2,
      wirtingerPartial_mul differentiableAt_fun_id h1, wirtingerPartial_mul hconj_d h2,
      show wirtingerPartial (fun w ↦ conj w) z = 0 by
        rw [wirtingerPartial_conj differentiableAt_fun_id,
          show wirtingerConjPartial (fun w : ℂ ↦ w) z = 0 by
            rw [wirtingerConjPartial_apply, show (fun w : ℂ ↦ w) = id from rfl,
              TauCeti.conjWirtingerDeriv_id]; rfl, map_zero],
      show wirtingerPartial (fun w : ℂ ↦ w) z = 1 by
        rw [wirtingerPartial_apply, show (fun w : ℂ ↦ w) = id from rfl,
          TauCeti.wirtingerDeriv_id]; rfl]
    ring
  have hDτ_cw : wirtingerConjPartial (polarAngularDeriv f) z =
      Complex.I * z * wirtingerConjPartial (wirtingerPartial f) z -
        Complex.I * wirtingerConjPartial f z -
        Complex.I * conj z * wirtingerConjPartial (wirtingerConjPartial f) z := by
    rw [wirtingerConjPartial_apply, hDτ_ev.conjWirtingerDeriv_eq, ← wirtingerConjPartial_apply]
    have hsub : (fun w ↦ Complex.I * w * wirtingerPartial f w -
        Complex.I * conj w * wirtingerConjPartial f w) =
        fun w ↦ Complex.I * (w * wirtingerPartial f w) +
          (-Complex.I) * (conj w * wirtingerConjPartial f w) := by ext w; ring
    rw [hsub, wirtingerConjPartial_add ((differentiableAt_const _).fun_mul hd_t1)
      ((differentiableAt_const _).fun_mul hd_t2), wirtingerConjPartial_const_mul,
      wirtingerConjPartial_const_mul, wirtingerConjPartial_mul differentiableAt_fun_id h1,
      wirtingerConjPartial_mul hconj_d h2,
      show wirtingerConjPartial (fun w : ℂ ↦ w) z = 0 by
        rw [wirtingerConjPartial_apply, show (fun w : ℂ ↦ w) = id from rfl,
          TauCeti.conjWirtingerDeriv_id]; rfl,
      show wirtingerConjPartial (fun w : ℂ ↦ conj w) z = 1 by
        rw [wirtingerConjPartial_conj differentiableAt_fun_id,
          show wirtingerPartial (fun w : ℂ ↦ w) z = 1 by
            rw [wirtingerPartial_apply, show (fun w : ℂ ↦ w) = id from rfl,
              TauCeti.wirtingerDeriv_id]; rfl, map_one]]
    ring
  have hDρ_w : wirtingerPartial (polarRadialDeriv f) z =
      (1 / (2 * (‖z‖ : ℂ))) * wirtingerPartial f z +
        (z / (‖z‖ : ℂ)) * wirtingerPartial (wirtingerPartial f) z -
        (conj z ^ 2 / (2 * (‖z‖ : ℂ) ^ 3)) * wirtingerConjPartial f z +
        (conj z / (‖z‖ : ℂ)) * wirtingerPartial (wirtingerConjPartial f) z := by
    rw [wirtingerPartial_apply, hDρ_ev.wirtingerDeriv_eq, ← wirtingerPartial_apply,
      wirtingerPartial_add (hdiv_d.fun_mul h1) (hcdiv_d.fun_mul h2),
      wirtingerPartial_mul hdiv_d h1, wirtingerPartial_mul hcdiv_d h2,
      wirtingerPartial_div_norm hz, hw_cdiv]
    ring
  have hDρ_cw : wirtingerConjPartial (polarRadialDeriv f) z =
      -(z ^ 2 / (2 * (‖z‖ : ℂ) ^ 3)) * wirtingerPartial f z +
        (z / (‖z‖ : ℂ)) * wirtingerConjPartial (wirtingerPartial f) z +
        (1 / (2 * (‖z‖ : ℂ))) * wirtingerConjPartial f z +
        (conj z / (‖z‖ : ℂ)) * wirtingerConjPartial (wirtingerConjPartial f) z := by
    rw [wirtingerConjPartial_apply, hDρ_ev.conjWirtingerDeriv_eq, ← wirtingerConjPartial_apply,
      wirtingerConjPartial_add (hdiv_d.fun_mul h1) (hcdiv_d.fun_mul h2),
      wirtingerConjPartial_mul hdiv_d h1, wirtingerConjPartial_mul hcdiv_d h2,
      wirtingerConjPartial_div_norm hz, hcw_cdiv]
    ring
  have hcomm := wirtingerPartial_wirtingerConjPartial_comm hf
  have hzz : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  rw [polarRadialDeriv_eq_wirtinger hd_Dτ hz, polarAngularDeriv_eq_wirtinger hd_Dρ,
    hDτ_w, hDτ_cw, hDρ_w, hDρ_cw, hcomm]
  field_simp [hnorm_ne]
  rw [show (‖z‖ : ℂ) ^ 2 = z * conj z from hzz.symm]
  ring

/-! ### 3. Domain and Annular $C^{\kappa,\alpha}$ Hölder Spaces -/

/-- Supremum norm of `f : ℂ → ℂ` on a subset `U ⊆ ℂ`. -/
@[expose] def domainSupNorm (U : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖f z‖) '' U)

/-- Definitional equation for `Complex.domainSupNorm`. -/
theorem domainSupNorm_def (U : Set ℂ) (f : ℂ → ℂ) :
    domainSupNorm U f = sSup ((fun z : ℂ ↦ ‖f z‖) '' U) := by rfl

theorem domainSupNorm_nonneg (U : Set ℂ) (f : ℂ → ℂ) : 0 ≤ domainSupNorm U f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem domainSupNorm_le {U : Set ℂ} {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z ∈ U, ‖f z‖ ≤ M) : domainSupNorm U f ≤ M :=
  Real.sSup_le (fun _ ⟨z, hz, hr⟩ ↦ hr ▸ hf z hz) hM

theorem norm_le_domainSupNorm {U : Set ℂ} {f : ℂ → ℂ}
    (hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' U)) {z : ℂ} (hz : z ∈ U) :
    ‖f z‖ ≤ domainSupNorm U f :=
  le_csSup hbdd ⟨z, hz, rfl⟩

@[simp, grind =] theorem domainSupNorm_zero (U : Set ℂ) : domainSupNorm U (0 : ℂ → ℂ) = 0 :=
  le_antisymm (domainSupNorm_le le_rfl fun _ _ ↦ by simp) (domainSupNorm_nonneg U 0)

theorem domainSupNorm_congr {U : Set ℂ} {f g : ℂ → ℂ} (h : EqOn f g U) :
    domainSupNorm U f = domainSupNorm U g := by
  rw [domainSupNorm_def, domainSupNorm_def, Set.image_congr fun z hz ↦ congrArg norm (h hz)]

theorem domainSupNorm_mono {U V : Set ℂ} (hUV : U ⊆ V) {f : ℂ → ℂ}
    (hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' V)) :
    domainSupNorm U f ≤ domainSupNorm V f :=
  domainSupNorm_le (domainSupNorm_nonneg V f) fun _ hz ↦ norm_le_domainSupNorm hbdd (hUV hz)

theorem domainSupNorm_add_le {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' U)) (hg : BddAbove ((fun z : ℂ ↦ ‖g z‖) '' U)) :
    domainSupNorm U (fun z ↦ f z + g z) ≤ domainSupNorm U f + domainSupNorm U g :=
  domainSupNorm_le (add_nonneg (domainSupNorm_nonneg U f) (domainSupNorm_nonneg U g)) fun _ hz ↦
    (norm_add_le _ _).trans (add_le_add (norm_le_domainSupNorm hf hz) (norm_le_domainSupNorm hg hz))

theorem domainSupNorm_smul (U : Set ℂ) (c : ℂ) (f : ℂ → ℂ) :
    domainSupNorm U (fun z ↦ c * f z) = ‖c‖ * domainSupNorm U f := by
  by_cases hU : U.Nonempty
  · by_cases hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' U)
    · refine le_antisymm ?_ ?_
      · exact domainSupNorm_le (mul_nonneg (norm_nonneg c) (domainSupNorm_nonneg U f)) fun z hz ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_domainSupNorm hbdd hz)
            (norm_nonneg c)
      · rcases eq_or_ne c 0 with rfl | hc
        · simp [domainSupNorm_nonneg]
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          rw [← le_div_iff₀' hc_pos]
          refine domainSupNorm_le (div_nonneg (domainSupNorm_nonneg _ _) hc_pos.le) fun z hz ↦ ?_
          rw [le_div_iff₀' hc_pos, ← norm_mul]
          obtain ⟨M, hM⟩ := hbdd
          refine norm_le_domainSupNorm (f := fun w ↦ c * f w)
            ⟨‖c‖ * M, fun _ ⟨w, hw, hr⟩ ↦ ?_⟩ hz
          rw [← hr]; dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hM ⟨w, hw, rfl⟩) (norm_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp only [zero_mul, norm_zero]
        exact domainSupNorm_zero U
      · have hnb : ¬ BddAbove ((fun z : ℂ ↦ ‖c * f z‖) '' U) := by
          intro ⟨M, hM⟩; apply hbdd; refine ⟨M / ‖c‖, fun r ⟨w, hw, hr⟩ ↦ ?_⟩
          rw [← hr, le_div_iff₀' (norm_pos_iff.mpr hc), ← norm_mul]
          exact hM ⟨w, hw, rfl⟩
        rw [domainSupNorm_def, domainSupNorm_def, Real.sSup_of_not_bddAbove hnb,
          Real.sSup_of_not_bddAbove hbdd, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty] at hU; subst hU
    simp [domainSupNorm_def]

theorem domainSupNorm_mul_le {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' U)) (hg : BddAbove ((fun z : ℂ ↦ ‖g z‖) '' U)) :
    domainSupNorm U (fun z ↦ f z * g z) ≤ domainSupNorm U f * domainSupNorm U g :=
  domainSupNorm_le (mul_nonneg (domainSupNorm_nonneg U f) (domainSupNorm_nonneg U g)) fun z hz ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_le_domainSupNorm hf hz) (norm_le_domainSupNorm hg hz)
      (norm_nonneg _) (domainSupNorm_nonneg U f)

/-- The `α`-Hölder seminorm of `f : ℂ → ℂ` on a subset `U ⊆ ℂ`. -/
@[expose] def domainHolderSeminorm (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z ∈ U, ∃ w ∈ U, z ≠ w ∧ r = ‖f z - f w‖ / ‖z - w‖ ^ α}

/-- Definitional equation for `Complex.domainHolderSeminorm`. -/
theorem domainHolderSeminorm_def (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) :
    domainHolderSeminorm α U f =
      sSup {r : ℝ | ∃ z ∈ U, ∃ w ∈ U, z ≠ w ∧ r = ‖f z - f w‖ / ‖z - w‖ ^ α} := by rfl

theorem domainHolderSeminorm_nonneg (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) :
    0 ≤ domainHolderSeminorm α U f :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem domainHolderSeminorm_le {α : ℝ} {U : Set ℂ} {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z ∈ U, ∀ w ∈ U, ‖f z - f w‖ ≤ C * ‖z - w‖ ^ α) :
    domainHolderSeminorm α U f ≤ C :=
  Real.sSup_le (fun _ ⟨z, hz, w, hw, hne, hr⟩ ↦
    hr ▸ (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α)).mpr (hf z hz w hw)) hC

theorem norm_sub_le_domainHolderSeminorm {α : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U, ‖f z - f w‖ ≤ C * ‖z - w‖ ^ α)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    ‖f z - f w‖ ≤ domainHolderSeminorm α U f * ‖z - w‖ ^ α := by
  rcases eq_or_ne z w with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg (domainHolderSeminorm_nonneg α U f) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨C, _, hC⟩ := hbdd
  have hBdd : BddAbove {r : ℝ | ∃ z ∈ U, ∃ w ∈ U, z ≠ w ∧ r = ‖f z - f w‖ / ‖z - w‖ ^ α} :=
    ⟨C, fun _ ⟨z', hz', w', hw', hne', hr⟩ ↦ hr ▸
      (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne') α)).mpr (hC z' hz' w' hw')⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α)).mp
    (le_csSup hBdd ⟨z, hz, w, hw, hne, rfl⟩)

@[simp, grind =] theorem domainHolderSeminorm_zero (α : ℝ) (U : Set ℂ) :
    domainHolderSeminorm α U (0 : ℂ → ℂ) = 0 :=
  le_antisymm (domainHolderSeminorm_le le_rfl fun _ _ _ _ ↦ by simp)
    (domainHolderSeminorm_nonneg α U 0)

theorem domainHolderSeminorm_congr {α : ℝ} {U : Set ℂ} {f g : ℂ → ℂ} (h : EqOn f g U) :
    domainHolderSeminorm α U f = domainHolderSeminorm α U g := by
  rw [domainHolderSeminorm_def, domainHolderSeminorm_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, w, hw, hne, hr⟩ ↦ ⟨z, hz, w, hw, hne, by rw [← h hz, ← h hw, hr]⟩,
    fun ⟨z, hz, w, hw, hne, hr⟩ ↦ ⟨z, hz, w, hw, hne, by rw [h hz, h hw, hr]⟩⟩

theorem domainHolderSeminorm_add_le {α : ℝ} {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U, ‖f z - f w‖ ≤ C * ‖z - w‖ ^ α)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U, ‖g z - g w‖ ≤ C * ‖z - w‖ ^ α) :
    domainHolderSeminorm α U (fun z ↦ f z + g z) ≤
      domainHolderSeminorm α U f + domainHolderSeminorm α U g :=
  domainHolderSeminorm_le
    (add_nonneg (domainHolderSeminorm_nonneg α U f) (domainHolderSeminorm_nonneg α U g))
    fun z hz w hw ↦ by
      rw [show (f z + g z) - (f w + g w) = (f z - f w) + (g z - g w) by ring]
      exact (norm_add_le _ _).trans
        ((add_le_add (norm_sub_le_domainHolderSeminorm hf hz hw)
          (norm_sub_le_domainHolderSeminorm hg hz hw)).trans_eq (by ring))

theorem domainHolderSeminorm_smul_le {α : ℝ} {U : Set ℂ} (c : ℂ) {f : ℂ → ℂ}
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U, ‖f z - f w‖ ≤ C * ‖z - w‖ ^ α) :
    domainHolderSeminorm α U (fun z ↦ c * f z) ≤ ‖c‖ * domainHolderSeminorm α U f :=
  domainHolderSeminorm_le (mul_nonneg (norm_nonneg c) (domainHolderSeminorm_nonneg α U f))
    fun z hz w hw ↦ by
      rw [← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_domainHolderSeminorm hf hz hw) (norm_nonneg c)

/-- **Product inequality for `domainHolderSeminorm`**:
`[f g]_{U,α} ≤ ‖f‖_{∞,U} [g]_{U,α} + [f]_{U,α} ‖g‖_{∞,U}`. -/
theorem domainHolderSeminorm_mul_le {α : ℝ} {U : Set ℂ} {f g : ℂ → ℂ}
    (hf_bdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' U))
    (hg_bdd : BddAbove ((fun z : ℂ ↦ ‖g z‖) '' U))
    (hf_hol : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U, ‖f z - f w‖ ≤ C * ‖z - w‖ ^ α)
    (hg_hol : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U, ‖g z - g w‖ ≤ C * ‖z - w‖ ^ α) :
    domainHolderSeminorm α U (fun z ↦ f z * g z) ≤
      domainSupNorm U f * domainHolderSeminorm α U g +
        domainHolderSeminorm α U f * domainSupNorm U g :=
  domainHolderSeminorm_le
    (add_nonneg (mul_nonneg (domainSupNorm_nonneg U f) (domainHolderSeminorm_nonneg α U g))
      (mul_nonneg (domainHolderSeminorm_nonneg α U f) (domainSupNorm_nonneg U g)))
    fun z hz w hw ↦ by
      rw [show f z * g z - f w * g w = f z * (g z - g w) + (f z - f w) * g w by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖f z‖ * ‖g z - g w‖ ≤
          domainSupNorm U f * (domainHolderSeminorm α U g * ‖z - w‖ ^ α) :=
        mul_le_mul (norm_le_domainSupNorm hf_bdd hz)
          (norm_sub_le_domainHolderSeminorm hg_hol hz hw) (norm_nonneg _)
          (domainSupNorm_nonneg U f)
      have h2 : ‖f z - f w‖ * ‖g w‖ ≤
          (domainHolderSeminorm α U f * ‖z - w‖ ^ α) * domainSupNorm U g :=
        mul_le_mul (norm_sub_le_domainHolderSeminorm hf_hol hz hw)
          (norm_le_domainSupNorm hg_bdd hw) (norm_nonneg _)
          (mul_nonneg (domainHolderSeminorm_nonneg α U f) (Real.rpow_nonneg (norm_nonneg _) _))
      exact (add_le_add h1 h2).trans_eq (by ring)

/-- Predicate that `f : ℂ → ℂ` belongs to the domain Hölder space `C^{κ,α}(U)` (in Wirtinger
coordinates): `f` is `C^κ` on `U`, all iterated Wirtinger derivatives `iteratedWirtinger m n f`
with `m + n ≤ κ` are bounded on `U`, and those with `m + n = κ` satisfy a uniform `α`-Hölder bound
on `U`. -/
@[expose] def IsDomainCkHolder (κ : ℕ) (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ κ f U ∧
    (∀ m n : ℕ, m + n ≤ κ → BddAbove ((fun z : ℂ ↦ ‖iteratedWirtinger m n f z‖) '' U)) ∧
    (∀ m n : ℕ, m + n = κ → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤ C * ‖z - w‖ ^ α)

@[simp, grind =] theorem isDomainCkHolder_iff (κ : ℕ) (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) :
    IsDomainCkHolder κ α U f ↔
      ContDiffOn ℝ κ f U ∧
        (∀ m n : ℕ, m + n ≤ κ → BddAbove ((fun z : ℂ ↦ ‖iteratedWirtinger m n f z‖) '' U)) ∧
        (∀ m n : ℕ, m + n = κ → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U,
          ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤ C * ‖z - w‖ ^ α) := by rfl

/-- Total Wirtinger `C^{κ,α}(U)` norm on `U ⊆ ℂ`:
`∑_{s=0}^{κ} ∑_{m+n=s} ‖∂^m ∂̄^n f‖_{∞,U} + ∑_{m+n=κ} [∂^m ∂̄^n f]_{U,α}`. -/
@[expose] def domainCkHolderNorm (κ : ℕ) (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  (∑ s ∈ Finset.range (κ + 1),
      ∑ p ∈ Finset.antidiagonal s, domainSupNorm U (iteratedWirtinger p.1 p.2 f)) +
    ∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 f)

/-- Definitional equation for `Complex.domainCkHolderNorm`. -/
theorem domainCkHolderNorm_def (κ : ℕ) (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) :
    domainCkHolderNorm κ α U f =
      (∑ s ∈ Finset.range (κ + 1),
          ∑ p ∈ Finset.antidiagonal s, domainSupNorm U (iteratedWirtinger p.1 p.2 f)) +
        ∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 f) := by
  rfl

theorem domainCkHolderNorm_nonneg (κ : ℕ) (α : ℝ) (U : Set ℂ) (f : ℂ → ℂ) :
    0 ≤ domainCkHolderNorm κ α U f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ domainSupNorm_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ domainHolderSeminorm_nonneg _ _ _)

theorem domainSupNorm_iteratedWirtinger_le {κ m n : ℕ} (hmn : m + n ≤ κ) (α : ℝ) (U : Set ℂ)
    (f : ℂ → ℂ) :
    domainSupNorm U (iteratedWirtinger m n f) ≤ domainCkHolderNorm κ α U f := by
  rw [domainCkHolderNorm_def]
  have h1 : domainSupNorm U (iteratedWirtinger m n f) ≤
      ∑ p ∈ Finset.antidiagonal (m + n), domainSupNorm U (iteratedWirtinger p.1 p.2 f) :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ domainSupNorm U (iteratedWirtinger p.1 p.2 f))
      (fun _ _ ↦ domainSupNorm_nonneg _ _)
      (show (m, n) ∈ Finset.antidiagonal (m + n) from Finset.mem_antidiagonal.mpr rfl)
  have h2 : ∑ p ∈ Finset.antidiagonal (m + n), domainSupNorm U (iteratedWirtinger p.1 p.2 f) ≤
      ∑ s ∈ Finset.range (κ + 1),
        ∑ p ∈ Finset.antidiagonal s, domainSupNorm U (iteratedWirtinger p.1 p.2 f) :=
    Finset.single_le_sum
      (f := fun s ↦ ∑ p ∈ Finset.antidiagonal s, domainSupNorm U (iteratedWirtinger p.1 p.2 f))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ domainSupNorm_nonneg _ _)
      (show m + n ∈ Finset.range (κ + 1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
  exact (h1.trans h2).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ domainHolderSeminorm_nonneg _ _ _))

theorem domainHolderSeminorm_iteratedWirtinger_le {κ m n : ℕ} (hmn : m + n = κ) (α : ℝ)
    (U : Set ℂ) (f : ℂ → ℂ) :
    domainHolderSeminorm α U (iteratedWirtinger m n f) ≤ domainCkHolderNorm κ α U f := by
  rw [domainCkHolderNorm_def]
  refine le_trans ?_ (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ domainSupNorm_nonneg _ _))
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ ↦ domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 f))
    (fun _ _ ↦ domainHolderSeminorm_nonneg _ _ _)
    (show (m, n) ∈ Finset.antidiagonal κ from Finset.mem_antidiagonal.mpr hmn)

/-- Predicate that `f : ℂ → ℂ` belongs to the annular polar Hölder space `C^{κ,α}(𝒜)`:
`f` is `C^κ` on `𝒜`, all iterated polar derivatives `iteratedPolar m n f` (`m + n ≤ κ`) are
bounded on `𝒜`, and those with `m + n = κ` satisfy a uniform `α`-Hölder bound on `𝒜`. -/
@[expose] def IsAnnulusCkHolder (κ : ℕ) (α : ℝ) (𝒜 : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ κ f 𝒜 ∧
    (∀ m n : ℕ, m + n ≤ κ → BddAbove ((fun z : ℂ ↦ ‖iteratedPolar m n f z‖) '' 𝒜)) ∧
    (∀ m n : ℕ, m + n = κ → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ 𝒜, ∀ w ∈ 𝒜,
      ‖iteratedPolar m n f z - iteratedPolar m n f w‖ ≤ C * ‖z - w‖ ^ α)

@[simp, grind =] theorem isAnnulusCkHolder_iff (κ : ℕ) (α : ℝ) (𝒜 : Set ℂ) (f : ℂ → ℂ) :
    IsAnnulusCkHolder κ α 𝒜 f ↔
      ContDiffOn ℝ κ f 𝒜 ∧
        (∀ m n : ℕ, m + n ≤ κ → BddAbove ((fun z : ℂ ↦ ‖iteratedPolar m n f z‖) '' 𝒜)) ∧
        (∀ m n : ℕ, m + n = κ → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ 𝒜, ∀ w ∈ 𝒜,
          ‖iteratedPolar m n f z - iteratedPolar m n f w‖ ≤ C * ‖z - w‖ ^ α) := by rfl

/-- Total annular polar `C^{κ,α}(𝒜)` norm on `𝒜 ⊆ ℂ`:
`∑_{s=0}^{κ} ∑_{m+n=s} ‖D_ρ^m D_τ^n f‖_{∞,𝒜} + ∑_{m+n=κ} [D_ρ^m D_τ^n f]_{𝒜,α}`. -/
@[expose] def annulusCkHolderNorm (κ : ℕ) (α : ℝ) (𝒜 : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  (∑ s ∈ Finset.range (κ + 1),
      ∑ p ∈ Finset.antidiagonal s, domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f)) +
    ∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α 𝒜 (iteratedPolar p.1 p.2 f)

/-- Definitional equation for `Complex.annulusCkHolderNorm`. -/
theorem annulusCkHolderNorm_def (κ : ℕ) (α : ℝ) (𝒜 : Set ℂ) (f : ℂ → ℂ) :
    annulusCkHolderNorm κ α 𝒜 f =
      (∑ s ∈ Finset.range (κ + 1),
          ∑ p ∈ Finset.antidiagonal s, domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f)) +
        ∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α 𝒜 (iteratedPolar p.1 p.2 f) := by rfl

theorem annulusCkHolderNorm_nonneg (κ : ℕ) (α : ℝ) (𝒜 : Set ℂ) (f : ℂ → ℂ) :
    0 ≤ annulusCkHolderNorm κ α 𝒜 f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ domainSupNorm_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ domainHolderSeminorm_nonneg _ _ _)

theorem domainSupNorm_iteratedPolar_le {κ m n : ℕ} (hmn : m + n ≤ κ) (α : ℝ) (𝒜 : Set ℂ)
    (f : ℂ → ℂ) :
    domainSupNorm 𝒜 (iteratedPolar m n f) ≤ annulusCkHolderNorm κ α 𝒜 f := by
  rw [annulusCkHolderNorm_def]
  have h1 : domainSupNorm 𝒜 (iteratedPolar m n f) ≤
      ∑ p ∈ Finset.antidiagonal (m + n), domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f) :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f))
      (fun _ _ ↦ domainSupNorm_nonneg _ _)
      (show (m, n) ∈ Finset.antidiagonal (m + n) from Finset.mem_antidiagonal.mpr rfl)
  have h2 : ∑ p ∈ Finset.antidiagonal (m + n), domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f) ≤
      ∑ s ∈ Finset.range (κ + 1),
        ∑ p ∈ Finset.antidiagonal s, domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f) :=
    Finset.single_le_sum
      (f := fun s ↦ ∑ p ∈ Finset.antidiagonal s, domainSupNorm 𝒜 (iteratedPolar p.1 p.2 f))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ domainSupNorm_nonneg _ _)
      (show m + n ∈ Finset.range (κ + 1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
  exact (h1.trans h2).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ domainHolderSeminorm_nonneg _ _ _))

theorem domainHolderSeminorm_iteratedPolar_le {κ m n : ℕ} (hmn : m + n = κ) (α : ℝ)
    (𝒜 : Set ℂ) (f : ℂ → ℂ) :
    domainHolderSeminorm α 𝒜 (iteratedPolar m n f) ≤ annulusCkHolderNorm κ α 𝒜 f := by
  rw [annulusCkHolderNorm_def]
  refine le_trans ?_ (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ domainSupNorm_nonneg _ _))
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ ↦ domainHolderSeminorm α 𝒜 (iteratedPolar p.1 p.2 f))
    (fun _ _ ↦ domainHolderSeminorm_nonneg _ _ _)
    (show (m, n) ∈ Finset.antidiagonal κ from Finset.mem_antidiagonal.mpr hmn)

end Complex
