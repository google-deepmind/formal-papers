module

public import PaperLib.NumberTheory.ModularMaassL.SiegelJacobiHilbertBianchi.SiegelPhi
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Holomorphic Jacobi Forms and Fourier–Jacobi Restriction

Develops the reusable theory of holomorphic Jacobi forms `J_{k, m}(Γ)` under standard Lean axioms:

1. **Modular and Heisenberg slash actions (`jacobiSlash`, `heisenbergSlash`)**: Eichler–Zagier
   weight-`k`, index-`m` slash action of `SL(2, ℝ)` / `SL(2, ℤ)` and Heisenberg translation action
   of `ℝ × ℝ`, with the Heisenberg composition law (`heisenbergSlash_add`, exact cocycle factor
   `e^{4πi m μ₁ ν₂}` which equals `1` for integral shifts `μ₁, ν₁, μ₂, ν₂ ∈ ℤ`) and the semidirect
   Jacobi group intertwining identity (`jacobiSlash_heisenbergSlash_cocycle`,
   `jacobiSlash_heisenbergSlash_int`).
2. **Jacobi and Jacobi cusp forms (`JacobiForm`, `JacobiCuspForm`)**: biholomorphicity
   `IsJacobiHolomorphic`, cusp Fourier expansions `HasJacobiFourierExpansion` supported on
   `4 m n - h r² ≥ 0` (and `> 0` for cusp forms), `AddCommGroup` and `Module ℂ` structures via
   common cusp widths, index-zero cusp vanishing (`jacobiCuspForm_zero_eq_zero`), Liouville's
   reduction and `ℂ`-linear equivalence at index `m = 0` (`jacobiForm_zero_indep_z`,
   `jacobiFormZeroToModularForm`, `jacobiFormZeroEquivModularForm`), and the Ramanujan `Δ` witness
   `jacobiDeltaZero`.
3. **Klingen embedding (`klingenEmbed`)**: Klingen parabolic embedding `SL(2, R) →* Sp_4(R)`.

## Main declarations

- `JacobiModular.jacobiSlash`, `JacobiModular.jacobiSlashInt`, `JacobiModular.heisenbergSlash`,
  `JacobiModular.heisenbergSlash_add_cocycle`, `JacobiModular.heisenbergSlash_add`,
  `JacobiModular.jacobiSlash_heisenbergSlash_cocycle`,
  `JacobiModular.jacobiSlash_heisenbergSlash_int`
- `JacobiModular.IsJacobiHolomorphic`, `JacobiModular.HasJacobiFourierExpansion`,
  `JacobiModular.JacobiForm`, `JacobiModular.JacobiCuspForm`, `JacobiModular.jacobiConst`
- `JacobiModular.jacobiCuspForm_zero_eq_zero`, `JacobiModular.jacobiForm_zero_indep_z`,
  `JacobiModular.jacobiFormZeroToModularForm`, `JacobiModular.jacobiFormZeroEquivModularForm`,
  `JacobiModular.jacobiDeltaZero`, `JacobiModular.klingenEmbed`

## Formalization notes

None.

## References

* Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso, *Further study on MacMahon-type sums
  of divisors*, arXiv:2409.20400 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Matrix UpperHalfPlane
open scoped MatrixGroups Topology ModularForm

namespace JacobiModular

/-- Weight-`k`, index-`m` Eichler–Zagier modular slash for `γ : SL(2, ℝ)` on `ℍ × ℂ → ℂ`. -/
@[expose] noncomputable def jacobiSlash (k : ℤ) (m : ℕ) (γ : SL(2, ℝ))
    (φ : UpperHalfPlane × ℂ → ℂ) (p : UpperHalfPlane × ℂ) : ℂ :=
  let c : ℂ := (γ 1 0 : ℝ)
  let d : ℂ := (γ 1 1 : ℝ)
  let denom : ℂ := c * (p.1 : ℂ) + d
  denom ^ (-k) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c * p.2 ^ 2 / denom)) *
    φ (Matrix.SpecialLinearGroup.mapGL ℝ γ • p.1, p.2 / denom)

@[simp, grind =]
theorem jacobiSlash_apply (k : ℤ) (m : ℕ) (γ : SL(2, ℝ))
    (φ : UpperHalfPlane × ℂ → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    jacobiSlash k m γ φ (τ, z) =
      ((γ 1 0 : ℝ) * (τ : ℂ) + (γ 1 1 : ℝ)) ^ (-k) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (γ 1 0 : ℝ) * z ^ 2 /
          ((γ 1 0 : ℝ) * (τ : ℂ) + (γ 1 1 : ℝ)))) *
        φ (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ,
          z / ((γ 1 0 : ℝ) * (τ : ℂ) + (γ 1 1 : ℝ))) := rfl

/-- Weight-`k`, index-`m` modular slash for integral `γ : SL(2, ℤ)`. -/
noncomputable def jacobiSlashInt (k : ℤ) (m : ℕ) (γ : SL(2, ℤ))
    (φ : UpperHalfPlane × ℂ → ℂ) (p : UpperHalfPlane × ℂ) : ℂ :=
  jacobiSlash k m (γ.map (Int.castRingHom ℝ)) φ p

theorem jacobiSlashInt_def (k : ℤ) (m : ℕ) (γ : SL(2, ℤ))
    (φ : UpperHalfPlane × ℂ → ℂ) (p : UpperHalfPlane × ℂ) :
    jacobiSlashInt k m γ φ p = jacobiSlash k m (γ.map (Int.castRingHom ℝ)) φ p := by
  rw [jacobiSlashInt]

@[simp, grind =]
theorem jacobiSlashInt_apply (k : ℤ) (m : ℕ) (γ : SL(2, ℤ))
    (φ : UpperHalfPlane × ℂ → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    jacobiSlashInt k m γ φ (τ, z) =
      jacobiSlash k m (γ.map (Int.castRingHom ℝ)) φ (τ, z) := by
  rw [jacobiSlashInt]

/-- Heisenberg elliptic slash:
`(φ ∣_m [μ, ν])(τ, z) = e^{2πi m (μ² τ + 2 μ z)} φ(τ, z + μ τ + ν)`. -/
@[expose] noncomputable def heisenbergSlash (m : ℕ) (v : ℝ × ℝ)
    (φ : UpperHalfPlane × ℂ → ℂ) (p : UpperHalfPlane × ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
    ((v.1 : ℂ) ^ 2 * (p.1 : ℂ) + 2 * (v.1 : ℂ) * p.2)) *
    φ (p.1, p.2 + (v.1 : ℂ) * (p.1 : ℂ) + (v.2 : ℂ))

@[simp, grind =]
theorem heisenbergSlash_apply (m : ℕ) (μ ν : ℝ) (φ : UpperHalfPlane × ℂ → ℂ)
    (τ : UpperHalfPlane) (z : ℂ) :
    heisenbergSlash m (μ, ν) φ (τ, z) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((μ : ℂ) ^ 2 * (τ : ℂ) + 2 * (μ : ℂ) * z)) *
        φ (τ, z + (μ : ℂ) * (τ : ℂ) + (ν : ℂ)) := rfl

/-- General Heisenberg composition law:
`(φ ∣_m v₁) ∣_m v₂ = e^{4πi m v₁.1 v₂.2} • (φ ∣_m (v₁ + v₂))`.
Note `heisenbergSlash m v₂ (heisenbergSlash m v₁ φ)` first applies `v₁`, then `v₂`, i.e.,
`((φ ∣_m v₁) ∣_m v₂)`. -/
theorem heisenbergSlash_add_cocycle (m : ℕ) (v₁ v₂ : ℝ × ℝ) (φ : UpperHalfPlane × ℂ → ℂ) :
    heisenbergSlash m v₂ (heisenbergSlash m v₁ φ) =
      Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (v₁.1 : ℂ) * (v₂.2 : ℂ)) •
        heisenbergSlash m (v₁ + v₂) φ := by
  ext ⟨τ, z⟩
  simp only [heisenbergSlash, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    Complex.ofReal_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((v₂.1 : ℂ) ^ 2 * (τ : ℂ) + 2 * (v₂.1 : ℂ) * z)) *
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((v₁.1 : ℂ) ^ 2 * (τ : ℂ) + 2 * (v₁.1 : ℂ) * (z + (v₂.1 : ℂ) * (τ : ℂ) + (v₂.2 : ℂ)))) *
        φ (τ, z + (v₂.1 : ℂ) * (τ : ℂ) + (v₂.2 : ℂ) + (v₁.1 : ℂ) * (τ : ℂ) + (v₁.2 : ℂ))) =
      Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (v₁.1 : ℂ) * (v₂.2 : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
          (((v₁.1 : ℂ) + (v₂.1 : ℂ)) ^ 2 * (τ : ℂ) +
            2 * ((v₁.1 : ℂ) + (v₂.1 : ℂ)) * z)) *
          φ (τ, z + ((v₁.1 : ℂ) + (v₂.1 : ℂ)) * (τ : ℂ) + ((v₁.2 : ℂ) + (v₂.2 : ℂ)))) := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1
      ring
    · congr 2
      ring
  exact h1

/-- Integral Heisenberg composition law: for `(μ₁, ν₁), (μ₂, ν₂) : ℤ × ℤ`,
`(φ ∣_m v₁) ∣_m v₂ = φ ∣_m (v₁ + v₂)`. -/
theorem heisenbergSlash_add (m : ℕ) (μ₁ ν₁ μ₂ ν₂ : ℤ) (φ : UpperHalfPlane × ℂ → ℂ) :
    heisenbergSlash m (μ₂, ν₂) (heisenbergSlash m (μ₁, ν₁) φ) =
      heisenbergSlash m ((μ₁ + μ₂ : ℤ), (ν₁ + ν₂ : ℤ)) φ := by
  have hc := heisenbergSlash_add_cocycle m ((μ₁ : ℝ), (ν₁ : ℝ)) ((μ₂ : ℝ), (ν₂ : ℝ)) φ
  have h1 : Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (μ₁ : ℂ) * (ν₂ : ℂ)) = 1 := by
    rw [show 4 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (μ₁ : ℂ) * (ν₂ : ℂ) =
      ((2 * (m : ℤ) * μ₁ * ν₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  change heisenbergSlash m ((μ₂ : ℝ), (ν₂ : ℝ)) (heisenbergSlash m ((μ₁ : ℝ), (ν₁ : ℝ)) φ) =
    heisenbergSlash m (((μ₁ + μ₂ : ℤ) : ℝ), ((ν₁ + ν₂ : ℤ) : ℝ)) φ
  rw [hc]
  have h1' : Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) *
      (((μ₁ : ℝ), (ν₁ : ℝ)).1 : ℂ) * (((μ₂ : ℝ), (ν₂ : ℝ)).2 : ℂ)) = 1 := h1
  rw [h1', one_smul]
  simp only [Prod.mk_add_mk, Int.cast_add]

/-- Right action of `SL(2, ℝ)` on row vectors `ℝ × ℝ`: `(λ, μ) · γ = (a λ + c μ, b λ + d μ)`. -/
def jacobiVecAction (v : ℝ × ℝ) (γ : SL(2, ℝ)) : ℝ × ℝ :=
  (γ 0 0 * v.1 + γ 1 0 * v.2, γ 0 1 * v.1 + γ 1 1 * v.2)

theorem jacobiVecAction_def (v : ℝ × ℝ) (γ : SL(2, ℝ)) :
    jacobiVecAction v γ = (γ 0 0 * v.1 + γ 1 0 * v.2, γ 0 1 * v.1 + γ 1 1 * v.2) := by
  rw [jacobiVecAction]

@[simp, grind =]
theorem jacobiVecAction_apply (μ ν : ℝ) (γ : SL(2, ℝ)) :
    jacobiVecAction (μ, ν) γ = (γ 0 0 * μ + γ 1 0 * ν, γ 0 1 * μ + γ 1 1 * ν) := by
  rw [jacobiVecAction]

private lemma sl2_mobius_coe (γ : SL(2, ℝ)) (τ : UpperHalfPlane) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ • τ : UpperHalfPlane) : ℂ) =
      ((γ 0 0 : ℝ) * (τ : ℂ) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (τ : ℂ) + (γ 1 1 : ℝ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl

/-- Semidirect intertwining identity with exact real cocycle factor:
`(φ ∣_{k,m} γ) ∣_m (v · γ) = e^{2πi m (v₁ v₂ - (v·γ)₁ (v·γ)₂)} • ((φ ∣_m v) ∣_{k,m} γ)`.
In particular, when `γ ∈ SL(2, ℤ)` and `v ∈ ℤ × ℤ`, the phase factor equals `1`. -/
theorem jacobiSlash_heisenbergSlash_cocycle (k : ℤ) (m : ℕ) (γ : SL(2, ℝ)) (v : ℝ × ℝ)
    (φ : UpperHalfPlane × ℂ → ℂ) :
    heisenbergSlash m (jacobiVecAction v γ) (jacobiSlash k m γ φ) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((v.1 : ℂ) * (v.2 : ℂ) -
          ((jacobiVecAction v γ).1 : ℂ) * ((jacobiVecAction v γ).2 : ℂ))) •
      jacobiSlash k m γ (heisenbergSlash m v φ) := by
  ext ⟨τ, z⟩
  let a : ℂ := (γ 0 0 : ℝ); let b : ℂ := (γ 0 1 : ℝ)
  let c : ℂ := (γ 1 0 : ℝ); let d : ℂ := (γ 1 1 : ℝ)
  let denom : ℂ := c * (τ : ℂ) + d
  have hden0 : denom ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, denom, c, d] using this
  have hdet : a * d - b * c = 1 := by
    have h := γ.property; rw [Matrix.det_fin_two] at h
    have hC := congrArg (Complex.ofReal : ℝ → ℂ) h
    simpa [a, b, c, d] using hC
  have htau' : ((Matrix.SpecialLinearGroup.mapGL ℝ γ • τ : UpperHalfPlane) : ℂ) =
      (a * (τ : ℂ) + b) / denom := sl2_mobius_coe γ τ
  have harg : (z + ((jacobiVecAction v γ).1 : ℂ) * (τ : ℂ) + ((jacobiVecAction v γ).2 : ℂ)) /
      denom =
      z / denom + (v.1 : ℂ) * ((a * (τ : ℂ) + b) / denom) + (v.2 : ℂ) := by
    simp only [jacobiVecAction, Complex.ofReal_add, Complex.ofReal_mul]
    rw [show z + ((γ 0 0 : ℝ) * (v.1 : ℂ) + (γ 1 0 : ℝ) * (v.2 : ℂ)) * (τ : ℂ) +
        ((γ 0 1 : ℝ) * (v.1 : ℂ) + (γ 1 1 : ℝ) * (v.2 : ℂ)) =
      z + (a * (v.1 : ℂ) + c * (v.2 : ℂ)) * (τ : ℂ) + (b * (v.1 : ℂ) + d * (v.2 : ℂ)) from rfl]
    field_simp [hden0]
    ring
  rw [heisenbergSlash_apply, jacobiSlash_apply, Pi.smul_apply, smul_eq_mul, jacobiSlash_apply,
    heisenbergSlash_apply]
  change Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      (((jacobiVecAction v γ).1 : ℂ) ^ 2 * (τ : ℂ) + 2 * ((jacobiVecAction v γ).1 : ℂ) * z)) *
    (denom ^ (-k) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c *
      (z + ((jacobiVecAction v γ).1 : ℂ) * (τ : ℂ) + ((jacobiVecAction v γ).2 : ℂ)) ^ 2 /
        denom)) *
      φ (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ,
        (z + ((jacobiVecAction v γ).1 : ℂ) * (τ : ℂ) + ((jacobiVecAction v γ).2 : ℂ)) /
          denom)) =
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      ((v.1 : ℂ) * (v.2 : ℂ) -
        ((jacobiVecAction v γ).1 : ℂ) * ((jacobiVecAction v γ).2 : ℂ))) *
    (denom ^ (-k) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c * z ^ 2 / denom)) *
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((v.1 : ℂ) ^ 2 * ((Matrix.SpecialLinearGroup.mapGL ℝ γ • τ : UpperHalfPlane) : ℂ) +
          2 * (v.1 : ℂ) * (z / denom))) *
        φ (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ,
          z / denom + (v.1 : ℂ) * ((Matrix.SpecialLinearGroup.mapGL ℝ γ • τ : UpperHalfPlane) : ℂ) +
            (v.2 : ℂ))))
  rw [htau', harg]
  have hcomm :
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        (((jacobiVecAction v γ).1 : ℂ) ^ 2 * (τ : ℂ) + 2 * ((jacobiVecAction v γ).1 : ℂ) * z)) *
       Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c *
        (z + ((jacobiVecAction v γ).1 : ℂ) * (τ : ℂ) + ((jacobiVecAction v γ).2 : ℂ)) ^ 2 /
          denom)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((v.1 : ℂ) * (v.2 : ℂ) -
          ((jacobiVecAction v γ).1 : ℂ) * ((jacobiVecAction v γ).2 : ℂ))) *
       Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c * z ^ 2 / denom)) *
       Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((v.1 : ℂ) ^ 2 * ((a * (τ : ℂ) + b) / denom) + 2 * (v.1 : ℂ) * (z / denom))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [jacobiVecAction, Complex.ofReal_add, Complex.ofReal_mul]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * c *
          (z + ((γ 0 0 : ℝ) * (v.1 : ℂ) + (γ 1 0 : ℝ) * (v.2 : ℂ)) * (τ : ℂ) +
            ((γ 0 1 : ℝ) * (v.1 : ℂ) + (γ 1 1 : ℝ) * (v.2 : ℂ))) ^ 2 / denom) =
        -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * c *
          (z + (a * (v.1 : ℂ) + c * (v.2 : ℂ)) * (τ : ℂ) +
            (b * (v.1 : ℂ) + d * (v.2 : ℂ))) ^ 2 / denom) from rfl]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          (((γ 0 0 : ℝ) * (v.1 : ℂ) + (γ 1 0 : ℝ) * (v.2 : ℂ)) ^ 2 * (τ : ℂ) +
            2 * ((γ 0 0 : ℝ) * (v.1 : ℂ) + (γ 1 0 : ℝ) * (v.2 : ℂ)) * z)) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((a * (v.1 : ℂ) + c * (v.2 : ℂ)) ^ 2 * (τ : ℂ) +
            2 * (a * (v.1 : ℂ) + c * (v.2 : ℂ)) * z) from rfl]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((v.1 : ℂ) * (v.2 : ℂ) -
            ((γ 0 0 : ℝ) * (v.1 : ℂ) + (γ 1 0 : ℝ) * (v.2 : ℂ)) *
              ((γ 0 1 : ℝ) * (v.1 : ℂ) + (γ 1 1 : ℝ) * (v.2 : ℂ))) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((v.1 : ℂ) * (v.2 : ℂ) -
            (a * (v.1 : ℂ) + c * (v.2 : ℂ)) * (b * (v.1 : ℂ) + d * (v.2 : ℂ))) from rfl]
    set lam : ℂ := a * (v.1 : ℂ) + c * (v.2 : ℂ)
    set mu : ℂ := b * (v.1 : ℂ) + d * (v.2 : ℂ)
    set tau' : ℂ := a * (τ : ℂ) + b
    have h1 : lam * denom - c * (lam * (τ : ℂ) + mu) = (v.1 : ℂ) := by
      calc lam * denom - c * (lam * (τ : ℂ) + mu)
          = (v.1 : ℂ) * (a * d - b * c) := by simp only [lam, mu, denom]; ring
        _ = (v.1 : ℂ) := by rw [hdet, mul_one]
    have h2 : a * mu - b * lam = (v.2 : ℂ) := by
      calc a * mu - b * lam
          = (v.2 : ℂ) * (a * d - b * c) := by simp only [lam, mu]; ring
        _ = (v.2 : ℂ) := by rw [hdet, mul_one]
    have h_diff_split : lam * (τ : ℂ) + mu - (v.2 : ℂ) * denom = (v.1 : ℂ) * tau' := by
      simp only [lam, mu, tau', denom]; ring
    have h_quad : (lam ^ 2 * (τ : ℂ) + 2 * lam * z) * denom -
          c * (z + lam * (τ : ℂ) + mu) ^ 2 -
        (((v.1 : ℂ) * (v.2 : ℂ) - lam * mu) * denom - c * z ^ 2 +
          ((v.1 : ℂ) ^ 2 * tau' + 2 * (v.1 : ℂ) * z)) = 0 := by
      have h_Z : 2 * z * (lam * denom - c * (lam * (τ : ℂ) + mu) - (v.1 : ℂ)) = 0 := by
        rw [h1, sub_self, mul_zero]
      have h_d : (v.1 : ℂ) * ((v.2 : ℂ) * denom - (lam * (τ : ℂ) + mu)) =
          -(v.1 : ℂ) ^ 2 * tau' := by
        linear_combination -(v.1 : ℂ) * h_diff_split
      have h_rest : lam * (lam * (τ : ℂ) * denom + mu * denom) -
            c * (lam * (τ : ℂ) + mu) ^ 2 =
          (lam * (τ : ℂ) + mu) * (v.1 : ℂ) := by
        calc lam * (lam * (τ : ℂ) * denom + mu * denom) - c * (lam * (τ : ℂ) + mu) ^ 2
            = (lam * (τ : ℂ) + mu) * (lam * denom - c * (lam * (τ : ℂ) + mu)) := by ring
          _ = (lam * (τ : ℂ) + mu) * (v.1 : ℂ) := by rw [h1]
      linear_combination h_Z + h_rest + h_d
    have h_eq : (lam ^ 2 * (τ : ℂ) + 2 * lam * z) * denom - c * (z + lam * (τ : ℂ) + mu) ^ 2 =
        ((v.1 : ℂ) * (v.2 : ℂ) - lam * mu) * denom - c * z ^ 2 +
          ((v.1 : ℂ) ^ 2 * tau' + 2 * (v.1 : ℂ) * z) := sub_eq_zero.mp h_quad
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (lam ^ 2 * (τ : ℂ) + 2 * lam * z) +
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * c * (z + lam * (τ : ℂ) + mu) ^ 2 / denom) =
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
          ((lam ^ 2 * (τ : ℂ) + 2 * lam * z) * denom - c * (z + lam * (τ : ℂ) + mu) ^ 2) /
          denom by field_simp [hden0]; ring]
    rw [h_eq]
    change (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        (((v.1 : ℂ) * (v.2 : ℂ) - lam * mu) * denom - c * z ^ 2 +
          ((v.1 : ℂ) ^ 2 * tau' + 2 * (v.1 : ℂ) * z)) / denom =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((v.1 : ℂ) * (v.2 : ℂ) - lam * mu) +
        -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * c * z ^ 2 / denom) +
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((v.1 : ℂ) ^ 2 * (tau' / denom) + 2 * (v.1 : ℂ) * (z / denom))
    field_simp [hden0]
    ring
  set E₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
    (((jacobiVecAction v γ).1 : ℂ) ^ 2 * (τ : ℂ) + 2 * ((jacobiVecAction v γ).1 : ℂ) * z))
  set E₂ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c *
    (z + ((jacobiVecAction v γ).1 : ℂ) * (τ : ℂ) + ((jacobiVecAction v γ).2 : ℂ)) ^ 2 / denom))
  set E_c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
    ((v.1 : ℂ) * (v.2 : ℂ) - ((jacobiVecAction v γ).1 : ℂ) * ((jacobiVecAction v γ).2 : ℂ)))
  set E₃ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * c * z ^ 2 / denom))
  set E₄ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
    ((v.1 : ℂ) ^ 2 * ((a * (τ : ℂ) + b) / denom) + 2 * (v.1 : ℂ) * (z / denom)))
  set Φ := φ (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ,
    z / denom + (v.1 : ℂ) * ((a * (τ : ℂ) + b) / denom) + (v.2 : ℂ))
  have hcomm' : E₁ * E₂ = E_c * E₃ * E₄ := hcomm
  change E₁ * (denom ^ (-k) * E₂ * Φ) = E_c * (denom ^ (-k) * E₃ * (E₄ * Φ))
  calc E₁ * (denom ^ (-k) * E₂ * Φ)
      = denom ^ (-k) * (E₁ * E₂) * Φ := by ring
    _ = denom ^ (-k) * (E_c * E₃ * E₄) * Φ := by rw [hcomm']
    _ = E_c * (denom ^ (-k) * E₃ * (E₄ * Φ)) := by ring

/-- Exact semidirect intertwining identity for integral `γ ∈ SL(2, ℤ)` and integral lattice shifts
`(μ, ν) ∈ ℤ × ℤ`: `(φ ∣_{k,m} γ) ∣_m ((μ, ν) · γ) = (φ ∣_m (μ, ν)) ∣_{k,m} γ`. -/
theorem jacobiSlash_heisenbergSlash_int (k : ℤ) (m : ℕ) (γ : SL(2, ℤ)) (μ ν : ℤ)
    (φ : UpperHalfPlane × ℂ → ℂ) :
    heisenbergSlash m
      ((γ 0 0 * μ + γ 1 0 * ν : ℤ), (γ 0 1 * μ + γ 1 1 * ν : ℤ))
      (jacobiSlashInt k m γ φ) =
      jacobiSlashInt k m γ (heisenbergSlash m (μ, ν) φ) := by
  have hc := jacobiSlash_heisenbergSlash_cocycle k m (γ.map (Int.castRingHom ℝ)) (μ, ν) φ
  have hjv : jacobiVecAction ((μ : ℝ), (ν : ℝ)) (γ.map (Int.castRingHom ℝ)) =
      (((γ 0 0 * μ + γ 1 0 * ν : ℤ) : ℝ), ((γ 0 1 * μ + γ 1 1 * ν : ℤ) : ℝ)) := by
    ext <;> simp [jacobiVecAction]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      (((μ : ℝ) : ℂ) * ((ν : ℝ) : ℂ) -
        ((jacobiVecAction ((μ : ℝ), (ν : ℝ)) (γ.map (Int.castRingHom ℝ))).1 : ℂ) *
          ((jacobiVecAction ((μ : ℝ), (ν : ℝ)) (γ.map (Int.castRingHom ℝ))).2 : ℂ))) = 1 := by
    rw [hjv]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        (((μ : ℝ) : ℂ) * ((ν : ℝ) : ℂ) -
          (((γ 0 0 * μ + γ 1 0 * ν : ℤ) : ℝ) : ℂ) *
            (((γ 0 1 * μ + γ 1 1 * ν : ℤ) : ℝ) : ℂ)) =
        (((m : ℤ) * (μ * ν - (γ 0 0 * μ + γ 1 0 * ν) * (γ 0 1 * μ + γ 1 1 * ν)) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  change heisenbergSlash m
      (((γ 0 0 * μ + γ 1 0 * ν : ℤ) : ℝ), ((γ 0 1 * μ + γ 1 1 * ν : ℤ) : ℝ))
      (jacobiSlash k m (γ.map (Int.castRingHom ℝ)) φ) =
    jacobiSlash k m (γ.map (Int.castRingHom ℝ)) (heisenbergSlash m ((μ : ℝ), (ν : ℝ)) φ)
  rw [← hjv, hc]
  have h1' : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      ((((μ : ℝ), (ν : ℝ)).1 : ℂ) * (((μ : ℝ), (ν : ℝ)).2 : ℂ) -
        ((jacobiVecAction ((μ : ℝ), (ν : ℝ)) (γ.map (Int.castRingHom ℝ))).1 : ℂ) *
          ((jacobiVecAction ((μ : ℝ), (ν : ℝ)) (γ.map (Int.castRingHom ℝ))).2 : ℂ))) = 1 := h1
  rw [h1', one_smul]

/-- Holomorphicity of `φ : ℍ × ℂ → ℂ` in both variables on `{p : ℂ × ℂ | 0 < p.1.im}`. -/
def IsJacobiHolomorphic (φ : UpperHalfPlane × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ φ (UpperHalfPlane.ofComplex p.1, p.2))
    {p : ℂ × ℂ | 0 < p.1.im}

theorem isJacobiHolomorphic_def (φ : UpperHalfPlane × ℂ → ℂ) :
    IsJacobiHolomorphic φ ↔
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ φ (UpperHalfPlane.ofComplex p.1, p.2))
        {p : ℂ × ℂ | 0 < p.1.im} := Iff.rfl

theorem isJacobiHolomorphic_const (c : ℂ) :
    IsJacobiHolomorphic (fun _ : UpperHalfPlane × ℂ ↦ c) :=
  differentiableOn_const c

/-- Boundedness/Fourier expansion at every cusp `δ ∈ SL(2, ℤ)` for weight-`k`, index-`m` Jacobi
forms, requiring `4 m n - h r² ≥ 0` (and `> 0` for cusp forms). -/
def HasJacobiFourierExpansion (k : ℤ) (m : ℕ) (φ : UpperHalfPlane × ℂ → ℂ)
    (isCusp : Bool) : Prop :=
  ∀ δ : SL(2, ℤ), ∃ (h : ℕ) (_ : 0 < h) (c : ℕ × ℤ → ℂ),
    (∀ nr : ℕ × ℤ, c nr ≠ 0 →
      if isCusp then (0 : ℤ) < 4 * (m : ℤ) * (nr.1 : ℤ) - (h : ℤ) * nr.2 ^ 2
      else (0 : ℤ) ≤ 4 * (m : ℤ) * (nr.1 : ℤ) - (h : ℤ) * nr.2 ^ 2) ∧
    ∀ p : UpperHalfPlane × ℂ,
      HasSum (fun nr : ℕ × ℤ ↦
        c nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / (h : ℂ)) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)))
        (jacobiSlashInt k m δ φ p)

theorem hasJacobiFourierExpansion_def (k : ℤ) (m : ℕ) (φ : UpperHalfPlane × ℂ → ℂ)
    (isCusp : Bool) :
    HasJacobiFourierExpansion k m φ isCusp ↔
      ∀ δ : SL(2, ℤ), ∃ (h : ℕ) (_ : 0 < h) (c : ℕ × ℤ → ℂ),
        (∀ nr : ℕ × ℤ, c nr ≠ 0 →
          if isCusp then (0 : ℤ) < 4 * (m : ℤ) * (nr.1 : ℤ) - (h : ℤ) * nr.2 ^ 2
          else (0 : ℤ) ≤ 4 * (m : ℤ) * (nr.1 : ℤ) - (h : ℤ) * nr.2 ^ 2) ∧
        ∀ p : UpperHalfPlane × ℂ,
          HasSum (fun nr : ℕ × ℤ ↦
            c nr * Complex.exp (2 * Real.pi * Complex.I *
              (((nr.1 : ℂ) / (h : ℂ)) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)))
            (jacobiSlashInt k m δ φ p) := Iff.rfl

/-- Holomorphic Jacobi form `φ ∈ J_{k, m}(Γ)` for a subgroup `Γ ≤ SL(2, ℤ)`. -/
structure JacobiForm (k : ℤ) (m : ℕ) (Γ : Subgroup SL(2, ℤ)) where
  /-- Underlying complex-valued function on `ℍ × ℂ`. -/
  toFun : UpperHalfPlane × ℂ → ℂ
  /-- Joint holomorphicity in `(τ, z)`. -/
  holo' : IsJacobiHolomorphic toFun
  /-- Modular slash invariance under `Γ`. -/
  modular_slash_eq' : ∀ γ ∈ Γ, jacobiSlashInt k m γ toFun = toFun
  /-- Heisenberg elliptic translation invariance under `ℤ × ℤ`. -/
  heisenberg_slash_eq' : ∀ μ ν : ℤ, heisenbergSlash m (μ, ν) toFun = toFun
  /-- Cusp Fourier expansion supported on `4 m n - h r² ≥ 0`. -/
  fourier' : HasJacobiFourierExpansion k m toFun false

/-- Holomorphic Jacobi cusp form `φ ∈ J_{k, m}^{\mathrm{cusp}}(Γ)`. -/
structure JacobiCuspForm (k : ℤ) (m : ℕ) (Γ : Subgroup SL(2, ℤ))
    extends JacobiForm k m Γ where
  /-- Cuspidal Fourier expansion supported strictly on `4 m n - h r² > 0`. -/
  cusp_fourier' : HasJacobiFourierExpansion k m toFun true

/-- Coercion from `JacobiForm k m Γ` to functions `ℍ × ℂ → ℂ`. -/
instance {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)} :
    FunLike (JacobiForm k m Γ) (UpperHalfPlane × ℂ) ℂ where
  coe φ := φ.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `JacobiForm`. -/
@[ext]
theorem JacobiForm.ext {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)} {φ₁ φ₂ : JacobiForm k m Γ}
    (h : ∀ p, φ₁ p = φ₂ p) : φ₁ = φ₂ := DFunLike.ext φ₁ φ₂ h

/-- Coercion from `JacobiCuspForm k m Γ` to functions `ℍ × ℂ → ℂ`. -/
instance {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)} :
    FunLike (JacobiCuspForm k m Γ) (UpperHalfPlane × ℂ) ℂ where
  coe φ := φ.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Pointwise extensionality for `JacobiCuspForm`. -/
@[ext]
theorem JacobiCuspForm.ext {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)}
    {φ₁ φ₂ : JacobiCuspForm k m Γ} (h : ∀ p, φ₁ p = φ₂ p) : φ₁ = φ₂ := DFunLike.ext φ₁ φ₂ h

/-- Integral Jacobi slash of the zero function vanishes. -/
theorem jacobiSlashInt_zero (k : ℤ) (m : ℕ) (γ : SL(2, ℤ)) :
    jacobiSlashInt k m γ 0 = 0 := by
  ext ⟨τ, z⟩; simp [jacobiSlashInt, jacobiSlash]

/-- Additivity of the integral Jacobi slash operator. -/
theorem jacobiSlashInt_add (k : ℤ) (m : ℕ) (γ : SL(2, ℤ))
    (φ₁ φ₂ : UpperHalfPlane × ℂ → ℂ) :
    jacobiSlashInt k m γ (φ₁ + φ₂) = jacobiSlashInt k m γ φ₁ + jacobiSlashInt k m γ φ₂ := by
  ext ⟨τ, z⟩; simp [jacobiSlashInt, jacobiSlash, mul_add]

/-- Complex linearity of the integral Jacobi slash operator. -/
theorem jacobiSlashInt_smul (k : ℤ) (m : ℕ) (γ : SL(2, ℤ)) (a : ℂ)
    (φ : UpperHalfPlane × ℂ → ℂ) :
    jacobiSlashInt k m γ (a • φ) = a • jacobiSlashInt k m γ φ := by
  ext ⟨τ, z⟩; simp only [jacobiSlashInt, jacobiSlash, Pi.smul_apply, smul_eq_mul]; ring

/-- Heisenberg slash of the zero function vanishes. -/
theorem heisenbergSlash_zero (m : ℕ) (v : ℝ × ℝ) : heisenbergSlash m v 0 = 0 := by
  ext ⟨τ, z⟩; simp [heisenbergSlash]

/-- Additivity of the Heisenberg slash operator. -/
theorem heisenbergSlash_add_fn (m : ℕ) (v : ℝ × ℝ) (φ₁ φ₂ : UpperHalfPlane × ℂ → ℂ) :
    heisenbergSlash m v (φ₁ + φ₂) = heisenbergSlash m v φ₁ + heisenbergSlash m v φ₂ := by
  ext ⟨τ, z⟩; simp [heisenbergSlash, mul_add]

/-- Complex linearity of the Heisenberg slash operator. -/
theorem heisenbergSlash_smul_fn (m : ℕ) (v : ℝ × ℝ) (a : ℂ)
    (φ : UpperHalfPlane × ℂ → ℂ) :
    heisenbergSlash m v (a • φ) = a • heisenbergSlash m v φ := by
  ext ⟨τ, z⟩; simp only [heisenbergSlash, Pi.smul_apply, smul_eq_mul]; ring

/-- The zero function is Jacobi-holomorphic. -/
theorem isJacobiHolomorphic_zero : IsJacobiHolomorphic 0 :=
  differentiableOn_const 0

/-- Sum of two Jacobi-holomorphic functions is Jacobi-holomorphic. -/
theorem IsJacobiHolomorphic.add {φ₁ φ₂ : UpperHalfPlane × ℂ → ℂ}
    (h₁ : IsJacobiHolomorphic φ₁) (h₂ : IsJacobiHolomorphic φ₂) :
    IsJacobiHolomorphic (φ₁ + φ₂) :=
  DifferentiableOn.add h₁ h₂

/-- Complex scalar multiple of a Jacobi-holomorphic function is Jacobi-holomorphic. -/
theorem IsJacobiHolomorphic.smul (a : ℂ) {φ : UpperHalfPlane × ℂ → ℂ}
    (h : IsJacobiHolomorphic φ) : IsJacobiHolomorphic (a • φ) :=
  DifferentiableOn.const_smul h a

/-- The zero function admits a Jacobi Fourier expansion at every cusp. -/
theorem hasJacobiFourierExpansion_zero (k : ℤ) (m : ℕ) (isCusp : Bool) :
    HasJacobiFourierExpansion k m 0 isCusp := fun δ ↦
  ⟨1, one_pos, 0, fun _ h ↦ (h rfl).elim, fun p ↦ by
    rw [jacobiSlashInt_zero, Pi.zero_apply]; exact hasSum_zero.congr_fun fun _ ↦ by simp⟩

/-- Scalar multiples preserve `HasJacobiFourierExpansion`. -/
theorem HasJacobiFourierExpansion.smul {k : ℤ} {m : ℕ} {φ : UpperHalfPlane × ℂ → ℂ}
    {isCusp : Bool} (a : ℂ) (hφ : HasJacobiFourierExpansion k m φ isCusp) :
    HasJacobiFourierExpansion k m (a • φ) isCusp := fun δ ↦ by
  obtain ⟨h, hh, c, hsupp, hsum⟩ := hφ δ
  refine ⟨h, hh, a • c, fun nr hne ↦ hsupp nr fun hc0 ↦ hne (by simp [hc0]), fun p ↦ ?_⟩
  rw [jacobiSlashInt_smul, Pi.smul_apply]
  exact ((hsum p).const_smul a).congr_fun fun nr ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Pointwise sum preserves `HasJacobiFourierExpansion` over the common cusp width `h₁ * h₂`. -/
theorem HasJacobiFourierExpansion.add {k : ℤ} {m : ℕ}
    {φ₁ φ₂ : UpperHalfPlane × ℂ → ℂ} {isCusp : Bool}
    (hφ₁ : HasJacobiFourierExpansion k m φ₁ isCusp)
    (hφ₂ : HasJacobiFourierExpansion k m φ₂ isCusp) :
    HasJacobiFourierExpansion k m (φ₁ + φ₂) isCusp := fun δ ↦ by
  obtain ⟨h₁, hh₁, c₁, hs₁, hsum₁⟩ := hφ₁ δ
  obtain ⟨h₂, hh₂, c₂, hs₂, hsum₂⟩ := hφ₂ δ
  let c₁' : ℕ × ℤ → ℂ := fun nr ↦ if nr.1 % h₂ = 0 then c₁ (nr.1 / h₂, nr.2) else 0
  let c₂' : ℕ × ℤ → ℂ := fun nr ↦ if nr.1 % h₁ = 0 then c₂ (nr.1 / h₁, nr.2) else 0
  have hs₁' : ∀ nr : ℕ × ℤ, c₁' nr ≠ 0 →
      if isCusp then (0 : ℤ) < 4 * (m : ℤ) * (nr.1 : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) * nr.2 ^ 2
      else (0 : ℤ) ≤ 4 * (m : ℤ) * (nr.1 : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) * nr.2 ^ 2 := by
    intro nr hne
    dsimp only [c₁'] at hne
    split_ifs at hne with hmod
    · have hmul : nr.1 = h₂ * (nr.1 / h₂) :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      have hdisc : 4 * (m : ℤ) * (nr.1 : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) * nr.2 ^ 2 =
          (h₂ : ℤ) * (4 * (m : ℤ) * ((nr.1 / h₂ : ℕ) : ℤ) - (h₁ : ℤ) * nr.2 ^ 2) := by
        conv_lhs => rw [hmul]
        push_cast; ring
      have hh₂Z : (0 : ℤ) < (h₂ : ℤ) := Int.natCast_pos.mpr hh₂
      have hbase := hs₁ (nr.1 / h₂, nr.2) hne
      cases isCusp <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbase ⊢ <;> rw [hdisc]
      · exact mul_nonneg hh₂Z.le hbase
      · exact mul_pos hh₂Z hbase
    · exact absurd rfl hne
  have hs₂' : ∀ nr : ℕ × ℤ, c₂' nr ≠ 0 →
      if isCusp then (0 : ℤ) < 4 * (m : ℤ) * (nr.1 : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) * nr.2 ^ 2
      else (0 : ℤ) ≤ 4 * (m : ℤ) * (nr.1 : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) * nr.2 ^ 2 := by
    intro nr hne
    dsimp only [c₂'] at hne
    split_ifs at hne with hmod
    · have hmul : nr.1 = h₁ * (nr.1 / h₁) :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      have hdisc : 4 * (m : ℤ) * (nr.1 : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) * nr.2 ^ 2 =
          (h₁ : ℤ) * (4 * (m : ℤ) * ((nr.1 / h₁ : ℕ) : ℤ) - (h₂ : ℤ) * nr.2 ^ 2) := by
        conv_lhs => rw [hmul]
        push_cast; ring
      have hh₁Z : (0 : ℤ) < (h₁ : ℤ) := Int.natCast_pos.mpr hh₁
      have hbase := hs₂ (nr.1 / h₁, nr.2) hne
      cases isCusp <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbase ⊢ <;> rw [hdisc]
      · exact mul_nonneg hh₁Z.le hbase
      · exact mul_pos hh₁Z hbase
    · exact absurd rfl hne
  refine ⟨h₁ * h₂, Nat.mul_pos hh₁ hh₂, c₁' + c₂', fun nr hne ↦ ?_, fun p ↦ ?_⟩
  · by_cases h1 : c₁' nr = 0
    · exact hs₂' nr fun h2 ↦ hne (by simp [h1, h2])
    · exact hs₁' nr h1
  · have hsum₁' : HasSum (fun nr : ℕ × ℤ ↦
        c₁' nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / ((h₁ * h₂ : ℕ) : ℂ)) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)))
        (jacobiSlashInt k m δ φ₁ p) := by
      let emb₁ : ℕ × ℤ → ℕ × ℤ := fun nr ↦ (h₂ * nr.1, nr.2)
      have hinj₁ : Function.Injective emb₁ := fun ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ h ↦ by
        simp only [emb₁, Prod.mk.injEq] at h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hh₂ h.1) h.2
      have hout₁ : ∀ nr ∉ Set.range emb₁,
          c₁' nr * Complex.exp (2 * Real.pi * Complex.I *
            (((nr.1 : ℂ) / ((h₁ * h₂ : ℕ) : ℂ)) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)) = 0 := by
        intro nr hnot
        have hc0 : c₁' nr = 0 := by
          dsimp only [c₁']
          split_ifs with hmod
          · exact absurd ⟨(nr.1 / h₂, nr.2),
              Prod.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)) rfl⟩ hnot
          · rfl
        simp [hc0]
      refine (Function.Injective.hasSum_iff hinj₁ hout₁).mp ((hsum₁ p).congr_fun fun nr ↦ ?_)
      have hc_eq : c₁' (emb₁ nr) = c₁ nr := by
        simp [c₁', emb₁, Nat.mul_mod_right, Nat.mul_div_right _ hh₂]
      have hdiv_eq : (((emb₁ nr).1 : ℂ) / ((h₁ * h₂ : ℕ) : ℂ)) = (nr.1 : ℂ) / (h₁ : ℂ) := by
        have hh₁C : (h₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh₁.ne'
        have hh₂C : (h₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh₂.ne'
        simp only [emb₁, Nat.cast_mul]
        field_simp [hh₁C, hh₂C]
      simp only [Function.comp_apply, hc_eq, hdiv_eq, emb₁]
    have hsum₂' : HasSum (fun nr : ℕ × ℤ ↦
        c₂' nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / ((h₁ * h₂ : ℕ) : ℂ)) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)))
        (jacobiSlashInt k m δ φ₂ p) := by
      let emb₂ : ℕ × ℤ → ℕ × ℤ := fun nr ↦ (h₁ * nr.1, nr.2)
      have hinj₂ : Function.Injective emb₂ := fun ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ h ↦ by
        simp only [emb₂, Prod.mk.injEq] at h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hh₁ h.1) h.2
      have hout₂ : ∀ nr ∉ Set.range emb₂,
          c₂' nr * Complex.exp (2 * Real.pi * Complex.I *
            (((nr.1 : ℂ) / ((h₁ * h₂ : ℕ) : ℂ)) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)) = 0 := by
        intro nr hnot
        have hc0 : c₂' nr = 0 := by
          dsimp only [c₂']
          split_ifs with hmod
          · exact absurd ⟨(nr.1 / h₁, nr.2),
              Prod.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)) rfl⟩ hnot
          · rfl
        simp [hc0]
      refine (Function.Injective.hasSum_iff hinj₂ hout₂).mp ((hsum₂ p).congr_fun fun nr ↦ ?_)
      have hc_eq : c₂' (emb₂ nr) = c₂ nr := by
        simp [c₂', emb₂, Nat.mul_mod_right, Nat.mul_div_right _ hh₁]
      have hdiv_eq : (((emb₂ nr).1 : ℂ) / ((h₁ * h₂ : ℕ) : ℂ)) = (nr.1 : ℂ) / (h₂ : ℂ) := by
        have hh₁C : (h₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh₁.ne'
        have hh₂C : (h₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh₂.ne'
        simp only [emb₂, Nat.cast_mul]
        field_simp [hh₁C, hh₂C]
      simp only [Function.comp_apply, hc_eq, hdiv_eq, emb₂]
    rw [jacobiSlashInt_add, Pi.add_apply]
    exact (hsum₁'.add hsum₂').congr_fun fun nr ↦ by simp [add_mul]

section AlgebraicInstances

variable {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- Zero Jacobi form. -/
noncomputable instance : Zero (JacobiForm k m Γ) where
  zero :=
    { toFun := 0
      holo' := isJacobiHolomorphic_zero
      modular_slash_eq' := fun γ _ ↦ jacobiSlashInt_zero k m γ
      heisenberg_slash_eq' := fun μ ν ↦ heisenbergSlash_zero m (μ, ν)
      fourier' := hasJacobiFourierExpansion_zero k m false }

/-- Pointwise addition of Jacobi forms. -/
noncomputable instance : Add (JacobiForm k m Γ) where
  add φ₁ φ₂ :=
    { toFun := φ₁.toFun + φ₂.toFun
      holo' := φ₁.holo'.add φ₂.holo'
      modular_slash_eq' := fun γ hγ ↦ by
        rw [jacobiSlashInt_add, φ₁.modular_slash_eq' γ hγ, φ₂.modular_slash_eq' γ hγ]
      heisenberg_slash_eq' := fun μ ν ↦ by
        rw [heisenbergSlash_add_fn, φ₁.heisenberg_slash_eq' μ ν, φ₂.heisenberg_slash_eq' μ ν]
      fourier' := φ₁.fourier'.add φ₂.fourier' }

/-- Complex scalar multiplication on Jacobi forms. -/
noncomputable instance : SMul ℂ (JacobiForm k m Γ) where
  smul a φ :=
    { toFun := a • φ.toFun
      holo' := φ.holo'.smul a
      modular_slash_eq' := fun γ hγ ↦ by
        rw [jacobiSlashInt_smul, φ.modular_slash_eq' γ hγ]
      heisenberg_slash_eq' := fun μ ν ↦ by
        rw [heisenbergSlash_smul_fn, φ.heisenberg_slash_eq' μ ν]
      fourier' := φ.fourier'.smul a }

/-- Negation on Jacobi forms. -/
noncomputable instance : Neg (JacobiForm k m Γ) where neg φ := (-1 : ℂ) • φ

/-- Subtraction on Jacobi forms. -/
noncomputable instance : Sub (JacobiForm k m Γ) where sub φ₁ φ₂ := φ₁ + -φ₂

/-- Natural-number scalar multiplication on Jacobi forms. -/
noncomputable instance : SMul ℕ (JacobiForm k m Γ) where smul n φ := (n : ℂ) • φ

/-- Integer scalar multiplication on Jacobi forms. -/
noncomputable instance : SMul ℤ (JacobiForm k m Γ) where smul n φ := (n : ℂ) • φ

@[simp] theorem JacobiForm.coe_zero :
    ((0 : JacobiForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = 0 := rfl

@[simp] theorem JacobiForm.coe_add (φ₁ φ₂ : JacobiForm k m Γ) :
    ((φ₁ + φ₂ : JacobiForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = φ₁ + φ₂ := rfl

@[simp] theorem JacobiForm.coe_smul (a : ℂ) (φ : JacobiForm k m Γ) :
    ((a • φ : JacobiForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = a • ⇑φ := rfl

@[simp] theorem JacobiForm.coe_neg (φ : JacobiForm k m Γ) :
    ((-φ : JacobiForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = -⇑φ := by
  ext p; change (-1 : ℂ) • φ p = -φ p; simp

@[simp] theorem JacobiForm.coe_sub (φ₁ φ₂ : JacobiForm k m Γ) :
    ((φ₁ - φ₂ : JacobiForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = ⇑φ₁ - ⇑φ₂ := by
  ext p; change φ₁ p + (-1 : ℂ) • φ₂ p = φ₁ p - φ₂ p; simp [sub_eq_add_neg]

/-- Additive group structure on `JacobiForm k m Γ`. -/
noncomputable instance : AddCommGroup (JacobiForm k m Γ) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    JacobiForm.coe_zero JacobiForm.coe_add JacobiForm.coe_neg JacobiForm.coe_sub
    (fun φ n ↦ by ext p; change (n : ℂ) • φ p = n • φ p; rw [← Nat.cast_smul_eq_nsmul ℂ n])
    (fun φ n ↦ by ext p; change (n : ℂ) • φ p = n • φ p; rw [← Int.cast_smul_eq_zsmul ℂ n])

/-- Complex vector space structure on `JacobiForm k m Γ`. -/
noncomputable instance : Module ℂ (JacobiForm k m Γ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := by ext; rfl, map_add' := fun _ _ ↦ by ext; rfl }
    JacobiForm.coe_smul

/-- Zero Jacobi cusp form. -/
noncomputable instance : Zero (JacobiCuspForm k m Γ) where
  zero :=
    { toJacobiForm := 0
      cusp_fourier' := hasJacobiFourierExpansion_zero k m true }

/-- Pointwise addition of Jacobi cusp forms. -/
noncomputable instance : Add (JacobiCuspForm k m Γ) where
  add φ₁ φ₂ :=
    { toJacobiForm := φ₁.toJacobiForm + φ₂.toJacobiForm
      cusp_fourier' := φ₁.cusp_fourier'.add φ₂.cusp_fourier' }

/-- Complex scalar multiplication on Jacobi cusp forms. -/
noncomputable instance : SMul ℂ (JacobiCuspForm k m Γ) where
  smul a φ :=
    { toJacobiForm := a • φ.toJacobiForm
      cusp_fourier' := φ.cusp_fourier'.smul a }

/-- Negation on Jacobi cusp forms. -/
noncomputable instance : Neg (JacobiCuspForm k m Γ) where neg φ := (-1 : ℂ) • φ

/-- Subtraction on Jacobi cusp forms. -/
noncomputable instance : Sub (JacobiCuspForm k m Γ) where sub φ₁ φ₂ := φ₁ + -φ₂

/-- Natural-number scalar multiplication on Jacobi cusp forms. -/
noncomputable instance : SMul ℕ (JacobiCuspForm k m Γ) where smul n φ := (n : ℂ) • φ

/-- Integer scalar multiplication on Jacobi cusp forms. -/
noncomputable instance : SMul ℤ (JacobiCuspForm k m Γ) where smul n φ := (n : ℂ) • φ

@[simp] theorem JacobiCuspForm.coe_zero :
    ((0 : JacobiCuspForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = 0 := rfl

@[simp] theorem JacobiCuspForm.coe_add (φ₁ φ₂ : JacobiCuspForm k m Γ) :
    ((φ₁ + φ₂ : JacobiCuspForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = φ₁ + φ₂ := rfl

@[simp] theorem JacobiCuspForm.coe_smul (a : ℂ) (φ : JacobiCuspForm k m Γ) :
    ((a • φ : JacobiCuspForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = a • ⇑φ := rfl

@[simp] theorem JacobiCuspForm.coe_neg (φ : JacobiCuspForm k m Γ) :
    ((-φ : JacobiCuspForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = -⇑φ := by
  ext p; change (-1 : ℂ) • φ p = -φ p; simp

@[simp] theorem JacobiCuspForm.coe_sub (φ₁ φ₂ : JacobiCuspForm k m Γ) :
    ((φ₁ - φ₂ : JacobiCuspForm k m Γ) : UpperHalfPlane × ℂ → ℂ) = ⇑φ₁ - ⇑φ₂ := by
  ext p; change φ₁ p + (-1 : ℂ) • φ₂ p = φ₁ p - φ₂ p; simp [sub_eq_add_neg]

/-- Additive group structure on `JacobiCuspForm k m Γ`. -/
noncomputable instance : AddCommGroup (JacobiCuspForm k m Γ) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    JacobiCuspForm.coe_zero JacobiCuspForm.coe_add JacobiCuspForm.coe_neg JacobiCuspForm.coe_sub
    (fun φ n ↦ by ext p; change (n : ℂ) • φ p = n • φ p; rw [← Nat.cast_smul_eq_nsmul ℂ n])
    (fun φ n ↦ by ext p; change (n : ℂ) • φ p = n • φ p; rw [← Int.cast_smul_eq_zsmul ℂ n])

/-- Complex vector space structure on `JacobiCuspForm k m Γ`. -/
noncomputable instance : Module ℂ (JacobiCuspForm k m Γ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := by ext; rfl, map_add' := fun _ _ ↦ by ext; rfl }
    JacobiCuspForm.coe_smul

end AlgebraicInstances

/-- Constant weight-`0`, index-`0` Jacobi form `(τ, z) ↦ c` for any subgroup `Γ ≤ SL(2, ℤ)`. -/
noncomputable def jacobiConst (c : ℂ) (Γ : Subgroup SL(2, ℤ)) : JacobiForm 0 0 Γ where
  toFun _ := c
  holo' := differentiableOn_const c
  modular_slash_eq' γ _ := by
    ext ⟨τ, z⟩
    simp [jacobiSlashInt, jacobiSlash]
  heisenberg_slash_eq' μ ν := by
    ext ⟨τ, z⟩
    simp [heisenbergSlash]
  fourier' δ := by
    refine ⟨1, one_pos, fun nr ↦ if nr = (0, 0) then c else 0, fun nr hne ↦ ?_, fun ⟨τ, z⟩ ↦ ?_⟩
    · dsimp only at hne
      split_ifs at hne with h0
      · subst h0; simp
      · exact absurd rfl hne
    · have hsl : jacobiSlashInt 0 0 δ (fun _ ↦ c) (τ, z) = c := by
        simp [jacobiSlashInt, jacobiSlash]
      rw [hsl]
      refine (hasSum_ite_eq (0, 0) c).congr_fun fun nr ↦ ?_
      split_ifs with h0
      · subst h0; simp
      · simp [h0]

@[simp, grind =]
theorem jacobiConst_apply (c : ℂ) (Γ : Subgroup SL(2, ℤ)) (p : UpperHalfPlane × ℂ) :
    jacobiConst c Γ p = c := by
  rw [jacobiConst]; rfl

/-- At index `m = 0`, every Jacobi cusp form `φ ∈ J_{k, 0}^{\mathrm{cusp}}(Γ)` vanishes identically
because `4 · 0 · n - h r² = -h r² ≤ 0` admits no strictly positive solutions for `h ≥ 1`. -/
theorem jacobiCuspForm_zero_eq_zero {k : ℤ} {Γ : Subgroup SL(2, ℤ)} (φ : JacobiCuspForm k 0 Γ) :
    φ = 0 := by
  ext ⟨τ, z⟩
  obtain ⟨h, hh, c, hsupp, hsum⟩ := φ.cusp_fourier' 1
  have hc_zero : ∀ nr : ℕ × ℤ, c nr = 0 := fun nr ↦ by
    by_contra hne
    have hpos := hsupp nr hne
    simp only [↓reduceIte, Nat.cast_zero, mul_zero] at hpos
    have hhZ : (0 : ℤ) < (h : ℤ) := Int.natCast_pos.mpr hh
    have hsq : (0 : ℤ) ≤ nr.2 ^ 2 := sq_nonneg nr.2
    nlinarith
  have hsum0 : HasSum (fun _ : ℕ × ℤ ↦ (0 : ℂ)) (jacobiSlashInt k 0 1 φ.toFun (τ, z)) :=
    (hsum (τ, z)).congr_fun fun nr ↦ by simp [hc_zero nr]
  have hsl1 : jacobiSlashInt k 0 1 φ.toFun (τ, z) = φ (τ, z) := by
    rw [jacobiSlashInt, map_one, jacobiSlash_apply]
    simp
    rfl
  rw [hsl1] at hsum0
  change φ (τ, z) = 0
  exact (hasSum_zero.unique hsum0).symm

/-- At index `m = 0`, any Jacobi form `φ ∈ J_{k, 0}(Γ)` is independent of `z` by Liouville's
theorem. -/
theorem jacobiForm_zero_indep_z {k : ℤ} {Γ : Subgroup SL(2, ℤ)} (φ : JacobiForm k 0 Γ)
    (τ : UpperHalfPlane) (z : ℂ) : φ (τ, z) = φ (τ, 0) := by
  let g : ℂ → ℂ := fun w ↦ φ (τ, w)
  have hg_diff : Differentiable ℂ g := fun w ↦ by
    have hd := φ.holo' (τ, w) τ.im_pos
    have hcomp : DifferentiableAt ℂ (fun u : ℂ ↦ ((τ : ℂ), u)) w :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have heq : (fun p : ℂ × ℂ ↦ φ (UpperHalfPlane.ofComplex p.1, p.2)) ∘
        (fun u : ℂ ↦ ((τ : ℂ), u)) = g := by ext u; simp [g, UpperHalfPlane.ofComplex_apply]
    have hopen : {p : ℂ × ℂ | 0 < p.1.im} ∈ 𝓝 ((τ : ℂ), w) :=
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds τ.im_pos
    exact heq ▸ (hd.differentiableAt hopen).comp w hcomp
  have hg_per : ∀ (μ ν : ℤ) (w : ℂ), g (w + (μ : ℂ) * (τ : ℂ) + (ν : ℂ)) = g w := fun μ ν w ↦ by
    have h := congrFun (φ.heisenberg_slash_eq' μ ν) (τ, w)
    change Complex.exp _ * φ.toFun (τ, w + (μ : ℂ) * (τ : ℂ) + (ν : ℂ)) = φ.toFun (τ, w) at h
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) *
        ((μ : ℂ) ^ 2 * (τ : ℂ) + 2 * (μ : ℂ) * w)) = 1 := by simp
    change Complex.exp _ * φ (τ, w + (μ : ℂ) * (τ : ℂ) + (ν : ℂ)) = φ (τ, w) at h
    simpa [g] using h
  let P : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hP_comp : IsCompact P :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const |>.add
        (Complex.continuous_ofReal.comp continuous_snd))
  obtain ⟨C, hC⟩ := (hP_comp.image hg_diff.continuous.norm).bddAbove
  have hlin_indep : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
  have hbdd : Bornology.IsBounded (Set.range g) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨w, rfl⟩
    let s : ℝ := w.im / (τ : ℂ).im
    let t : ℝ := w.re - s * (τ : ℂ).re
    let μ : ℤ := ⌊s⌋; let ν : ℤ := ⌊t⌋
    have hP_mem : ((s - μ : ℝ) : ℂ) * (τ : ℂ) + ((t - ν : ℝ) : ℂ) ∈ P :=
      ⟨(s - μ, t - ν), ⟨⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one s]⟩,
        ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one t]⟩⟩, rfl⟩
    have hw_eq : (((s - μ : ℝ) : ℂ) * (τ : ℂ) + ((t - ν : ℝ) : ℂ)) + (μ : ℂ) * (τ : ℂ) +
        (ν : ℂ) = w := by
      apply Complex.ext
      · simp [t]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
        have hs : s * (τ : ℂ).im = w.im := div_mul_cancel₀ w.im hlin_indep
        linarith
    have hgw : g w = g (((s - μ : ℝ) : ℂ) * (τ : ℂ) + ((t - ν : ℝ) : ℂ)) := by
      rw [← hw_eq]; exact hg_per μ ν _
    rw [mem_closedBall_zero_iff, hgw]
    exact (hC ⟨_, hP_mem, rfl⟩).trans (le_max_left _ _)
  exact hg_diff.apply_eq_apply_of_bounded hbdd z 0

/-- At index `m = 0`, any Jacobi form `φ ∈ J_{k, 0}(Γ)` restricts along `z = 0` to a classical
modular form of weight `k` for `Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)`. -/
noncomputable def jacobiFormZeroToModularForm {k : ℤ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (φ : JacobiForm k 0 Γ) :
    ModularForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k where
  toFun τ := φ (τ, 0)
  slash_action_eq' := fun γ hγ ↦ by
    obtain ⟨δ, hδ, rfl⟩ := hγ
    have hτ := congrFun (φ.modular_slash_eq' δ hδ)
    ext τ; have hτ' := hτ (τ, 0)
    change ((δ.map (Int.castRingHom ℝ) 1 0 : ℝ) * (τ : ℂ) +
        (δ.map (Int.castRingHom ℝ) 1 1 : ℝ)) ^ (-k) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) *
          (δ.map (Int.castRingHom ℝ) 1 0 : ℝ) * (0 : ℂ) ^ 2 /
          ((δ.map (Int.castRingHom ℝ) 1 0 : ℝ) * (τ : ℂ) +
            (δ.map (Int.castRingHom ℝ) 1 1 : ℝ)))) *
        φ (Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) • τ,
          0 / ((δ.map (Int.castRingHom ℝ) 1 0 : ℝ) * (τ : ℂ) +
            (δ.map (Int.castRingHom ℝ) 1 1 : ℝ))) = φ (τ, 0) at hτ'
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      Int.coe_castRingHom] at hτ'
    have hSL : ((fun τ ↦ φ (τ, 0)) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ δ) τ =
        ((fun τ ↦ φ (τ, 0)) ∣[k] δ) τ := rfl
    rw [hSL, ModularForm.SL_slash_apply, UpperHalfPlane.denom]
    change φ (Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) • τ, 0) *
        ((((δ.map (Int.castRingHom ℝ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) *
          (τ : ℂ) +
        (((δ.map (Int.castRingHom ℝ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) ^ (-k) =
      φ (τ, 0)
    simpa [mul_comm] using hτ'
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have hd := φ.holo' (z, (0 : ℂ)) hz
    have hcomp : DifferentiableWithinAt ℂ (fun w : ℂ ↦ (w, (0 : ℂ))) {w : ℂ | 0 < w.im} z :=
      (differentiableWithinAt_id).prodMk (differentiableWithinAt_const _)
    exact (hd.comp z hcomp (fun w hw ↦ hw)).congr (fun w hw ↦ by
      change φ (UpperHalfPlane.ofComplex w, 0) = _
      rfl) rfl
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro δ _
    obtain ⟨h, hh, c_coeff, hc_supp, hc_sum⟩ := φ.fourier' δ
    let f : ℍ → ℂ := fun τ ↦ jacobiSlashInt k 0 δ φ (τ, 0)
    have hf_eq : ((fun τ ↦ φ (τ, 0)) ∣[k] δ) = f := by
      ext τ
      rw [ModularForm.SL_slash_apply]
      change φ (Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) • τ, 0) *
          (UpperHalfPlane.denom δ τ) ^ (-k) =
        jacobiSlashInt k 0 δ φ (τ, 0)
      rw [jacobiSlashInt, jacobiSlash_apply]
      simp only [zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
        Int.coe_castRingHom, UpperHalfPlane.denom]
      change φ (Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) • τ, 0) *
          ((((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * (τ : ℂ) +
            (((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)) ^ (-k) =
        ((((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * (τ : ℂ) +
            (((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)) ^ (-k) *
          φ (Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) • τ, 0)
      rw [mul_comm]
    rw [hf_eq, UpperHalfPlane.isBoundedAtImInfty_iff]
    have hsumm : Summable fun nr : ℕ × ℤ ↦
        ‖c_coeff nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / (h : ℂ)) * (UpperHalfPlane.I : ℂ)))‖ :=
      summable_norm_iff.mpr (by simpa using (hc_sum (UpperHalfPlane.I, 0)).summable)
    refine ⟨∑' nr : ℕ × ℤ, ‖c_coeff nr * Complex.exp (2 * Real.pi * Complex.I *
      (((nr.1 : ℂ) / (h : ℂ)) * (UpperHalfPlane.I : ℂ)))‖, 1, fun τ hτ ↦ ?_⟩
    have hc_τ := hc_sum (τ, 0)
    have hτ_le : ∀ nr : ℕ × ℤ,
        ‖c_coeff nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / (h : ℂ)) * (τ : ℂ) + (nr.2 : ℂ) * 0))‖ ≤
        ‖c_coeff nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / (h : ℂ)) * (UpperHalfPlane.I : ℂ)))‖ := fun nr ↦ by
      rw [mul_zero, add_zero, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (((nr.1 : ℂ) / (h : ℂ)) * (τ : ℂ)))‖ =
          Real.exp (-2 * Real.pi * ((nr.1 : ℝ) / (h : ℝ)) * τ.im) := by
        rw [Complex.norm_exp]; congr 1
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((nr.1 : ℂ) / (h : ℂ)) * (τ : ℂ)) =
          ((2 * Real.pi * ((nr.1 : ℝ) / (h : ℝ)) : ℝ) : ℂ) * Complex.I * (τ : ℂ) by
          push_cast; ring]
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
        ring
      have hexp2 : ‖Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / (h : ℂ)) * (UpperHalfPlane.I : ℂ)))‖ =
          Real.exp (-2 * Real.pi * ((nr.1 : ℝ) / (h : ℝ))) := by
        rw [Complex.norm_exp]; congr 1
        rw [UpperHalfPlane.coe_I]
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((nr.1 : ℂ) / (h : ℂ)) * Complex.I) =
          ((2 * Real.pi * ((nr.1 : ℝ) / (h : ℝ)) : ℝ) : ℂ) * (Complex.I * Complex.I) by
          push_cast; ring]
        rw [Complex.I_mul_I, mul_neg_one, ← Complex.ofReal_neg, Complex.ofReal_re]; ring
      rw [hexp1, hexp2, Real.exp_le_exp]
      have hratio : (0 : ℝ) ≤ (nr.1 : ℝ) / (h : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpi_nr : 0 ≤ 2 * Real.pi * ((nr.1 : ℝ) / (h : ℝ)) := by positivity
      have hτ1 : 1 ≤ τ.im := hτ
      nlinarith
    have hsumm_τ : Summable fun nr : ℕ × ℤ ↦
        ‖c_coeff nr * Complex.exp (2 * Real.pi * Complex.I *
          (((nr.1 : ℂ) / (h : ℂ)) * (τ : ℂ) + (nr.2 : ℂ) * 0))‖ :=
      hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hτ_le
    rw [show f τ = jacobiSlashInt k 0 δ φ.toFun (τ, 0) from rfl, ← hc_τ.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm_τ).trans (hsumm_τ.tsum_le_tsum hτ_le hsumm)

@[simp, grind =]
theorem jacobiFormZeroToModularForm_apply {k : ℤ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (φ : JacobiForm k 0 Γ) (τ : UpperHalfPlane) :
    jacobiFormZeroToModularForm φ τ = φ (τ, 0) := by
  rw [jacobiFormZeroToModularForm]; rfl

/-- **Index-zero equivalence for full-level Jacobi forms**:
`JacobiForm k 0 ⊤ ≃ₗ[ℂ] ModularForm 𝒮ℒ k`, identifying `φ ∈ J_{k, 0}(SL_2(ℤ))` with `τ ↦ φ(τ, 0)`
and lifting `f ∈ M_k(SL_2(ℤ))` to `(τ, z) ↦ f(τ)`. -/
noncomputable def jacobiFormZeroEquivModularForm (k : ℤ) :
    JacobiForm k 0 ⊤ ≃ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun φ :=
    (jacobiFormZeroToModularForm φ).mcast rfl
      (Subgroup.map_top (Matrix.SpecialLinearGroup.mapGL ℝ)).symm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun f :=
    { toFun := fun p ↦ f p.1
      holo' := by
        have hf : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
          UpperHalfPlane.mdifferentiable_iff.mp f.holo'
        exact hf.comp differentiable_fst.differentiableOn fun p hp ↦ hp
      modular_slash_eq' := fun γ _ ↦ by
        ext ⟨τ, z⟩
        rw [jacobiSlashInt, jacobiSlash_apply]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero, mul_one,
          Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
          Int.coe_castRingHom]
        have hSL := congrFun (f.slash_action_eq' _ ⟨γ, rfl⟩) τ
        have hSL' : ((f : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
            ((f : ℍ → ℂ) ∣[k] γ) τ := rfl
        change (f.toFun ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = f.toFun τ at hSL
        change ((f : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = f τ at hSL
        rw [hSL', ModularForm.SL_slash_apply, UpperHalfPlane.denom] at hSL
        change ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
            (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) : ℂ)) ^ (-k) *
            f (Matrix.SpecialLinearGroup.mapGL ℝ (γ.map (Int.castRingHom ℝ)) • τ) = f τ
        have hact : Matrix.SpecialLinearGroup.mapGL ℝ (γ.map (Int.castRingHom ℝ)) =
            Matrix.SpecialLinearGroup.mapGL ℝ γ := rfl
        rw [hact, mul_comm]
        exact hSL
      heisenberg_slash_eq' := fun μ ν ↦ by
        ext ⟨τ, z⟩
        simp [heisenbergSlash]
      fourier' := fun δ ↦ by
        let c : ℕ × ℤ → ℂ := fun nr ↦
          if nr.2 = 0 then (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff nr.1 else 0
        refine ⟨1, one_pos, c, fun nr hne ↦ ?_, fun ⟨τ, z⟩ ↦ ?_⟩
        · dsimp only [c] at hne
          split_ifs at hne with hr0
          · simp [hr0]
          · exact absurd rfl hne
        · have hsl : jacobiSlashInt k 0 δ (fun p : UpperHalfPlane × ℂ ↦ f p.1) (τ, z) = f τ := by
            rw [jacobiSlashInt, jacobiSlash_apply]
            simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero,
              mul_one, Matrix.SpecialLinearGroup.map_apply_coe,
              Matrix.map_apply, Int.coe_castRingHom]
            have hSL := congrFun (f.slash_action_eq' _ ⟨δ, rfl⟩) τ
            have hSL' : ((f : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ δ) τ =
                ((f : ℍ → ℂ) ∣[k] δ) τ := rfl
            change ((f : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ δ) τ = f τ at hSL
            rw [hSL', ModularForm.SL_slash_apply, UpperHalfPlane.denom] at hSL
            have hact : Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) =
                Matrix.SpecialLinearGroup.mapGL ℝ δ := rfl
            change ((((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
                (((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) : ℂ)) ^ (-k) *
                f (Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) • τ) = f τ
            rw [hact, mul_comm]
            exact hSL
          rw [hsl]
          have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
          have hq := UpperHalfPlane.hasSum_qExpansion one_pos hper f.holo'
            (ModularFormClass.bdd_at_infty f) τ
          let emb : ℕ → ℕ × ℤ := fun n ↦ (n, 0)
          have hinj : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj h).1
          have hout : ∀ nr ∉ Set.range emb,
              c nr * Complex.exp (2 * Real.pi * Complex.I *
                (((nr.1 : ℂ) / ((1 : ℕ) : ℂ)) * (τ : ℂ) + (nr.2 : ℂ) * z)) = 0 := by
            intro nr hnot
            have hr : nr.2 ≠ 0 := fun hr0 ↦ hnot ⟨nr.1, Prod.ext rfl hr0.symm⟩
            simp [c, hr]
          refine (Function.Injective.hasSum_iff hinj hout).mp (hq.congr_fun fun n ↦ ?_)
          have hqpow : Function.Periodic.qParam (1 : ℝ) τ ^ n =
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) / (1 : ℕ)) * (τ : ℂ) +
                ((0 : ℤ) : ℂ) * z)) := by
            rw [Function.Periodic.qParam, ← exp_natCast_mul]; simp; congr 1; ring
          simp only [Function.comp_apply, c, emb, ↓reduceIte, hqpow, smul_eq_mul, mul_comm] }
  left_inv φ := by
    ext ⟨τ, z⟩
    exact (jacobiForm_zero_indep_z φ τ z).symm
  right_inv f := by ext τ; rfl

@[simp, grind =]
theorem jacobiFormZeroEquivModularForm_apply (k : ℤ) (φ : JacobiForm k 0 ⊤)
    (τ : UpperHalfPlane) :
    jacobiFormZeroEquivModularForm k φ τ = φ (τ, 0) := by
  simp [jacobiFormZeroEquivModularForm]

@[simp, grind =]
theorem jacobiFormZeroEquivModularForm_symm_apply (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (p : UpperHalfPlane × ℂ) :
    (jacobiFormZeroEquivModularForm k).symm f p = f p.1 := by
  simp [jacobiFormZeroEquivModularForm]; rfl

/-- Nonvanishing weight-`12`, index-`0` Jacobi form lifted from Ramanujan's discriminant `Δ`. -/
noncomputable def jacobiDeltaZero : JacobiForm 12 0 ⊤ :=
  (jacobiFormZeroEquivModularForm 12).symm CuspForm.discriminant.toModularFormₗ

theorem jacobiDeltaZero_def :
    jacobiDeltaZero =
      (jacobiFormZeroEquivModularForm 12).symm CuspForm.discriminant.toModularFormₗ := by
  rw [jacobiDeltaZero]

@[simp, grind =]
theorem jacobiDeltaZero_apply (p : UpperHalfPlane × ℂ) :
    jacobiDeltaZero p = CuspForm.discriminant p.1 := by
  rw [jacobiDeltaZero_def, jacobiFormZeroEquivModularForm_symm_apply]; rfl

/-- Nonvanishing witness: `jacobiDeltaZero (i, 0) ≠ 0`. -/
theorem jacobiDeltaZero_I_ne_zero : jacobiDeltaZero (UpperHalfPlane.I, 0) ≠ 0 := by
  rw [jacobiDeltaZero_apply]
  simp only [CuspForm.coe_discriminant, ModularForm.discriminant]
  exact pow_ne_zero 24 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos)

/-- Klingen parabolic embedding `SL(2, R) ↪ Sp_4(R)` fixing the second genus-`2` variable. -/
def klingenEmbed (R : Type*) [CommRing R] :
    SL(2, R) →* TauCeti.GLSymplectic (Fin 2) R :=
  (SiegelModular.spLift (g := 1) R).comp (SiegelModular.spFinOneEquivSL2 R).symm.toMonoidHom

theorem klingenEmbed_def (R : Type*) [CommRing R] :
    klingenEmbed R =
      (SiegelModular.spLift (g := 1) R).comp
        (SiegelModular.spFinOneEquivSL2 R).symm.toMonoidHom := by
  rw [klingenEmbed]

@[simp, grind =]
theorem klingenEmbed_apply (R : Type*) [CommRing R] (g : SL(2, R)) :
    klingenEmbed R g =
      SiegelModular.spLift (g := 1) R ((SiegelModular.spFinOneEquivSL2 R).symm g) := by
  rw [klingenEmbed_def]; rfl

/-- Injectivity of the Klingen parabolic embedding `SL(2, R) ↪ Sp_4(R)`. -/
theorem klingenEmbed_injective (R : Type*) [CommRing R] :
    Function.Injective (klingenEmbed R) :=
  (SiegelModular.spLift_injective (g := 1) R).comp
    (SiegelModular.spFinOneEquivSL2 R).symm.injective

end JacobiModular
