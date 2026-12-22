module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Kac Automorphic Slash Action, Extended Dedekind Eta, and Level-$m$ Theta Functions

This module develops Kac's automorphic slash action on functions of
$(\tau, z, t) \in \mathbb{H} \times V \times \mathbb{C}$, the extended Dedekind eta function,
level-$m$ Kac theta functions, and Mumford theta functions with integer characteristics, proved
entirely under standard Lean axioms. Both theta families are factored through the canonical
characteristic carrier `PaperLib.UpperHalfPlane.jacobiThetaChar`.

1. **Kac's automorphic slash action** (`ModularForm.kacSlash`): algebraic laws (linearity,
   multiplicativity with additive weight, division, powers) and cocycle laws for even integer
   weights, translations $T^n$, and the word $S T^2 S$ at arbitrary complex weight $\ell$.
2. **Extended Dedekind eta function** (`ModularForm.extendedEta`):
   $\tilde{\eta}(\tau, t) = e^{\pi i t}\eta(\tau)$ and its nonvanishing on
   $\mathbb{H} \times \mathbb{C}$.
3. **Level-$m$ Kac theta functions** (`ModularForm.kacTheta`, `ModularForm.extendedKacTheta`):
   bridges to `PaperLib.UpperHalfPlane.jacobiThetaChar` and `jacobiTheta₂`, convergence,
   periodicity modulo $2m$, reflection $z \mapsto -z$, and elliptic shifts $z \mapsto z + c$ and
   $z \mapsto z + c\tau$ for $c m \in \mathbb{Z}$.
4. **Mumford theta functions** (`ModularForm.mumfordTheta`, `ModularForm.extendedMumfordTheta`):
   bridges to `PaperLib.UpperHalfPlane.jacobiThetaChar` and `jacobiTheta₂`, convergence, reflection
   parity, characteristic shifts, Jacobi triple product expansions via `TauCeti.qPochhammerInf`,
   the Dedekind eta quotient formula for $(1, 1)$, and nonvanishing criteria off the half-lattice
   zero loci.

## Main declarations

- `ModularForm.kacSlash`, `ModularForm.kacSlash_mul_of_even`, `ModularForm.kacSlash_zero_mul`,
  `ModularForm.kacSlash_S_mul_T_sq_mul_S`, `ModularForm.extendedEta`,
  `ModularForm.extendedEta_ne_zero`.
- `ModularForm.kacTheta`, `ModularForm.kacTheta_eq_jacobiThetaChar`,
  `ModularForm.extendedKacTheta`, `ModularForm.summable_kacTheta_term`,
  `ModularForm.kacTheta_eq_jacobiTheta₂`, `ModularForm.kacTheta_add_two_mul`,
  `ModularForm.kacTheta_mod`, `ModularForm.kacTheta_neg_z`, `ModularForm.kacTheta_z_add`,
  `ModularForm.kacTheta_z_add_mul_tau`.
- `ModularForm.mumfordTheta`, `ModularForm.mumfordTheta_eq_jacobiThetaChar`,
  `ModularForm.extendedMumfordTheta`, `ModularForm.summable_mumfordTheta_term`,
  `ModularForm.mumfordTheta_eq_jacobiTheta₂`, `ModularForm.mumfordTheta_neg_z`,
  `ModularForm.mumfordTheta_eq_qPochhammerInf`, `ModularForm.mumfordTheta_eq_tprod`,
  `ModularForm.mumfordTheta_eq_tprod_of_zero_or_one`, `ModularForm.mumfordTheta_one_one_eq_tprod`,
  `ModularForm.tprod_eq_extendedMumfordTheta_one_one`,
  `ModularForm.tprod_eq_mumfordTheta_one_one_div_eta`, `ModularForm.mumfordTheta_ne_zero`,
  `ModularForm.mumfordTheta_one_one_ne_zero`, `ModularForm.mumfordTheta_zero_one_ne_zero`,
  `ModularForm.mumfordTheta_zero_zero_ne_zero`.

## References

* Minoru Wakimoto, *A note on modular properties of non-principal and non-coprincipal admissible
  $C^{(1)}_2$-modules of integer level*, arXiv:2512.10556 (2025) (source licensed under CC0
  1.0).
-/

public noncomputable section

open Complex Real
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

namespace ModularForm

/-! ### 1. Kac Automorphic Slash Action -/

section KacSlash

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Kac's automorphic slash action of `A ∈ SL(2, ℤ)` at complex weight `ℓ` and quadratic form
`Q : V → ℂ` on a function `F : ℍ → V → ℂ → ℂ`. -/
def kacSlash (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ)
    (τ : ℍ) (z : V) (t : ℂ) : ℂ :=
  cexp (-(ℓ / 2) * Complex.log (denom A τ)) *
    F (A • τ) ((denom A τ)⁻¹ • z) (t - (A 1 0 : ℂ) * Q z / (2 * denom A τ))

theorem kacSlash_def (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q A F = fun (τ : ℍ) z t ↦
      cexp (-(ℓ / 2) * Complex.log (denom A τ)) *
        F (A • τ) ((denom A τ)⁻¹ • z) (t - (A 1 0 : ℂ) * Q z / (2 * denom A τ)) := by rfl

@[simp]
theorem kacSlash_apply (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ)
    (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash ℓ Q A F τ z t =
      cexp (-(ℓ / 2) * Complex.log (denom A τ)) *
        F (A • τ) ((denom A τ)⁻¹ • z) (t - (A 1 0 : ℂ) * Q z / (2 * denom A τ)) := by rfl

private lemma denom_SL_T_zpow (n : ℤ) (τ : ℍ) :
    denom (ModularGroup.T ^ n : SL(2, ℤ)) τ = 1 := by
  have h10 : (ModularGroup.T ^ n).val 1 0 = 0 := by rw [ModularGroup.coe_T_zpow]; rfl
  have h11 : (ModularGroup.T ^ n).val 1 1 = 1 := by rw [ModularGroup.coe_T_zpow]; rfl
  rw [ModularGroup.denom_apply]
  change ((ModularGroup.T ^ n).val 1 0 : ℂ) * (τ : ℂ) + ((ModularGroup.T ^ n).val 1 1 : ℂ) = 1
  simp [h10, h11]

private lemma denom_SL_mul (A B : SL(2, ℤ)) (τ : ℍ) :
    denom (A * B : SL(2, ℤ)) τ = denom A (B • τ : ℍ) * denom B τ := by
  have hdet : 0 < (B : GL (Fin 2) ℝ).det.val := by simp
  rw [show ((A * B : SL(2, ℤ)) : GL (Fin 2) ℝ) = (A : GL (Fin 2) ℝ) * (B : GL (Fin 2) ℝ) by simp,
    UpperHalfPlane.denom_cocycle _ _ τ.im_ne_zero]
  congr 1; rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos hdet]

private lemma denom_SL_cocycle_t_shift (A B : SL(2, ℤ)) (τ : ℍ) :
    (B 1 0 : ℂ) / (2 * denom B τ) +
        (A 1 0 : ℂ) / (2 * denom A (B • τ : ℍ) * denom B τ ^ 2) =
      ((A * B) 1 0 : ℂ) / (2 * denom (A * B : SL(2, ℤ)) τ) := by
  rw [denom_SL_mul A B τ]
  have hdetB : (B 0 0 : ℂ) * (B 1 1 : ℂ) - (B 0 1 : ℂ) * (B 1 0 : ℂ) = 1 := by
    have h := B.prop; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  have hAB : ∀ j : Fin 2, ((A * B) 1 j : ℂ) =
      (A 1 0 : ℂ) * (B 0 j : ℂ) + (A 1 1 : ℂ) * (B 1 j : ℂ) := fun j ↦ by
    have h : (A * B) 1 j = A 1 0 * B 0 j + A 1 1 * B 1 j := by
      change (A.val * B.val) 1 j = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have hdAB : denom A (B • τ : ℍ) * denom B τ =
      ((A 1 0 : ℂ) * (B 0 0 : ℂ) + (A 1 1 : ℂ) * (B 1 0 : ℂ)) * (τ : ℂ) +
        ((A 1 0 : ℂ) * (B 0 1 : ℂ) + (A 1 1 : ℂ) * (B 1 1 : ℂ)) := by
    rw [← denom_SL_mul A B τ, ModularGroup.denom_apply, hAB 0, hAB 1]
  have hdB_eq : denom B τ = (B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ) := rfl
  field_simp [denom_ne_zero _ (B • τ), denom_ne_zero _ τ]; rw [hAB 0]
  linear_combination (B 1 0 : ℂ) * hdAB - (A 1 0 : ℂ) * hdetB -
    ((A 1 0 : ℂ) * (B 0 0 : ℂ) + (A 1 1 : ℂ) * (B 1 0 : ℂ)) * hdB_eq

/-- The identity matrix acts trivially under `kacSlash`. -/
@[simp]
theorem kacSlash_one (ℓ : ℂ) (Q : V → ℂ) (F : ℍ → V → ℂ → ℂ) : kacSlash ℓ Q 1 F = F := by
  ext τ z t; simp [kacSlash_apply]

/-- Action of `ModularGroup.T ^ n` under `kacSlash`. -/
theorem kacSlash_T_zpow (ℓ : ℂ) (Q : V → ℂ) (n : ℤ) (F : ℍ → V → ℂ → ℂ)
    (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash ℓ Q (ModularGroup.T ^ n) F τ z t = F ((n : ℝ) +ᵥ τ) z t := by
  have h10 : ((ModularGroup.T ^ n) 1 0 : ℂ) = 0 := by
    exact_mod_cast (by rw [ModularGroup.coe_T_zpow]; rfl : (ModularGroup.T ^ n).val 1 0 = 0)
  rw [kacSlash_apply, denom_SL_T_zpow, h10, UpperHalfPlane.modular_T_zpow_smul]; simp

/-- Action of `ModularGroup.T` under `kacSlash`. -/
theorem kacSlash_T (ℓ : ℂ) (Q : V → ℂ) (F : ℍ → V → ℂ → ℂ) (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash ℓ Q ModularGroup.T F τ z t = F ((1 : ℝ) +ᵥ τ) z t := by
  simpa using kacSlash_T_zpow ℓ Q 1 F τ z t

/-- Action of `ModularGroup.S` under `kacSlash`. -/
theorem kacSlash_S (ℓ : ℂ) (Q : V → ℂ) (F : ℍ → V → ℂ → ℂ) (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash ℓ Q ModularGroup.S F τ z t = cexp (-(ℓ / 2) * Complex.log (τ : ℂ)) *
      F (ModularGroup.S • τ) ((τ : ℂ)⁻¹ • z) (t - Q z / (2 * (τ : ℂ))) := by
  simp [kacSlash_apply, ModularGroup.denom_S]

/-- Additivity of `kacSlash` in the function argument. -/
theorem kacSlash_add (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F G : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q A (F + G) = kacSlash ℓ Q A F + kacSlash ℓ Q A G := by
  ext τ z t; simp [kacSlash_apply, mul_add]

/-- Subtractivity of `kacSlash` in the function argument. -/
theorem kacSlash_sub (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F G : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q A (F - G) = kacSlash ℓ Q A F - kacSlash ℓ Q A G := by
  ext τ z t; simp [kacSlash_apply, mul_sub]

/-- Compatibility of `kacSlash` with negation. -/
theorem kacSlash_neg (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q A (-F) = -kacSlash ℓ Q A F := by ext τ z t; simp [kacSlash_apply]

/-- Compatibility of `kacSlash` with complex scalar multiplication. -/
theorem kacSlash_smul (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (c : ℂ) (F : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q A (c • F) = c • kacSlash ℓ Q A F := by
  ext τ z t; simp only [kacSlash_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Compatibility of `kacSlash` with finite sums. -/
theorem kacSlash_sum {ι : Type*} (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ))
    (s : Finset ι) (F : ι → ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q A (∑ i ∈ s, F i) = ∑ i ∈ s, kacSlash ℓ Q A (F i) := by
  ext τ z t; simp [kacSlash_apply, Finset.mul_sum]

/-- Multiplicativity of `kacSlash` with additive weight. -/
theorem kacSlash_mul (ℓ₁ ℓ₂ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F G : ℍ → V → ℂ → ℂ) :
    kacSlash (ℓ₁ + ℓ₂) Q A (F * G) = kacSlash ℓ₁ Q A F * kacSlash ℓ₂ Q A G := by
  ext τ z t; simp only [kacSlash_apply, Pi.mul_apply]
  rw [show -((ℓ₁ + ℓ₂) / 2) * Complex.log (denom A τ) =
      -(ℓ₁ / 2) * Complex.log (denom A τ) + -(ℓ₂ / 2) * Complex.log (denom A τ) by ring,
    Complex.exp_add]; ring

/-- Compatibility of `kacSlash` with division and subtractive weight. -/
theorem kacSlash_div (ℓ₁ ℓ₂ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F G : ℍ → V → ℂ → ℂ) :
    kacSlash (ℓ₁ - ℓ₂) Q A (F / G) = kacSlash ℓ₁ Q A F / kacSlash ℓ₂ Q A G := by
  ext τ z t; simp only [kacSlash_apply, Pi.div_apply]
  rw [show -((ℓ₁ - ℓ₂) / 2) * Complex.log (denom A τ) =
      -(ℓ₁ / 2) * Complex.log (denom A τ) - -(ℓ₂ / 2) * Complex.log (denom A τ) by ring,
    Complex.exp_sub]; ring

/-- Compatibility of `kacSlash` with natural powers. -/
theorem kacSlash_pow (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) (n : ℕ) :
    kacSlash ((n : ℂ) * ℓ) Q A (F ^ n) = (kacSlash ℓ Q A F) ^ n := by
  ext τ z t
  simp only [kacSlash_apply, Pi.pow_apply, mul_pow, ← Complex.exp_natCast_mul]; congr 2; ring

/-- Compatibility of `kacSlash` with integer powers. -/
theorem kacSlash_zpow (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) (n : ℤ) :
    kacSlash ((n : ℂ) * ℓ) Q A (F ^ n) = (kacSlash ℓ Q A F) ^ n := by
  ext τ z t
  change cexp (-((n : ℂ) * ℓ / 2) * Complex.log (denom A τ)) *
      (F (A • τ) ((denom A τ)⁻¹ • z) (t - (A 1 0 : ℂ) * Q z / (2 * denom A τ))) ^ n =
    (cexp (-(ℓ / 2) * Complex.log (denom A τ)) *
      F (A • τ) ((denom A τ)⁻¹ • z) (t - (A 1 0 : ℂ) * Q z / (2 * denom A τ))) ^ n
  rw [mul_zpow, ← Complex.exp_intCast_mul]; congr 2; ring

/-- Pointwise cocycle law for `kacSlash` whenever the exponential automorphy factor splits. -/
theorem kacSlash_mul_of_exp_eq (ℓ : ℂ) {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v)
    (A B : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) (τ : ℍ) (z : V) (t : ℂ)
    (hexp : cexp (-(ℓ / 2) * Complex.log (denom (A * B : SL(2, ℤ)) τ)) =
      cexp (-(ℓ / 2) * Complex.log (denom A (B • τ : ℍ))) *
        cexp (-(ℓ / 2) * Complex.log (denom B τ))) :
    kacSlash ℓ Q (A * B) F τ z t = kacSlash ℓ Q B (kacSlash ℓ Q A F) τ z t := by
  rw [kacSlash_apply, kacSlash_apply, kacSlash_apply, hexp, mul_smul, denom_SL_mul A B τ, hQ]
  have hshift := denom_SL_cocycle_t_shift A B τ
  rw [denom_SL_mul A B τ] at hshift
  have ht : t - ((A * B) 1 0 : ℂ) * Q z / (2 * (denom A (B • τ : ℍ) * denom B τ)) =
      t - (B 1 0 : ℂ) * Q z / (2 * denom B τ) -
        (A 1 0 : ℂ) * ((denom B τ)⁻¹ ^ 2 * Q z) / (2 * denom A (B • τ : ℍ)) := by
    have h1 : ((A * B) 1 0 : ℂ) * Q z / (2 * (denom A (B • τ : ℍ) * denom B τ)) =
        (((A * B) 1 0 : ℂ) / (2 * (denom A (B • τ : ℍ) * denom B τ))) * Q z := by ring
    rw [h1, ← hshift]; field_simp [denom_ne_zero _ (B • τ), denom_ne_zero _ τ]; ring
  rw [mul_inv, mul_smul, ht]; ring

/-- Cocycle law for `kacSlash` when `log ∘ denom` is additive on `ℍ`. -/
theorem kacSlash_mul_of_log_denom_eq (ℓ : ℂ) {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v) (A B : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ)
    (hlog : ∀ τ : ℍ, Complex.log (denom (A * B : SL(2, ℤ)) τ) =
      Complex.log (denom A (B • τ : ℍ)) + Complex.log (denom B τ)) :
    kacSlash ℓ Q (A * B) F = kacSlash ℓ Q B (kacSlash ℓ Q A F) := by
  ext τ z t
  exact kacSlash_mul_of_exp_eq ℓ hQ A B F τ z t (by rw [hlog τ, mul_add, Complex.exp_add])

/-- Cocycle law for `kacSlash` at every even integer weight `ℓ = 2k`. -/
theorem kacSlash_mul_of_even (k : ℤ) {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v) (A B : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) :
    kacSlash (2 * (k : ℂ)) Q (A * B) F =
      kacSlash (2 * (k : ℂ)) Q B (kacSlash (2 * (k : ℂ)) Q A F) := by
  ext τ z t
  refine kacSlash_mul_of_exp_eq (2 * (k : ℂ)) hQ A B F τ z t ?_
  have h1 : ∀ w : ℂ, w ≠ 0 → cexp (-(2 * (k : ℂ) / 2) * Complex.log w) = w ^ (-k) := fun w hw ↦ by
    rw [show -(2 * (k : ℂ) / 2) * Complex.log w = ((-k : ℤ) : ℂ) * Complex.log w by
      push_cast; ring, Complex.exp_intCast_mul, Complex.exp_log hw]
  rw [h1 _ (denom_ne_zero _ τ), h1 _ (denom_ne_zero _ (B • τ)), h1 _ (denom_ne_zero _ τ),
    denom_SL_mul A B τ, mul_zpow]

/-- Cocycle law for `kacSlash` at weight `0`. -/
theorem kacSlash_zero_mul {Q : V → ℂ} (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v)
    (A B : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) :
    kacSlash 0 Q (A * B) F = kacSlash 0 Q B (kacSlash 0 Q A F) := by
  simpa using kacSlash_mul_of_even 0 hQ A B F

/-- Cocycle law for right multiplication by `ModularGroup.T ^ n` at arbitrary complex weight. -/
theorem kacSlash_mul_T_zpow (ℓ : ℂ) {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v)
    (A : SL(2, ℤ)) (n : ℤ) (F : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q (A * ModularGroup.T ^ n) F =
      kacSlash ℓ Q (ModularGroup.T ^ n) (kacSlash ℓ Q A F) :=
  kacSlash_mul_of_log_denom_eq ℓ hQ A (ModularGroup.T ^ n) F fun τ ↦ by
    rw [denom_SL_mul, denom_SL_T_zpow, mul_one, Complex.log_one, add_zero]

/-- Cocycle law for left multiplication by `ModularGroup.T ^ n` at arbitrary complex weight. -/
theorem kacSlash_T_zpow_mul (ℓ : ℂ) {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v)
    (n : ℤ) (A : SL(2, ℤ)) (F : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q (ModularGroup.T ^ n * A) F =
      kacSlash ℓ Q A (kacSlash ℓ Q (ModularGroup.T ^ n) F) :=
  kacSlash_mul_of_log_denom_eq ℓ hQ (ModularGroup.T ^ n) A F fun τ ↦ by
    rw [denom_SL_mul, denom_SL_T_zpow, one_mul, Complex.log_one, zero_add]

private lemma arg_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < w.arg ∧ w.arg < π := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hsin : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]; exact div_pos hw (norm_pos_iff.mpr hw0)
  refine ⟨by_contra fun hle0 ↦ ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun hEq ↦ ?_⟩
  · push Not at hle0
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 (Complex.neg_pi_lt_arg w).le]
  · rw [hEq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin

private lemma log_mul_of_im_pos {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : 0 < (u * v).im) : Complex.log (u * v) = Complex.log u + Complex.log v := by
  rw [Complex.log_mul_eq_add_log_iff (fun h ↦ by simp [h] at hu) (fun h ↦ by simp [h] at hv)]
  obtain ⟨hu_pos, hu_lt⟩ := arg_mem_Ioo_of_im_pos hu
  obtain ⟨hv_pos, hv_lt⟩ := arg_mem_Ioo_of_im_pos hv
  refine ⟨by linarith [Real.pi_pos], by_contra fun hle ↦ ?_⟩
  push Not at hle
  have hsin : Real.sin (u.arg + v.arg) ≤ 0 := by
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u.arg + v.arg - π)
      (by linarith : u.arg + v.arg - π ≤ π)
    rw [Real.sin_sub_pi] at h2; linarith
  have hmul : u * v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * cexp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I v]
    rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  have him_eq : (u * v).im = ‖u‖ * ‖v‖ * Real.sin (u.arg + v.arg) := by
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hsin
  linarith

/-- Cocycle law for the word `S * T ^ 2 * S` at arbitrary complex weight `ℓ`. -/
theorem kacSlash_S_mul_T_sq_mul_S (ℓ : ℂ) {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v) (F : ℍ → V → ℂ → ℂ) :
    kacSlash ℓ Q (ModularGroup.S * ModularGroup.T ^ 2 * ModularGroup.S) F =
      kacSlash ℓ Q ModularGroup.S
        (kacSlash ℓ Q (ModularGroup.T ^ 2) (kacSlash ℓ Q ModularGroup.S F)) := by
  change kacSlash ℓ Q (ModularGroup.S * ModularGroup.T ^ (2 : ℤ) * ModularGroup.S) F =
    kacSlash ℓ Q ModularGroup.S
      (kacSlash ℓ Q (ModularGroup.T ^ (2 : ℤ)) (kacSlash ℓ Q ModularGroup.S F))
  set A : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ (2 : ℤ)
  have h1 : kacSlash ℓ Q (A * ModularGroup.S) F =
      kacSlash ℓ Q ModularGroup.S (kacSlash ℓ Q A F) := by
    refine kacSlash_mul_of_log_denom_eq ℓ hQ A ModularGroup.S F fun τ ↦ ?_
    rw [denom_SL_mul]
    have hdA : denom A (ModularGroup.S • τ : ℍ) = (ModularGroup.S • τ : ℍ) + 2 := by
      rw [denom_SL_mul, denom_SL_T_zpow, mul_one, ModularGroup.denom_S,
        UpperHalfPlane.modular_T_zpow_smul]; simp [UpperHalfPlane.coe_vadd, add_comm]
    have hprod : denom A (ModularGroup.S • τ : ℍ) * denom ModularGroup.S τ = 2 * (τ : ℂ) - 1 := by
      rw [hdA, ModularGroup.denom_S, UpperHalfPlane.modular_S_smul]
      change ((-(τ : ℂ))⁻¹ + 2) * (τ : ℂ) = 2 * (τ : ℂ) - 1; field_simp [τ.ne_zero]; ring
    exact log_mul_of_im_pos (by rw [hdA]; simpa using (ModularGroup.S • τ).im_pos)
      (by rw [ModularGroup.denom_S]; exact τ.im_pos)
      (by rw [hprod, show (2 * (τ : ℂ) - 1).im = 2 * τ.im by simp]; linarith [τ.im_pos])
  rw [h1, kacSlash_mul_T_zpow ℓ hQ ModularGroup.S 2 F]

end KacSlash

/-! ### 2. Extended Dedekind Eta Function -/

/-- The extended Dedekind eta function $\tilde{\eta}(\tau, t) = e^{\pi i t}\eta(\tau)$. -/
def extendedEta (τ : ℍ) (t : ℂ) : ℂ := cexp (π * I * t) * eta (τ : ℂ)

theorem extendedEta_def :
    extendedEta = fun (τ : ℍ) t ↦ cexp (π * I * t) * eta (τ : ℂ) := by rfl

@[simp]
theorem extendedEta_apply (τ : ℍ) (t : ℂ) :
    extendedEta τ t = cexp (π * I * t) * eta (τ : ℂ) := by rfl

/-- The extended Dedekind eta function never vanishes on `ℍ × ℂ`. -/
theorem extendedEta_ne_zero (τ : ℍ) (t : ℂ) : extendedEta τ t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (eta_ne_zero τ.im_pos)

/-! ### 3. Level-$m$ Kac Theta Functions -/

/-- The level-$m$ Kac theta function
$\theta_{j, m}(\tau, z) = \sum_{n \in \mathbb{Z}} \exp\bigl(2\pi i m (n + j/(2m)) z +
2\pi i m (n + j/(2m))^2 \tau\bigr)$, factored onto `PaperLib.UpperHalfPlane.jacobiThetaChar`
(and equal to `0` at $m = 0$, matching the non-summable constant series). -/
def kacTheta (j : ℤ) (m : ℕ) (τ : ℍ) (z : ℂ) : ℂ :=
  if hm : 0 < m then
    PaperLib.UpperHalfPlane.jacobiThetaChar ((j : ℂ) / (2 * (m : ℂ))) 0
      (PaperLib.UpperHalfPlane.scalePos (2 * (m : ℝ)) (by positivity) τ) ((m : ℂ) * z)
  else 0

/-- Bridge expressing `ModularForm.kacTheta` at positive level $m > 0$ in terms of the canonical
characteristic carrier `PaperLib.UpperHalfPlane.jacobiThetaChar`. -/
theorem kacTheta_eq_jacobiThetaChar {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    kacTheta j m τ z =
      PaperLib.UpperHalfPlane.jacobiThetaChar ((j : ℂ) / (2 * (m : ℂ))) 0
        (PaperLib.UpperHalfPlane.scalePos (2 * (m : ℝ)) (by positivity) τ) ((m : ℂ) * z) := by
  simp [kacTheta, hm]

private lemma not_summable_const_one_int : ¬ Summable (fun _ : ℤ ↦ (1 : ℂ)) := fun h ↦ by
  have hfin : Finite ℤ := Finite.of_summable_const (by norm_num : (0 : ℝ) < 1)
    (by simpa using h.norm)
  exact not_finite ℤ

@[simp]
theorem kacTheta_apply (j : ℤ) (m : ℕ) (τ : ℍ) (z : ℂ) :
    kacTheta j m τ z =
      ∑' n : ℤ, cexp
        (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * z +
          2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kacTheta, tsum_eq_zero_of_not_summable not_summable_const_one_int]
  · rw [kacTheta_eq_jacobiThetaChar hm,
      ← (PaperLib.UpperHalfPlane.hasSum_jacobiThetaChar ((j : ℂ) / (2 * (m : ℂ))) 0
        (PaperLib.UpperHalfPlane.scalePos (2 * (m : ℝ)) (by positivity) τ) ((m : ℂ) * z)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [PaperLib.UpperHalfPlane.coe_scalePos]; push_cast; congr 1; ring

theorem kacTheta_def (j : ℤ) (m : ℕ) :
    kacTheta j m = fun (τ : ℍ) z ↦
      ∑' n : ℤ, cexp
        (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * z +
          2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) :=
  funext fun τ ↦ funext fun z ↦ kacTheta_apply j m τ z

/-- The extended level-$m$ Kac theta function
$\Theta_{j, m}(\tau, z, t) = e^{\pi i m t} \theta_{j, m}(\tau, z)$. -/
def extendedKacTheta (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  cexp (π * I * (m : ℂ) * t) * kacTheta j m τ z

theorem extendedKacTheta_def (j : ℤ) (m : ℕ) :
    extendedKacTheta j m = fun (τ : ℍ) z t ↦
      cexp (π * I * (m : ℂ) * t) * kacTheta j m τ z := by rfl

@[simp]
theorem extendedKacTheta_apply (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    extendedKacTheta j m τ z t = cexp (π * I * (m : ℂ) * t) * kacTheta j m τ z := by rfl

/-- Absolute summability of the defining series of `kacTheta j m τ z` for positive level `m`. -/
theorem summable_kacTheta_term {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    Summable fun n : ℤ ↦ cexp
      (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) :=
  (PaperLib.UpperHalfPlane.summable_jacobiThetaChar ((j : ℂ) / (2 * (m : ℂ))) 0
    (PaperLib.UpperHalfPlane.scalePos (2 * (m : ℝ)) (by positivity) τ) ((m : ℂ) * z)).congr
    fun n ↦ by rw [PaperLib.UpperHalfPlane.coe_scalePos]; push_cast; congr 1; ring

/-- Bridge expressing `kacTheta` in terms of Mathlib's two-variable Jacobi theta function
`jacobiTheta₂`. -/
theorem kacTheta_eq_jacobiTheta₂ {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    kacTheta j m τ z =
      cexp (π * I * (j : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) + π * I * (j : ℂ) * z) *
        jacobiTheta₂ ((m : ℂ) * z + (j : ℂ) * (τ : ℂ)) (2 * (m : ℂ) * (τ : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [kacTheta_eq_jacobiThetaChar hm, PaperLib.UpperHalfPlane.jacobiThetaChar_def,
    PaperLib.UpperHalfPlane.coe_scalePos]
  congr 1
  · congr 1; push_cast; field_simp [hm0]; ring
  · congr 1
    · push_cast; field_simp [hm0]; ring
    · push_cast; ring

/-- Periodicity of `kacTheta` in its index `j` with period `2 * m`. -/
theorem kacTheta_add_two_mul (j : ℤ) (m : ℕ) (τ : ℍ) (z : ℂ) :
    kacTheta (j + 2 * (m : ℤ)) m τ z = kacTheta j m τ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kacTheta]
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [kacTheta_eq_jacobiThetaChar hm, kacTheta_eq_jacobiThetaChar hm,
      show ((j + 2 * (m : ℤ) : ℤ) : ℂ) / (2 * (m : ℂ)) = (j : ℂ) / (2 * (m : ℂ)) + 1 by
        push_cast; field_simp [hm0],
      PaperLib.UpperHalfPlane.jacobiThetaChar_add_one_left]

/-- `kacTheta j m τ z` depends on `j` only modulo `2 * m`. -/
theorem kacTheta_mod (j : ℤ) (m : ℕ) (τ : ℍ) (z : ℂ) :
    kacTheta (j % (2 * (m : ℤ))) m τ z = kacTheta j m τ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kacTheta]
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    let q : ℤ := j / (2 * (m : ℤ))
    have hdivC : ((j % (2 * (m : ℤ)) : ℤ) : ℂ) + 2 * (m : ℂ) * (q : ℂ) = (j : ℂ) := by
      exact_mod_cast Int.emod_add_mul_ediv j (2 * (m : ℤ))
    rw [kacTheta_eq_jacobiThetaChar hm, kacTheta_eq_jacobiThetaChar hm,
      show (j : ℂ) / (2 * (m : ℂ)) = ((j % (2 * (m : ℤ)) : ℤ) : ℂ) / (2 * (m : ℂ)) + (q : ℂ) by
        field_simp [hm0]; linear_combination -hdivC,
      PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_left]

/-- Reflection law `kacTheta j m τ (-z) = kacTheta (-j) m τ z`. -/
theorem kacTheta_neg_z (j : ℤ) (m : ℕ) (τ : ℍ) (z : ℂ) :
    kacTheta j m τ (-z) = kacTheta (-j) m τ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kacTheta]
  · rw [kacTheta_eq_jacobiThetaChar hm, kacTheta_eq_jacobiThetaChar hm]
    simpa [mul_neg, neg_div] using
      PaperLib.UpperHalfPlane.jacobiThetaChar_neg_params (-((j : ℂ) / (2 * (m : ℂ)))) 0
        (PaperLib.UpperHalfPlane.scalePos (2 * (m : ℝ)) (by positivity) τ) ((m : ℂ) * z)

/-- Elliptic translation law for `kacTheta` under `z ↦ z + c` when `c * m = k` for `k : ℤ`. -/
theorem kacTheta_z_add {m : ℕ} (hm : 0 < m) (j k : ℤ) (τ : ℍ) (z c : ℂ)
    (hc : c * (m : ℂ) = (k : ℂ)) :
    kacTheta j m τ (z + c) = cexp (π * I * (j : ℂ) * c) * kacTheta j m τ z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [kacTheta_eq_jacobiThetaChar hm, kacTheta_eq_jacobiThetaChar hm]
  have hz : (m : ℂ) * (z + c) = (m : ℂ) * z + (0 : ℤ) *
      ((PaperLib.UpperHalfPlane.scalePos (2 * (m : ℝ)) (by positivity) τ : ℍ) : ℂ) + (k : ℤ) := by
    rw [mul_add, mul_comm (m : ℂ) c, hc]; simp
  rw [hz, PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_mul_tau_add_int]
  congr 2
  rw [eq_div_of_mul_eq hm0 hc]; field_simp [hm0]; ring

/-- Elliptic quasi-periodicity law for `kacTheta` under `z ↦ z + c * τ` when `c * m = k`. -/
theorem kacTheta_z_add_mul_tau {m : ℕ} (hm : 0 < m) (j k : ℤ) (τ : ℍ) (z c : ℂ)
    (hc : c * (m : ℂ) = (k : ℂ)) :
    kacTheta j m τ (z + c * (τ : ℂ)) =
      cexp (-π * I * (m : ℂ) * c ^ 2 * (τ : ℂ) / 2 - π * I * (m : ℂ) * c * z) *
        kacTheta (j + k) m τ z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [kacTheta_eq_jacobiTheta₂ hm, kacTheta_eq_jacobiTheta₂ hm, ← mul_assoc, ← Complex.exp_add]
  have harg : (m : ℂ) * (z + c * (τ : ℂ)) + (j : ℂ) * (τ : ℂ) =
      (m : ℂ) * z + ((j + k : ℤ) : ℂ) * (τ : ℂ) := by
    rw [eq_div_of_mul_eq hm0 hc]; push_cast; field_simp [hm0]; ring
  rw [harg]; congr 2
  rw [eq_div_of_mul_eq hm0 hc]; push_cast; field_simp [hm0]; ring

/-- Periodicity of `extendedKacTheta` in `j` with period `2 * m`. -/
theorem extendedKacTheta_add_two_mul (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    extendedKacTheta (j + 2 * (m : ℤ)) m τ z t = extendedKacTheta j m τ z t := by
  rw [extendedKacTheta_apply, extendedKacTheta_apply, kacTheta_add_two_mul]

/-- `extendedKacTheta j m τ z t` depends on `j` only modulo `2 * m`. -/
theorem extendedKacTheta_mod (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    extendedKacTheta (j % (2 * (m : ℤ))) m τ z t = extendedKacTheta j m τ z t := by
  rw [extendedKacTheta_apply, extendedKacTheta_apply, kacTheta_mod]

/-- Reflection law for `extendedKacTheta` under `z ↦ -z`. -/
theorem extendedKacTheta_neg_z (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    extendedKacTheta j m τ (-z) t = extendedKacTheta (-j) m τ z t := by
  rw [extendedKacTheta_apply, extendedKacTheta_apply, kacTheta_neg_z]

/-- Elliptic translation law for `extendedKacTheta` under `z ↦ z + c` when `c * m = k`. -/
theorem extendedKacTheta_z_add {m : ℕ} (hm : 0 < m) (j k : ℤ) (τ : ℍ) (z t c : ℂ)
    (hc : c * (m : ℂ) = (k : ℂ)) :
    extendedKacTheta j m τ (z + c) t =
      cexp (π * I * (j : ℂ) * c) * extendedKacTheta j m τ z t := by
  rw [extendedKacTheta_apply, extendedKacTheta_apply, kacTheta_z_add hm j k τ z c hc]; ring

/-- Elliptic quasi-periodicity law for `extendedKacTheta` under `z ↦ z + c * τ` (`c * m = k`). -/
theorem extendedKacTheta_z_add_mul_tau {m : ℕ} (hm : 0 < m) (j k : ℤ) (τ : ℍ) (z t c : ℂ)
    (hc : c * (m : ℂ) = (k : ℂ)) :
    extendedKacTheta j m τ (z + c * (τ : ℂ)) t =
      cexp (-π * I * (m : ℂ) * c ^ 2 * (τ : ℂ) / 2 - π * I * (m : ℂ) * c * z) *
        extendedKacTheta (j + k) m τ z t := by
  rw [extendedKacTheta_apply, extendedKacTheta_apply, kacTheta_z_add_mul_tau hm j k τ z c hc]
  ring

/-! ### 4. Mumford Theta Functions and Jacobi Triple Product -/

/-- Mumford's theta function with integer characteristics `(a, b)`, factored onto
`PaperLib.UpperHalfPlane.jacobiThetaChar`:
$\vartheta_{a, b}(\tau, z) = \theta_{a/2, b/2}(\tau, z) =
\sum_{n \in \mathbb{Z}} \exp\bigl(\pi i (n + a/2)^2 \tau +
2\pi i (n + a/2)(z + b/2)\bigr)$. -/
def mumfordTheta (a b : ℤ) (τ : ℍ) (z : ℂ) : ℂ :=
  PaperLib.UpperHalfPlane.jacobiThetaChar ((a : ℂ) / 2) ((b : ℂ) / 2) τ z

/-- Bridge expressing `ModularForm.mumfordTheta` directly via
`PaperLib.UpperHalfPlane.jacobiThetaChar`. -/
theorem mumfordTheta_eq_jacobiThetaChar (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a b τ z =
      PaperLib.UpperHalfPlane.jacobiThetaChar ((a : ℂ) / 2) ((b : ℂ) / 2) τ z := by
  rfl

@[simp]
theorem mumfordTheta_apply (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a b τ z = ∑' n : ℤ, cexp
      (π * I * ((n : ℂ) + (a : ℂ) / 2) ^ 2 * (τ : ℂ) +
        2 * π * I * ((n : ℂ) + (a : ℂ) / 2) * (z + (b : ℂ) / 2)) :=
  (PaperLib.UpperHalfPlane.hasSum_jacobiThetaChar ((a : ℂ) / 2) ((b : ℂ) / 2) τ z).tsum_eq.symm

theorem mumfordTheta_def (a b : ℤ) :
    mumfordTheta a b = fun (τ : ℍ) z ↦ ∑' n : ℤ, cexp
      (π * I * ((n : ℂ) + (a : ℂ) / 2) ^ 2 * (τ : ℂ) +
        2 * π * I * ((n : ℂ) + (a : ℂ) / 2) * (z + (b : ℂ) / 2)) :=
  funext fun τ ↦ funext fun z ↦ mumfordTheta_apply a b τ z

/-- Extended Mumford theta function
$\tilde{\vartheta}_{a, b}(\tau, z, t) = e^{2\pi i t} \vartheta_{a, b}(\tau, z)$. -/
def extendedMumfordTheta (a b : ℤ) (τ : ℍ) (z t : ℂ) : ℂ :=
  cexp (2 * π * I * t) * mumfordTheta a b τ z

theorem extendedMumfordTheta_def (a b : ℤ) :
    extendedMumfordTheta a b = fun (τ : ℍ) z t ↦ cexp (2 * π * I * t) * mumfordTheta a b τ z := by
  rfl

@[simp]
theorem extendedMumfordTheta_apply (a b : ℤ) (τ : ℍ) (z t : ℂ) :
    extendedMumfordTheta a b τ z t = cexp (2 * π * I * t) * mumfordTheta a b τ z := by rfl

/-- Absolute summability of the defining series of `mumfordTheta a b τ z`. -/
theorem summable_mumfordTheta_term (a b : ℤ) (τ : ℍ) (z : ℂ) :
    Summable fun n : ℤ ↦ cexp (π * I * ((n : ℂ) + (a : ℂ) / 2) ^ 2 * (τ : ℂ) +
      2 * π * I * ((n : ℂ) + (a : ℂ) / 2) * (z + (b : ℂ) / 2)) :=
  PaperLib.UpperHalfPlane.summable_jacobiThetaChar ((a : ℂ) / 2) ((b : ℂ) / 2) τ z

/-- Bridge expressing `mumfordTheta` in terms of `jacobiTheta₂`. -/
theorem mumfordTheta_eq_jacobiTheta₂ (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a b τ z =
      cexp (π * I * ((a : ℂ) / 2) ^ 2 * (τ : ℂ) + π * I * (a : ℂ) * (z + (b : ℂ) / 2)) *
        jacobiTheta₂ (z + (b : ℂ) / 2 + (a : ℂ) * (τ : ℂ) / 2) (τ : ℂ) := by
  rw [mumfordTheta_eq_jacobiThetaChar, PaperLib.UpperHalfPlane.jacobiThetaChar_def]
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma exp_int_mul_pi_I (k : ℤ) : cexp ((k : ℂ) * (π * I)) = (-1 : ℂ) ^ k := by
  rw [Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow]; norm_num

/-- Reflection parity of `mumfordTheta` under `z ↦ -z` for all integer characteristics `a, b`. -/
theorem mumfordTheta_neg_z (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a b τ (-z) = (-1 : ℂ) ^ (a * b) * mumfordTheta a b τ z := by
  rw [mumfordTheta_eq_jacobiThetaChar, mumfordTheta_eq_jacobiThetaChar]
  have hneg : PaperLib.UpperHalfPlane.jacobiThetaChar ((a : ℂ) / 2) ((b : ℂ) / 2) τ (-z) =
      PaperLib.UpperHalfPlane.jacobiThetaChar (-((a : ℂ) / 2)) (-((b : ℂ) / 2)) τ z := by
    simpa using
      PaperLib.UpperHalfPlane.jacobiThetaChar_neg_params (-((a : ℂ) / 2)) (-((b : ℂ) / 2)) τ z
  have h1 : PaperLib.UpperHalfPlane.jacobiThetaChar (-((a : ℂ) / 2)) (-((b : ℂ) / 2)) τ z =
      PaperLib.UpperHalfPlane.jacobiThetaChar ((a : ℂ) / 2) (-((b : ℂ) / 2)) τ z := by
    conv_rhs =>
      rw [show (a : ℂ) / 2 = -((a : ℂ) / 2) + (a : ℤ) by ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_left]
  have h2 : PaperLib.UpperHalfPlane.jacobiThetaChar ((a : ℂ) / 2) ((b : ℂ) / 2) τ z =
      (-1 : ℂ) ^ (a * b) *
        PaperLib.UpperHalfPlane.jacobiThetaChar ((a : ℂ) / 2) (-((b : ℂ) / 2)) τ z := by
    conv_lhs =>
      rw [show (b : ℂ) / 2 = -((b : ℂ) / 2) + (b : ℤ) by ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right]
    rw [show 2 * π * I * ((a : ℂ) / 2) * (b : ℂ) = ((a * b : ℤ) : ℂ) * (π * I) by push_cast; ring,
      exp_int_mul_pi_I]
  rw [hneg, h1, h2, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show a * b + a * b = 2 * (a * b) by ring, zpow_mul]
  norm_num

/-- Reflection parity of `extendedMumfordTheta` under `z ↦ -z`. -/
theorem extendedMumfordTheta_neg_z (a b : ℤ) (τ : ℍ) (z t : ℂ) :
    extendedMumfordTheta a b τ (-z) t = (-1 : ℂ) ^ (a * b) * extendedMumfordTheta a b τ z t := by
  rw [extendedMumfordTheta_apply, extendedMumfordTheta_apply, mumfordTheta_neg_z]; ring

/-- Periodicity of `mumfordTheta` under shifting the first characteristic by `2`. -/
theorem mumfordTheta_add_two_left (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta (a + 2) b τ z = mumfordTheta a b τ z := by
  rw [mumfordTheta_eq_jacobiThetaChar, mumfordTheta_eq_jacobiThetaChar,
    show ((a + 2 : ℤ) : ℂ) / 2 = (a : ℂ) / 2 + 1 by push_cast; ring,
    PaperLib.UpperHalfPlane.jacobiThetaChar_add_one_left]

/-- Quasi-periodicity of `mumfordTheta` under shifting the second characteristic by `2`. -/
theorem mumfordTheta_add_two_right (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a (b + 2) τ z = (-1 : ℂ) ^ a * mumfordTheta a b τ z := by
  rw [mumfordTheta_eq_jacobiThetaChar, mumfordTheta_eq_jacobiThetaChar,
    show ((b + 2 : ℤ) : ℂ) / 2 = (b : ℂ) / 2 + 1 by push_cast; ring,
    PaperLib.UpperHalfPlane.jacobiThetaChar_add_one_right,
    show 2 * π * I * ((a : ℂ) / 2) = (a : ℂ) * (π * I) by ring, exp_int_mul_pi_I]

/-- The odd Mumford theta function `mumfordTheta 1 1` vanishes at `z = 0`. -/
theorem mumfordTheta_one_one_zero (τ : ℍ) : mumfordTheta 1 1 τ 0 = 0 := by
  rw [mumfordTheta_eq_jacobiThetaChar, Int.cast_one, ← PaperLib.UpperHalfPlane.theta11_def]
  exact PaperLib.UpperHalfPlane.theta11_zero τ

private lemma multipliable_one_sub_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable fun n : ℕ ↦ 1 - u * q ^ n :=
  multipliable_one_sub_of_summable <| by
    simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖u‖

/-- Jacobi triple product representation of `mumfordTheta a b τ z` via
`TauCeti.qPochhammerInf`. -/
theorem mumfordTheta_eq_qPochhammerInf (a b : ℤ) (τ : ℍ) (z : ℂ) :
    let q := cexp (2 * π * I * (τ : ℂ))
    let w := (-1 : ℂ) ^ b * cexp (2 * π * I * z) *
      cexp (2 * π * I * (τ : ℂ) * ((1 - (a : ℂ)) / 2))
    mumfordTheta a b τ z =
      cexp (2 * π * I * (τ : ℂ) * ((a : ℂ) ^ 2 / 8)) *
        cexp (-(a : ℂ) * π * I * (z + (b : ℂ) / 2)) *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-w) q *
          TauCeti.qPochhammerInf (-q / w) q) := by
  intro q w
  have hshift : mumfordTheta a b τ z =
      PaperLib.UpperHalfPlane.jacobiThetaChar (-((a : ℂ) / 2)) ((b : ℂ) / 2) τ z := by
    rw [mumfordTheta_eq_jacobiThetaChar]
    conv_lhs =>
      rw [show (a : ℂ) / 2 = -((a : ℂ) / 2) + (a : ℤ) by ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_left]
  have hw_eq : cexp (2 * π * I * (z + (b : ℂ) / 2) +
      2 * π * I * (τ : ℂ) * (-((a : ℂ) / 2) + 1 / 2)) = w := by
    simp only [w, ← exp_int_mul_pi_I b, ← Complex.exp_add]; congr 1; ring
  have hpre : cexp (π * I * (-((a : ℂ) / 2)) ^ 2 * (τ : ℂ) +
      2 * π * I * (-((a : ℂ) / 2)) * (z + (b : ℂ) / 2)) =
      cexp (2 * π * I * (τ : ℂ) * ((a : ℂ) ^ 2 / 8)) *
        cexp (-(a : ℂ) * π * I * (z + (b : ℂ) / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hshift, PaperLib.UpperHalfPlane.jacobiThetaChar_eq_qPochhammerInf, hw_eq, hpre]

/-- Jacobi triple product formula for `mumfordTheta a b τ z` as a single infinite product over `ℕ`
for all integer characteristics `a, b`. -/
theorem mumfordTheta_eq_tprod (a b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a b τ z =
      cexp (2 * π * I * (τ : ℂ) * ((a : ℂ) ^ 2 / 8)) *
        cexp (-(a : ℂ) * π * I * (z + (b : ℂ) / 2)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)) *
          (1 + (-1 : ℂ) ^ b * cexp (2 * π * I * z) *
            cexp (2 * π * I * (τ : ℂ) * ((n + 1 : ℂ) - ((a : ℂ) + 1) / 2))) *
          (1 + (-1 : ℂ) ^ b * cexp (-2 * π * I * z) *
            cexp (2 * π * I * (τ : ℂ) * ((n + 1 : ℂ) + ((a : ℂ) - 1) / 2))) := by
  let q := cexp (2 * π * I * (τ : ℂ))
  let w := (-1 : ℂ) ^ b * cexp (2 * π * I * z) *
    cexp (2 * π * I * (τ : ℂ) * ((1 - (a : ℂ)) / 2))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  rw [mumfordTheta_eq_qPochhammerInf a b τ z]; change _ = _ * _ * ∏' n : ℕ, _; congr 1
  rw [QSeries.qPochhammerInf_eq_tprod q hq,
    QSeries.qPochhammerInf_eq_tprod (-w) hq,
    QSeries.qPochhammerInf_eq_tprod (-q / w) hq]
  have hm1 := multipliable_one_sub_mul_pow hq q
  have hm2 := multipliable_one_sub_mul_pow hq (-w)
  have hm3 := multipliable_one_sub_mul_pow hq (-q / w)
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  refine tprod_congr fun n ↦ ?_
  have hf2 : 1 - -w * q ^ n = 1 + (-1 : ℂ) ^ b * cexp (2 * π * I * z) *
      cexp (2 * π * I * (τ : ℂ) * ((n + 1 : ℂ) - ((a : ℂ) + 1) / 2)) := by
    rw [neg_mul, sub_neg_eq_add]; congr 1
    simp only [w, q, mul_assoc, ← Complex.exp_natCast_mul]; rw [← Complex.exp_add]; congr 3; ring
  have hf3 : 1 - -q / w * q ^ n = 1 + (-1 : ℂ) ^ b * cexp (-2 * π * I * z) *
      cexp (2 * π * I * (τ : ℂ) * ((n + 1 : ℂ) + ((a : ℂ) - 1) / 2)) := by
    rw [neg_div, neg_mul, sub_neg_eq_add]; congr 1
    have hnegb : ((-1 : ℂ) ^ b)⁻¹ = (-1 : ℂ) ^ b := by rw [← zpow_neg, neg_one_zpow_neg]
    have hq_inv : q / w * q ^ n = (-1 : ℂ) ^ b * cexp (-2 * π * I * z) *
        (cexp (2 * π * I * (τ : ℂ)) * cexp (-(2 * π * I * (τ : ℂ) * ((1 - (a : ℂ)) / 2))) *
          cexp ((n : ℂ) * (2 * π * I * (τ : ℂ)))) := by
      have hz : -(2 * π * I * z) = -2 * π * I * z := by ring
      rw [div_eq_mul_inv]; simp only [w, q, mul_inv, hnegb, ← Complex.exp_neg,
        ← Complex.exp_natCast_mul, hz]; ring
    rw [hq_inv, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  rw [pow_succ', hf2, hf3]

/-- Jacobi triple product formula for `mumfordTheta a b τ z` with `a ∈ {0, 1}`, simplifying
`a ^ 2 / 8` to `a / 8`. -/
theorem mumfordTheta_eq_tprod_of_zero_or_one {a : ℤ} (ha : a = 0 ∨ a = 1) (b : ℤ)
    (τ : ℍ) (z : ℂ) :
    mumfordTheta a b τ z =
      cexp (2 * π * I * (τ : ℂ) * ((a : ℂ) / 8)) *
        cexp (-(a : ℂ) * π * I * (z + (b : ℂ) / 2)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)) *
          (1 + (-1 : ℂ) ^ b * cexp (2 * π * I * z) *
            cexp (2 * π * I * (τ : ℂ) * ((n + 1 : ℂ) - ((a : ℂ) + 1) / 2))) *
          (1 + (-1 : ℂ) ^ b * cexp (-2 * π * I * z) *
            cexp (2 * π * I * (τ : ℂ) * ((n + 1 : ℂ) + ((a : ℂ) - 1) / 2))) := by
  have hsq : (a : ℂ) ^ 2 = (a : ℂ) := by rcases ha with rfl | rfl <;> norm_num
  simpa [hsq] using mumfordTheta_eq_tprod a b τ z

/-- Product formula for the odd Mumford theta function `mumfordTheta 1 1`. -/
theorem mumfordTheta_one_one_eq_tprod (τ : ℍ) (z : ℂ) :
    mumfordTheta 1 1 τ z =
      I * cexp (π * I * (τ : ℂ) / 4) * cexp (π * I * z) *
        (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * (τ : ℂ)) ^ n * cexp (-2 * π * I * z)) *
          (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * I * z)) := by
  let q := cexp (2 * π * I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hneg := mumfordTheta_neg_z 1 1 τ z
  simp only [mul_one, zpow_one, neg_one_mul] at hneg
  have hprod := mumfordTheta_eq_qPochhammerInf 1 1 τ (-z)
  simp only [Int.cast_one, one_pow, zpow_one, sub_self, zero_div, mul_zero,
    Complex.exp_zero, mul_one, neg_one_mul] at hprod
  have hw_eq : -(-cexp (2 * π * I * -z)) = cexp (-2 * π * I * z) := by rw [neg_neg]; congr 1; ring
  have hqw_eq : -q / (-cexp (2 * π * I * -z)) = q * cexp (2 * π * I * z) := by
    rw [neg_div_neg_eq, div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  rw [hw_eq, hqw_eq, QSeries.qPochhammerInf_eq_tprod q hq,
    QSeries.qPochhammerInf_eq_tprod (cexp (-2 * π * I * z)) hq,
    QSeries.qPochhammerInf_eq_tprod (q * cexp (2 * π * I * z)) hq,
    mul_assoc (∏' n : ℕ, (1 - q * q ^ n)),
    ← (multipliable_one_sub_mul_pow hq _).tprod_mul (multipliable_one_sub_mul_pow hq _)] at hprod
  have hexp_half : cexp (-π * I * (-z + 1 / 2)) = -I * cexp (π * I * z) := by
    rw [show -π * I * (-z + 1 / 2) = -(π / 2 * I) + π * I * z by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hp1 : (∏' n : ℕ, (1 - q * q ^ n)) = ∏' n : ℕ, (1 - q ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [pow_succ']
  have hp2 : (∏' n : ℕ, (1 - cexp (-2 * π * I * z) * q ^ n) *
      (1 - q * cexp (2 * π * I * z) * q ^ n)) =
      ∏' n : ℕ, (1 - q ^ n * cexp (-2 * π * I * z)) * (1 - q ^ (n + 1) * cexp (2 * π * I * z)) :=
    tprod_congr fun n ↦ by rw [pow_succ']; ring
  rw [show mumfordTheta 1 1 τ z = -mumfordTheta 1 1 τ (-z) by rw [hneg, neg_neg], hprod,
    show 2 * π * I * (τ : ℂ) * (1 / 8) = π * I * (τ : ℂ) / 4 by ring, hexp_half, hp1, hp2]; ring

/-- Infinite-product expression for the bilateral theta factor in terms of
`extendedMumfordTheta 1 1`. -/
theorem tprod_eq_extendedMumfordTheta_one_one (τ : ℍ) (z t : ℂ) :
    ∏' n : ℕ,
        (1 - cexp (2 * π * I * (τ : ℂ)) ^ n * cexp (-2 * π * I * z)) *
        (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * I * z)) =
      -I * cexp (-2 * π * I * t) * cexp (-π * I * z) * cexp (-π * I * (τ : ℂ) / 4) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) *
        extendedMumfordTheta 1 1 τ z t := by
  have heuler := TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  rw [extendedMumfordTheta_apply, mumfordTheta_one_one_eq_tprod τ z]
  have h1 : cexp (-2 * π * I * t) * cexp (2 * π * I * t) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : cexp (-π * I * z) * cexp (π * I * z) = 1 := by rw [← Complex.exp_add]; simp
  have h3 : cexp (-π * I * (τ : ℂ) / 4) * cexp (π * I * (τ : ℂ) / 4) = 1 := by
    rw [← Complex.exp_add, show -π * I * (τ : ℂ) / 4 + π * I * (τ : ℂ) / 4 = 0 by ring,
      Complex.exp_zero]
  set E := ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))
  set P := ∏' n : ℕ,
    (1 - cexp (2 * π * I * (τ : ℂ)) ^ n * cexp (-2 * π * I * z)) *
    (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * I * z))
  rw [show (-I * cexp (-2 * π * I * t) * cexp (-π * I * z) * cexp (-π * I * (τ : ℂ) / 4) / E) *
      (cexp (2 * π * I * t) * (I * cexp (π * I * (τ : ℂ) / 4) * cexp (π * I * z) * E * P)) =
      ((-I * I) * (cexp (-2 * π * I * t) * cexp (2 * π * I * t)) *
        (cexp (-π * I * z) * cexp (π * I * z)) *
        (cexp (-π * I * (τ : ℂ) / 4) * cexp (π * I * (τ : ℂ) / 4)) * (E / E)) * P by ring,
    h1, h2, h3, div_self heuler]; simp

/-- Infinite-product expression for the bilateral theta factor as a quotient of
`mumfordTheta 1 1` by Dedekind's `eta`. -/
theorem tprod_eq_mumfordTheta_one_one_div_eta (τ : ℍ) (z : ℂ) :
    ∏' n : ℕ,
        (1 - cexp (2 * π * I * (τ : ℂ)) ^ n * cexp (-2 * π * I * z)) *
        (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * I * z)) =
      -I * cexp (-π * I * z) * cexp (-π * I * (τ : ℂ) / 6) / eta (τ : ℂ) *
        mumfordTheta 1 1 τ z := by
  have h := tprod_eq_extendedMumfordTheta_one_one τ z 0
  simp only [mul_zero, Complex.exp_zero, mul_one, extendedMumfordTheta_apply, one_mul] at h
  rw [h, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    ← show cexp (-π * I * (τ : ℂ) / 6) / cexp (2 * π * I * (τ : ℂ) / 24) =
      cexp (-π * I * (τ : ℂ) / 4) by rw [← Complex.exp_sub]; congr 1; ring]; ring

/-! ### 5. Nonvanishing Criteria and Concrete Witnesses -/

/-- General nonvanishing criterion for `mumfordTheta a b τ z`: it is nonzero whenever `z` avoids
the shifted lattice `(ℤ + (1 - a)/2) τ + (ℤ + (1 - b)/2)`. -/
theorem mumfordTheta_ne_zero (a b : ℤ) (τ : ℍ) (z : ℂ)
    (hz : ∀ m n : ℤ,
      z ≠ ((m : ℂ) + (1 - (a : ℂ)) / 2) * (τ : ℂ) + ((n : ℂ) + (1 - (b : ℂ)) / 2)) :
    mumfordTheta a b τ z ≠ 0 := by
  rw [mumfordTheta_eq_jacobiThetaChar, ne_eq, PaperLib.UpperHalfPlane.jacobiThetaChar_eq_zero_iff,
    PeriodPair.mem_lattice]
  rintro ⟨m, n, hmn⟩
  rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  exact hz (m - 1) (n - 1) (by push_cast; linear_combination -hmn)

/-- Nonvanishing criterion for `mumfordTheta 1 1 τ z` off the lattice `ℤ τ + ℤ`. -/
theorem mumfordTheta_one_one_ne_zero (τ : ℍ) (z : ℂ)
    (hz : ∀ m n : ℤ, z ≠ (m : ℂ) * (τ : ℂ) + (n : ℂ)) : mumfordTheta 1 1 τ z ≠ 0 :=
  mumfordTheta_ne_zero 1 1 τ z fun m n h ↦ hz m n (by simpa using h)

/-- Nonvanishing criterion for `mumfordTheta 0 1 τ z` off `(ℤ + 1/2) τ + ℤ`. -/
theorem mumfordTheta_zero_one_ne_zero (τ : ℍ) (z : ℂ)
    (hz : ∀ m n : ℤ, z ≠ ((m : ℂ) + 1 / 2) * (τ : ℂ) + (n : ℂ)) : mumfordTheta 0 1 τ z ≠ 0 :=
  mumfordTheta_ne_zero 0 1 τ z fun m n h ↦ hz m n (by simpa using h)

/-- Nonvanishing criterion for `mumfordTheta 0 0 τ z` off `(ℤ + 1/2) τ + (ℤ + 1/2)`. -/
theorem mumfordTheta_zero_zero_ne_zero (τ : ℍ) (z : ℂ)
    (hz : ∀ m n : ℤ, z ≠ ((m : ℂ) + 1 / 2) * (τ : ℂ) + ((n : ℂ) + 1 / 2)) :
    mumfordTheta 0 0 τ z ≠ 0 :=
  mumfordTheta_ne_zero 0 0 τ z fun m n h ↦ hz m n (by simpa using h)

/-- Nonvanishing criterion for `mumfordTheta 1 0 τ z` off `ℤ τ + (ℤ + 1/2)`. -/
theorem mumfordTheta_one_zero_ne_zero (τ : ℍ) (z : ℂ)
    (hz : ∀ m n : ℤ, z ≠ (m : ℂ) * (τ : ℂ) + ((n : ℂ) + 1 / 2)) : mumfordTheta 1 0 τ z ≠ 0 :=
  mumfordTheta_ne_zero 1 0 τ z fun m n h ↦ hz m n (by simpa using h)

/-- General nonvanishing criterion for `extendedMumfordTheta a b τ z t`. -/
theorem extendedMumfordTheta_ne_zero (a b : ℤ) (τ : ℍ) (z t : ℂ)
    (hz : ∀ m n : ℤ,
      z ≠ ((m : ℂ) + (1 - (a : ℂ)) / 2) * (τ : ℂ) + ((n : ℂ) + (1 - (b : ℂ)) / 2)) :
    extendedMumfordTheta a b τ z t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (mumfordTheta_ne_zero a b τ z hz)

private lemma int_add_half_ne_zero (n : ℤ) : (n : ℝ) + 1 / 2 ≠ 0 := fun h ↦ by
  have h2 : (2 * n + 1 : ℤ) = 0 := by
    exact_mod_cast (by push_cast; linarith : ((2 * n + 1 : ℤ) : ℝ) = 0)
  omega

/-- Non-vacuity witness: `mumfordTheta 0 0` does not vanish at `(I, 0)`. -/
theorem mumfordTheta_zero_zero_I_zero_ne_zero : mumfordTheta 0 0 UpperHalfPlane.I 0 ≠ 0 :=
  mumfordTheta_zero_zero_ne_zero UpperHalfPlane.I 0 fun _ n h ↦
    int_add_half_ne_zero n (by simpa [UpperHalfPlane.coe_I] using (congrArg Complex.re h).symm)

/-- Non-vacuity witness: `mumfordTheta 0 1` does not vanish at `(I, 0)`. -/
theorem mumfordTheta_zero_one_I_zero_ne_zero : mumfordTheta 0 1 UpperHalfPlane.I 0 ≠ 0 :=
  mumfordTheta_zero_one_ne_zero UpperHalfPlane.I 0 fun m _ h ↦
    int_add_half_ne_zero m (by simpa [UpperHalfPlane.coe_I] using (congrArg Complex.im h).symm)

/-- Non-vacuity witness: `mumfordTheta 1 1` does not vanish at `(I, 1/2)`. -/
theorem mumfordTheta_one_one_I_half_ne_zero : mumfordTheta 1 1 UpperHalfPlane.I (1 / 2) ≠ 0 :=
  mumfordTheta_one_one_ne_zero UpperHalfPlane.I (1 / 2) fun _ n h ↦
    int_add_half_ne_zero (-n) <| by
      have hre : (1 / 2 : ℝ) = (n : ℝ) := by
        simpa [UpperHalfPlane.coe_I] using congrArg Complex.re h
      push_cast; linarith

end ModularForm
