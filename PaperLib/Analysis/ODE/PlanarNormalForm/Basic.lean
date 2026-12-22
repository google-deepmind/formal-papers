module

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Planar Hopf Normal Form Linearization, First Lyapunov Coefficient, and Complex Taylor Jets

Normal-form linear algebra, Schwarz permutation symmetry, and directional/complexified Taylor
coefficients for planar autonomous vector fields `f : (ℝ × ℝ) → (ℝ × ℝ)` at a non-degenerate Hopf
equilibrium (`tr J = 0`, `det J = ω^2 > 0`):

1. **Planar Hopf linearization & canonical eigenbasis**: `ODE.IsHopfLinear` (`0 < ω`,
   `J.trace = 0`, `J.det = ω ^ 2`), companion eigenvector `ODE.hopfBasisSecond`, nonvanishing
   determinant `ODE.hopfBasisDet_ne_zero`, dual coordinate functionals `ODE.hopfCoordFst` /
   `ODE.hopfCoordSnd`, and bundled continuous linear equivalence `ODE.hopfBasisEquiv` conjugating
   `ODE.prodMatrixCLM J` to the canonical rotation generator `(X, Y) ↦ (-ω * Y, ω * X)`.
2. **Directional jets & first Lyapunov coefficient**: `ODE.hopfJetFst`, `ODE.hopfJetSnd`, Schwarz
   permutation symmetry `ODE.ContDiffAt.iteratedFDeriv_comp_perm`, mixed directional
   `iteratedDeriv` bridge `ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv`, the Guckenheimer–Holmes
   first Lyapunov coefficient `ODE.firstLyapunovGH` (`Re(c₁)`), the scaled coefficient
   `ODE.firstLyapunovKuznetsov` (`ℓ₁ = 2 * ω * Re(c₁)`), exact quadratic scaling
   `ODE.firstLyapunovGH_smul`, and time-reversal negation `ODE.firstLyapunovGH_neg`.
3. **Complex normal-form Taylor coefficients**: `ODE.hopfComplexTaylorCoeff` (`a_{p,r}`), explicit
   formulas `hopfComplexTaylorCoeff_two_zero` through `hopfComplexTaylorCoeff_three_two`, and exact
   equivalence `ODE.firstLyapunovGH_eq_complex` with `Re(I * a₂₀ * a₁₁) / ω + Re(a₂₁)`.

## Main declarations

* `ODE.IsHopfLinear`, `ODE.hopfBasisSecond`, `ODE.hopfBasisDet`, `ODE.hopfCoordFst`,
  `ODE.hopfCoordSnd`, `ODE.hopfBasisEquiv`, `ODE.hopfBasisEquiv_symm_prodMatrixCLM`.
* `ODE.hopfJetFst`, `ODE.hopfJetSnd`, `ODE.ContDiffAt.iteratedFDeriv_comp_perm`,
  `ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv`, `ODE.firstLyapunovGH`,
  `ODE.firstLyapunovKuznetsov`, `ODE.firstLyapunovGH_smul`, `ODE.firstLyapunovGH_neg`.
* `ODE.hopfComplexTaylorCoeff`, `ODE.hopfComplexTaylorCoeff_eq_zero_of_jets_zero`,
  `ODE.hopfComplexTaylorCoeff_two_zero`, `ODE.hopfComplexTaylorCoeff_one_one`,
  `ODE.hopfComplexTaylorCoeff_zero_two`, `ODE.hopfComplexTaylorCoeff_two_one`,
  `ODE.hopfComplexTaylorCoeff_three_two`, `ODE.firstLyapunovGH_eq_complex`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Matrix Set Topology
open scoped Nat

namespace ODE

/-! ### 1. Planar Hopf Linearization and Canonical Eigenbasis -/

section HopfLinear

/-- A `2 × 2` real matrix `J` is a **planar Hopf linearization** with frequency `ω` if `0 < ω`,
`J.trace = 0`, and `J.det = ω ^ 2`. -/
@[expose] def IsHopfLinear (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) : Prop :=
  0 < ω ∧ J.trace = 0 ∧ J.det = ω ^ 2

theorem isHopfLinear_def (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    IsHopfLinear J ω = (0 < ω ∧ J.trace = 0 ∧ J.det = ω ^ 2) := rfl

@[simp, grind =]
theorem isHopfLinear_iff {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} :
    IsHopfLinear J ω ↔ 0 < ω ∧ J.trace = 0 ∧ J.det = ω ^ 2 := Iff.rfl

/-- Negating a Hopf matrix preserves `IsHopfLinear` with the same frequency `ω`. -/
theorem IsHopfLinear.neg {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hJ : IsHopfLinear J ω) :
    IsHopfLinear (-J) ω := by
  refine ⟨hJ.1, by simp [hJ.2.1], ?_⟩
  rw [Matrix.det_fin_two]
  simpa [Matrix.det_fin_two] using hJ.2.2

/-- **Cayley–Hamilton identity for a Hopf linear operator**: `(L_J)^2 = -ω^2 • id`. -/
theorem prodMatrixCLM_prodMatrixCLM_of_isHopfLinear {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ}
    (hJ : IsHopfLinear J ω) (v : ℝ × ℝ) :
    prodMatrixCLM J (prodMatrixCLM J v) = -(ω ^ 2) • v := by
  have htr : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hJ.2.1
  have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 = ω ^ 2 := by
    simpa [Matrix.det_fin_two] using hJ.2.2
  ext <;> simp only [prodMatrixCLM_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination (J 0 0 * v.1 + J 0 1 * v.2) * htr - v.1 * hdet
  · linear_combination (J 1 0 * v.1 + J 1 1 * v.2) * htr - v.2 * hdet

/-- Canonical companion basis vector `e₂ = ω⁻¹ • L_J e₁` paired with `e₁ : ℝ × ℝ`. -/
@[expose] def hopfBasisSecond (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) : ℝ × ℝ :=
  ω⁻¹ • prodMatrixCLM J e₁

theorem hopfBasisSecond_def (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) :
    hopfBasisSecond J ω e₁ = ω⁻¹ • prodMatrixCLM J e₁ := rfl

@[simp, grind =]
theorem hopfBasisSecond_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) :
    hopfBasisSecond J ω e₁ =
      (ω⁻¹ * (J 0 0 * e₁.1 + J 0 1 * e₁.2), ω⁻¹ * (J 1 0 * e₁.1 + J 1 1 * e₁.2)) := rfl

theorem hopfBasisSecond_smul (J : Matrix (Fin 2) (Fin 2) ℝ) (ω c : ℝ) (e₁ : ℝ × ℝ) :
    hopfBasisSecond J ω (c • e₁) = c • hopfBasisSecond J ω e₁ := by
  rw [hopfBasisSecond_def, map_smul, smul_comm, ← hopfBasisSecond_def]

/-- `L_J e₂ = -ω • e₁` whenever `IsHopfLinear J ω`. -/
theorem prodMatrixCLM_hopfBasisSecond {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ}
    (hJ : IsHopfLinear J ω) (e₁ : ℝ × ℝ) :
    prodMatrixCLM J (hopfBasisSecond J ω e₁) = -ω • e₁ := by
  rw [hopfBasisSecond_def, map_smul, prodMatrixCLM_prodMatrixCLM_of_isHopfLinear hJ, smul_smul]
  congr 1
  field_simp [hJ.1.ne']

/-- `L_J e₁ = ω • e₂` whenever `ω ≠ 0`. -/
theorem prodMatrixCLM_eq_smul_hopfBasisSecond {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ}
    (hω : ω ≠ 0) (e₁ : ℝ × ℝ) :
    prodMatrixCLM J e₁ = ω • hopfBasisSecond J ω e₁ := by
  rw [hopfBasisSecond_def, smul_smul, mul_inv_cancel₀ hω, one_smul]

/-- Determinant `e₁.1 * e₂.2 - e₁.2 * e₂.1` of the canonical Hopf eigenbasis `(e₁, e₂)`. -/
@[expose] def hopfBasisDet (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) : ℝ :=
  e₁.1 * (hopfBasisSecond J ω e₁).2 - e₁.2 * (hopfBasisSecond J ω e₁).1

theorem hopfBasisDet_def (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) :
    hopfBasisDet J ω e₁ =
      e₁.1 * (hopfBasisSecond J ω e₁).2 - e₁.2 * (hopfBasisSecond J ω e₁).1 := rfl

@[simp]
theorem hopfBasisDet_smul (J : Matrix (Fin 2) (Fin 2) ℝ) (ω c : ℝ) (e₁ : ℝ × ℝ) :
    hopfBasisDet J ω (c • e₁) = c ^ 2 * hopfBasisDet J ω e₁ := by
  simp only [hopfBasisDet_def, hopfBasisSecond_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- For a Hopf linear matrix `J` and any nonzero `e₁ : ℝ × ℝ`, the basis `(e₁, hopfBasisSecond)`
has strictly nonzero determinant. -/
theorem hopfBasisDet_ne_zero {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ}
    (hJ : IsHopfLinear J ω) {e₁ : ℝ × ℝ} (he₁ : e₁ ≠ 0) :
    hopfBasisDet J ω e₁ ≠ 0 := by
  have htr : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hJ.2.1
  have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 = ω ^ 2 := by
    simpa [Matrix.det_fin_two] using hJ.2.2
  have hprod : J 0 1 * J 1 0 = -(ω ^ 2 + J 0 0 ^ 2) := by linear_combination -hdet + J 0 0 * htr
  have hJ10 : J 1 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; nlinarith [sq_pos_of_pos hJ.1, sq_nonneg (J 0 0)]
  have hid : J 1 0 * (ω * hopfBasisDet J ω e₁) =
      (J 1 0 * e₁.1 - J 0 0 * e₁.2) ^ 2 + ω ^ 2 * e₁.2 ^ 2 := by
    rw [hopfBasisDet_def, hopfBasisSecond_apply]
    calc
      J 1 0 * (ω * (e₁.1 * (ω⁻¹ * (J 1 0 * e₁.1 + J 1 1 * e₁.2)) -
          e₁.2 * (ω⁻¹ * (J 0 0 * e₁.1 + J 0 1 * e₁.2))))
          = J 1 0 * (e₁.1 * (J 1 0 * e₁.1 + (-J 0 0) * e₁.2) -
              e₁.2 * (J 0 0 * e₁.1 + J 0 1 * e₁.2)) := by
            have hJ11 : J 1 1 = -J 0 0 := by linarith
            rw [hJ11]
            field_simp [hJ.1.ne']
      _ = (J 1 0 * e₁.1 - J 0 0 * e₁.2) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * e₁.2 ^ 2 := by ring
      _ = (J 1 0 * e₁.1 - J 0 0 * e₁.2) ^ 2 + ω ^ 2 * e₁.2 ^ 2 := by rw [hprod]; ring
  intro h0
  rw [h0, mul_zero, mul_zero] at hid
  have h1 : (J 1 0 * e₁.1 - J 0 0 * e₁.2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (J 1 0 * e₁.1 - J 0 0 * e₁.2), sq_nonneg ω, sq_nonneg e₁.2]
  have h2 : ω ^ 2 * e₁.2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (J 1 0 * e₁.1 - J 0 0 * e₁.2), sq_nonneg ω, sq_nonneg e₁.2]
  have he2 : e₁.2 = 0 := by
    rcases mul_eq_zero.mp h2 with hω2 | he2
    · exact absurd (sq_eq_zero_iff.mp hω2) hJ.1.ne'
    · exact sq_eq_zero_iff.mp he2
  rw [he2, mul_zero, sub_zero] at h1
  have he1 : e₁.1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp h1)).resolve_left hJ10
  exact he₁ (Prod.ext he1 he2)

/-- First coordinate functional in the canonical Hopf eigenbasis `(e₁, e₂)`. -/
@[expose] def hopfCoordFst (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ p : ℝ × ℝ) : ℝ :=
  (p.1 * (hopfBasisSecond J ω e₁).2 - p.2 * (hopfBasisSecond J ω e₁).1) / hopfBasisDet J ω e₁

/-- Second coordinate functional in the canonical Hopf eigenbasis `(e₁, e₂)`. -/
@[expose] def hopfCoordSnd (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ p : ℝ × ℝ) : ℝ :=
  (e₁.1 * p.2 - e₁.2 * p.1) / hopfBasisDet J ω e₁

theorem hopfCoordFst_def (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ p : ℝ × ℝ) :
    hopfCoordFst J ω e₁ p =
      (p.1 * (hopfBasisSecond J ω e₁).2 - p.2 * (hopfBasisSecond J ω e₁).1) /
        hopfBasisDet J ω e₁ := rfl

theorem hopfCoordSnd_def (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ p : ℝ × ℝ) :
    hopfCoordSnd J ω e₁ p = (e₁.1 * p.2 - e₁.2 * p.1) / hopfBasisDet J ω e₁ := rfl

@[simp]
theorem hopfCoordFst_smul (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0)
    (e₁ p : ℝ × ℝ) :
    hopfCoordFst J ω (c • e₁) p = c⁻¹ * hopfCoordFst J ω e₁ p := by
  simp only [hopfCoordFst_def, hopfBasisSecond_smul, hopfBasisDet_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  field_simp [hc]

@[simp]
theorem hopfCoordSnd_smul (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0)
    (e₁ p : ℝ × ℝ) :
    hopfCoordSnd J ω (c • e₁) p = c⁻¹ * hopfCoordSnd J ω e₁ p := by
  simp only [hopfCoordSnd_def, hopfBasisDet_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [hc]

/-- Continuous linear map version of `ODE.hopfCoordFst`. -/
@[expose] def hopfCoordFstCLM (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  ((hopfBasisSecond J ω e₁).2 / hopfBasisDet J ω e₁) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ((hopfBasisSecond J ω e₁).1 / hopfBasisDet J ω e₁) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Continuous linear map version of `ODE.hopfCoordSnd`. -/
@[expose] def hopfCoordSndCLM (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  (-(e₁.2 / hopfBasisDet J ω e₁)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (e₁.1 / hopfBasisDet J ω e₁) • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp, grind =]
theorem hopfCoordFstCLM_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ p : ℝ × ℝ) :
    hopfCoordFstCLM J ω e₁ p = hopfCoordFst J ω e₁ p := by
  simp only [hopfCoordFstCLM, hopfCoordFst_def, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

@[simp, grind =]
theorem hopfCoordSndCLM_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ p : ℝ × ℝ) :
    hopfCoordSndCLM J ω e₁ p = hopfCoordSnd J ω e₁ p := by
  simp only [hopfCoordSndCLM, hopfCoordSnd_def, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Bundled continuous linear equivalence `(X, Y) ↦ X • e₁ + Y • hopfBasisSecond J ω e₁`
putting a Hopf matrix `J` into canonical rotation form `[0, -ω; ω, 0]`. -/
@[expose] def hopfBasisEquiv (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (e₁ : ℝ × ℝ)
    (hJ : IsHopfLinear J ω) (he₁ : e₁ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let e₂ := hopfBasisSecond J ω e₁
  let hdet := hopfBasisDet_ne_zero hJ he₁
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ ℝ ℝ |>.smulRight e₁) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ |>.smulRight e₂))
    ((hopfCoordFstCLM J ω e₁).prod (hopfCoordSndCLM J ω e₁))
    (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
      have hdet₁ : e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0 := hdet
      have hdet₂ : e₂.2 * e₁.1 - e₂.1 * e₁.2 ≠ 0 := fun h ↦ hdet₁ (by linear_combination h)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, hopfCoordFstCLM_apply,
        hopfCoordSndCLM_apply, hopfCoordFst_def, hopfCoordSnd_def, hopfBasisDet_def]
      change ((u * e₂.2 - v * e₂.1) / (e₁.1 * e₂.2 - e₁.2 * e₂.1)) • e₁ +
          ((e₁.1 * v - e₁.2 * u) / (e₁.1 * e₂.2 - e₁.2 * e₂.1)) • e₂ = (u, v)
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet₁, hdet₂] <;> ring)
    (ContinuousLinearMap.ext fun ⟨X, Y⟩ ↦ by
      have hdet₁ : e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0 := hdet
      have hdet₂ : e₁.1 * e₂.2 - e₂.1 * e₁.2 ≠ 0 := fun h ↦ hdet₁ (by linear_combination h)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, hopfCoordFstCLM_apply,
        hopfCoordSndCLM_apply, hopfCoordFst_def, hopfCoordSnd_def, hopfBasisDet_def]
      change (((X • e₁ + Y • e₂).1 * e₂.2 - (X • e₁ + Y • e₂).2 * e₂.1) /
          (e₁.1 * e₂.2 - e₁.2 * e₂.1),
        (e₁.1 * (X • e₁ + Y • e₂).2 - e₁.2 * (X • e₁ + Y • e₂).1) /
          (e₁.1 * e₂.2 - e₁.2 * e₂.1)) = (X, Y)
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet₁, hdet₂] <;> ring)

@[simp, grind =]
theorem hopfBasisEquiv_apply {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} {e₁ : ℝ × ℝ}
    (hJ : IsHopfLinear J ω) (he₁ : e₁ ≠ 0) (p : ℝ × ℝ) :
    hopfBasisEquiv J ω e₁ hJ he₁ p = p.1 • e₁ + p.2 • hopfBasisSecond J ω e₁ := rfl

@[simp, grind =]
theorem hopfBasisEquiv_symm_apply {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} {e₁ : ℝ × ℝ}
    (hJ : IsHopfLinear J ω) (he₁ : e₁ ≠ 0) (p : ℝ × ℝ) :
    (hopfBasisEquiv J ω e₁ hJ he₁).symm p =
      (hopfCoordFst J ω e₁ p, hopfCoordSnd J ω e₁ p) := by
  simp [hopfBasisEquiv]

/-- **Canonical Hopf conjugation identity**: in `hopfBasisEquiv`, `prodMatrixCLM J` becomes
`(X, Y) ↦ (-ω * Y, ω * X)`. -/
theorem hopfBasisEquiv_symm_prodMatrixCLM {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} {e₁ : ℝ × ℝ}
    (hJ : IsHopfLinear J ω) (he₁ : e₁ ≠ 0) (X Y : ℝ) :
    (hopfBasisEquiv J ω e₁ hJ he₁).symm
        (prodMatrixCLM J (hopfBasisEquiv J ω e₁ hJ he₁ (X, Y))) =
      (-ω * Y, ω * X) := by
  apply (hopfBasisEquiv J ω e₁ hJ he₁).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hopfBasisEquiv_apply, hopfBasisEquiv_apply,
    map_add, map_smul, map_smul, prodMatrixCLM_eq_smul_hopfBasisSecond hJ.1.ne',
    prodMatrixCLM_hopfBasisSecond hJ]
  ext <;> simp <;> ring

end HopfLinear

/-! ### 2. Directional Jets, Iterated Derivative Bridge, and First Lyapunov Coefficient -/

section FirstLyapunov

/-- Directional `(j, k)`-th derivative projection onto the first coordinate `e₁^*` of the
canonical Hopf eigenbasis `(e₁, hopfBasisSecond J ω e₁)`. -/
@[expose] def hopfJetFst (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : ℝ) (j k : ℕ) : ℝ :=
  hopfCoordFst J ω e₁
    (iteratedFDeriv ℝ (j + k) f p₀ fun i : Fin (j + k) ↦
      if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁)

/-- Directional `(j, k)`-th derivative projection onto the second coordinate `e₂^*` of the
canonical Hopf eigenbasis `(e₁, hopfBasisSecond J ω e₁)`. -/
@[expose] def hopfJetSnd (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : ℝ) (j k : ℕ) : ℝ :=
  hopfCoordSnd J ω e₁
    (iteratedFDeriv ℝ (j + k) f p₀ fun i : Fin (j + k) ↦
      if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁)

theorem hopfJetFst_def (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : ℝ) (j k : ℕ) :
    hopfJetFst f p₀ e₁ J ω j k =
      hopfCoordFst J ω e₁
        (iteratedFDeriv ℝ (j + k) f p₀ fun i : Fin (j + k) ↦
          if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := rfl

theorem hopfJetSnd_def (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : ℝ) (j k : ℕ) :
    hopfJetSnd f p₀ e₁ J ω j k =
      hopfCoordSnd J ω e₁
        (iteratedFDeriv ℝ (j + k) f p₀ fun i : Fin (j + k) ↦
          if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := rfl

@[simp]
theorem hopfJetFst_smul (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0) (j k : ℕ) :
    hopfJetFst f p₀ (c • e₁) J ω j k = c ^ (j + k : ℤ) * c⁻¹ * hopfJetFst f p₀ e₁ J ω j k := by
  rw [hopfJetFst_def, hopfJetFst_def]
  have hvec : (fun i : Fin (j + k) ↦ if (i : ℕ) < j then c • e₁ else hopfBasisSecond J ω (c • e₁)) =
      fun i : Fin (j + k) ↦ c • (if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := by
    funext i
    split_ifs
    · rfl
    · exact hopfBasisSecond_smul J ω c e₁
  rw [hvec, (iteratedFDeriv ℝ (j + k) f p₀).map_smul_univ]
  simp only [Finset.prod_const, Finset.card_fin, hopfCoordFst_smul _ _ hc]
  have hlin : ∀ (r : ℝ) (u : ℝ × ℝ), hopfCoordFst J ω e₁ (r • u) = r * hopfCoordFst J ω e₁ u := by
    intro r u; simp only [hopfCoordFst_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hlin, ← Nat.cast_add j k, zpow_natCast]
  ring

@[simp]
theorem hopfJetSnd_smul (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0) (j k : ℕ) :
    hopfJetSnd f p₀ (c • e₁) J ω j k = c ^ (j + k : ℤ) * c⁻¹ * hopfJetSnd f p₀ e₁ J ω j k := by
  rw [hopfJetSnd_def, hopfJetSnd_def]
  have hvec : (fun i : Fin (j + k) ↦ if (i : ℕ) < j then c • e₁ else hopfBasisSecond J ω (c • e₁)) =
      fun i : Fin (j + k) ↦ c • (if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := by
    funext i
    split_ifs
    · rfl
    · exact hopfBasisSecond_smul J ω c e₁
  rw [hvec, (iteratedFDeriv ℝ (j + k) f p₀).map_smul_univ]
  simp only [Finset.prod_const, Finset.card_fin, hopfCoordSnd_smul _ _ hc]
  have hlin : ∀ (r : ℝ) (u : ℝ × ℝ), hopfCoordSnd J ω e₁ (r • u) = r * hopfCoordSnd J ω e₁ u := by
    intro r u; simp only [hopfCoordSnd_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hlin, ← Nat.cast_add j k, zpow_natCast]
  ring

/-- **Schwarz permutation symmetry of `iteratedFDeriv`**: for any `d : ℕ` and any `C^d` map
`f : E → F` at `x : E`, `iteratedFDeriv ℝ d f x` is invariant under arbitrary coordinate
permutations `σ : Equiv.Perm (Fin d)`. -/
theorem ContDiffAt.iteratedFDeriv_comp_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ (d : WithTop ℕ∞) f x)
    (σ : Equiv.Perm (Fin d)) (m : Fin d → E) :
    iteratedFDeriv ℝ d f x (m ∘ σ) = iteratedFDeriv ℝ d f x m :=
  hf.iteratedFDeriv_comp_perm_of_minSmoothness (by simp) m σ

/-- **Mixed directional `iteratedFDeriv` via nested 1D `iteratedDeriv`**: for any `C^{j+k}` map
`f : E → F`, differentiating `f (p₀ + s • u + t • v)` `k` times in `t` at `0` and `j` times in
`s` at `0` yields `iteratedFDeriv ℝ (j + k) f p₀` applied to `j` copies of `u` and `k` copies of
`v`. -/
theorem iteratedFDeriv_add_smul_eq_iteratedDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k : ℕ} {f : E → F} (hf : ContDiff ℝ (j + k) f) (p₀ u v : E) :
    iteratedFDeriv ℝ (j + k) f p₀ (fun i : Fin (j + k) ↦ if (i : ℕ) < j then u else v) =
      iteratedDeriv j (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ f (p₀ + s • u + t • v)) 0) 0 := by
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_add_left k j)
  have hk_fun : (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ f (p₀ + s • u + t • v)) 0) =
      fun s : ℝ ↦ iteratedFDeriv ℝ k f (p₀ + s • u) (fun _ ↦ v) := by
    funext s
    simpa using (hfk.contDiffAt (x := p₀ + s • u + (0 : ℝ) • v)).iteratedDeriv_comp_add_smul
  rw [hk_fun]
  have hg : ContDiff ℝ j (fun y ↦ iteratedFDeriv ℝ k f y (fun _ ↦ v)) := by
    have hf' : ContDiff ℝ ((j : WithTop ℕ∞) + k) f := by exact_mod_cast hf
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F (fun _ ↦ v)).contDiff.comp
      (hf'.iteratedFDeriv_right le_rfl))
  have hgj : iteratedDeriv j (fun s : ℝ ↦ iteratedFDeriv ℝ k f (p₀ + s • u) (fun _ ↦ v)) 0 =
      iteratedFDeriv ℝ j (fun y ↦ iteratedFDeriv ℝ k f y (fun _ ↦ v)) p₀ (fun _ ↦ u) := by
    simpa using (hg.contDiffAt (x := p₀ + (0 : ℝ) • u)).iteratedDeriv_comp_add_smul
  rw [hgj]
  have hg_eq : (fun y ↦ iteratedFDeriv ℝ k f y (fun _ ↦ v)) =
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn (fun _ : Fin k ↦ v)) f :=
    funext fun y ↦ (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hfk (fun _ ↦ v) y).symm
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg (fun _ ↦ u) p₀, hg_eq,
    ← TauCeti.iteratedFDerivAlong_append,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (by exact_mod_cast hf) _ p₀]
  congr 2
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]
  simp only [List.length_ofFn]
  split_ifs <;> simp

/-- **Guckenheimer–Holmes first Lyapunov coefficient** `Re(c₁)` for a planar vector field `f` at
equilibrium `p₀` with Hopf linearization `J` (`tr J = 0, det J = ω^2`) and eigenbasis
`(e₁, ω⁻¹ L_J e₁)`. -/
@[expose] def firstLyapunovGH (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) : ℝ :=
  let F₂₀ := hopfJetFst f p₀ e₁ J ω 2 0
  let F₁₁ := hopfJetFst f p₀ e₁ J ω 1 1
  let F₀₂ := hopfJetFst f p₀ e₁ J ω 0 2
  let G₂₀ := hopfJetSnd f p₀ e₁ J ω 2 0
  let G₁₁ := hopfJetSnd f p₀ e₁ J ω 1 1
  let G₀₂ := hopfJetSnd f p₀ e₁ J ω 0 2
  let F₃₀ := hopfJetFst f p₀ e₁ J ω 3 0
  let F₁₂ := hopfJetFst f p₀ e₁ J ω 1 2
  let G₂₁ := hopfJetSnd f p₀ e₁ J ω 2 1
  let G₀₃ := hopfJetSnd f p₀ e₁ J ω 0 3
  (1 / 16 : ℝ) * (F₃₀ + F₁₂ + G₂₁ + G₀₃) +
    (1 / (16 * ω)) * (F₁₁ * (F₂₀ + F₀₂) - G₁₁ * (G₂₀ + G₀₂) - F₂₀ * G₂₀ + F₀₂ * G₀₂)

theorem firstLyapunovGH_def (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    firstLyapunovGH f p₀ e₁ J ω =
      (1 / 16 : ℝ) * (hopfJetFst f p₀ e₁ J ω 3 0 + hopfJetFst f p₀ e₁ J ω 1 2 +
          hopfJetSnd f p₀ e₁ J ω 2 1 + hopfJetSnd f p₀ e₁ J ω 0 3) +
        (1 / (16 * ω)) *
          (hopfJetFst f p₀ e₁ J ω 1 1 *
              (hopfJetFst f p₀ e₁ J ω 2 0 + hopfJetFst f p₀ e₁ J ω 0 2) -
            hopfJetSnd f p₀ e₁ J ω 1 1 *
              (hopfJetSnd f p₀ e₁ J ω 2 0 + hopfJetSnd f p₀ e₁ J ω 0 2) -
            hopfJetFst f p₀ e₁ J ω 2 0 * hopfJetSnd f p₀ e₁ J ω 2 0 +
            hopfJetFst f p₀ e₁ J ω 0 2 * hopfJetSnd f p₀ e₁ J ω 0 2) := rfl

/-- Scaled first Lyapunov coefficient `ℓ₁ = 2 * ω * Re(c₁)` relative to the unit-basis `e₁`,
matching `2 * ω⁻¹ * Re(c₁)` in the `ω`-scaled basis `ω • e₁`. -/
@[expose] def firstLyapunovKuznetsov (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) : ℝ :=
  2 * ω * firstLyapunovGH f p₀ e₁ J ω

theorem firstLyapunovKuznetsov_def (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    firstLyapunovKuznetsov f p₀ e₁ J ω = 2 * ω * firstLyapunovGH f p₀ e₁ J ω := rfl

/-- **Eigenbasis scaling law for `ODE.firstLyapunovGH`**: scaling `e₁ ↦ c • e₁` (`c ≠ 0`)
multiplies `firstLyapunovGH` by `c ^ 2`. -/
theorem firstLyapunovGH_smul (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0) :
    firstLyapunovGH f p₀ (c • e₁) J ω = c ^ 2 * firstLyapunovGH f p₀ e₁ J ω := by
  rw [firstLyapunovGH_def, firstLyapunovGH_def]
  simp only [hopfJetFst_smul _ _ _ _ _ hc, hopfJetSnd_smul _ _ _ _ _ hc]
  norm_cast
  field_simp [hc]
  ring

/-- Nonzero scaling `e₁ ↦ c • e₁` (`c ≠ 0`) preserves positivity, negativity, and vanishing of
`ODE.firstLyapunovGH`. -/
theorem firstLyapunovGH_smul_pos_iff (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0) :
    0 < firstLyapunovGH f p₀ (c • e₁) J ω ↔ 0 < firstLyapunovGH f p₀ e₁ J ω := by
  rw [firstLyapunovGH_smul _ _ _ _ _ hc, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hc)]

theorem firstLyapunovGH_smul_neg_iff (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0) :
    firstLyapunovGH f p₀ (c • e₁) J ω < 0 ↔ firstLyapunovGH f p₀ e₁ J ω < 0 := by
  rw [firstLyapunovGH_smul _ _ _ _ _ hc, mul_neg_iff]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ False.elim (hc2.not_gt h1)),
    fun h ↦ Or.inl ⟨hc2, h⟩⟩

theorem firstLyapunovGH_smul_eq_zero_iff (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {c : ℝ} (hc : c ≠ 0) :
    firstLyapunovGH f p₀ (c • e₁) J ω = 0 ↔ firstLyapunovGH f p₀ e₁ J ω = 0 := by
  rw [firstLyapunovGH_smul _ _ _ _ _ hc, mul_eq_zero, or_iff_right (pow_ne_zero 2 hc)]

private lemma card_filter_lt_eq (j k : ℕ) :
    (Finset.univ.filter fun x : Fin (j + k) ↦ (x : ℕ) < j).card = j := by
  refine Finset.card_eq_of_bijective
    (fun m hm ↦ ⟨m, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩)
    (fun ⟨m, hm⟩ h ↦ ⟨m, Finset.mem_filter.mp h |>.2, rfl⟩)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    (fun _ _ _ _ h ↦ by simpa using Fin.ext_iff.mp h)

/-- Negating a vector field `f ↦ -f` and its Hopf linearization `J ↦ -J` reverses the sign of
`ODE.firstLyapunovGH`. -/
theorem firstLyapunovGH_neg (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    firstLyapunovGH (-f) p₀ e₁ (-J) ω = -firstLyapunovGH f p₀ e₁ J ω := by
  have he2 : hopfBasisSecond (-J) ω e₁ = -hopfBasisSecond J ω e₁ := by
    ext <;> simp [hopfBasisSecond_apply] <;> ring
  have hdet : hopfBasisDet (-J) ω e₁ = -hopfBasisDet J ω e₁ := by
    rw [hopfBasisDet_def, hopfBasisDet_def, he2]; simp; ring
  have hcf : ∀ u, hopfCoordFst (-J) ω e₁ u = hopfCoordFst J ω e₁ u := fun u ↦ by
    rw [hopfCoordFst_def, hopfCoordFst_def, he2, hdet]; simp; ring
  have hcs : ∀ u, hopfCoordSnd (-J) ω e₁ u = -hopfCoordSnd J ω e₁ u := fun u ↦ by
    rw [hopfCoordSnd_def, hopfCoordSnd_def, hdet]; ring
  have hjet : ∀ (j k : ℕ),
      iteratedFDeriv ℝ (j + k) (-f) p₀ (fun i : Fin (j + k) ↦
          if (i : ℕ) < j then e₁ else hopfBasisSecond (-J) ω e₁) =
        (-1 : ℝ) ^ (k + 1) • iteratedFDeriv ℝ (j + k) f p₀ (fun i : Fin (j + k) ↦
          if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := by
    intro j k
    rw [iteratedFDeriv_neg]
    have harg : (fun i : Fin (j + k) ↦ if (i : ℕ) < j then e₁ else hopfBasisSecond (-J) ω e₁) =
        fun i : Fin (j + k) ↦
          (if (i : ℕ) < j then (1 : ℝ) else -1) •
            (if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := by
      funext i
      by_cases hi : (i : ℕ) < j <;> simp only [hi, ↓reduceIte, one_smul, neg_one_smul, he2]
    rw [harg, Pi.neg_apply, neg_apply,
      (iteratedFDeriv ℝ (j + k) f p₀).map_smul_univ]
    have hprod : (∏ i : Fin (j + k), if (i : ℕ) < j then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      rw [show (Finset.univ.filter fun x : Fin (j + k) ↦ ¬(x : ℕ) < j) =
          Finset.univ.filter fun x : Fin (j + k) ↦ j ≤ (x : ℕ) from by ext; simp]
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin (j + k) ↦ (x : ℕ) < j)
          (Finset.univ.filter fun x : Fin (j + k) ↦ j ≤ (x : ℕ)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_lt.mpr h2)
      have hunion : (Finset.univ.filter fun x : Fin (j + k) ↦ (x : ℕ) < j) ∪
          (Finset.univ.filter fun x : Fin (j + k) ↦ j ≤ (x : ℕ)) = Finset.univ := by
        ext x; simp [lt_or_ge]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_lt_eq j k] at hsum
      omega
    rw [hprod, ← neg_one_smul ℝ, smul_smul, pow_succ']
  have hF : ∀ j k, hopfJetFst (-f) p₀ e₁ (-J) ω j k =
      (-1 : ℝ) ^ (k + 1) * hopfJetFst f p₀ e₁ J ω j k := by
    intro j k
    rw [hopfJetFst_def, hopfJetFst_def, hjet j k, hcf]
    have hlin : ∀ (r : ℝ) (u : ℝ × ℝ), hopfCoordFst J ω e₁ (r • u) = r * hopfCoordFst J ω e₁ u := by
      intro r u; simp only [hopfCoordFst_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hlin]
  have hG : ∀ j k, hopfJetSnd (-f) p₀ e₁ (-J) ω j k =
      (-1 : ℝ) ^ k * hopfJetSnd f p₀ e₁ J ω j k := by
    intro j k
    rw [hopfJetSnd_def, hopfJetSnd_def, hjet j k, hcs]
    have hlin : ∀ (r : ℝ) (u : ℝ × ℝ), hopfCoordSnd J ω e₁ (r • u) = r * hopfCoordSnd J ω e₁ u := by
      intro r u; simp only [hopfCoordSnd_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hlin, pow_succ]
    ring
  rw [firstLyapunovGH_def, firstLyapunovGH_def]
  simp only [hF, hG]
  norm_num
  ring

end FirstLyapunov

/-! ### 3. Complex Normal Form Taylor Coefficients -/

section ComplexTaylor

/-- Complexified Taylor coefficient `a_{p,r}` of `Z^p * conj(Z)^r` in the planar Hopf coordinate
`Z = X + i Y` (`X e₁ + Y e₂ = Z (e₁/2 - i e₂/2) + conj(Z) (e₁/2 + i e₂/2)`). -/
@[expose] def hopfComplexTaylorCoeff (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (p r : ℕ) : ℂ :=
  (((p ! * r ! : ℕ) : ℂ))⁻¹ *
    ∑ s : Fin (p + r) → Fin 2,
      (∏ k : Fin (p + r),
        if s k = 0 then (1 / 2 : ℂ) else if (k : ℕ) < p then -(Complex.I / 2) else Complex.I / 2) *
      ⟨hopfCoordFst J ω e₁
          (iteratedFDeriv ℝ (p + r) f p₀ fun k : Fin (p + r) ↦
            if s k = 0 then e₁ else hopfBasisSecond J ω e₁),
        hopfCoordSnd J ω e₁
          (iteratedFDeriv ℝ (p + r) f p₀ fun k : Fin (p + r) ↦
            if s k = 0 then e₁ else hopfBasisSecond J ω e₁)⟩

theorem hopfComplexTaylorCoeff_eq_zero_of_iteratedFDeriv_eq_zero
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ}
    {p r : ℕ} (h0 : iteratedFDeriv ℝ (p + r) f p₀ = 0) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω p r = 0 := by
  rw [hopfComplexTaylorCoeff, h0]
  simp [hopfCoordFst_def, hopfCoordSnd_def, show ({ re := (0 : ℝ), im := 0 } : ℂ) = 0 from rfl]

private lemma iteratedFDeriv_hopf_perm {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} {d j k : ℕ} (hf : ContDiffAt ℝ d f p₀)
    (hjk : j + k = d) (s : Fin d → Fin 2)
    (hc : (Finset.univ.filter fun i : Fin d ↦ s i = 0).card = j) :
    (iteratedFDeriv ℝ d f p₀ fun i : Fin d ↦ if s i = 0 then e₁ else hopfBasisSecond J ω e₁) =
      iteratedFDeriv ℝ (j + k) f p₀ (fun i : Fin (j + k) ↦
        if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) := by
  subst hjk
  let A := Finset.univ.filter fun i : Fin (j + k) ↦ s i = 0
  let B := Finset.univ.filter fun i : Fin (j + k) ↦ (i : ℕ) < j
  have hB : B.card = j := card_filter_lt_eq j k
  have hAcB : Aᶜ.card = Bᶜ.card := by
    have hA' := Finset.card_compl_add_card A
    have hB' := Finset.card_compl_add_card B
    have hA_card : A.card = j := hc
    rw [hA_card] at hA'
    rw [hB] at hB'
    omega
  let eA := Finset.equivOfCardEq (hc.trans hB.symm)
  let eAc := Finset.equivOfCardEq hAcB
  classical
  let σ : Equiv.Perm (Fin (j + k)) :=
    { toFun := fun i ↦ if hi : i ∈ A then (eA ⟨i, hi⟩).val else
        (eAc ⟨i, Finset.mem_compl.mpr hi⟩).val
      invFun := fun i ↦ if hi : i ∈ B then (eA.symm ⟨i, hi⟩).val
        else (eAc.symm ⟨i, Finset.mem_compl.mpr hi⟩).val
      left_inv := fun i ↦ by
        by_cases hi : i ∈ A
        · simp [hi, (eA ⟨i, hi⟩).property]
        · have h1 := (eAc ⟨i, Finset.mem_compl.mpr hi⟩).property; simp [hi, Finset.mem_compl.mp h1]
      right_inv := fun i ↦ by
        by_cases hi : i ∈ B
        · simp [hi]
        · have h1 := (eAc.symm ⟨i, Finset.mem_compl.mpr hi⟩).property; simp [hi,
            Finset.mem_compl.mp h1] }
  have hvec : (fun i : Fin (j + k) ↦ if s i = 0 then e₁ else hopfBasisSecond J ω e₁) =
      (fun i : Fin (j + k) ↦ if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁) ∘ σ := by
    funext i
    dsimp only [Function.comp_apply]
    by_cases hi : i ∈ A
    · have hs0 : s i = 0 := (Finset.mem_filter.mp hi).2
      have hb : ((eA ⟨i, hi⟩).val : ℕ) < j := (Finset.mem_filter.mp (eA ⟨i, hi⟩).property).2
      have hσ : (σ i : ℕ) < j := by simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]; exact hb
      simp only [hs0, hσ, ↓reduceIte]
    · have hs0 : s i ≠ 0 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hb : ¬((eAc ⟨i, Finset.mem_compl.mpr hi⟩).val : ℕ) < j := fun h ↦
        (Finset.mem_compl.mp (eAc ⟨i, Finset.mem_compl.mpr hi⟩).property)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hσ : ¬(σ i : ℕ) < j := by simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]; exact hb
      simp only [hs0, hσ, ↓reduceIte]
  rw [hvec]
  exact hf.iteratedFDeriv_comp_perm_of_minSmoothness (by simp) _ σ

private lemma hopfComplexTerm_eq {f : (ℝ × ℝ) → (ℝ × ℝ)} (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) {d j k : ℕ} (hf : ContDiffAt ℝ d f p₀)
    (hjk : j + k = d) (s : Fin d → Fin 2)
    (hc : (Finset.univ.filter fun i : Fin d ↦ s i = 0).card = j) :
    (⟨hopfCoordFst J ω e₁
        (iteratedFDeriv ℝ d f p₀ fun i : Fin d ↦
          if s i = 0 then e₁ else hopfBasisSecond J ω e₁),
      hopfCoordSnd J ω e₁
        (iteratedFDeriv ℝ d f p₀ fun i : Fin d ↦
          if s i = 0 then e₁ else hopfBasisSecond J ω e₁)⟩ : ℂ) =
      ⟨hopfJetFst f p₀ e₁ J ω j k, hopfJetSnd f p₀ e₁ J ω j k⟩ := by
  have h := iteratedFDeriv_hopf_perm (e₁ := e₁) (J := J) (ω := ω) hf hjk s hc
  subst hjk
  rw [hopfJetFst_def, hopfJetSnd_def, h]

/-- Vanishing of all directional `(j, k)`-jets of order `p + r` implies vanishing of the complex
Taylor coefficient `a_{p,r}`. -/
theorem hopfComplexTaylorCoeff_eq_zero_of_jets_zero
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ}
    {p r : ℕ} (hf : ContDiffAt ℝ (p + r) f p₀)
    (hjet : ∀ j k : ℕ, j + k = p + r →
      hopfJetFst f p₀ e₁ J ω j k = 0 ∧ hopfJetSnd f p₀ e₁ J ω j k = 0) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω p r = 0 := by
  rw [hopfComplexTaylorCoeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ ↦ ?_)
  let j := (Finset.univ.filter fun i : Fin (p + r) ↦ s i = 0).card
  have hj_le : j ≤ p + r := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hjk : j + (p + r - j) = p + r := Nat.add_sub_cancel' hj_le
  have hterm := hopfComplexTerm_eq p₀ e₁ J ω hf hjk s rfl
  rw [hterm, (hjet j (p + r - j) hjk).1, (hjet j (p + r - j) hjk).2]
  simp [show ({ re := (0 : ℝ), im := 0 } : ℂ) = 0 from rfl]

private lemma sum_fin_two_fun {α : Type*} [AddCommMonoid α] (g : (Fin 2 → Fin 2) → α) :
    (∑ s : Fin 2 → Fin 2, g s) = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  have heq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 ↦ Fin 2)).symm
    (fun s ↦ g s) (fun p ↦ g (Fin.cons p.1 (fun _ ↦ p.2 0))) (fun s ↦ by
      congr 1; ext i; fin_cases i <;> rfl)
  rw [heq, Fintype.sum_prod_type]
  have heq1 : ∀ a : Fin 2, (∑ x : Fin 1 → Fin 2, g (Fin.cons a fun _ ↦ x 0)) =
      g ![a, 0] + g ![a, 1] := fun a ↦ by
    have h1 := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
      (fun x ↦ g (Fin.cons a fun _ ↦ x 0)) (fun y ↦ g ![a, y]) (fun x ↦ by
        congr 1; ext i; fin_cases i <;> rfl)
    rw [h1, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, heq1]
  abel

private lemma sum_fin_three_fun {α : Type*} [AddCommMonoid α] (g : (Fin 3 → Fin 2) → α) :
    (∑ s : Fin 3 → Fin 2, g s) =
      g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 1, 0] + g ![0, 1, 1] +
      g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 1, 0] + g ![1, 1, 1] := by
  have heq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 ↦ Fin 2)).symm
    (fun s ↦ g s) (fun p ↦ g (Fin.cons p.1 p.2)) (fun s ↦ by
      congr 1; ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have heq2 : ∀ a : Fin 2, (∑ x : Fin 2 → Fin 2, g (Fin.cons a x)) =
      g ![a, 0, 0] + g ![a, 0, 1] + g ![a, 1, 0] + g ![a, 1, 1] := fun a ↦ by
    rw [sum_fin_two_fun]
    have c1 : Fin.cons a ![0, 0] = ![a, 0, 0] := by ext i; fin_cases i <;> rfl
    have c2 : Fin.cons a ![0, 1] = ![a, 0, 1] := by ext i; fin_cases i <;> rfl
    have c3 : Fin.cons a ![1, 0] = ![a, 1, 0] := by ext i; fin_cases i <;> rfl
    have c4 : Fin.cons a ![1, 1] = ![a, 1, 1] := by ext i; fin_cases i <;> rfl
    rw [c1, c2, c3, c4]
  simp only [heq2]
  abel

private lemma prod_fin_three_weight (p : ℕ) (a b c : Fin 2) :
    (∏ k : Fin 3,
        if ![a, b, c] k = 0 then (1 / 2 : ℂ)
        else if (k : ℕ) < p then -(Complex.I / 2) else Complex.I / 2) =
      (if a = 0 then (1 / 2 : ℂ) else if 0 < p then -(Complex.I / 2) else Complex.I / 2) *
      (if b = 0 then (1 / 2 : ℂ) else if 1 < p then -(Complex.I / 2) else Complex.I / 2) *
      (if c = 0 then (1 / 2 : ℂ) else if 2 < p then -(Complex.I / 2) else Complex.I / 2) := by
  rw [Fin.prod_univ_three]
  rfl

private lemma prod_fin_two_weight (p : ℕ) (a b : Fin 2) :
    (∏ k : Fin 2,
        if ![a, b] k = 0 then (1 / 2 : ℂ)
        else if (k : ℕ) < p then -(Complex.I / 2) else Complex.I / 2) =
      (if a = 0 then (1 / 2 : ℂ) else if 0 < p then -(Complex.I / 2) else Complex.I / 2) *
      (if b = 0 then (1 / 2 : ℂ) else if 1 < p then -(Complex.I / 2) else Complex.I / 2) := by
  rw [Fin.prod_univ_two]
  rfl

private lemma card_filter_eq_zero_two (a b : Fin 2) :
    (Finset.univ.filter fun j : Fin 2 ↦ ![a, b] j = 0).card =
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_filter_eq_zero_three (a b c : Fin 2) :
    (Finset.univ.filter fun i : Fin 3 ↦ ![a, b, c] i = 0).card =
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma hopfComplexTaylorCoeff_deg2_aux {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 2 f p₀)
    {p r : ℕ} (hpr : p + r = 2) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω p r =
      (((p ! * r ! : ℕ) : ℂ))⁻¹ *
        ((if 0 < p then (1 / 4 : ℂ) else (1 / 4 : ℂ)) *
          ⟨hopfJetFst f p₀ e₁ J ω 2 0, hopfJetSnd f p₀ e₁ J ω 2 0⟩ +
        (if p = 2 then -(Complex.I / 2) else if p = 1 then 0 else Complex.I / 2) *
          ⟨hopfJetFst f p₀ e₁ J ω 1 1, hopfJetSnd f p₀ e₁ J ω 1 1⟩ +
        (if p = 2 then -(1 / 4 : ℂ) else if p = 1 then (1 / 4 : ℂ) else -(1 / 4 : ℂ)) *
          ⟨hopfJetFst f p₀ e₁ J ω 0 2, hopfJetSnd f p₀ e₁ J ω 0 2⟩) := by
  have hp2 : p = 2 ∨ p = 1 ∨ p = 0 := by omega
  obtain rfl : r = 2 - p := by omega
  rcases hp2 with rfl | rfl | rfl <;>
  · rw [hopfComplexTaylorCoeff]
    change (((_ ! * _ ! : ℕ) : ℂ))⁻¹ * ∑ s : Fin 2 → Fin 2,
        (∏ k : Fin 2,
          if s k = 0 then (1 / 2 : ℂ)
          else if (k : ℕ) < _ then -(Complex.I / 2) else Complex.I / 2) *
        ⟨hopfCoordFst J ω e₁
            (iteratedFDeriv ℝ 2 f p₀ fun k : Fin 2 ↦
              if s k = 0 then e₁ else hopfBasisSecond J ω e₁),
          hopfCoordSnd J ω e₁
            (iteratedFDeriv ℝ 2 f p₀ fun k : Fin 2 ↦
              if s k = 0 then e₁ else hopfBasisSecond J ω e₁)⟩ = _
    rw [sum_fin_two_fun]
    have h00 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 2) (k := 0) rfl ![0, 0] (by decide)
    have h01 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 1) (k := 1) rfl ![0, 1] (by decide)
    have h10 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 1) (k := 1) rfl ![1, 0] (by decide)
    have h11 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 0) (k := 2) rfl ![1, 1] (by decide)
    simp_rw [prod_fin_two_weight]
    rw [h00, h01, h10, h11]
    apply Complex.ext <;> simp <;> norm_num <;> ring

/-- Explicit formula for `a_{2,0}` in terms of `hopfJetFst` and `hopfJetSnd` for `C^2` fields. -/
theorem hopfComplexTaylorCoeff_two_zero {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 2 f p₀) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω 2 0 =
      (1 / 8 : ℂ) * (⟨hopfJetFst f p₀ e₁ J ω 2 0, hopfJetSnd f p₀ e₁ J ω 2 0⟩ -
          ⟨hopfJetFst f p₀ e₁ J ω 0 2, hopfJetSnd f p₀ e₁ J ω 0 2⟩) -
        (Complex.I / 4) * ⟨hopfJetFst f p₀ e₁ J ω 1 1, hopfJetSnd f p₀ e₁ J ω 1 1⟩ := by
  rw [hopfComplexTaylorCoeff_deg2_aux hf (p := 2) (r := 0) rfl]
  norm_num
  ring

/-- Explicit formula for `a_{1,1}` in terms of `hopfJetFst` and `hopfJetSnd` for `C^2` fields. -/
theorem hopfComplexTaylorCoeff_one_one {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 2 f p₀) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω 1 1 =
      (1 / 4 : ℂ) * (⟨hopfJetFst f p₀ e₁ J ω 2 0, hopfJetSnd f p₀ e₁ J ω 2 0⟩ +
          ⟨hopfJetFst f p₀ e₁ J ω 0 2, hopfJetSnd f p₀ e₁ J ω 0 2⟩) := by
  rw [hopfComplexTaylorCoeff_deg2_aux hf (p := 1) (r := 1) rfl]
  norm_num
  ring

/-- Explicit formula for `a_{0,2}` in terms of `hopfJetFst` and `hopfJetSnd` for `C^2` fields. -/
theorem hopfComplexTaylorCoeff_zero_two {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 2 f p₀) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω 0 2 =
      (1 / 8 : ℂ) * (⟨hopfJetFst f p₀ e₁ J ω 2 0, hopfJetSnd f p₀ e₁ J ω 2 0⟩ -
          ⟨hopfJetFst f p₀ e₁ J ω 0 2, hopfJetSnd f p₀ e₁ J ω 0 2⟩) +
        (Complex.I / 4) * ⟨hopfJetFst f p₀ e₁ J ω 1 1, hopfJetSnd f p₀ e₁ J ω 1 1⟩ := by
  rw [hopfComplexTaylorCoeff_deg2_aux hf (p := 0) (r := 2) rfl]
  norm_num
  ring

/-- Explicit formula for `a_{2,1}` in terms of `hopfJetFst` and `hopfJetSnd` for `C^3` fields. -/
theorem hopfComplexTaylorCoeff_two_one {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 3 f p₀) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω 2 1 =
      (1 / 16 : ℂ) *
        (⟨hopfJetFst f p₀ e₁ J ω 3 0, hopfJetSnd f p₀ e₁ J ω 3 0⟩ -
          Complex.I * ⟨hopfJetFst f p₀ e₁ J ω 2 1, hopfJetSnd f p₀ e₁ J ω 2 1⟩ +
          ⟨hopfJetFst f p₀ e₁ J ω 1 2, hopfJetSnd f p₀ e₁ J ω 1 2⟩ -
          Complex.I * ⟨hopfJetFst f p₀ e₁ J ω 0 3, hopfJetSnd f p₀ e₁ J ω 0 3⟩) := by
  rw [hopfComplexTaylorCoeff]
  change (((2 ! * 1! : ℕ) : ℂ))⁻¹ * ∑ s : Fin 3 → Fin 2,
      (∏ k : Fin 3,
        if s k = 0 then (1 / 2 : ℂ)
        else if (k : ℕ) < 2 then -(Complex.I / 2) else Complex.I / 2) *
      ⟨hopfCoordFst J ω e₁
          (iteratedFDeriv ℝ 3 f p₀ fun k : Fin 3 ↦
            if s k = 0 then e₁ else hopfBasisSecond J ω e₁),
        hopfCoordSnd J ω e₁
          (iteratedFDeriv ℝ 3 f p₀ fun k : Fin 3 ↦
            if s k = 0 then e₁ else hopfBasisSecond J ω e₁)⟩ = _
  rw [sum_fin_three_fun]
  have h000 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 3) (k := 0) rfl ![0, 0, 0] (by decide)
  have h001 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 2) (k := 1) rfl ![0, 0, 1] (by decide)
  have h010 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 2) (k := 1) rfl ![0, 1, 0] (by decide)
  have h011 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 1) (k := 2) rfl ![0, 1, 1] (by decide)
  have h100 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 2) (k := 1) rfl ![1, 0, 0] (by decide)
  have h101 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 1) (k := 2) rfl ![1, 0, 1] (by decide)
  have h110 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 1) (k := 2) rfl ![1, 1, 0] (by decide)
  have h111 := hopfComplexTerm_eq p₀ e₁ J ω hf (j := 0) (k := 3) rfl ![1, 1, 1] (by decide)
  simp_rw [prod_fin_three_weight 2]
  rw [h000, h001, h010, h011, h100, h101, h110, h111]
  apply Complex.ext <;> simp <;> ring

/-- Explicit formula for `a_{3,2}` in terms of `hopfJetFst` and `hopfJetSnd` for `C^5` fields. -/
theorem hopfComplexTaylorCoeff_three_two {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 5 f p₀) :
    hopfComplexTaylorCoeff f p₀ e₁ J ω 3 2 =
      (1 / 384 : ℂ) *
        (⟨hopfJetFst f p₀ e₁ J ω 5 0, hopfJetSnd f p₀ e₁ J ω 5 0⟩ -
          Complex.I * ⟨hopfJetFst f p₀ e₁ J ω 4 1, hopfJetSnd f p₀ e₁ J ω 4 1⟩ +
          2 * ⟨hopfJetFst f p₀ e₁ J ω 3 2, hopfJetSnd f p₀ e₁ J ω 3 2⟩ -
          2 * Complex.I * ⟨hopfJetFst f p₀ e₁ J ω 2 3, hopfJetSnd f p₀ e₁ J ω 2 3⟩ +
          ⟨hopfJetFst f p₀ e₁ J ω 1 4, hopfJetSnd f p₀ e₁ J ω 1 4⟩ -
          Complex.I * ⟨hopfJetFst f p₀ e₁ J ω 0 5, hopfJetSnd f p₀ e₁ J ω 0 5⟩) := by
  let Z : ℕ → ℕ → ℂ := fun j k ↦ ⟨hopfJetFst f p₀ e₁ J ω j k, hopfJetSnd f p₀ e₁ J ω j k⟩
  let e : (Fin 3 → Fin 2) × (Fin 2 → Fin 2) ≃ (Fin 5 → Fin 2) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun s ↦ (fun i ↦ s (Fin.castAdd 2 i), fun j ↦ s (Fin.natAdd 3 j))
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (funext fun i ↦ Fin.append_left a b i) (funext fun j ↦ Fin.append_right a b j)
      right_inv := fun s ↦ funext fun i ↦ Fin.addCases
        (fun a ↦ by change Fin.append _ _ (Fin.castAdd 2 a) = _; rw [Fin.append_left])
        (fun b ↦ by change Fin.append _ _ (Fin.natAdd 3 b) = _; rw [Fin.append_right]) i }
  have hsum : ∀ a : Fin 3 → Fin 2, ∀ b : Fin 2 → Fin 2,
      (∏ k : Fin 5,
        if Fin.append a b k = 0 then (1 / 2 : ℂ)
        else if (k : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) *
      ⟨hopfCoordFst J ω e₁
          (iteratedFDeriv ℝ 5 f p₀ fun k ↦
            if Fin.append a b k = 0 then e₁ else hopfBasisSecond J ω e₁),
        hopfCoordSnd J ω e₁
          (iteratedFDeriv ℝ 5 f p₀ fun k ↦
            if Fin.append a b k = 0 then e₁ else hopfBasisSecond J ω e₁)⟩ =
      ((if a 0 = 0 then (1 / 2 : ℂ) else -(Complex.I / 2)) *
        (if a 1 = 0 then (1 / 2 : ℂ) else -(Complex.I / 2)) *
        (if a 2 = 0 then (1 / 2 : ℂ) else -(Complex.I / 2))) *
      ((if b 0 = 0 then (1 / 2 : ℂ) else Complex.I / 2) *
        (if b 1 = 0 then (1 / 2 : ℂ) else Complex.I / 2)) *
      Z ((Finset.univ.filter fun i : Fin 3 ↦ a i = 0).card +
          (Finset.univ.filter fun j : Fin 2 ↦ b j = 0).card)
        (5 - ((Finset.univ.filter fun i : Fin 3 ↦ a i = 0).card +
          (Finset.univ.filter fun j : Fin 2 ↦ b j = 0).card)) := by
    intro a b
    let s₁ : Finset (Fin 5) :=
      (Finset.univ.filter fun i : Fin 3 ↦ a i = 0).map (Fin.castAddEmb 2)
    let s₂ : Finset (Fin 5) :=
      (Finset.univ.filter fun j : Fin 2 ↦ b j = 0).map (Fin.natAddEmb 3)
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      rcases Finset.mem_map.mp hk₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hk₂ with ⟨j, _, hj⟩
      have := congrArg Fin.val hj
      change 3 + (j : ℕ) = (i : ℕ) at this
      omega
    have hfilt : (Finset.univ.filter fun k : Fin 5 ↦ Fin.append a b k = 0) =
        s₁.disjUnion s₂ hdisj := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_disjUnion, s₁, s₂,
        Finset.mem_map]
      constructor
      · intro hk
        refine Fin.addCases
          (motive := fun k ↦ Fin.append a b k = 0 →
            (∃ i, a i = 0 ∧ Fin.castAddEmb 2 i = k) ∨
            ∃ j, b j = 0 ∧ Fin.natAddEmb 3 j = k)
          (fun i hi ↦ Or.inl ⟨i, by rw [Fin.append_left] at hi; exact hi, rfl⟩)
          (fun j hj ↦ Or.inr ⟨j, by rw [Fin.append_right] at hj; exact hj, rfl⟩) k hk
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · change Fin.append a b (Fin.castAdd 2 i) = 0
          rw [Fin.append_left]; exact hi
        · change Fin.append a b (Fin.natAdd 3 j) = 0
          rw [Fin.append_right]; exact hj
    have hcard : (Finset.univ.filter fun k : Fin 5 ↦ Fin.append a b k = 0).card =
        (Finset.univ.filter fun i : Fin 3 ↦ a i = 0).card +
        (Finset.univ.filter fun j : Fin 2 ↦ b j = 0).card := by
      rw [hfilt, Finset.card_disjUnion, Finset.card_map, Finset.card_map]
    have hc_le : (Finset.univ.filter fun i : Fin 3 ↦ a i = 0).card +
        (Finset.univ.filter fun j : Fin 2 ↦ b j = 0).card ≤ 5 := by
      have h1 := (Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun i ↦ a i = 0)).trans_eq
        (Fintype.card_fin 3)
      have h2 := (Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun j ↦ b j = 0)).trans_eq
        (Fintype.card_fin 2)
      omega
    have hterm := hopfComplexTerm_eq p₀ e₁ J ω hf (Nat.add_sub_cancel' hc_le) (Fin.append a b) hcard
    have hw : (∏ k : Fin 5,
        if Fin.append a b k = 0 then (1 / 2 : ℂ)
        else if (k : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) =
        ((if a 0 = 0 then (1 / 2 : ℂ) else -(Complex.I / 2)) *
          (if a 1 = 0 then (1 / 2 : ℂ) else -(Complex.I / 2)) *
          (if a 2 = 0 then (1 / 2 : ℂ) else -(Complex.I / 2))) *
        ((if b 0 = 0 then (1 / 2 : ℂ) else Complex.I / 2) *
          (if b 1 = 0 then (1 / 2 : ℂ) else Complex.I / 2)) := by
      rw [Fin.prod_univ_five]
      have p0 : Fin.append a b 0 = a 0 := Fin.append_left a b 0
      have p1 : Fin.append a b 1 = a 1 := Fin.append_left a b 1
      have p2 : Fin.append a b 2 = a 2 := Fin.append_left a b 2
      have p3 : Fin.append a b 3 = b 0 := Fin.append_right a b 0
      have p4 : Fin.append a b 4 = b 1 := Fin.append_right a b 1
      have hlt0 : (0 : ℕ) < 3 := by omega
      have hlt1 : (1 : ℕ) < 3 := by omega
      have hlt2 : (2 : ℕ) < 3 := by omega
      have hge3 : ¬((3 : ℕ) < 3) := by omega
      have hge4 : ¬((4 : ℕ) < 3) := by omega
      change (if Fin.append a b 0 = 0 then (1 / 2 : ℂ)
          else if (0 : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) *
        (if Fin.append a b 1 = 0 then (1 / 2 : ℂ)
          else if (1 : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) *
        (if Fin.append a b 2 = 0 then (1 / 2 : ℂ)
          else if (2 : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) *
        (if Fin.append a b 3 = 0 then (1 / 2 : ℂ)
          else if (3 : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) *
        (if Fin.append a b 4 = 0 then (1 / 2 : ℂ)
          else if (4 : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) = _
      simp only [p0, p1, p2, p3, p4, hlt0, hlt1, hlt2, hge3, hge4, ↓reduceIte]
      ring
    rw [hterm, hw, mul_assoc]
  rw [hopfComplexTaylorCoeff]
  change (((3! * 2! : ℕ) : ℂ))⁻¹ * ∑ s : Fin 5 → Fin 2,
      (∏ k : Fin 5,
        if s k = 0 then (1 / 2 : ℂ)
        else if (k : ℕ) < 3 then -(Complex.I / 2) else Complex.I / 2) *
      ⟨hopfCoordFst J ω e₁
          (iteratedFDeriv ℝ 5 f p₀ fun k : Fin 5 ↦
            if s k = 0 then e₁ else hopfBasisSecond J ω e₁),
        hopfCoordSnd J ω e₁
          (iteratedFDeriv ℝ 5 f p₀ fun k : Fin 5 ↦
            if s k = 0 then e₁ else hopfBasisSecond J ω e₁)⟩ = _
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [hsum]
  simp_rw [sum_fin_two_fun]
  simp only [sum_fin_three_fun, Matrix.cons_val_zero, Matrix.cons_val_one,
    card_filter_eq_zero_two, card_filter_eq_zero_three]
  norm_num [Z]
  apply Complex.ext <;> simp <;> ring

/-- **Complex-to-real bridge for `ODE.firstLyapunovGH`**: for any `C^3` planar field at `p₀`,
`firstLyapunovGH f p₀ e₁ J ω = (Complex.I * a₂₀ * a₁₁).re / ω + a₂₁.re`. -/
theorem firstLyapunovGH_eq_complex {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 3 f p₀) :
    ((Complex.I * hopfComplexTaylorCoeff f p₀ e₁ J ω 2 0 *
        hopfComplexTaylorCoeff f p₀ e₁ J ω 1 1).re / ω +
      (hopfComplexTaylorCoeff f p₀ e₁ J ω 2 1).re) =
      firstLyapunovGH f p₀ e₁ J ω := by
  rw [hopfComplexTaylorCoeff_two_zero (hf.of_le (by norm_num)),
    hopfComplexTaylorCoeff_one_one (hf.of_le (by norm_num)),
    hopfComplexTaylorCoeff_two_one hf, firstLyapunovGH_def]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.div_ofNat_im]
  norm_num
  ring

end ComplexTaylor

end ODE

end

end
