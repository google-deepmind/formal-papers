module

public import PaperLib.NumberTheory.ModularForms.EpsteinZeta
public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic

/-!
# Planar Lattice Geometry and Harmonic-Gaussian Theta Inversion

This module constructs the planar lattice $\Lambda_z = \mathbb{Z} z + \mathbb{Z} \subset \mathbb{C}$
for $z \in \mathbb{H}$, computes its covolume $\mathrm{Im}(z)$ and dual lattice
$\Lambda_z^\vee = \frac{i}{\mathrm{Im}(z)} \Lambda_z$, establishes the weight-$0$ reduction of
Montoro's normalized real-analytic Eisenstein series to the $2 \times 2$ unimodular Epstein zeta
function of $u_z = y^{-1} \begin{pmatrix} x^2 + y^2 & x \\ x & 1 \end{pmatrix}$, and proves
summability, continuity, self-dual Poisson inversion of weight $2k + 1$, exponential decay, and
strong functional-equation pair packaging for the harmonic-Gaussian theta series
$\Theta_{z, \pm}^{(k)}(t)$.

## Main declarations

- `ModularForm.planarLattice`, `ModularForm.planarBasis`, `ModularForm.planarLatticeEquiv`,
  `ModularForm.covolume_planarLattice`, `ModularForm.mem_dual_planarLattice_iff`,
  `ModularForm.planarLatticeDualEquiv`: the planar lattice $\Lambda_z$ and its dual.
- `ModularForm.epsteinLatticeMatrix`, `ModularForm.epsteinLatticeMatrix_posDef`,
  `ModularForm.det_epsteinLatticeMatrix`, `ModularForm.inv_epsteinLatticeMatrix`,
  `ModularForm.sharpRealAnalyticEisensteinOne_zero_eq_epsteinZeta`: unimodular matrix $u_z$ and
  the weight-$0$ Epstein zeta identity.
- `ModularForm.harmonicThetaPos`, `ModularForm.harmonicThetaNeg`, `ModularForm.harmonicThetaSign`,
  `ModularForm.continuousOn_harmonicThetaSign`, `ModularForm.harmonicThetaSign_inv`,
  `ModularForm.exists_norm_harmonicThetaSign_le_exp`, `ModularForm.harmonicThetaWeakFEPair`,
  `ModularForm.isStrongFEPair_harmonicThetaWeakFEPair`: harmonic-Gaussian theta series, self-dual
  Poisson inversion, exponential decay, and strong functional-equation pairs.

## References

* Michael Montoro, *The Hlawka Zeta Function as a Respectable Object*, arXiv:1810.00382 (2018)
  (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Module Set Submodule UpperHalfPlane
open scoped FourierTransform MatrixGroups Real RealInnerProductSpace SchwartzMap UpperHalfPlane

namespace ModularForm

/-! ### 1. Planar Lattice Invariants and Weight-0 Epstein Reduction -/

/-- The planar lattice `ℤ z + ℤ ⊂ ℂ` attached to `z : ℍ`. -/
def planarLattice (z : ℍ) : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range ![(z : ℂ), (1 : ℂ)])

/-- Definitional equation for `ModularForm.planarLattice`. -/
theorem planarLattice_def (z : ℍ) :
    planarLattice z = Submodule.span ℤ (Set.range ![(z : ℂ), (1 : ℂ)]) :=
  rfl

/-- Coordinate `ℝ`-linear equivalence `(Fin 2 → ℝ) ≃ₗ[ℝ] ℂ` with basis `(z, 1)`. -/
def planarCoordEquiv (z : ℍ) : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)
  map_add' u v := by
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
    ring
  invFun w := ![w.im / z.im, w.re - w.im / z.im * z.re]
  left_inv v := by
    have hz : z.im ≠ 0 := z.im_ne_zero
    ext i
    fin_cases i
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      change v 0 * z.im / z.im = v 0
      field_simp [hz]
    · simp only [Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_im, Complex.mul_im, add_zero]
      change (v 0 * z.re + v 1) - (v 0 * z.im) / z.im * z.re = v 1
      field_simp [hz]
      ring
  right_inv w := by
    have hz : z.im ≠ 0 := z.im_ne_zero
    apply Complex.ext
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      change w.im / z.im * z.re + (w.re - w.im / z.im * z.re) = w.re
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      change w.im / z.im * z.im = w.im
      field_simp [hz]

/-- The `ℝ`-basis `![(z : ℂ), (1 : ℂ)]` of `ℂ` for `z : ℍ`. -/
def planarBasis (z : ℍ) : Basis (Fin 2) ℝ ℂ :=
  (Pi.basisFun ℝ (Fin 2)).map (planarCoordEquiv z)

@[simp]
theorem coe_planarBasis (z : ℍ) : (planarBasis z : Fin 2 → ℂ) = ![(z : ℂ), (1 : ℂ)] := by
  ext i
  fin_cases i <;> simp [planarBasis, planarCoordEquiv]

theorem planarLattice_eq_span_planarBasis (z : ℍ) :
    planarLattice z = Submodule.span ℤ (Set.range (planarBasis z)) := by
  rw [planarLattice_def, coe_planarBasis]

instance instDiscreteTopologyPlanarLattice (z : ℍ) : DiscreteTopology (planarLattice z) := by
  rw [planarLattice_eq_span_planarBasis]
  infer_instance

instance instIsZLatticePlanarLattice (z : ℍ) : IsZLattice ℝ (planarLattice z) :=
  ⟨by
    rw [planarLattice_eq_span_planarBasis]
    exact IsZLattice.span_top (K := ℝ) (L := Submodule.span ℤ (Set.range (planarBasis z)))⟩

/-- The rank of `planarLattice z` over `ℤ` is `2`. -/
theorem rank_planarLattice (z : ℍ) : Module.finrank ℤ (planarLattice z) = 2 := by
  rw [ZLattice.rank ℝ (planarLattice z), Complex.finrank_real_complex]

/-- Characterization of membership in `planarLattice z`. -/
theorem mem_planarLattice_iff (z : ℍ) (w : ℂ) :
    w ∈ planarLattice z ↔ ∃ m n : ℤ, w = (m : ℂ) * (z : ℂ) + (n : ℂ) := by
  rw [planarLattice_eq_span_planarBasis, (planarBasis z).mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    refine ⟨m, n, ?_⟩
    have hsum := ((planarBasis z).sum_repr w).symm
    rw [Fin.sum_univ_two, coe_planarBasis] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.real_smul, ← hm, ← hn, mul_one] at hsum
    exact hsum
  · rintro ⟨m, n, rfl⟩ i
    have hlin : (m : ℂ) * (z : ℂ) + (n : ℂ) =
        (m : ℝ) • planarBasis z 0 + (n : ℝ) • planarBasis z 1 := by
      simp [coe_planarBasis, Complex.real_smul]
    rw [hlin, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self]
    fin_cases i
    · exact ⟨m, by simp⟩
    · exact ⟨n, by simp⟩

/-- Explicit `ℤ`-linear equivalence `(Fin 2 → ℤ) ≃ₗ[ℤ] planarLattice z`. -/
def planarLatticeEquiv (z : ℍ) : (Fin 2 → ℤ) ≃ₗ[ℤ] planarLattice z :=
  ((planarBasis z).restrictScalars ℤ).equivFun.symm.trans
    (LinearEquiv.ofEq _ _ (planarLattice_eq_span_planarBasis z).symm)

@[simp]
theorem coe_planarLatticeEquiv_apply (z : ℍ) (v : Fin 2 → ℤ) :
    (planarLatticeEquiv z v : ℂ) = (v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ) := by
  simp [planarLatticeEquiv, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

/-- The covolume of `planarLattice z` equals `z.im`. -/
@[simp, grind =]
theorem covolume_planarLattice (z : ℍ) : ZLattice.covolume (planarLattice z) = z.im := by
  have hsq : ZLattice.covolume (planarLattice z) ^ 2 = z.im ^ 2 := by
    rw [planarLattice_eq_span_planarBasis, ZLattice.covolume_span_sq_eq_det_gram]
    have hgram : (Matrix.gram ℝ (planarBasis z)).det = z.im ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.gram_apply, coe_planarBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.inner, map_one, one_mul, mul_one, Complex.one_re,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      change (z : ℂ).re * (z : ℂ).re - (z : ℂ).im * -(z : ℂ).im -
          (z : ℂ).re * (z : ℂ).re = z.im ^ 2
      ring_nf
      rfl
    exact hgram
  have hpos1 : 0 ≤ ZLattice.covolume (planarLattice z) :=
    (ZLattice.covolume_pos (planarLattice z) volume).le
  have hpos2 : 0 ≤ z.im := z.im_pos.le
  nlinarith [sq_nonneg (ZLattice.covolume (planarLattice z) - z.im)]

/-- Characterization of membership in the dual lattice of `planarLattice z`:
`Λ_z^∨ = (i / Im(z)) * Λ_z`. -/
theorem mem_dual_planarLattice_iff (z : ℍ) (v : ℂ) :
    v ∈ ZLattice.dual (planarLattice z) ↔
      ∃ w ∈ planarLattice z, v = (Complex.I / (z.im : ℂ)) * w := by
  rw [ZLattice.mem_dual]
  have hz : z.im ≠ 0 := z.im_ne_zero
  constructor
  · intro hv
    have h1 : ∃ n : ℤ, ⟪v, (1 : ℂ)⟫ = (n : ℝ) :=
      hv 1 ((mem_planarLattice_iff z 1).mpr ⟨0, 1, by simp⟩)
    have hz_in : ∃ n : ℤ, ⟪v, (z : ℂ)⟫ = (n : ℝ) :=
      hv (z : ℂ) ((mem_planarLattice_iff z z).mpr ⟨1, 0, by simp⟩)
    obtain ⟨m', hm'⟩ := h1
    obtain ⟨n, hn⟩ := hz_in
    set m : ℤ := -m'
    refine ⟨(m : ℂ) * (z : ℂ) + (n : ℂ), (mem_planarLattice_iff z _).mpr ⟨m, n, rfl⟩, ?_⟩
    have hvre : v.re = -(m : ℝ) := by
      have hre' : ⟪v, (1 : ℂ)⟫ = v.re := by simp [Complex.inner]
      rw [hre'] at hm'
      simp [m, hm']
    have hvim : v.im = ((m : ℝ) * z.re + (n : ℝ)) / z.im := by
      have him' : ⟪v, (z : ℂ)⟫ = v.re * z.re + v.im * z.im := by
        simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        ring
      rw [him', hvre] at hn
      field_simp [hz]
      linarith
    apply Complex.ext
    · simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero, hvre]
      field_simp [hz]
      ring
    · simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero, hvim]
      field_simp [hz]
      ring
  · rintro ⟨w, hw, rfl⟩ u hu
    obtain ⟨m, n, rfl⟩ := (mem_planarLattice_iff z w).mp hw
    obtain ⟨a, b, rfl⟩ := (mem_planarLattice_iff z u).mp hu
    refine ⟨-m * b + n * a, ?_⟩
    simp only [Complex.inner, div_eq_mul_inv, ← Complex.ofReal_inv, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_add, map_intCast, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [hz]
    push_cast
    ring

/-- The `ℤ`-linear equivalence `planarLattice z ≃ₗ[ℤ] ZLattice.dual (planarLattice z)` given by
multiplication by `i / Im(z)`. -/
def planarLatticeDualEquiv (z : ℍ) : planarLattice z ≃ₗ[ℤ] ZLattice.dual (planarLattice z) where
  toFun w := ⟨(Complex.I / (z.im : ℂ)) * w, by
    rw [mem_dual_planarLattice_iff]
    exact ⟨w.val, w.property, rfl⟩⟩
  map_add' w₁ w₂ := Subtype.ext (by simp [mul_add])
  map_smul' n w := Subtype.ext (by simp [zsmul_eq_mul]; ring)
  invFun v := ⟨-((z.im : ℂ) * Complex.I) * v, by
    obtain ⟨w, hw, hvw⟩ := (mem_dual_planarLattice_iff z v.val).mp v.property
    have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    have heq : -((z.im : ℂ) * Complex.I) * v.val = w := by
      rw [hvw]
      field_simp [hz]
      simp [Complex.I_sq]
    rwa [heq]⟩
  left_inv w := by
    apply Subtype.ext
    have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    change -((z.im : ℂ) * Complex.I) * ((Complex.I / (z.im : ℂ)) * w.val) = w.val
    field_simp [hz]
    simp [Complex.I_sq]
  right_inv v := by
    apply Subtype.ext
    have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    change (Complex.I / (z.im : ℂ)) * (-((z.im : ℂ) * Complex.I) * v.val) = v.val
    field_simp [hz]
    simp [Complex.I_sq]

@[simp]
theorem coe_planarLatticeDualEquiv_apply (z : ℍ) (w : planarLattice z) :
    (planarLatticeDualEquiv z w : ℂ) = (Complex.I / (z.im : ℂ)) * (w : ℂ) :=
  rfl

/-- The unimodular symmetric positive definite matrix
`u_z = y⁻¹ • [[x² + y², x], [x, 1]]` attached to `z = x + i y : ℍ`. -/
def epsteinLatticeMatrix (z : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  z.im⁻¹ • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then z.re ^ 2 + z.im ^ 2 else z.re)
    else (if j = 0 then z.re else 1)

/-- Definitional equation for `ModularForm.epsteinLatticeMatrix`. -/
theorem epsteinLatticeMatrix_def (z : ℍ) :
    epsteinLatticeMatrix z = z.im⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then z.re ^ 2 + z.im ^ 2 else z.re)
      else (if j = 0 then z.re else 1) :=
  rfl

@[simp]
theorem epsteinLatticeMatrix_apply_zero_zero (z : ℍ) :
    epsteinLatticeMatrix z 0 0 = (z.re ^ 2 + z.im ^ 2) / z.im := by
  simp [epsteinLatticeMatrix, div_eq_inv_mul]

@[simp]
theorem epsteinLatticeMatrix_apply_zero_one (z : ℍ) :
    epsteinLatticeMatrix z 0 1 = z.re / z.im := by
  simp [epsteinLatticeMatrix, div_eq_inv_mul]

@[simp]
theorem epsteinLatticeMatrix_apply_one_zero (z : ℍ) :
    epsteinLatticeMatrix z 1 0 = z.re / z.im := by
  simp [epsteinLatticeMatrix, div_eq_inv_mul]

@[simp]
theorem epsteinLatticeMatrix_apply_one_one (z : ℍ) :
    epsteinLatticeMatrix z 1 1 = z.im⁻¹ := by
  simp [epsteinLatticeMatrix]

@[simp]
theorem epsteinLatticeMatrix_I : epsteinLatticeMatrix UpperHalfPlane.I = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `epsteinLatticeMatrix z` is symmetric. -/
theorem epsteinLatticeMatrix_transpose (z : ℍ) :
    (epsteinLatticeMatrix z)ᵀ = epsteinLatticeMatrix z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `epsteinLatticeMatrix z` has determinant `1`. -/
@[simp, grind =]
theorem det_epsteinLatticeMatrix (z : ℍ) : (epsteinLatticeMatrix z).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [epsteinLatticeMatrix_apply_zero_zero, epsteinLatticeMatrix_apply_zero_one,
    epsteinLatticeMatrix_apply_one_zero, epsteinLatticeMatrix_apply_one_one]
  have hz : z.im ≠ 0 := z.im_ne_zero
  field_simp [hz]
  ring

/-- The quadratic form of `epsteinLatticeMatrix z` on `v : Fin 2 → ℝ` equals
`‖v 0 * z + v 1‖ ^ 2 / z.im`. -/
theorem epsteinLatticeMatrix_quadratic (z : ℍ) (v : Fin 2 → ℝ) :
    dotProduct v (epsteinLatticeMatrix z *ᵥ v) = ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ 2 / z.im := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epsteinLatticeMatrix_apply_zero_zero,
    epsteinLatticeMatrix_apply_zero_one, epsteinLatticeMatrix_apply_one_zero,
    epsteinLatticeMatrix_apply_one_one, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
    Complex.mul_im, add_zero]
  have hz : z.im ≠ 0 := z.im_ne_zero
  change (v 0 * ((z.re ^ 2 + z.im ^ 2) / z.im * v 0 + z.re / z.im * v 1) +
      v 1 * (z.re / z.im * v 0 + z.im⁻¹ * v 1)) =
    ((v 0 * z.re + v 1) * (v 0 * z.re + v 1) + v 0 * z.im * (v 0 * z.im)) / z.im
  field_simp [hz]
  ring

/-- `epsteinLatticeMatrix z` is symmetric positive definite. -/
theorem epsteinLatticeMatrix_posDef (z : ℍ) : (epsteinLatticeMatrix z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact epsteinLatticeMatrix_transpose z
  · rw [star_trivial, epsteinLatticeMatrix_quadratic]
    have hw : (x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ) ≠ 0 := by
      have hx' : (fun i : Fin 2 ↦ x i) ≠ 0 := hx
      simpa using UpperHalfPlane.linear_ne_zero z hx'
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) z.im_pos

/-- The inverse of `epsteinLatticeMatrix z` satisfies `u_z⁻¹ = Jᵀ u_z J` for
`J = -ModularGroup.S = [[0, 1], [-1, 0]] ∈ SL(2, ℤ)`. -/
theorem inv_epsteinLatticeMatrix (z : ℍ) :
    (epsteinLatticeMatrix z)⁻¹ =
      (((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        epsteinLatticeMatrix z *
        ((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  set J : Matrix (Fin 2) (Fin 2) ℝ :=
    ((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : ((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hJ : J = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := by
    ext i j
    change (((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) = _
    rw [hS]
    fin_cases i <;> fin_cases j <;> simp
  have hmul : epsteinLatticeMatrix z * (Jᵀ * epsteinLatticeMatrix z * J) = 1 := by
    have hz : z.im ≠ 0 := z.im_ne_zero
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        epsteinLatticeMatrix_apply_zero_zero, epsteinLatticeMatrix_apply_zero_one,
        epsteinLatticeMatrix_apply_one_zero, epsteinLatticeMatrix_apply_one_one, Matrix.one_apply,
        Fin.isValue]
      norm_num
      field_simp [hz]
      ring
  exact Matrix.inv_eq_right_inv hmul

/-- On `1 < s.re`, the weight-`0` slice `sharpRealAnalyticEisensteinOne 0 g s` equals the
Epstein zeta function `Matrix.epsteinZeta (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s`. -/
theorem sharpRealAnalyticEisensteinOne_zero_eq_epsteinZeta (g : GL(2, ℝ)⁺) {s : ℂ}
    (hs : 1 < s.re) :
    sharpRealAnalyticEisensteinOne 0 g s =
      Matrix.epsteinZeta (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s := by
  set z : ℍ := g • UpperHalfPlane.I
  have hs' : 1 < (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2).re := by
    have hEq : ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = s := by ring
    rw [hEq]
    exact hs
  rw [sharpRealAnalyticEisensteinOne_def, sharpRealAnalyticEisenstein_eq_tsum 0 hs' g,
    Matrix.epsteinZeta_apply]
  have hpow0 : ((g.val.det : ℝ) : ℂ) ^ (((s - 1 / 2) + (-s + 1 / 2)) / 2) = 1 := by
    have h0 : ((s - 1 / 2) + (-s + 1 / 2)) / 2 = 0 := by ring
    rw [h0, Complex.cpow_zero]
  have hy_eq : ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = s := by ring
  have h2s_eq : -(s - 1 / 2 - (-s + 1 / 2) + 1) = -2 * s := by ring
  rw [hpow0, one_mul, hy_eq, zpow_zero, mul_one, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  rw [zpow_zero, one_mul, h2s_eq, epsteinLatticeMatrix_quadratic]
  have hv_real : (fun i : Fin 2 ↦ (v.val i : ℝ)) ≠ 0 := by
    intro h0
    apply v.property
    ext i
    exact Int.cast_eq_zero.mp (congrFun h0 i)
  have hw_ne : (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ) ≠ 0 := by
    simpa using UpperHalfPlane.linear_ne_zero z hv_real
  have hnorm_pos : 0 < ‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ := norm_pos_iff.mpr hw_ne
  have hy_pos : 0 < z.im := z.im_pos
  have hdiv : ((‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ ^ 2 / z.im : ℝ) : ℂ) ^ (-s) =
      (z.im : ℂ) ^ s * (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (sq_nonneg _),
      Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hy_pos.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg (z.im : ℂ), inv_inv,
      ← Real.rpow_two ‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖,
      ← Complex.cpow_mul_ofReal_nonneg hnorm_pos.le 2 (-s)]
    have hmul_exp : ((2 : ℝ) : ℂ) * (-s) = -2 * s := by push_cast; ring
    rw [hmul_exp, mul_comm]
  change (iwasawaY g : ℂ) ^ s *
      (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s) =
    ((‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ ^ 2 / z.im : ℝ) : ℂ) ^ (-s)
  rw [show iwasawaY g = z.im from rfl, hdiv]

/-! ### 2. Harmonic-Gaussian Theta Series and Self-Dual Poisson Inversion -/

/-- The conjugate-harmonic Gaussian theta series
`Θ_{z,+}^{(k)}(t) = ∑_{v ∈ Λ_z} \bar{v}^{2k} exp(-π t |v|² / Im(z))`. -/
def harmonicThetaPos (z : ℍ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑' v : planarLattice z,
    (star (v : ℂ)) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im)

/-- Definitional equation for `ModularForm.harmonicThetaPos`. -/
theorem harmonicThetaPos_def (z : ℍ) (k : ℕ) (t : ℝ) :
    harmonicThetaPos z k t =
      ∑' v : planarLattice z,
        (star (v : ℂ)) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im) :=
  rfl

/-- The holomorphic-harmonic Gaussian theta series
`Θ_{z,-}^{(k)}(t) = ∑_{v ∈ Λ_z} v^{2k} exp(-π t |v|² / Im(z))`. -/
def harmonicThetaNeg (z : ℍ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑' v : planarLattice z,
    (v : ℂ) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im)

/-- Definitional equation for `ModularForm.harmonicThetaNeg`. -/
theorem harmonicThetaNeg_def (z : ℍ) (k : ℕ) (t : ℝ) :
    harmonicThetaNeg z k t =
      ∑' v : planarLattice z,
        (v : ℂ) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im) :=
  rfl

/-- Unified harmonic-Gaussian theta series selected by orientation `pos : Bool`
(`true` for `\bar{v}^{2k}`, `false` for `v^{2k}`). -/
def harmonicThetaSign (pos : Bool) (z : ℍ) (k : ℕ) (t : ℝ) : ℂ :=
  if pos then harmonicThetaPos z k t else harmonicThetaNeg z k t

@[simp]
theorem harmonicThetaSign_true (z : ℍ) (k : ℕ) (t : ℝ) :
    harmonicThetaSign true z k t = harmonicThetaPos z k t :=
  rfl

@[simp]
theorem harmonicThetaSign_false (z : ℍ) (k : ℕ) (t : ℝ) :
    harmonicThetaSign false z k t = harmonicThetaNeg z k t :=
  rfl

private lemma harmonicGaussian_re_pos (z : ℍ) {t : ℝ} (ht : 0 < t) :
    0 < (((Real.pi * t / z.im : ℝ) : ℂ)).re := by
  simpa using div_pos (mul_pos Real.pi_pos ht) z.im_pos

private lemma complexPowMulGaussian_harmonic_apply (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (w : ℂ) :
    (SchwartzMap.complexPowMulGaussian (harmonicGaussian_re_pos z ht) (2 * k) : ℂ → ℂ) w =
      w ^ (2 * k) * Complex.exp (-Real.pi * t * ‖w‖ ^ 2 / z.im) := by
  rw [SchwartzMap.complexPowMulGaussian_apply]
  congr 2
  push_cast
  ring

private lemma conjComplexPowMulGaussian_harmonic_apply (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (w : ℂ) :
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Complex.conjLIE.toContinuousLinearEquiv
        (SchwartzMap.complexPowMulGaussian (harmonicGaussian_re_pos z ht) (2 * k)) : ℂ → ℂ) w =
      (star w) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖w‖ ^ 2 / z.im) := by
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Complex.conjLIE_apply,
    complexPowMulGaussian_harmonic_apply z k ht, Complex.norm_conj]
  rfl

/-- Absolute summability of `harmonicThetaNeg z k t` for `t > 0`. -/
theorem summable_norm_harmonicThetaNeg (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun v : planarLattice z ↦
      ‖(v : ℂ) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im)‖ := by
  have hlat := ZLattice.summable_norm_poisson_left (planarLattice z)
    (SchwartzMap.complexPowMulGaussian (harmonicGaussian_re_pos z ht) (2 * k)) 0
  refine hlat.congr fun v ↦ ?_
  simp only [zero_add, complexPowMulGaussian_harmonic_apply z k ht]

/-- Summability of `harmonicThetaNeg z k t` for `t > 0`. -/
theorem summable_harmonicThetaNeg (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun v : planarLattice z ↦
      (v : ℂ) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im) :=
  (summable_norm_harmonicThetaNeg z k ht).of_norm

/-- Absolute summability of `harmonicThetaPos z k t` for `t > 0`. -/
theorem summable_norm_harmonicThetaPos (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun v : planarLattice z ↦
      ‖(star (v : ℂ)) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im)‖ := by
  refine (summable_norm_harmonicThetaNeg z k ht).congr fun v ↦ ?_
  simp only [norm_mul, norm_pow, _root_.norm_star]

/-- Summability of `harmonicThetaPos z k t` for `t > 0`. -/
theorem summable_harmonicThetaPos (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun v : planarLattice z ↦
      (star (v : ℂ)) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im) :=
  (summable_norm_harmonicThetaPos z k ht).of_norm

/-- For `1 ≤ k`, the `v = 0` summand of `harmonicThetaPos z k t` vanishes. -/
theorem harmonicThetaPos_eq_tsum_ne_zero (z : ℍ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    harmonicThetaPos z k t =
      ∑' v : {v : planarLattice z // v ≠ 0},
        (star ((v : planarLattice z) : ℂ)) ^ (2 * k) *
          Complex.exp (-Real.pi * t * ‖((v : planarLattice z) : ℂ)‖ ^ 2 / z.im) := by
  rw [harmonicThetaPos_def]
  refine (tsum_subtype_eq_of_support_subset (s := {v : planarLattice z | v ≠ 0}) fun v hv ↦ ?_
    ).symm.trans (tsum_congr fun v ↦ rfl)
  intro hv0
  have h2k : 2 * k ≠ 0 := by omega
  simp [hv0, h2k] at hv

/-- For `1 ≤ k`, the `v = 0` summand of `harmonicThetaNeg z k t` vanishes. -/
theorem harmonicThetaNeg_eq_tsum_ne_zero (z : ℍ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    harmonicThetaNeg z k t =
      ∑' v : {v : planarLattice z // v ≠ 0},
        ((v : planarLattice z) : ℂ) ^ (2 * k) *
          Complex.exp (-Real.pi * t * ‖((v : planarLattice z) : ℂ)‖ ^ 2 / z.im) := by
  rw [harmonicThetaNeg_def]
  refine (tsum_subtype_eq_of_support_subset (s := {v : planarLattice z | v ≠ 0}) fun v hv ↦ ?_
    ).symm.trans (tsum_congr fun v ↦ rfl)
  intro hv0
  have h2k : 2 * k ≠ 0 := by omega
  simp [hv0, h2k] at hv

private lemma harmonicTheta_continuousOn_aux (pos : Bool) (z : ℍ) (k : ℕ) :
    ContinuousOn (harmonicThetaSign pos z k) (Set.Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro t₀ (ht₀ : 0 < t₀)
  have ht1 : 0 < t₀ / 2 := half_pos ht₀
  have hdom : Summable fun v : planarLattice z ↦
      ‖(v : ℂ)‖ ^ (2 * k) * Real.exp (-Real.pi * (t₀ / 2) * ‖(v : ℂ)‖ ^ 2 / z.im) := by
    refine (summable_norm_harmonicThetaNeg z k ht1).congr fun v ↦ ?_
    have hexp_eq :
        (-Real.pi * ((t₀ / 2 : ℝ) : ℂ) * (‖(v : ℂ)‖ : ℂ) ^ 2 / (z.im : ℂ)) =
          ((-Real.pi * (t₀ / 2) * ‖(v : ℂ)‖ ^ 2 / z.im : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, norm_pow, hexp_eq, Complex.norm_exp_ofReal]
  let term : planarLattice z → ℝ → ℂ := fun v s ↦
    (if pos then star (v : ℂ) else (v : ℂ)) ^ (2 * k) *
      Complex.exp (-Real.pi * s * ‖(v : ℂ)‖ ^ 2 / z.im)
  have hfun : harmonicThetaSign pos z k = fun s ↦ ∑' v : planarLattice z, term v s := by
    ext s
    cases pos <;> simp [harmonicThetaPos_def, harmonicThetaNeg_def, term]
  have hcont : ContinuousOn (fun s ↦ ∑' v : planarLattice z, term v s) (Set.Ioi (t₀ / 2)) := by
    refine continuousOn_tsum (fun v ↦ (by fun_prop : Continuous (term v)).continuousOn) hdom
      fun v s (hs : t₀ / 2 < s) ↦ ?_
    have hnorm_if : ‖if pos then star (v : ℂ) else (v : ℂ)‖ = ‖(v : ℂ)‖ := by
      cases pos <;> simp
    have hexp_eq :
        (-Real.pi * (s : ℂ) * (‖(v : ℂ)‖ : ℂ) ^ 2 / (z.im : ℂ)) =
          ((-Real.pi * s * ‖(v : ℂ)‖ ^ 2 / z.im : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp only [term]
    rw [norm_mul, norm_pow, hnorm_if, hexp_eq, Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (norm_nonneg _) _)
    refine div_le_div_of_nonneg_right ?_ z.im_pos.le
    have hpv : 0 ≤ Real.pi * ‖(v : ℂ)‖ ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
    calc -Real.pi * s * ‖(v : ℂ)‖ ^ 2
        = -(Real.pi * ‖(v : ℂ)‖ ^ 2) * s := by ring
      _ ≤ -(Real.pi * ‖(v : ℂ)‖ ^ 2) * (t₀ / 2) := mul_le_mul_of_nonpos_left hs.le (by linarith)
      _ = -Real.pi * (t₀ / 2) * ‖(v : ℂ)‖ ^ 2 := by ring
  rw [hfun]
  exact hcont.continuousAt (isOpen_Ioi.mem_nhds (show t₀ / 2 < t₀ by linarith))

/-- Continuity of `harmonicThetaSign pos z k` on `(0, ∞)`. -/
theorem continuousOn_harmonicThetaSign (pos : Bool) (z : ℍ) (k : ℕ) :
    ContinuousOn (harmonicThetaSign pos z k) (Set.Ioi 0) :=
  harmonicTheta_continuousOn_aux pos z k

/-- Continuity of `harmonicThetaPos z k` on `(0, ∞)`. -/
theorem continuousOn_harmonicThetaPos (z : ℍ) (k : ℕ) :
    ContinuousOn (harmonicThetaPos z k) (Set.Ioi 0) :=
  harmonicTheta_continuousOn_aux true z k

/-- Continuity of `harmonicThetaNeg z k` on `(0, ∞)`. -/
theorem continuousOn_harmonicThetaNeg (z : ℍ) (k : ℕ) :
    ContinuousOn (harmonicThetaNeg z k) (Set.Ioi 0) :=
  harmonicTheta_continuousOn_aux false z k

private lemma harmonicTheta_inv_prefactor (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (w : planarLattice z) :
    let b : ℂ := ((Real.pi * (1 / t) / z.im : ℝ) : ℂ)
    ((Real.pi : ℂ) / b) ^ (2 * k + 1) * (-Complex.I) ^ (2 * k) *
        Complex.exp (-Real.pi ^ 2 *
          ‖((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)‖ ^ 2 / b) =
      (z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) * (z.im : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k *
        Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im) := by
  intro b
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpb : (Real.pi : ℂ) / b = (t : ℂ) * (z.im : ℂ) := by
    simp only [b]
    push_cast
    field_simp [hpi, hy, htC]
  have hpow_pref : ((Real.pi : ℂ) / b) ^ (2 * k + 1) =
      (t : ℂ) ^ (2 * k + 1 : ℂ) * (z.im : ℂ) ^ (2 * k + 1) := by
    rw [hpb, mul_pow, ← Complex.cpow_natCast (t : ℂ) (2 * k + 1)]
    push_cast
    rfl
  have hpow_I : (-Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k := by
    rw [pow_mul]
    norm_num
  have hexp : Complex.exp
      (-Real.pi ^ 2 * ‖((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)‖ ^ 2 /
        b) = Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im) := by
    rw [coe_planarLatticeDualEquiv_apply, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg z.im_pos.le, one_div]
    congr 1
    simp only [b]
    push_cast
    rw [mul_pow, inv_pow]
    field_simp [hpi, hy, htC]
  rw [hpow_pref, hpow_I, hexp, pow_succ (z.im : ℂ) (2 * k)]
  ring

/-- Self-dual Poisson inversion for `harmonicThetaNeg`:
`Θ_{z, -}^{(k)}(1 / t) = t^(2k + 1) * Θ_{z, -}^{(k)}(t)` for `t > 0`. -/
theorem harmonicThetaNeg_inv (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    harmonicThetaNeg z k (1 / t) = (t : ℂ) ^ (2 * k + 1 : ℂ) * harmonicThetaNeg z k t := by
  set b : ℂ := ((Real.pi * (1 / t) / z.im : ℝ) : ℂ)
  have hb : 0 < b.re := harmonicGaussian_re_pos z (one_div_pos.mpr ht)
  let Φ : 𝓢(ℂ, ℂ) := SchwartzMap.complexPowMulGaussian hb (2 * k)
  have hps := SchwartzMap.tsum_eq_tsum_dual_fourier Φ (planarLattice z) 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, covolume_planarLattice] at hps
  have hlhs : (∑' v : planarLattice z, Φ (v : ℂ)) = harmonicThetaNeg z k (1 / t) := by
    rw [harmonicThetaNeg_def]
    exact tsum_congr fun v ↦ complexPowMulGaussian_harmonic_apply z k (one_div_pos.mpr ht) (v : ℂ)
  have hrhs_term : ∀ w : planarLattice z,
      𝓕 (Φ : ℂ → ℂ) ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ) =
        (z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) *
          ((w : ℂ) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im)) := by
    intro w
    have hΦ_coe : (Φ : ℂ → ℂ) = fun u : ℂ ↦ u ^ (2 * k) * Complex.exp (-b * ‖u‖ ^ 2) :=
      funext (SchwartzMap.complexPowMulGaussian_apply hb (2 * k))
    rw [hΦ_coe, TauCeti.fourier_pow_mul_cexp_neg_mul_norm_sq hb (2 * k)]
    have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    have hpow_w : ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ) ^ (2 * k) =
        (-1 : ℂ) ^ k * ((z.im : ℂ) ^ (2 * k))⁻¹ * (w : ℂ) ^ (2 * k) := by
      rw [coe_planarLatticeDualEquiv_apply, mul_pow, div_pow, pow_mul Complex.I 2 k]
      norm_num [div_eq_mul_inv]
    have hpref := harmonicTheta_inv_prefactor z k ht w
    dsimp only at hpref
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((Real.pi : ℂ) / b) ^ (2 * k + 1) * (-Complex.I) ^ (2 * k) *
          ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ) ^ (2 * k) *
          Complex.exp (-Real.pi ^ 2 *
            ‖((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)‖ ^ 2 / b)
        = (((Real.pi : ℂ) / b) ^ (2 * k + 1) * (-Complex.I) ^ (2 * k) *
            Complex.exp (-Real.pi ^ 2 *
              ‖((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)‖ ^ 2 / b)) *
            ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ) ^ (2 * k) := by
          ring
      _ = ((z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) * (z.im : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k *
            Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im)) *
            ((-1 : ℂ) ^ k * ((z.im : ℂ) ^ (2 * k))⁻¹ * (w : ℂ) ^ (2 * k)) := by
          rw [hpref, hpow_w]
      _ = (z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) *
            ((w : ℂ) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im)) *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((z.im : ℂ) ^ (2 * k) * ((z.im : ℂ) ^ (2 * k))⁻¹) := by
          ring
      _ = _ := by
          rw [hsign, mul_inv_cancel₀ (pow_ne_zero (2 * k) hy), mul_one, mul_one]
  have hrhs : (z.im : ℂ)⁻¹ * (∑' m : ZLattice.dual (planarLattice z), 𝓕 (Φ : ℂ → ℂ) m) =
      (t : ℂ) ^ (2 * k + 1 : ℂ) * harmonicThetaNeg z k t := by
    rw [← (planarLatticeDualEquiv z).toEquiv.tsum_eq]
    simp only [LinearEquiv.coe_toEquiv, hrhs_term, tsum_mul_left]
    have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    rw [← harmonicThetaNeg_def]
    field_simp [hy]
  rw [hlhs, hrhs] at hps
  exact hps

/-- Self-dual Poisson inversion for `harmonicThetaPos`:
`Θ_{z, +}^{(k)}(1 / t) = t^(2k + 1) * Θ_{z, +}^{(k)}(t)` for `t > 0`. -/
theorem harmonicThetaPos_inv (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    harmonicThetaPos z k (1 / t) = (t : ℂ) ^ (2 * k + 1 : ℂ) * harmonicThetaPos z k t := by
  set b : ℂ := ((Real.pi * (1 / t) / z.im : ℝ) : ℂ)
  have hb : 0 < b.re := harmonicGaussian_re_pos z (one_div_pos.mpr ht)
  let Φ : 𝓢(ℂ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    Complex.conjLIE.toContinuousLinearEquiv (SchwartzMap.complexPowMulGaussian hb (2 * k))
  have hps := SchwartzMap.tsum_eq_tsum_dual_fourier Φ (planarLattice z) 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, covolume_planarLattice] at hps
  have hlhs : (∑' v : planarLattice z, Φ (v : ℂ)) = harmonicThetaPos z k (1 / t) := by
    rw [harmonicThetaPos_def]
    exact tsum_congr fun v ↦
      conjComplexPowMulGaussian_harmonic_apply z k (one_div_pos.mpr ht) (v : ℂ)
  have hrhs_term : ∀ w : planarLattice z,
      𝓕 (Φ : ℂ → ℂ) ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ) =
        (z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) *
          ((star (w : ℂ)) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im)) := by
    intro w
    have hΦ_coe : (Φ : ℂ → ℂ) =
        fun u : ℂ ↦ starRingEnd ℂ u ^ (2 * k) * Complex.exp (-b * ‖u‖ ^ 2) := by
      ext u
      rw [conjComplexPowMulGaussian_harmonic_apply z k (one_div_pos.mpr ht) u]
      congr 2
      simp only [b]
      push_cast
      ring
    rw [hΦ_coe, TauCeti.fourier_conj_pow_mul_cexp_neg_mul_norm_sq hb (2 * k)]
    have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    have hpow_w :
        (starRingEnd ℂ ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)) ^
            (2 * k) =
          (-1 : ℂ) ^ k * ((z.im : ℂ) ^ (2 * k))⁻¹ * (star (w : ℂ)) ^ (2 * k) := by
      rw [coe_planarLatticeDualEquiv_apply, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
        mul_pow, div_pow, pow_mul (-Complex.I) 2 k]
      norm_num [div_eq_mul_inv]
    have hpref := harmonicTheta_inv_prefactor z k ht w
    dsimp only at hpref
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((Real.pi : ℂ) / b) ^ (2 * k + 1) * (-Complex.I) ^ (2 * k) *
          (starRingEnd ℂ ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)) ^
            (2 * k) *
          Complex.exp (-Real.pi ^ 2 *
            ‖((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)‖ ^ 2 / b)
        = (((Real.pi : ℂ) / b) ^ (2 * k + 1) * (-Complex.I) ^ (2 * k) *
            Complex.exp (-Real.pi ^ 2 *
              ‖((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)‖ ^ 2 / b)) *
            (starRingEnd ℂ ((planarLatticeDualEquiv z w : ZLattice.dual (planarLattice z)) : ℂ)) ^
              (2 * k) := by ring
      _ = ((z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) * (z.im : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k *
            Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im)) *
            ((-1 : ℂ) ^ k * ((z.im : ℂ) ^ (2 * k))⁻¹ * (star (w : ℂ)) ^ (2 * k)) := by
          rw [hpref, hpow_w]
      _ = (z.im : ℂ) * (t : ℂ) ^ (2 * k + 1 : ℂ) *
            ((star (w : ℂ)) ^ (2 * k) * Complex.exp (-Real.pi * t * ‖(w : ℂ)‖ ^ 2 / z.im)) *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((z.im : ℂ) ^ (2 * k) * ((z.im : ℂ) ^ (2 * k))⁻¹) := by
          ring
      _ = _ := by
          rw [hsign, mul_inv_cancel₀ (pow_ne_zero (2 * k) hy), mul_one, mul_one]
  have hrhs : (z.im : ℂ)⁻¹ * (∑' m : ZLattice.dual (planarLattice z), 𝓕 (Φ : ℂ → ℂ) m) =
      (t : ℂ) ^ (2 * k + 1 : ℂ) * harmonicThetaPos z k t := by
    rw [← (planarLatticeDualEquiv z).toEquiv.tsum_eq]
    simp only [LinearEquiv.coe_toEquiv, hrhs_term, tsum_mul_left]
    have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    rw [← harmonicThetaPos_def]
    field_simp [hy]
  rw [hlhs, hrhs] at hps
  exact hps

/-- Self-dual Poisson inversion for `harmonicThetaSign pos z k`:
`Θ_{z, pos}^{(k)}(1 / t) = t^(2k + 1) * Θ_{z, pos}^{(k)}(t)` for `t > 0`. -/
theorem harmonicThetaSign_inv (pos : Bool) (z : ℍ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    harmonicThetaSign pos z k (1 / t) =
      (t : ℂ) ^ (2 * k + 1 : ℂ) * harmonicThetaSign pos z k t := by
  cases pos
  · exact harmonicThetaNeg_inv z k ht
  · exact harmonicThetaPos_inv z k ht

private lemma exists_planarLattice_norm_sq_div_im_ge (z : ℍ) :
    ∃ c > 0, ∀ v : planarLattice z, v ≠ 0 → c ≤ ‖(v : ℂ)‖ ^ 2 / z.im := by
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := (planarCoordEquiv z).symm.toContinuousLinearEquiv
  have hL_pos : 0 < ‖(L : ℂ →L[ℝ] (Fin 2 → ℝ))‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : L (1 : ℂ) = 0 := by
      change (L : ℂ →L[ℝ] (Fin 2 → ℝ)) 1 = 0
      rw [h0, zero_apply]
    exact one_ne_zero (L.injective (h1.trans (map_zero L).symm))
  set c : ℝ := ‖(L : ℂ →L[ℝ] (Fin 2 → ℝ))‖⁻¹ ^ 2 / z.im
  refine ⟨c, div_pos (sq_pos_of_pos (inv_pos.mpr hL_pos)) z.im_pos, fun v hv ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ := (mem_planarLattice_iff z v.val).mp v.property
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not] at h
    apply hv
    apply Subtype.ext
    simp [hmn, h.1, h.2]
  have hLv : L v.val = ![(m : ℝ), (n : ℝ)] := by
    apply (planarCoordEquiv z).injective
    rw [show (planarCoordEquiv z) (L v.val) =
        v.val from (planarCoordEquiv z).apply_symm_apply v.val]
    simpa [planarCoordEquiv] using hmn
  have hnorm_ge_one : 1 ≤ ‖L v.val‖ := by
    rw [hLv, Pi.norm_def]
    rcases hmn_ne with hm | hn
    · have hm1 : (1 : ℝ) ≤ ‖(m : ℝ)‖ := by
        rw [Real.norm_eq_abs]
        exact_mod_cast Int.one_le_abs hm
      exact hm1.trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i : Fin 2 ↦ ‖![(m : ℝ), (n : ℝ)] i‖₊) (Finset.mem_univ 0)))
    · have hn1 : (1 : ℝ) ≤ ‖(n : ℝ)‖ := by
        rw [Real.norm_eq_abs]
        exact_mod_cast Int.one_le_abs hn
      exact hn1.trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i : Fin 2 ↦ ‖![(m : ℝ), (n : ℝ)] i‖₊) (Finset.mem_univ 1)))
  have hle : 1 ≤ ‖(v : ℂ)‖ * ‖(L : ℂ →L[ℝ] (Fin 2 → ℝ))‖ := by
    rw [mul_comm]
    exact hnorm_ge_one.trans ((L : ℂ →L[ℝ] (Fin 2 → ℝ)).le_opNorm v.val)
  have hinv : ‖(L : ℂ →L[ℝ] (Fin 2 → ℝ))‖⁻¹ ≤ ‖(v : ℂ)‖ :=
    (inv_le_iff_one_le_mul₀ hL_pos).mpr hle
  have hsq : ‖(L : ℂ →L[ℝ] (Fin 2 → ℝ))‖⁻¹ ^ 2 ≤ ‖(v : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hL_pos.le) hinv 2
  exact div_le_div_of_nonneg_right hsq z.im_pos.le

/-- Exponential decay of `harmonicThetaSign pos z k t` as `t → ∞` (for `1 ≤ k`):
there exist `c > 0` and `C > 0` such that `‖Θ(t)‖ ≤ C * exp (-π * c / 2 * t)` for all `t ≥ 1`. -/
theorem exists_norm_harmonicThetaSign_le_exp (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      ‖harmonicThetaSign pos z k t‖ ≤ C * Real.exp (-Real.pi * c / 2 * t) := by
  obtain ⟨c, hc_pos, hc_lb⟩ := exists_planarLattice_norm_sq_div_im_ge z
  set C : ℝ := ∑' v : {v : planarLattice z // v ≠ 0},
    ‖((v : planarLattice z) : ℂ)‖ ^ (2 * k) *
      Real.exp (-Real.pi * ‖((v : planarLattice z) : ℂ)‖ ^ 2 / (2 * z.im))
  have hC_sum : Summable fun v : {v : planarLattice z // v ≠ 0} ↦
      ‖((v : planarLattice z) : ℂ)‖ ^ (2 * k) *
        Real.exp (-Real.pi * ‖((v : planarLattice z) : ℂ)‖ ^ 2 / (2 * z.im)) := by
    have hsum := (summable_norm_harmonicThetaNeg z k (by norm_num : (0 : ℝ) < 1 / 2)).subtype
      (· ≠ 0)
    refine hsum.congr fun v ↦ ?_
    dsimp only [Function.comp_apply]
    have hexp_eq :
        (-Real.pi * ((1 / 2 : ℝ) : ℂ) * (‖((v : planarLattice z) : ℂ)‖ : ℂ) ^ 2 / (z.im : ℂ)) =
          ((-Real.pi * ‖((v : planarLattice z) : ℂ)‖ ^ 2 / (2 * z.im) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, norm_pow, hexp_eq, Complex.norm_exp_ofReal]
  have h1_mem : (1 : ℂ) ∈ planarLattice z := (mem_planarLattice_iff z 1).mpr ⟨0, 1, by simp⟩
  have h1_ne : (⟨(1 : ℂ), h1_mem⟩ : planarLattice z) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Subtype.val h0)
  have hC_pos : 0 < C := by
    refine hC_sum.tsum_pos (fun v ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
      ⟨⟨(1 : ℂ), h1_mem⟩, h1_ne⟩ ?_
    simp only [norm_one, one_pow, one_mul, Real.exp_pos]
  refine ⟨c, hc_pos, C, hC_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htheta_eq : harmonicThetaSign pos z k t =
      ∑' v : {v : planarLattice z // v ≠ 0},
        (if pos then star ((v.val : ℂ)) else (v.val : ℂ)) ^ (2 * k) *
          Complex.exp (-Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im) := by
    cases pos
    · exact harmonicThetaNeg_eq_tsum_ne_zero z hk t
    · exact harmonicThetaPos_eq_tsum_ne_zero z hk t
  have hnorm_sum : Summable fun v : {v : planarLattice z // v ≠ 0} ↦
      ‖(if pos then star ((v.val : ℂ)) else (v.val : ℂ)) ^ (2 * k) *
        Complex.exp (-Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im)‖ := by
    cases pos
    · exact (summable_norm_harmonicThetaNeg z k ht_pos).subtype (· ≠ 0)
    · exact (summable_norm_harmonicThetaPos z k ht_pos).subtype (· ≠ 0)
  have hle_term : ∀ v : {v : planarLattice z // v ≠ 0},
      ‖(if pos then star ((v.val : ℂ)) else (v.val : ℂ)) ^ (2 * k) *
          Complex.exp (-Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im)‖ ≤
        (‖(v.val : ℂ)‖ ^ (2 * k) *
          Real.exp (-Real.pi * ‖(v.val : ℂ)‖ ^ 2 / (2 * z.im))) *
          Real.exp (-Real.pi * c / 2 * t) := by
    intro v
    have hnorm_if : ‖if pos then star (v.val : ℂ) else (v.val : ℂ)‖ = ‖(v.val : ℂ)‖ := by
      cases pos <;> simp
    have hexp_eq :
        (-Real.pi * (t : ℂ) * (‖(v.val : ℂ)‖ : ℂ) ^ 2 / (z.im : ℂ)) =
          ((-Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, norm_pow, hnorm_if, hexp_eq, Complex.norm_exp_ofReal,
      mul_assoc (‖(v.val : ℂ)‖ ^ (2 * k))]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc_v : c ≤ ‖(v.val : ℂ)‖ ^ 2 / z.im := hc_lb v.val v.property
    have hhalf : t / 2 ≤ t - 1 / 2 := by linarith
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hcomb : Real.pi * (t / 2) * c ≤ Real.pi * (t - 1 / 2) * (‖(v.val : ℂ)‖ ^ 2 / z.im) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hhalf hpi) hc_v hc_pos.le
        (mul_nonneg hpi (sub_nonneg.mpr (by linarith)))
    have hz : z.im ≠ 0 := z.im_ne_zero
    have hsplit : -Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im =
        -Real.pi * ‖(v.val : ℂ)‖ ^ 2 / (2 * z.im) +
          -(Real.pi * (t - 1 / 2) * (‖(v.val : ℂ)‖ ^ 2 / z.im)) := by
      field_simp [hz]
      ring
    rw [hsplit]
    linarith
  calc ‖harmonicThetaSign pos z k t‖
      = ‖∑' v : {v : planarLattice z // v ≠ 0},
          (if pos then star ((v.val : ℂ)) else (v.val : ℂ)) ^ (2 * k) *
            Complex.exp (-Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im)‖ := by rw [htheta_eq]
    _ ≤ ∑' v : {v : planarLattice z // v ≠ 0},
          ‖(if pos then star ((v.val : ℂ)) else (v.val : ℂ)) ^ (2 * k) *
            Complex.exp (-Real.pi * t * ‖(v.val : ℂ)‖ ^ 2 / z.im)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' v : {v : planarLattice z // v ≠ 0},
          (‖(v.val : ℂ)‖ ^ (2 * k) *
            Real.exp (-Real.pi * ‖(v.val : ℂ)‖ ^ 2 / (2 * z.im))) *
            Real.exp (-Real.pi * c / 2 * t) :=
        hnorm_sum.tsum_le_tsum hle_term (hC_sum.mul_right _)
    _ = C * Real.exp (-Real.pi * c / 2 * t) := tsum_mul_right

/-- Super-polynomial decay of `harmonicThetaSign pos z k t` as `t → ∞` (for `1 ≤ k`). -/
theorem harmonicThetaSign_isBigO_atTop (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    harmonicThetaSign pos z k =O[atTop] (· ^ r) := by
  obtain ⟨c, hc_pos, C, _, hbd⟩ := exists_norm_harmonicThetaSign_le_exp pos z hk
  have hO : harmonicThetaSign pos z k =O[atTop] fun t : ℝ ↦ Real.exp (-(Real.pi * c / 2) * t) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_div, neg_mul] using hbd t ht
  exact hO.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

/-- Packaging `(harmonicThetaSign pos z k, harmonicThetaSign pos z k)` as a self-dual
`WeakFEPair` of weight `2k + 1`, root number `1`, and constant terms `0` for `1 ≤ k`. -/
def harmonicThetaWeakFEPair (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) : WeakFEPair ℂ where
  f := harmonicThetaSign pos z k
  g := harmonicThetaSign pos z k
  k := ((2 * k + 1 : ℕ) : ℝ)
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := by exact (continuousOn_harmonicThetaSign pos z k).locallyIntegrableOn measurableSet_Ioi
  hg_int := by exact (continuousOn_harmonicThetaSign pos z k).locallyIntegrableOn measurableSet_Ioi
  hk := by positivity
  hε := one_ne_zero
  h_feq t ht := by
    have ht' : 0 < t := ht
    have hpow : (((t ^ ((2 * k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = (t : ℂ) ^ (2 * k + 1 : ℂ) := by
      rw [Real.rpow_natCast, Complex.ofReal_pow, ← Complex.cpow_natCast]
      push_cast
      rfl
    rw [one_mul, smul_eq_mul, hpow]
    exact harmonicThetaSign_inv pos z k ht'
  hf_top r := by
    simpa only [sub_zero] using harmonicThetaSign_isBigO_atTop pos z hk r
  hg_top r := by
    simpa only [sub_zero] using harmonicThetaSign_isBigO_atTop pos z hk r

@[simp]
theorem harmonicThetaWeakFEPair_f (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    (harmonicThetaWeakFEPair pos z hk).f = harmonicThetaSign pos z k := rfl

@[simp]
theorem harmonicThetaWeakFEPair_g (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    (harmonicThetaWeakFEPair pos z hk).g = harmonicThetaSign pos z k := rfl

@[simp]
theorem harmonicThetaWeakFEPair_k (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    (harmonicThetaWeakFEPair pos z hk).k = 2 * (k : ℝ) + 1 := by
  simp [harmonicThetaWeakFEPair]

@[simp]
theorem harmonicThetaWeakFEPair_ε (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    (harmonicThetaWeakFEPair pos z hk).ε = 1 := rfl

@[simp]
theorem harmonicThetaWeakFEPair_f₀ (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    (harmonicThetaWeakFEPair pos z hk).f₀ = 0 := rfl

@[simp]
theorem harmonicThetaWeakFEPair_g₀ (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    (harmonicThetaWeakFEPair pos z hk).g₀ = 0 := rfl

/-- `harmonicThetaWeakFEPair pos z hk` is a strong functional-equation pair. -/
theorem isStrongFEPair_harmonicThetaWeakFEPair (pos : Bool) (z : ℍ) {k : ℕ} (hk : 1 ≤ k) :
    IsStrongFEPair (harmonicThetaWeakFEPair pos z hk) where
  hf₀ := rfl
  hg₀ := rfl

end ModularForm
