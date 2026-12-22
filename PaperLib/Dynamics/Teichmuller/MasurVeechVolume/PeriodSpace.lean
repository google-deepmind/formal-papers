module

public import PaperLib.Dynamics.Teichmuller.PeriodCoordinate
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Lattice-Normalized Period Space, Marking Changes, and Diagonal Real Actions

Lattice-normalized Lebesgue measure on the period space `Fin d → ℂ`, covolume `1` of the Gaussian
period lattice `(ℤ ⊕ iℤ)^d`, marking-change `GL_d(ℤ)` invariance, diagonal `GL_2^+(ℝ)` Haar
scaling, and `SL(2, ℝ)` measure preservation on both `Fin d → ℂ` and torus period pairs `ℂ × ℂ`.

## Main declarations

* `Dynamics.gaussianPeriodBasis`, `Dynamics.volume_periodLatticeFundDomain`,
  `Dynamics.volumeReal_periodLatticeFundDomain`.
* `Dynamics.periodMarkingAct`, `Dynamics.periodMarkingLinearEquiv`,
  `Dynamics.periodRealMatAct`, `Dynamics.periodRealMatAct_periodMarkingAct`,
  `Dynamics.torusRealMatAct`.
* `Dynamics.volume_image_periodMarkingAct`, `Dynamics.measurePreserving_periodMarkingAct`,
  `Dynamics.volume_image_periodRealMatAct`, `Dynamics.map_volume_periodRealMatAct`,
  `Dynamics.measurePreserving_periodRealMatAct_sl2`, `Dynamics.volume_image_torusRealMatAct`,
  `Dynamics.measurePreserving_torusRealMatAct_sl2`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Measure Set
open scoped ENNReal MatrixGroups

namespace Dynamics

/-! ### Lattice-normalized period space, marking changes, and diagonal real actions -/

section PeriodSpace

/-- Standard `ℤ`-basis `(1, i)^d` of the Gaussian period lattice `(ℤ ⊕ iℤ)^d` in `Fin d → ℂ`. -/
def gaussianPeriodBasis (d : ℕ) : Module.Basis ((_ : Fin d) × Fin 2) ℝ (Fin d → ℂ) :=
  Pi.basis fun _ : Fin d ↦ Complex.basisOneI

/-- Definitional unfolding of `Dynamics.gaussianPeriodBasis`. -/
theorem gaussianPeriodBasis_def (d : ℕ) :
    gaussianPeriodBasis d = Pi.basis fun _ : Fin d ↦ Complex.basisOneI :=
  rfl

/-- Standard `2d`-dimensional Lebesgue measure on `Fin d → ℂ` assigns covolume `1` to the
fundamental domain of the Gaussian period lattice `(ℤ ⊕ iℤ)^d`. -/
theorem volume_periodLatticeFundDomain (d : ℕ) :
    volume (ZSpan.fundamentalDomain (gaussianPeriodBasis d)) = 1 := by
  have h1 : (volume : Measure ℂ) (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
    have hrect : ZSpan.fundamentalDomain Complex.basisOneI =
        Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
      ext z
      rw [ZSpan.mem_fundamentalDomain, mem_preimage, Complex.measurableEquivRealProd_apply,
        mem_prod, Fin.forall_fin_two]
      have hrepr := congrFun (Complex.coe_basisOneI_repr z)
      have h0 : Complex.basisOneI.repr z 0 = z.re := hrepr 0
      have h1' : Complex.basisOneI.repr z 1 = z.im := hrepr 1
      rw [h0, h1']
    rw [hrect, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]
  rw [gaussianPeriodBasis_def, ZSpan.fundamentalDomain_pi_basis, volume_pi, Measure.pi_pi]
  simp [h1]

/-- Real-valued Lebesgue covolume `1` of the Gaussian period lattice `(ℤ ⊕ iℤ)^d` in `Fin d → ℂ`. -/
theorem volumeReal_periodLatticeFundDomain (d : ℕ) :
    volume.real (ZSpan.fundamentalDomain (gaussianPeriodBasis d)) = 1 := by
  rw [Measure.real, volume_periodLatticeFundDomain, ENNReal.toReal_one]

/-- Marking-change action of `P ∈ GL_d(ℤ)` on the period space `Fin d → ℂ`, defined by
`(P ⋆ z)_j = ∑ k, P_{j k} z_k`. -/
def periodMarkingAct {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : Fin d → ℂ) :
    Fin d → ℂ :=
  fun j ↦ ∑ k : Fin d, ((P : Matrix (Fin d) (Fin d) ℤ) j k : ℂ) * z k

/-- Definitional unfolding of `Dynamics.periodMarkingAct`. -/
theorem periodMarkingAct_def {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : Fin d → ℂ) :
    periodMarkingAct P z =
      fun j ↦ ∑ k : Fin d, ((P : Matrix (Fin d) (Fin d) ℤ) j k : ℂ) * z k :=
  rfl

/-- Coordinatewise evaluation of the marking-change action `Dynamics.periodMarkingAct`. -/
@[simp, grind =]
theorem periodMarkingAct_apply {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : Fin d → ℂ)
    (j : Fin d) :
    periodMarkingAct P z j = ∑ k : Fin d, ((P : Matrix (Fin d) (Fin d) ℤ) j k : ℂ) * z k :=
  rfl

/-- The identity matrix in `GL_d(ℤ)` acts trivially via `Dynamics.periodMarkingAct`. -/
@[simp, grind =]
theorem periodMarkingAct_one {d : ℕ} (z : Fin d → ℂ) :
    periodMarkingAct 1 z = z := by
  ext j
  simp [periodMarkingAct, Matrix.one_apply]

/-- Multiplicativity of the marking-change action `Dynamics.periodMarkingAct` of `GL_d(ℤ)`. -/
@[simp, grind =]
theorem periodMarkingAct_mul {d : ℕ} (P Q : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : Fin d → ℂ) :
    periodMarkingAct (P * Q) z = periodMarkingAct P (periodMarkingAct Q z) := by
  ext j
  simp only [periodMarkingAct_apply, Units.val_mul, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- `ℂ`-linear equivalence realizing the marking-change action of `P ∈ GL_d(ℤ)` on `Fin d → ℂ`. -/
def periodMarkingLinearEquiv {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) where
  toFun := periodMarkingAct P
  map_add' x y := by ext j; simp [periodMarkingAct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j; simp [periodMarkingAct, Finset.mul_sum, mul_left_comm]
  invFun := periodMarkingAct P⁻¹
  left_inv x := by rw [← periodMarkingAct_mul, inv_mul_cancel, periodMarkingAct_one]
  right_inv x := by rw [← periodMarkingAct_mul, mul_inv_cancel, periodMarkingAct_one]

/-- Evaluation of `Dynamics.periodMarkingLinearEquiv` equals `Dynamics.periodMarkingAct`. -/
@[simp, grind =]
theorem periodMarkingLinearEquiv_apply {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (z : Fin d → ℂ) :
    periodMarkingLinearEquiv P z = periodMarkingAct P z :=
  rfl

/-- Evaluation of the inverse of `Dynamics.periodMarkingLinearEquiv` equals action by `P⁻¹`. -/
@[simp, grind =]
theorem periodMarkingLinearEquiv_symm_apply {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (z : Fin d → ℂ) :
    (periodMarkingLinearEquiv P).symm z = periodMarkingAct P⁻¹ z :=
  rfl

/-- Diagonal coordinatewise action of `g ∈ Mat_{2 × 2}(ℝ)` on the period space `Fin d → ℂ`. -/
def periodRealMatAct {d : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  fun j ↦ matTwoRealAct g (z j)

/-- Definitional unfolding of `Dynamics.periodRealMatAct`. -/
theorem periodRealMatAct_def {d : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin d → ℂ) :
    periodRealMatAct g z = fun j ↦ matTwoRealAct g (z j) :=
  rfl

/-- Coordinatewise evaluation of `Dynamics.periodRealMatAct`. -/
@[simp, grind =]
theorem periodRealMatAct_apply {d : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin d → ℂ) (j : Fin d) :
    periodRealMatAct g z j = matTwoRealAct g (z j) :=
  rfl

/-- The identity matrix in `Mat_{2 × 2}(ℝ)` acts trivially via `Dynamics.periodRealMatAct`. -/
@[simp, grind =]
theorem periodRealMatAct_one {d : ℕ} (z : Fin d → ℂ) :
    periodRealMatAct 1 z = z := by
  ext j; simp

/-- Multiplicativity of `Dynamics.periodRealMatAct` on `Mat_{2 × 2}(ℝ)`. -/
@[simp, grind =]
theorem periodRealMatAct_mul {d : ℕ} (g h : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin d → ℂ) :
    periodRealMatAct (g * h) z = periodRealMatAct g (periodRealMatAct h z) := by
  ext j; simp

/-- Marking-change `GL_d(ℤ)` and diagonal `Mat_{2 × 2}(ℝ)` actions on `Fin d → ℂ` commute. -/
theorem periodRealMatAct_periodMarkingAct {d : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ)
    (P : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : Fin d → ℂ) :
    periodRealMatAct g (periodMarkingAct P z) = periodMarkingAct P (periodRealMatAct g z) := by
  ext j
  simp only [periodRealMatAct_apply, periodMarkingAct_apply]
  have hmap : ∀ s : Finset (Fin d), ∀ f : Fin d → ℂ,
      matTwoRealAct g (∑ k ∈ s, f k) = ∑ k ∈ s, matTwoRealAct g (f k) :=
    fun s f ↦ map_sum (matTwoRealAct g) f s
  rw [hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact matTwoRealAct_intCast_mul g _ _

/-- Diagonal action of `g ∈ Mat_{2 × 2}(ℝ)` on torus period pairs `(z₁, z₂) ∈ ℂ × ℂ`. -/
def torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (matTwoRealAct g z.1, matTwoRealAct g z.2)

/-- Definitional unfolding of `Dynamics.torusRealMatAct`. -/
theorem torusRealMatAct_def (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    torusRealMatAct g z = (matTwoRealAct g z.1, matTwoRealAct g z.2) :=
  rfl

/-- First coordinate of `Dynamics.torusRealMatAct`. -/
@[simp, grind =]
theorem torusRealMatAct_fst (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    (torusRealMatAct g z).1 = matTwoRealAct g z.1 :=
  rfl

/-- Second coordinate of `Dynamics.torusRealMatAct`. -/
@[simp, grind =]
theorem torusRealMatAct_snd (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    (torusRealMatAct g z).2 = matTwoRealAct g z.2 :=
  rfl

/-- The identity matrix in `Mat_{2 × 2}(ℝ)` acts trivially via `Dynamics.torusRealMatAct`. -/
@[simp, grind =]
theorem torusRealMatAct_one (z : ℂ × ℂ) :
    torusRealMatAct 1 z = z := by
  ext <;> simp

/-- Multiplicativity of `Dynamics.torusRealMatAct` on `Mat_{2 × 2}(ℝ)`. -/
@[simp, grind =]
theorem torusRealMatAct_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    torusRealMatAct (g * h) z = torusRealMatAct g (torusRealMatAct h z) := by
  ext <;> simp

private theorem det_periodMarkingLinearMap {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    ((periodMarkingLinearEquiv P).toLinearMap.restrictScalars ℝ).det = 1 := by
  rw [LinearMap.det_restrictScalars_eq_normSq]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
      (periodMarkingLinearEquiv P).toLinearMap =
      (P : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ) := by
    ext j k
    simp [periodMarkingAct, Pi.single_apply]
  have hdet_C : (periodMarkingLinearEquiv P).toLinearMap.det =
      ((P : Matrix (Fin d) (Fin d) ℤ).det : ℂ) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin d)), hmat]
    exact (RingHom.map_det (Int.castRingHom ℂ) (P : Matrix (Fin d) (Fin d) ℤ)).symm
  have hunit : IsUnit ((P : Matrix (Fin d) (Fin d) ℤ).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  rcases Int.isUnit_iff.mp hunit with h1 | hm1
  · rw [hdet_C, h1]; simp
  · rw [hdet_C, hm1]; simp

private theorem det_matTwoRealAct (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (matTwoRealAct g).det = g.det := by
  rw [LinearMap.det_complex, Matrix.det_fin_two]
  simp

private theorem det_periodRealMatLinearMap {d : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (LinearMap.pi fun j : Fin d ↦ (matTwoRealAct g).comp (LinearMap.proj j)).det =
      g.det ^ d := by
  let b : Module.Basis (Fin 2 × Fin d) ℝ (Fin d → ℂ) :=
    (gaussianPeriodBasis d).reindex
      ((Equiv.sigmaEquivProd (Fin d) (Fin 2)).trans (Equiv.prodComm (Fin d) (Fin 2)))
  have hmat : LinearMap.toMatrix b b
      (LinearMap.pi fun j : Fin d ↦ (matTwoRealAct g).comp (LinearMap.proj j)) =
      Matrix.blockDiagonal fun _ : Fin d ↦
        LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (matTwoRealAct g) := by
    ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
    simp only [b, gaussianPeriodBasis_def, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
      Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply,
      Equiv.symm_trans_apply, Equiv.prodComm_symm,
      LinearMap.toMatrix_apply, Pi.basis_apply, Matrix.blockDiagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp [Pi.single_eq_same]
    · fin_cases a₁ <;> simp [hj]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_blockDiagonal,
    LinearMap.det_toMatrix Complex.basisOneI, det_matTwoRealAct]
  simp

/-- Every marking change `P ∈ GL_d(ℤ)` preserves Lebesgue measure on `Fin d → ℂ`. -/
theorem volume_image_periodMarkingAct {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (E : Set (Fin d → ℂ)) :
    volume (periodMarkingAct P '' E) = volume E := by
  let L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
    (periodMarkingLinearEquiv P).toLinearMap.restrictScalars ℝ
  have himg := Measure.addHaar_image_linearMap (volume : Measure (Fin d → ℂ)) L E
  rw [det_periodMarkingLinearMap, abs_one, ENNReal.ofReal_one, one_mul] at himg
  exact himg

/-- Every marking change `P ∈ GL_d(ℤ)` is a measure-preserving transformation of `Fin d → ℂ`. -/
theorem measurePreserving_periodMarkingAct {d : ℕ} (P : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    MeasurePreserving (periodMarkingAct P) volume volume := by
  let L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
    LinearEquiv.toContinuousLinearEquiv ((periodMarkingLinearEquiv P).restrictScalars ℝ)
  have hmeas : Measurable (periodMarkingAct P) := L.continuous.measurable
  refine ⟨hmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hmeas hE]
  have hpre : periodMarkingAct P ⁻¹' E = periodMarkingAct P⁻¹ '' E := by
    ext x
    exact ⟨fun hx ↦ ⟨periodMarkingAct P x, hx,
        by rw [← periodMarkingAct_mul, inv_mul_cancel, periodMarkingAct_one]⟩,
      by rintro ⟨y, hy, rfl⟩
         simpa [← periodMarkingAct_mul, mul_inv_cancel, periodMarkingAct_one] using hy⟩
  rw [hpre, volume_image_periodMarkingAct]

/-- Every `g ∈ GL_2^+(ℝ)` (`0 < g.det`) scales Lebesgue measure on `Fin d → ℂ` by `(det g)^d`. -/
theorem volume_image_periodRealMatAct {d : ℕ} {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det)
    (E : Set (Fin d → ℂ)) :
    volume (periodRealMatAct g '' E) = ENNReal.ofReal (g.det ^ d) * volume E := by
  let L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
    LinearMap.pi fun j : Fin d ↦ (matTwoRealAct g).comp (LinearMap.proj j)
  have himg := Measure.addHaar_image_linearMap (volume : Measure (Fin d → ℂ)) L E
  rw [det_periodRealMatLinearMap g, abs_of_pos (pow_pos hg d)] at himg
  exact himg

/-- Pushforward of Lebesgue measure on `Fin d → ℂ` under `g ∈ GL_2^+(ℝ)` scales by
`(det g)^{-d}`. -/
theorem map_volume_periodRealMatAct {d : ℕ} {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det)
    (E : Set (Fin d → ℂ)) :
    (Measure.map (periodRealMatAct g) volume) E =
      ENNReal.ofReal ((g.det ^ d)⁻¹) * volume E := by
  let g_inv : Matrix (Fin 2) (Fin 2) ℝ := g⁻¹
  have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.ne'
  have hmul : g * g_inv = 1 := Matrix.mul_nonsing_inv g hunit
  have hinv_mul : g_inv * g = 1 := Matrix.nonsing_inv_mul g hunit
  let e : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ) :=
    { toFun := periodRealMatAct g
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; exact map_smul (matTwoRealAct g) c (x j)
      invFun := periodRealMatAct g_inv
      left_inv := fun x ↦ by rw [← periodRealMatAct_mul, hinv_mul, periodRealMatAct_one]
      right_inv := fun x ↦ by rw [← periodRealMatAct_mul, hmul, periodRealMatAct_one] }
  let L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) := LinearEquiv.toContinuousLinearEquiv e
  change (Measure.map L.toHomeomorph.toMeasurableEquiv volume) E = _
  rw [L.toHomeomorph.toMeasurableEquiv.map_apply]
  have hpre : L.toHomeomorph.toMeasurableEquiv ⁻¹' E = periodRealMatAct g_inv '' E := by
    ext x
    exact ⟨fun hx ↦ ⟨periodRealMatAct g x, hx,
        by rw [← periodRealMatAct_mul, hinv_mul, periodRealMatAct_one]⟩,
      by rintro ⟨y, hy, rfl⟩
         change periodRealMatAct g (periodRealMatAct g_inv y) ∈ E
         rwa [← periodRealMatAct_mul, hmul, periodRealMatAct_one]⟩
  have hg_inv_det : g_inv.det = (g.det)⁻¹ := by
    rw [show g_inv = g⁻¹ from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hg_inv_pos : 0 < g_inv.det := by rw [hg_inv_det]; exact inv_pos.mpr hg
  rw [hpre, volume_image_periodRealMatAct hg_inv_pos, hg_inv_det, inv_pow]

/-- Every `g ∈ SL(2, ℝ)` preserves Lebesgue measure on `Fin d → ℂ`. -/
theorem measurePreserving_periodRealMatAct_sl2 {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    MeasurePreserving (periodRealMatAct (d := d) (g : Matrix (Fin 2) (Fin 2) ℝ)) volume volume := by
  have hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [g.property]; exact zero_lt_one
  let L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
    LinearMap.pi fun j : Fin d ↦
      (matTwoRealAct (g : Matrix (Fin 2) (Fin 2) ℝ)).comp (LinearMap.proj j)
  have hmeas : Measurable (periodRealMatAct (d := d) (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (LinearMap.toContinuousLinearMap L).continuous.measurable
  refine ⟨hmeas, Measure.ext fun E _ ↦ ?_⟩
  rw [map_volume_periodRealMatAct hg E, g.property, one_pow, inv_one, ENNReal.ofReal_one, one_mul]

private instance instIsAddHaarMeasureComplexProd :
    (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

/-- Every `g ∈ GL_2^+(ℝ)` scales planar Lebesgue measure on `ℂ × ℂ` by `(det g)^2`. -/
theorem volume_image_torusRealMatAct {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det)
    (E : Set (ℂ × ℂ)) :
    volume (torusRealMatAct g '' E) = ENNReal.ofReal (g.det ^ 2) * volume E := by
  let L : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) :=
    LinearMap.prodMap (matTwoRealAct g) (matTwoRealAct g)
  have hdet : L.det = g.det ^ 2 := by
    rw [LinearMap.det_prodMap, det_matTwoRealAct, sq]
  have himg := Measure.addHaar_image_linearMap (volume : Measure (ℂ × ℂ)) L E
  rw [hdet, abs_of_pos (sq_pos_of_pos hg)] at himg
  exact himg

/-- Every `g ∈ SL(2, ℝ)` preserves planar Lebesgue measure on `ℂ × ℂ`. -/
theorem measurePreserving_torusRealMatAct_sl2 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    MeasurePreserving (torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ)) volume volume := by
  let e : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ) :=
    { toFun := torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ Prod.ext (map_smul (matTwoRealAct _) c x.1)
        (map_smul (matTwoRealAct _) c x.2)
      invFun := torusRealMatAct ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)
      left_inv := fun x ↦ by
        rw [← torusRealMatAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, torusRealMatAct_one]
      right_inv := fun x ↦ by
        rw [← torusRealMatAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, torusRealMatAct_one] }
  let L := LinearEquiv.toContinuousLinearEquiv e
  have hmeas : Measurable (torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
    L.continuous.measurable
  refine ⟨hmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hmeas hE]
  have hpre : torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) ⁻¹' E =
      torusRealMatAct ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) '' E := by
    ext x
    exact ⟨fun hx ↦ ⟨torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) x, hx,
        by rw [← torusRealMatAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
             Matrix.SpecialLinearGroup.coe_one, torusRealMatAct_one]⟩,
      by rintro ⟨y, hy, rfl⟩
         change torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) _ ∈ E
         rwa [← torusRealMatAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
           Matrix.SpecialLinearGroup.coe_one, torusRealMatAct_one]⟩
  have hdet : 0 < ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [(g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).property]; exact zero_lt_one
  rw [hpre, volume_image_torusRealMatAct hdet, (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).property,
    one_pow, ENNReal.ofReal_one, one_mul]

end PeriodSpace

end Dynamics
