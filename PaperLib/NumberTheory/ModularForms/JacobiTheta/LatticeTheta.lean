module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.HigherDerivatives
public import Mathlib.NumberTheory.Modular
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality

/-!
# Real Lattice Theta Function, Unit-Covolume Classification, and Hexagonal Critical Point

This module develops the real lattice theta function $\theta(\alpha; z)$ ($\alpha > 0$,
$z \in \mathbb{H}$), the unit-covolume normalization $\Lambda_z$ of complex period lattices, the
isometric classification of $2$-dimensional Euclidean lattices modulo covolume rescaling, modular
and inversion symmetries, Montgomery's Jacobi-theta expansion, joint smoothness and partial
differential identities, and critical-point vanishing at
$z_0 = \frac{1}{2} + i \frac{\sqrt{3}}{2}$.

## Main declarations

- `Complex.mulIIsometry`, `UpperHalfPlane.hexagonalPoint`, `UpperHalfPlane.toUnitLattice`,
  `UpperHalfPlane.covolume_toUnitLattice`, `UpperHalfPlane.dual_toUnitLattice`.
- `ZLattice.exists_linearIsometryEquiv_toUnitLattice`,
  `ZLattice.tsum_exp_neg_pi_mul_sq_eq_latticeTheta`.
- `Real.latticeTheta`, `Real.ofReal_latticeTheta`, `Real.latticeTheta_smul`,
  `Real.latticeTheta_J_smul`, `Real.latticeTheta_inv`,
  `Real.latticeTheta_eq_tsum_jacobiTheta₂Cos`, `Real.latticeTheta_eq_add_tsum_nat`.
- `Real.contDiffOn_latticeTheta`, `Real.hasDerivAt_latticeTheta_fst`,
  `Real.hasDerivAt_latticeTheta_re`, `Real.hasDerivAt_latticeTheta_im`,
  `Real.deriv_deriv_latticeTheta_im_add_two_div_im`.
- `UpperHalfPlane.deriv_re_eq_zero_at_hexagonalPoint_of_invariant`,
  `UpperHalfPlane.deriv_im_eq_zero_at_hexagonalPoint_of_invariant`,
  `Real.deriv_latticeTheta_im_hexagonalPoint`.

## References

* Senping Luo, Juncheng Wei, *On lattice hexagonal crystallization for non-monotone potentials*,
  arXiv:2302.05042 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff MatrixGroups Modular Pointwise Real UpperHalfPlane

/-! ### Complex Multiplication by $i$ as a Linear Isometry -/

namespace Complex

/-- Multiplication by $i$ as a real linear isometry equivalence of $\mathbb{C}$. -/
def mulIIsometry : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.I * z
  invFun z := -Complex.I * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]
  norm_map' z := by simp

@[simp]
theorem mulIIsometry_apply (z : ℂ) : mulIIsometry z = Complex.I * z := rfl

@[simp]
theorem mulIIsometry_symm_apply (z : ℂ) : mulIIsometry.symm z = -Complex.I * z := rfl

end Complex

/-! ### Hexagonal Point, Unit-Covolume Lattice, and Critical Point of Invariant Functions -/

namespace UpperHalfPlane

/-- The hexagonal point $z_0 = 1 + \rho = \frac{1}{2} + i \frac{\sqrt{3}}{2} \in \mathbb{H}$. -/
def hexagonalPoint : ℍ := (1 : ℝ) +ᵥ UpperHalfPlane.ρ

/-- Definitional unfolding of `UpperHalfPlane.hexagonalPoint`. -/
lemma hexagonalPoint_def : hexagonalPoint = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := rfl

@[simp]
lemma hexagonalPoint_re : hexagonalPoint.re = 1 / 2 := by
  simp only [hexagonalPoint_def, UpperHalfPlane.vadd_re, UpperHalfPlane.ρ, UpperHalfPlane.mk_re]
  norm_num

@[simp]
lemma hexagonalPoint_im : hexagonalPoint.im = Real.sqrt 3 / 2 := by
  simp only [hexagonalPoint_def, UpperHalfPlane.vadd_im, UpperHalfPlane.ρ, UpperHalfPlane.mk_im]

@[simp]
lemma coe_hexagonalPoint :
    (hexagonalPoint : ℂ) = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  apply Complex.ext <;> simp

lemma norm_hexagonalPoint : ‖(hexagonalPoint : ℂ)‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexagonalPoint_re, hexagonalPoint_im]
  have hsq : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hsq, Real.sqrt_one]

/-- The hexagonal point belongs to the standard closed fundamental domain $\mathcal{D}$. -/
theorem hexagonalPoint_mem_fd : hexagonalPoint ∈ ModularGroup.fd :=
  ⟨by rw [Complex.normSq_eq_norm_sq, norm_hexagonalPoint, one_pow],
    by rw [hexagonalPoint_re, abs_of_nonneg (by norm_num)]⟩

/-- Exponential representation $z_0 = e^{\pi i / 3}$ of `UpperHalfPlane.hexagonalPoint`. -/
theorem hexagonalPoint_eq_cexp :
    (hexagonalPoint : ℂ) = Complex.exp (Real.pi * Complex.I / 3) := by
  rw [show Real.pi * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three, coe_hexagonalPoint]
  push_cast; ring

/-- Unit-covolume lattice $\Lambda_z = (\mathrm{Im}\, z)^{-1/2}(\mathbb{Z} z + \mathbb{Z})$. -/
def toUnitLattice (z : ℍ) : Submodule ℤ ℂ :=
  (Real.sqrt z.im)⁻¹ • z.periodPair.lattice

/-- Definitional unfolding of `UpperHalfPlane.toUnitLattice`. -/
lemma toUnitLattice_def (z : ℍ) :
    z.toUnitLattice = (Real.sqrt z.im)⁻¹ • z.periodPair.lattice := rfl

lemma mem_toUnitLattice_iff (z : ℍ) {w : ℂ} :
    w ∈ z.toUnitLattice ↔
      ∃ m n : ℤ, w = ((Real.sqrt z.im)⁻¹ : ℝ) • ((m : ℂ) * (z : ℂ) + n) := by
  rw [toUnitLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx; exact ⟨m, n, by simp⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m : ℂ) * (z : ℂ) + n, intCast_mul_add_intCast_mem_lattice_periodPair z m n, rfl⟩

/-- $\mathbb{Z}$-linear isomorphism $\mathbb{Z} \times \mathbb{Z} \simeq \Lambda_z$. -/
def toUnitLatticeEquiv (z : ℍ) : (ℤ × ℤ) ≃ₗ[ℤ] z.toUnitLattice :=
  have hc : (Real.sqrt z.im)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr z.im_pos)
  z.periodPair.latticeEquivProd.symm.trans
    ((z.periodPair.lattice.equivMapOfInjective
      (DistribSMul.toLinearMap ℤ ℂ (Real.sqrt z.im)⁻¹) (smul_right_injective ℂ hc)).trans
      (LinearEquiv.ofEq _ _ rfl))

@[simp]
lemma coe_toUnitLatticeEquiv_apply (z : ℍ) (p : ℤ × ℤ) :
    (z.toUnitLatticeEquiv p : ℂ) = (Real.sqrt z.im)⁻¹ • ((p.1 : ℂ) * (z : ℂ) + p.2) := by
  dsimp [toUnitLatticeEquiv]
  change (Real.sqrt z.im)⁻¹ • (z.periodPair.latticeEquivProd.symm p : ℂ) = _
  rw [z.periodPair.latticeEquiv_symm_apply]; simp [Complex.real_smul]; ring

/-- The unit-covolume lattice $\Lambda_z$ is discrete in $\mathbb{C}$. -/
instance instDiscreteTopologyToUnitLattice (z : ℍ) : DiscreteTopology z.toUnitLattice :=
  have : NeZero (Real.sqrt z.im)⁻¹ := ⟨inv_ne_zero (Real.sqrt_ne_zero'.mpr z.im_pos)⟩
  inferInstanceAs (DiscreteTopology ((Real.sqrt z.im)⁻¹ • z.periodPair.lattice : Submodule ℤ ℂ))

/-- The unit-covolume lattice $\Lambda_z$ is a full $\mathbb{Z}$-lattice in $\mathbb{C}$. -/
instance instIsZLatticeToUnitLattice (z : ℍ) : IsZLattice ℝ z.toUnitLattice where
  span_top := by
    have : NeZero (Real.sqrt z.im)⁻¹ := ⟨inv_ne_zero (Real.sqrt_ne_zero'.mpr z.im_pos)⟩
    change Submodule.span ℝ
      (((Real.sqrt z.im)⁻¹ • z.periodPair.lattice : Submodule ℤ ℂ) : Set ℂ) = ⊤
    exact IsZLattice.span_top

/-- The period lattice $\mathbb{Z} z + \mathbb{Z}$ has covolume $\mathrm{Im}\, z$. -/
@[simp]
theorem covolume_periodPair_lattice (z : ℍ) : ZLattice.covolume z.periodPair.lattice = z.im := by
  have hsq : ZLattice.covolume z.periodPair.lattice ^ 2 = z.im ^ 2 := by
    conv_lhs => rw [z.periodPair.lattice_eq_span_range_basis]
    rw [ZLattice.covolume_span_sq_eq_det_gram, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, PeriodPair.basis_zero, PeriodPair.basis_one,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Complex.inner, map_one,
      one_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, mul_one, Complex.one_re]
    ring
  exact (pow_left_inj₀ (ZLattice.covolume_pos z.periodPair.lattice volume).le
    z.im_pos.le two_ne_zero).mp hsq

/-- The normalized lattice $\Lambda_z$ has covolume $1$. -/
@[simp]
theorem covolume_toUnitLattice (z : ℍ) : ZLattice.covolume z.toUnitLattice = 1 := by
  rw [toUnitLattice_def, ZLattice.covolume_smul z.periodPair.lattice volume,
    covolume_periodPair_lattice, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), inv_pow, Real.sq_sqrt z.im_pos.le]
  exact inv_mul_cancel₀ z.im_ne_zero

private lemma complex_inner_eq (x y : ℂ) : inner ℝ x y = x.re * y.re + x.im * y.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- The dual lattice of $\Lambda_z$ is $\Lambda_z^\vee = i \Lambda_z$. -/
theorem dual_toUnitLattice (z : ℍ) :
    ZLattice.dual z.toUnitLattice =
      ZLattice.comap ℝ z.toUnitLattice Complex.mulIIsometry.toLinearEquiv.toLinearMap := by
  have hy : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr z.im_pos
  ext x
  simp only [ZLattice.mem_dual, ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Complex.mulIIsometry_apply]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ :=
      hx ((Real.sqrt z.im)⁻¹ • (1 : ℂ)) ((mem_toUnitLattice_iff z).mpr ⟨0, 1, by simp⟩)
    obtain ⟨b, hb⟩ :=
      hx ((Real.sqrt z.im)⁻¹ • (z : ℂ)) ((mem_toUnitLattice_iff z).mpr ⟨1, 0, by simp⟩)
    simp only [complex_inner_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul]
      at ha hb
    have hare : x.re = a * Real.sqrt z.im := by
      have h := congrArg (· * Real.sqrt z.im) ha; field_simp [hy.ne'] at h; linarith
    have hxb : x.re * z.re + x.im * z.im = b * Real.sqrt z.im := by
      have h := congrArg (· * Real.sqrt z.im) hb
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
      field_simp [hy.ne'] at h; linarith
    have haim : x.im = (b - a * z.re) / Real.sqrt z.im := (eq_div_iff hy.ne').mpr
      (mul_right_cancel₀ hy.ne' (by
        linear_combination hxb - z.re * hare + x.im * (Real.mul_self_sqrt z.im_pos.le)))
    refine (mem_toUnitLattice_iff z).mpr ⟨a, -b, ?_⟩
    have hre_rhs : ((Real.sqrt z.im)⁻¹ • ((a : ℂ) * (z : ℂ) + ((-b : ℤ) : ℂ))).re =
        (Real.sqrt z.im)⁻¹ * ((a : ℝ) * z.re - (b : ℝ)) := by
      simp [Complex.real_smul, sub_eq_add_neg]; ring
    have him_rhs : ((Real.sqrt z.im)⁻¹ • ((a : ℂ) * (z : ℂ) + ((-b : ℤ) : ℂ))).im =
        (Real.sqrt z.im)⁻¹ * ((a : ℝ) * z.im) := by simp [Complex.real_smul]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, hre_rhs, haim]
      field_simp [hy.ne']; ring
    · rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, him_rhs, hare]
      field_simp [hy.ne']; rw [Real.sq_sqrt z.im_pos.le]
  · intro hx y hyL
    obtain ⟨m, n, hmn⟩ := (mem_toUnitLattice_iff z).mp hx
    obtain ⟨p, q, hpq⟩ := (mem_toUnitLattice_iff z).mp hyL
    have hx' : x = -Complex.I * ((Real.sqrt z.im)⁻¹ • ((m : ℂ) * (z : ℂ) + n)) := by
      simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using
        congrArg (-Complex.I * ·) hmn
    refine ⟨m * q - n * p, ?_⟩
    rw [hx', hpq, complex_inner_eq]
    simp only [Complex.real_smul, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_sub]
    push_cast; field_simp [hy.ne']; rw [Real.sq_sqrt z.im_pos.le]; ring

/-- The unit lattice of $J \cdot z = -\bar z$ is the pullback of $\Lambda_z$ under conjugation. -/
theorem toUnitLattice_J_smul (z : ℍ) :
    (J • z).toUnitLattice =
      ZLattice.comap ℝ z.toUnitLattice Complex.conjLIE.toLinearEquiv.toLinearMap := by
  have him : (J • z).im = z.im := by rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_J_smul]; simp
  ext w
  simp only [mem_toUnitLattice_iff, ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Complex.conjLIE_apply, him]
  constructor
  · rintro ⟨m, n, rfl⟩; refine ⟨-m, n, ?_⟩; rw [UpperHalfPlane.coe_J_smul]; simp
  · rintro ⟨m, n, h⟩; refine ⟨-m, n, ?_⟩
    have h' := congrArg (starRingEnd ℂ) h
    rw [Complex.conj_conj] at h'; rw [h', UpperHalfPlane.coe_J_smul]; simp

/-! ### Critical Points of $\mathcal{G}$-Invariant $C^1$ Functions at the Hexagonal Point -/

/-- Vanishing of $\partial_x f(z_0)$ at $z_0 = \frac{1}{2} + i\frac{\sqrt{3}}{2}$ under $T, J$. -/
theorem deriv_re_eq_zero_at_hexagonalPoint_of_invariant {f : ℍ → ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      f (ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) (1 / 2, Real.sqrt 3 / 2))
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z)
    (hJ : ∀ z : ℍ, f (J • z) = f z) :
    deriv (fun x : ℝ ↦ f (ofComplex ((x : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)))
      (1 / 2) = 0 := by
  let g : ℝ → ℝ := fun x ↦ f (ofComplex ((x : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I))
  have hg_diff : DifferentiableAt ℝ g (1 / 2) := by
    change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦
      f (ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) ∘
      fun x : ℝ ↦ (x, Real.sqrt 3 / 2)) (1 / 2)
    exact hf.comp (1 / 2 : ℝ) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hsymm : ∀ x : ℝ, g (1 - x) = g x := fun x ↦ by
    have him1 : 0 < (((1 - x : ℝ) : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I).im := by
      simp [Real.sqrt_pos]
    have him2 : 0 < ((x : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I).im := by simp [Real.sqrt_pos]
    let z : ℍ := ⟨(x : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I, him2⟩
    have hTJ : ModularGroup.T • (J • z) =
        ⟨((1 - x : ℝ) : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I, him1⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_J_smul]
      apply Complex.ext <;> simp [z, map_ofNat]; ring
    dsimp only [g]
    rw [ofComplex_apply_of_im_pos him1, ofComplex_apply_of_im_pos him2, ← hTJ, hT, hJ]
  have hder := congrArg (fun φ : ℝ → ℝ ↦ deriv φ (1 / 2)) (funext hsymm)
  have hcomp : HasDerivAt (fun x : ℝ ↦ g (1 - x)) (-deriv g (1 / 2)) (1 / 2) := by
    have hg1 : HasDerivAt g (deriv g (1 / 2)) (1 - (1 / 2 : ℝ)) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; exact hg_diff.hasDerivAt
    simpa only [Function.comp_def, mul_neg_one] using
      hg1.comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
  rw [hcomp.deriv] at hder; linarith

/-- Vanishing of $\partial_y f(z_0)$ at $z_0 = \frac{1}{2} + i\frac{\sqrt{3}}{2}$ under $S,T$. -/
theorem deriv_im_eq_zero_at_hexagonalPoint_of_invariant {f : ℍ → ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      f (ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) (1 / 2, Real.sqrt 3 / 2))
    (hS : ∀ z : ℍ, f (ModularGroup.S • z) = f z)
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z)
    (hJ : ∀ z : ℍ, f (J • z) = f z) :
    deriv (fun y : ℝ ↦ f (ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)))
      (Real.sqrt 3 / 2) = 0 := by
  let F : ℂ → ℝ := f ∘ ofComplex
  have hF_diff : DifferentiableAt ℝ F (hexagonalPoint : ℂ) := by
    have hpt : Complex.equivRealProdCLM (hexagonalPoint : ℂ) = (1 / 2, Real.sqrt 3 / 2) := by
      ext <;> simp
    convert (hpt ▸ hf).comp (hexagonalPoint : ℂ) Complex.equivRealProdCLM.differentiableAt
      using 1
    ext z; simp [F]
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ F (hexagonalPoint : ℂ)
  have hL : HasFDerivAt F L (hexagonalPoint : ℂ) := hF_diff.hasFDerivAt
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
  have hγ_val : γ (1 / 2) = (hexagonalPoint : ℂ) := by simp [γ, coe_hexagonalPoint]
  have hγ_deriv : HasDerivAt γ 1 (1 / 2 : ℝ) := by
    simpa [γ] using Complex.ofRealCLM.hasDerivAt.add_const ((Real.sqrt 3 / 2 : ℝ) * Complex.I)
  have hL₀ : HasFDerivAt F L (γ (1 / 2)) := hγ_val ▸ hL
  have hL1 : L 1 = 0 := by
    have hzero := deriv_re_eq_zero_at_hexagonalPoint_of_invariant hf hT hJ
    change deriv (F ∘ γ) (1 / 2) = 0 at hzero
    rw [(hL₀.comp_hasDerivAt (1 / 2 : ℝ) hγ_deriv).deriv] at hzero; simpa using hzero
  let w : ℂ → ℂ := fun z ↦ -(z⁻¹) + 1
  have hz0_inv : (hexagonalPoint : ℂ)⁻¹ = 1 - (hexagonalPoint : ℂ) := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    rw [coe_hexagonalPoint]; apply Complex.ext <;> simp
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · ring
  have hw_comp :
      HasDerivAt (fun t : ℝ ↦ F (w (γ t))) (L ((hexagonalPoint : ℂ)⁻¹ ^ 2)) (1 / 2) := by
    have hw_d : HasDerivAt w ((hexagonalPoint : ℂ)⁻¹ ^ 2) (γ (1 / 2)) := by
      rw [hγ_val]
      exact ((hasDerivAt_inv hexagonalPoint.ne_zero).neg.add_const 1).congr_deriv
        (by rw [neg_neg, ← inv_pow])
    have hL' : HasFDerivAt F L (w (γ (1 / 2))) := by
      rw [hγ_val, show w (hexagonalPoint : ℂ) = (hexagonalPoint : ℂ) by
        dsimp [w]; rw [hz0_inv]; ring]
      exact hL
    exact hL'.comp_hasDerivAt (1 / 2 : ℝ)
      (by simpa only [mul_one] using hw_d.comp (1 / 2 : ℝ) hγ_deriv)
  have hFw_eq : (fun t : ℝ ↦ F (w (γ t))) = F ∘ γ := by
    ext t
    have himγ : 0 < (γ t).im := by simp [γ, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    let zt : ℍ := ⟨γ t, himγ⟩
    have himw : 0 < (w (γ t)).im := by
      simpa [w, neg_div] using div_pos himγ (Complex.normSq_pos.mpr zt.ne_zero)
    have hTS : (ModularGroup.T * ModularGroup.S) • zt = ofComplex (w (γ t)) := by
      rw [ofComplex_apply_of_im_pos himw]; apply UpperHalfPlane.ext
      rw [mul_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
        UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]; simp [w, zt, inv_neg, add_comm]
    change f (ofComplex (w (γ t))) = f (ofComplex (γ t))
    rw [← hTS, ofComplex_apply_of_im_pos himγ, mul_smul, hT, hS]
  let v : ℂ := (hexagonalPoint : ℂ)⁻¹ ^ 2
  have hL_eq : L v = 0 := by
    have h1 := hw_comp.deriv
    rw [hFw_eq, (hL₀.comp_hasDerivAt (1 / 2 : ℝ) hγ_deriv).deriv] at h1
    simpa [hL1, v] using h1.symm
  have hvim : v.im = -(Real.sqrt 3 / 2) := by
    rw [show v = (1 - (hexagonalPoint : ℂ)) ^ 2 by dsimp only [v]; rw [hz0_inv],
      coe_hexagonalPoint, pow_two]; simp; ring
  have hLI : L Complex.I = 0 := by
    have hL_exp : L v = v.re * L 1 + v.im * L Complex.I := by
      conv_lhs => rw [← Complex.re_add_im v]
      rw [map_add, show (v.re : ℂ) = v.re • (1 : ℂ) by simp [Complex.real_smul],
        show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hL_exp, hL1, mul_zero, zero_add, hvim] at hL_eq
    exact (mul_eq_zero.mp hL_eq).resolve_left (neg_ne_zero.mpr (by positivity))
  let γ₂ : ℝ → ℂ := fun y ↦ (1 / 2 : ℝ) + (y : ℂ) * Complex.I
  have hγ₂_deriv : HasDerivAt γ₂ Complex.I (Real.sqrt 3 / 2) := by
    simpa [γ₂] using ((Complex.ofRealCLM.hasDerivAt (x := Real.sqrt 3 / 2)).mul_const
      Complex.I).const_add ((1 / 2 : ℝ) : ℂ)
  have hL₂ : HasFDerivAt F L (γ₂ (Real.sqrt 3 / 2)) :=
    (show γ₂ (Real.sqrt 3 / 2) = (hexagonalPoint : ℂ) by simp [γ₂, coe_hexagonalPoint]) ▸ hL
  change deriv (F ∘ γ₂) (Real.sqrt 3 / 2) = 0
  rw [(hL₂.comp_hasDerivAt (Real.sqrt 3 / 2) hγ₂_deriv).deriv]; simpa using hLI

end UpperHalfPlane

/-! ### Isometric Classification of $2$-Dimensional Euclidean Lattices -/

namespace ZLattice

private lemma mem_real_smul_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    (S : Submodule ℤ M) {c : ℝ} (hc : c ≠ 0) (x : M) : x ∈ c • S ↔ c⁻¹ • x ∈ S := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [← h, inv_smul_smul₀ hc],
    fun h ↦ ⟨c⁻¹ • x, h, smul_inv_smul₀ hc x⟩⟩

/-- Every full lattice $L$ in a $2$-dimensional real inner product space $E$ is linearly
isometric, after rescaling by $(\mathrm{covol}\, L)^{-1/2}$, to the unit-covolume complex lattice
$\Lambda_z$ for some $z$ in $\{z \in \mathcal{D} : \mathrm{Re}\, z \ge 0\}$. -/
theorem exists_linearIsometryEquiv_toUnitLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 2) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (z : ℍ) (e : E ≃ₗᵢ[ℝ] ℂ), z ∈ ModularGroup.fd ∧ 0 ≤ z.re ∧
      ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap =
        (Real.sqrt (ZLattice.covolume L))⁻¹ • L := by
  have hcovL_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  let e₀ : E ≃ₗᵢ[ℝ] ℂ :=
    (Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim))).symm
  let L₁ : Submodule ℤ ℂ := ZLattice.comap ℝ L e₀.symm.toLinearEquiv.toLinearMap
  obtain ⟨ι, _, _, b₁, hb₁⟩ := ZLattice.exists_basis_span_eq ℝ L₁
  let b₁' : Basis (Fin 2) ℝ ℂ := b₁.reindex (Fintype.equivFinOfCardEq
    (by rw [← Module.finrank_eq_card_basis b₁, Complex.finrank_real_complex]))
  have hb₁'_span : Submodule.span ℤ (Set.range b₁') = L₁ := by
    rw [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hb₁]
  let P : PeriodPair := ⟨b₁' 0, b₁' 1, by
    rw [show ![b₁' 0, b₁' 1] = b₁' by ext i; fin_cases i <;> rfl]; exact b₁'.linearIndependent⟩
  have hP_lat : P.lattice = L₁ := by
    rw [← hb₁'_span, PeriodPair.lattice]; congr 1; ext x; simp [Fin.exists_fin_two]; tauto
  obtain ⟨c, τ, hτ⟩ := P.exists_lattice_eq_smul_periodPair
  obtain ⟨g, hz₀_fd⟩ := ModularGroup.exists_smul_mem_fd τ
  let z₀ : ℍ := g • τ
  let u₁ : ℂˣ := Units.mk0 (UpperHalfPlane.denom g τ) (UpperHalfPlane.denom_ne_zero g τ)
  let u : ℂˣ := c * u₁
  have hL₁_u : L₁ = (u • z₀.periodPair).lattice := by
    have hτ' : (u₁ • z₀.periodPair).lattice = τ.periodPair.lattice := by
      simpa [z₀, u₁, ← mul_smul] using
        PeriodPair.lattice_smul_eq_of_lattice_eq u₁ (UpperHalfPlane.lattice_periodPair_smul g τ)
    rw [← hP_lat, hτ, PeriodPair.lattice_smul_eq_of_lattice_eq c hτ'.symm, ← mul_smul]
  let r : ℝ := ‖(u : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr u.ne_zero
  have : NeZero r := ⟨hr.ne'⟩
  let a : Circle := ⟨(r : ℂ) / (u : ℂ),
    mem_sphere_zero_iff_norm.mpr (by simp [r, norm_ne_zero_iff.mpr u.ne_zero])⟩
  let eRot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { DistribMulAction.toLinearEquiv ℝ ℂ a with norm_map' := Circle.norm_smul a }
  let e₁ : E ≃ₗᵢ[ℝ] ℂ := e₀.trans eRot
  have hcomap_r :
      ZLattice.comap ℝ (r • z₀.periodPair.lattice) e₁.toLinearEquiv.toLinearMap = L := by
    ext v; rw [ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
    change (r : ℂ) / (u : ℂ) * e₀ v ∈ r • z₀.periodPair.lattice ↔ v ∈ L
    rw [mem_real_smul_iff _ hr.ne', ← show e₀ v ∈ L₁ ↔ v ∈ L by simp [L₁, ZLattice.mem_comap],
      hL₁_u, PeriodPair.lattice_smul, Submodule.mem_map]
    refine ⟨fun hw ↦ ⟨r⁻¹ • ((r : ℂ) / (u : ℂ) * e₀ v), hw, ?_⟩, fun ⟨w, hw, hw_eq⟩ ↦ ?_⟩
    · rw [LinearMap.mulLeft_apply, Complex.real_smul]; push_cast; field_simp [u.ne_zero, hr.ne']
    · rwa [show r⁻¹ • ((r : ℂ) / (u : ℂ) * e₀ v) = w by
        simp only [LinearMap.mulLeft_apply] at hw_eq
        rw [← hw_eq, Complex.real_smul]; push_cast; field_simp [u.ne_zero, hr.ne']]
  have hcov_r : ZLattice.covolume (r • z₀.periodPair.lattice) = ZLattice.covolume L := by
    have hdet := ZLattice.det_comap (r • z₀.periodPair.lattice) e₁
    rw [hcomap_r, ZLattice.det_def, ZLattice.det_def] at hdet
    exact (pow_left_inj₀ (ZLattice.covolume_pos _ volume).le hcovL_pos.le
      two_ne_zero).mp hdet.symm
  have hsqrt_eq : Real.sqrt (ZLattice.covolume L) = r * Real.sqrt z₀.im := by
    have hcov_eq : r ^ 2 * z₀.im = ZLattice.covolume L := by
      simpa [Complex.finrank_real_complex, abs_of_nonneg hr.le,
        UpperHalfPlane.covolume_periodPair_lattice, hcov_r] using
        (ZLattice.covolume_smul z₀.periodPair.lattice volume (c := r)).symm
    rw [← hcov_eq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hunit_z₀ : ZLattice.comap ℝ z₀.toUnitLattice e₁.toLinearEquiv.toLinearMap =
      (Real.sqrt (ZLattice.covolume L))⁻¹ • L := by
    ext v
    have hmem : ∀ w : E, w ∈ L ↔ r⁻¹ • e₁ w ∈ z₀.periodPair.lattice := fun w ↦ by
      conv_lhs => rw [← hcomap_r]
      simp [ZLattice.mem_comap, mem_real_smul_iff _ hr.ne']
    rw [ZLattice.mem_comap, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      UpperHalfPlane.toUnitLattice_def,
      mem_real_smul_iff _ (inv_ne_zero (Real.sqrt_ne_zero'.mpr z₀.im_pos)), inv_inv,
      mem_real_smul_iff _ (inv_ne_zero (Real.sqrt_ne_zero'.mpr hcovL_pos)), inv_inv, hmem,
      map_smul, smul_smul, hsqrt_eq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  by_cases hz₀_re : 0 ≤ z₀.re
  · exact ⟨z₀, e₁, hz₀_fd, hz₀_re, hunit_z₀⟩
  · refine ⟨UpperHalfPlane.J • z₀, e₁.trans Complex.conjLIE,
      ⟨by simpa [Complex.normSq_eq_norm_sq, UpperHalfPlane.coe_J_smul, z₀] using hz₀_fd.1,
        by simpa [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_J_smul, z₀] using hz₀_fd.2⟩,
      ?_, ?_⟩
    · rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_J_smul]
      simp only [Complex.neg_re, Complex.conj_re, UpperHalfPlane.coe_re]; linarith
    · rw [UpperHalfPlane.toUnitLattice_J_smul]
      ext v; simpa [ZLattice.mem_comap] using congrArg (v ∈ ·) hunit_z₀

end ZLattice

/-! ### Real Lattice Theta Function, Symmetries, Inversion, and Montgomery Expansion -/

namespace Real

/-- The real lattice theta function
$\theta(\alpha; z) = \sum_{(m, n) \in \mathbb{Z}^2} e^{-\pi \alpha |m z + n|^2 / \mathrm{Im}\, z}$
for $\alpha \in \mathbb{R}$ and $z \in \mathbb{H}$. -/
def latticeTheta (α : ℝ) (z : ℍ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))

/-- Definitional unfolding of `Real.latticeTheta`. -/
lemma latticeTheta_def (α : ℝ) (z : ℍ) :
    latticeTheta α z =
      ∑' p : ℤ × ℤ, Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := rfl

private lemma norm_toUnitLatticeEquiv_sq (z : ℍ) (p : ℤ × ℤ) :
    ‖(z.toUnitLatticeEquiv p : ℂ)‖ ^ 2 = ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im := by
  rw [UpperHalfPlane.coe_toUnitLatticeEquiv_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), mul_pow, inv_pow,
    Real.sq_sqrt z.im_pos.le, inv_mul_eq_div]

private lemma cexp_thetaSeries_toUnitLattice {α : ℝ} (hα : 0 < α) (z : ℍ) (p : ℤ × ℤ) :
    Complex.exp (Real.pi * Complex.I * (‖(z.toUnitLatticeEquiv p : ℂ)‖ ^ 2 : ℝ) *
        (⟨Complex.I * α, by simpa using hα⟩ : ℍ)) =
      (Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) : ℂ) := by
  rw [norm_toUnitLatticeEquiv_sq, UpperHalfPlane.coe_mk, show (Real.pi : ℂ) * Complex.I *
      (((‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im : ℝ) : ℂ)) * (Complex.I * (α : ℂ)) =
      ((-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) : ℝ) : ℂ) by
    push_cast; ring_nf; rw [Complex.I_sq]; ring, Complex.ofReal_exp]

/-- Summability of the defining series of `Real.latticeTheta α z` for $\alpha > 0$. -/
theorem summable_latticeTheta_term {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  have hs :=
    (ZLattice.summable_thetaSeries z.toUnitLattice ⟨Complex.I * α, by simpa using hα⟩).norm
  rw [← (z.toUnitLatticeEquiv).toEquiv.summable_iff] at hs
  refine hs.congr fun p ↦ ?_
  change ‖Complex.exp (Real.pi * Complex.I * (‖(z.toUnitLatticeEquiv p : ℂ)‖ ^ 2 : ℝ) *
    (⟨Complex.I * α, by simpa using hα⟩ : ℍ))‖ = _
  rw [cexp_thetaSeries_toUnitLattice hα z p, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `HasSum` witness for `Real.latticeTheta α z` ($\alpha > 0$). -/
theorem hasSum_latticeTheta {α : ℝ} (hα : 0 < α) (z : ℍ) :
    HasSum (fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))) (latticeTheta α z) :=
  (summable_latticeTheta_term hα z).hasSum

/-- Nonnegativity of `Real.latticeTheta α z` for all real $\alpha$ and $z \in \mathbb{H}$. -/
theorem latticeTheta_nonneg (α : ℝ) (z : ℍ) : 0 ≤ latticeTheta α z :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Lower bound $\theta(\alpha; z) \ge 1$ for $\alpha > 0$ (from the $(0, 0)$ term). -/
theorem one_le_latticeTheta {α : ℝ} (hα : 0 < α) (z : ℍ) : 1 ≤ latticeTheta α z := by
  rw [latticeTheta_def]
  simpa using (summable_latticeTheta_term hα z).le_tsum (0, 0) fun _ _ ↦ (Real.exp_pos _).le

/-- Strict positivity $\theta(\alpha; z) > 0$ for $\alpha > 0$. -/
theorem latticeTheta_pos {α : ℝ} (hα : 0 < α) (z : ℍ) : 0 < latticeTheta α z :=
  zero_lt_one.trans_le (one_le_latticeTheta hα z)

/-- Bridge $(\theta(\alpha; z) : \mathbb{C}) = \Theta_{\Lambda_z}(i \alpha)$ for $\alpha > 0$. -/
theorem ofReal_latticeTheta {α : ℝ} (hα : 0 < α) (z : ℍ) :
    (latticeTheta α z : ℂ) =
      ZLattice.thetaSeries z.toUnitLattice ⟨Complex.I * α, by simpa using hα⟩ := by
  rw [ZLattice.thetaSeries_apply, ← (z.toUnitLatticeEquiv).toEquiv.tsum_eq,
    latticeTheta_def, Complex.ofReal_tsum]
  exact tsum_congr fun p ↦ (cexp_thetaSeries_toUnitLattice hα z p).symm

/-- Real-part representation $\theta(\alpha; z) = \mathrm{Re}\,\Theta_{\Lambda_z}(i\alpha)$. -/
theorem latticeTheta_eq_re_thetaSeries {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α z =
      (ZLattice.thetaSeries z.toUnitLattice ⟨Complex.I * α, by simpa using hα⟩).re := by
  rw [← ofReal_latticeTheta hα z, Complex.ofReal_re]

/-- Modular invariance $\theta(\alpha; \gamma \cdot z) = \theta(\alpha; z)$. -/
theorem latticeTheta_smul (α : ℝ) (g : SL(2, ℤ)) (z : ℍ) :
    latticeTheta α (g • z) = latticeTheta α z := by
  let eℤ : (ℤ × ℤ) ≃ (ℤ × ℤ) := (finTwoArrowEquiv ℤ).symm.trans
    ((Matrix.toLinearEquivRight'OfInv (M := ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (g : Matrix (Fin 2) (Fin 2) ℤ)) (by simp [Matrix.adjugate_mul])
      (by simp [Matrix.mul_adjugate])).toEquiv.trans (finTwoArrowEquiv ℤ))
  rw [latticeTheta_def, latticeTheta_def]; conv_rhs => rw [← eℤ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hp' : (p.1 : ℂ) * ↑(g • z) + p.2 =
      (((eℤ p).1 : ℂ) * (z : ℂ) + (eℤ p).2) / UpperHalfPlane.denom g z := by
    simpa [eℤ, finTwoArrowEquiv] using UpperHalfPlane.intCast_mul_smul_add_intCast g z ![p.1, p.2]
  rw [hp', norm_div, div_pow, ModularGroup.im_smul_eq_div_normSq g z, Complex.normSq_eq_norm_sq]
  congr 2; field_simp [norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero g z), z.im_ne_zero]

/-- Reflection invariance $\theta(\alpha; J \cdot z) = \theta(\alpha; z)$ under $J$. -/
theorem latticeTheta_J_smul (α : ℝ) (z : ℍ) :
    latticeTheta α (UpperHalfPlane.J • z) = latticeTheta α z := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  rw [latticeTheta_def, latticeTheta_def]; conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have him : (UpperHalfPlane.J • z).im = z.im := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_J_smul]; simp
  rw [him, show ‖(p.1 : ℂ) * ↑(UpperHalfPlane.J • z) + p.2‖ =
      ‖((e p).1 : ℂ) * (z : ℂ) + (e p).2‖ by
    rw [← Complex.norm_conj]; simp [e, UpperHalfPlane.coe_J_smul]]

/-- Fourier inversion $\theta(\alpha^{-1}; z) = \alpha\,\theta(\alpha; z)$ for $\alpha > 0$. -/
theorem latticeTheta_inv {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α⁻¹ z = α * latticeTheta α z := by
  apply Complex.ofReal_injective
  let τ : ℍ := ⟨Complex.I * α, by simpa using hα⟩
  have hS : ModularGroup.S • τ = ⟨Complex.I * α⁻¹, by simpa using inv_pos.mpr hα⟩ := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk,
      UpperHalfPlane.coe_mk]
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hα.ne']
    ring_nf; simp [Complex.I_sq]
  have hk : Module.finrank ℝ ℂ = 2 * 1 := by simp [Complex.finrank_real_complex]
  have hinv := ZLattice.thetaSeries_S_smul z.toUnitLattice hk τ
  rw [hS, UpperHalfPlane.covolume_toUnitLattice, UpperHalfPlane.dual_toUnitLattice,
    ZLattice.thetaSeries_comap, ← ofReal_latticeTheta (inv_pos.mpr hα) z,
    ← ofReal_latticeTheta hα z,
    show ((1 : ℝ) : ℂ)⁻¹ * ((-Complex.I) ^ 1 * (τ : ℂ) ^ 1) = (α : ℂ) by
      simp [τ, ← mul_assoc, Complex.I_mul_I]] at hinv
  simpa [Complex.ofReal_mul] using hinv

end Real

namespace ZLattice

/-- Normalized Gaussian sum equals `Real.latticeTheta α z` under isometry to $\Lambda_z$. -/
theorem tsum_exp_neg_pi_mul_sq_eq_latticeTheta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {z : ℍ}
    (e : E ≃ₗᵢ[ℝ] ℂ)
    (he : ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap =
      (Real.sqrt (ZLattice.covolume L))⁻¹ • L)
    {α : ℝ} (hα : 0 < α) :
    ∑' v : L, Real.exp (-Real.pi * α * (‖(v : E)‖ ^ 2 / ZLattice.covolume L)) =
      Real.latticeTheta α z := by
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  let c : ℝ := (Real.sqrt (ZLattice.covolume L))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hcov)
  let τ : ℍ := ⟨Complex.I * α, by simpa using hα⟩
  let τ' : ℍ := ⟨Complex.I * (α / ZLattice.covolume L), by simpa using div_pos hα hcov⟩
  have hτ' : (⟨c ^ 2, sq_pos_of_ne_zero hc⟩ : {r : ℝ // 0 < r}) • τ = τ' := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, τ, τ']
    rw [show c ^ 2 = (ZLattice.covolume L)⁻¹ by simp [c, inv_pow, Real.sq_sqrt hcov.le]]
    push_cast; ring
  have hsmul := ZLattice.thetaSeries_smul L hc τ
  rw [← he, ZLattice.thetaSeries_comap, ← Real.ofReal_latticeTheta hα z, hτ',
    ZLattice.thetaSeries_apply] at hsmul
  apply Complex.ofReal_injective; rw [Complex.ofReal_tsum, hsmul]
  refine tsum_congr fun v ↦ ?_
  rw [Complex.ofReal_exp]; congr 1
  rw [show (τ' : ℂ) = Complex.I * (α / ZLattice.covolume L) from rfl]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Every $2$-dimensional lattice has normalized sum equal to `Real.latticeTheta α z`. -/
theorem exists_tsum_exp_neg_pi_mul_sq_eq_latticeTheta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 2) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {α : ℝ} (hα : 0 < α) :
    ∃ z ∈ ModularGroup.fd, 0 ≤ z.re ∧
      ∑' v : L, Real.exp (-Real.pi * α * (‖(v : E)‖ ^ 2 / ZLattice.covolume L)) =
        Real.latticeTheta α z := by
  obtain ⟨z, e, hz_fd, hz_re, he⟩ := exists_linearIsometryEquiv_toUnitLattice hdim L
  exact ⟨z, hz_fd, hz_re, tsum_exp_neg_pi_mul_sq_eq_latticeTheta L e he hα⟩

end ZLattice

namespace Real

/-- Summability of the Montgomery--Jacobi expansion series ($\alpha > 0$). -/
theorem summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Summable fun n : ℤ ↦
      Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) := by
  have hyα : 0 < z.im / α := div_pos z.im_pos hα
  refine ((Real.summable_exp_neg_pi_mul_sq_int (mul_pos hα z.im_pos)).mul_right
    (Real.jacobiTheta₃ (z.im / α))).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.jacobiTheta₂Cos_nonneg hyα _),
    show -α * Real.pi * z.im * (n : ℝ) ^ 2 = -Real.pi * (n : ℝ) ^ 2 * (α * z.im) by ring]
  exact mul_le_mul_of_nonneg_left (Real.jacobiTheta₂Cos_le_jacobiTheta₃ hyα _) (Real.exp_pos _).le

/-- Montgomery's Jacobi-theta expansion of `Real.latticeTheta` ($\alpha > 0$). -/
theorem latticeTheta_eq_tsum_jacobiTheta₂Cos {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α z =
      Real.sqrt (z.im / α) *
        ∑' n : ℤ, Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) := by
  have hyα : 0 < z.im / α := div_pos z.im_pos hα
  have hprod := (summable_latticeTheta_term hα z).tsum_prod' fun n ↦
    (summable_latticeTheta_term hα z).comp_injective fun m₁ m₂ h ↦ by simpa using h
  rw [latticeTheta_def, hprod, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hterm : (fun m : ℤ ↦ Real.exp (-Real.pi * α * (‖(n : ℂ) * (z : ℂ) + m‖ ^ 2 / z.im))) =
      fun m : ℤ ↦ Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((m : ℝ) - (-(n : ℝ) * z.re)) ^ 2 / (z.im / α)) := by
    ext m; rw [← Real.exp_add]; congr 1
    have hnorm : ‖(n : ℂ) * (z : ℂ) + m‖ ^ 2 =
        ((n : ℝ) * z.re + m) ^ 2 + ((n : ℝ) * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnorm]; field_simp [hα.ne', z.im_ne_zero]; ring
  rw [hterm, tsum_mul_left]
  have hmul := congrArg (Real.sqrt (z.im / α) * ·)
    (show Real.jacobiTheta₂Cos (z.im / α) (-(n : ℝ) * z.re) =
      Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re) by simp [neg_mul])
  rw [Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum hyα (-(n : ℝ) * z.re), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hyα), one_mul] at hmul
  rw [hmul]; ring

/-- Unilateral cosine-series form of Montgomery's expansion:
$\theta(\alpha; z) = \sqrt{\frac{y}{\alpha}}\,\vartheta\!\left(\frac{y}{\alpha}; 0\right)
+ 2\sqrt{\frac{y}{\alpha}}\sum_{n = 0}^{\infty} e^{-\alpha\pi y (n+1)^2}
\vartheta\!\left(\frac{y}{\alpha}; (n+1) x\right)$. -/
theorem latticeTheta_eq_add_tsum_nat {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeTheta α z =
      Real.sqrt (z.im / α) * Real.jacobiTheta₂Cos (z.im / α) 0 +
        2 * Real.sqrt (z.im / α) *
          ∑' n : ℕ, Real.exp (-α * Real.pi * z.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (z.im / α) (((n + 1 : ℕ) : ℝ) * z.re) := by
  rw [latticeTheta_eq_tsum_jacobiTheta₂Cos hα z]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := fun n : ℤ ↦
    Real.exp (-α * Real.pi * z.im * (n : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (z.im / α) ((n : ℝ) * z.re))
    (fun n ↦ by simp only [Int.cast_neg, neg_sq, neg_mul, Real.jacobiTheta₂Cos_neg_right])
    (summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos hα z)
  have hnat : ∑' n : ℕ+, Real.exp (-α * Real.pi * z.im * ((n : ℤ) : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (z.im / α) (((n : ℤ) : ℝ) * z.re) =
      ∑' k : ℕ, Real.exp (-α * Real.pi * z.im * ((k + 1 : ℕ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) (((k + 1 : ℕ) : ℝ) * z.re) := by
    simpa only [Int.cast_natCast] using tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦
      Real.exp (-α * Real.pi * z.im * (k : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (z.im / α) ((k : ℝ) * z.re))
  rw [hsplit, hnat, two_smul, ← two_mul]; simp; ring

/-! ### Smoothness and Termwise Partial Derivatives -/

/-- Weighted polynomial-Gaussian summability on $\mathbb{Z} \times \mathbb{Z}$ for
powers of $|m z + n|^2 / \mathrm{Im}\, z$. -/
theorem summable_latticeTheta_norm_sq_div_im_pow_mul_exp (k : ℕ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) ^ k *
        Real.exp (-Real.pi * r * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  let c : ℝ := Real.pi * (r / 2)
  have hc : 0 < c := by positivity
  let C : ℝ := (Nat.factorial k : ℝ) / c ^ k
  refine ((summable_latticeTheta_term (half_pos hr) z).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun p ↦ ?_
  let u : ℝ := ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im
  have hbound : u ^ k ≤ C * Real.exp (c * u) := by
    calc u ^ k = C * ((c * u) ^ k / (Nat.factorial k : ℝ)) := by
          dsimp [C, c]; rw [mul_pow]
          field_simp [Real.pi_ne_zero, hr.ne', (Nat.factorial_pos k).ne']; ring
      _ ≤ C * Real.exp (c * u) := mul_le_mul_of_nonneg_left
          (Real.pow_div_factorial_le_exp (c * u) (by positivity) k) (by positivity)
  exact (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [c]; ring)

private lemma norm_sq_div_im_eq (p : ℤ × ℤ) (x y : ℝ) :
    ‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y =
      ((p.1 : ℝ) * x + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y := by
  have hnorm : ‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 =
      ((p.1 : ℝ) * x + p.2) ^ 2 + ((p.1 : ℝ) * y) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hnorm]; by_cases hy : y = 0 <;> [simp [hy]; field_simp [hy]]

private lemma summable_latticeTheta_poly_bound (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (k : ℕ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      (A * (p.1 : ℝ) ^ 2 + B * ((p.1 : ℝ) * z.re + p.2) ^ 2) ^ k *
        Real.exp (-Real.pi * r * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  let C : ℝ := A / z.im + B * z.im
  refine ((summable_latticeTheta_norm_sq_div_im_pow_mul_exp k hr z).mul_left
    (C ^ k)).of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
  let u : ℝ := ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im
  have hu_eq : u = ((p.1 : ℝ) * z.re + p.2) ^ 2 / z.im + (p.1 : ℝ) ^ 2 * z.im := by
    simpa [u, UpperHalfPlane.re_add_im z] using norm_sq_div_im_eq p z.re z.im
  have hp1_le : (p.1 : ℝ) ^ 2 ≤ u / z.im := by
    rw [le_div_iff₀ z.im_pos, hu_eq]
    linarith [div_nonneg (sq_nonneg ((p.1 : ℝ) * z.re + p.2)) z.im_pos.le]
  have hp2_le : ((p.1 : ℝ) * z.re + p.2) ^ 2 ≤ z.im * u := by
    rw [hu_eq, mul_add, mul_div_cancel₀ _ z.im_ne_zero]
    linarith [mul_nonneg z.im_pos.le (mul_nonneg (sq_nonneg (p.1 : ℝ)) z.im_pos.le)]
  have hlin : A * (p.1 : ℝ) ^ 2 + B * ((p.1 : ℝ) * z.re + p.2) ^ 2 ≤ C * u :=
    (add_le_add (mul_le_mul_of_nonneg_left hp1_le hA)
      (mul_le_mul_of_nonneg_left hp2_le hB)).trans_eq (by simp only [C]; ring)
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin k) (Real.exp_pos _).le

private lemma summable_sq_add_sq_add_one_pow_mul_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun p : ℤ × ℤ ↦
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ^ k *
        Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
  have hs : ∀ p : ℤ × ℤ,
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ^ k * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ j *
          Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := fun p ↦ by
    rw [add_pow, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp; ring
  simp_rw [hs]
  refine summable_sum fun j _ ↦ Summable.mul_left _ ?_
  refine (summable_latticeTheta_norm_sq_div_im_pow_mul_exp j
    (div_pos hc Real.pi_pos) UpperHalfPlane.I).congr fun p ↦ ?_
  rw [show ‖(p.1 : ℂ) * (UpperHalfPlane.I : ℂ) + p.2‖ ^ 2 / UpperHalfPlane.I.im =
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 by
    simpa [UpperHalfPlane.coe_I] using (norm_sq_div_im_eq p 0 1).trans (by ring),
    show -Real.pi * (c / Real.pi) = -c by field_simp [Real.pi_ne_zero]]

private lemma norm_iteratedFDeriv_eq_zero_of_bump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] {c q : E} (b : ContDiffBump c)
    (hq : b.rOut < dist q c) (m : ℕ) {φ : E → ℝ} (hφ : ∀ x, b x = 0 → φ x = 0) :
    ‖iteratedFDeriv ℝ m φ q‖ = 0 := by
  have hzero : φ =ᶠ[𝓝 q] 0 := by
    have hop : IsOpen {t : E | b.rOut < dist t c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [hop.mem_nhds hq] with t ht
    exact hφ t (b.zero_of_le_dist (le_of_lt ht))
  rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds]; rcases m with _ | m <;> simp

private lemma exists_bound_iteratedFDeriv_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : E)
    (r : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ closedBall c r, ‖iteratedFDeriv ℝ k φ q‖ ≤ C := by
  have hcont : Continuous fun q : E ↦ ‖iteratedFDeriv ℝ k φ q‖ :=
    (hφ.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall c r).bddAbove_image hcont.continuousOn
  exact ⟨max C₀ 0, le_max_right _ _, fun q hq ↦ (hC₀ ⟨q, hq, rfl⟩).trans (le_max_left _ _)⟩

private lemma norm_iteratedFDeriv_three_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ₁ φ₂ φ₃ : E → ℝ} (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂)
    (h₃ : ContDiff ℝ ∞ φ₃) {q : E} {j : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hM₁ : ‖iteratedFDeriv ℝ j φ₁ q‖ ≤ M) (hM₂ : ‖iteratedFDeriv ℝ j φ₂ q‖ ≤ M)
    (hM₃ : ‖iteratedFDeriv ℝ j φ₃ q‖ ≤ M) (a b : ℝ) :
    ‖iteratedFDeriv ℝ j (fun x ↦ a ^ 2 * φ₁ x + (a * b) * φ₂ x + b ^ 2 * φ₃ x) q‖ ≤
      2 * (a ^ 2 + b ^ 2 + 1) * M := by
  have hj : ((j : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsm (c : ℝ) {φ : E → ℝ} (h : ContDiff ℝ ∞ φ) : ContDiffAt ℝ j (fun x ↦ c • φ x) q :=
    (h.const_smul c).contDiffAt.of_le hj
  have h23 : ContDiffAt ℝ j ((fun x ↦ (a * b) • φ₂ x) + fun x ↦ b ^ 2 • φ₃ x) q :=
    (hsm _ h₂).add (hsm _ h₃)
  have hfun : (fun x ↦ a ^ 2 * φ₁ x + (a * b) * φ₂ x + b ^ 2 * φ₃ x) =
      (fun x ↦ a ^ 2 • φ₁ x) + ((fun x ↦ (a * b) • φ₂ x) + fun x ↦ b ^ 2 • φ₃ x) := by
    ext x; simp [smul_eq_mul]; ring
  rw [hfun, iteratedFDeriv_add_apply (hsm _ h₁) h23,
    iteratedFDeriv_add_apply (hsm _ h₂) (hsm _ h₃)]
  have hn1 := norm_add_le (iteratedFDeriv ℝ j (fun x ↦ a ^ 2 • φ₁ x) q)
    (iteratedFDeriv ℝ j (fun x ↦ (a * b) • φ₂ x) q +
      iteratedFDeriv ℝ j (fun x ↦ b ^ 2 • φ₃ x) q)
  have hn2 := norm_add_le (iteratedFDeriv ℝ j (fun x ↦ (a * b) • φ₂ x) q)
    (iteratedFDeriv ℝ j (fun x ↦ b ^ 2 • φ₃ x) q)
  refine (hn1.trans (add_le_add_right hn2 _)).trans ?_
  change ‖iteratedFDeriv ℝ j (a ^ 2 • φ₁) q‖ +
      (‖iteratedFDeriv ℝ j ((a * b) • φ₂) q‖ + ‖iteratedFDeriv ℝ j (b ^ 2 • φ₃) q‖) ≤ _
  rw [iteratedFDeriv_const_smul_apply (h₁.contDiffAt.of_le hj),
    iteratedFDeriv_const_smul_apply (h₂.contDiffAt.of_le hj),
    iteratedFDeriv_const_smul_apply (h₃.contDiffAt.of_le hj),
    norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sq, abs_sq]
  have hab : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  nlinarith [mul_le_mul_of_nonneg_left hM₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left hM₂ (abs_nonneg (a * b)),
    mul_le_mul_of_nonneg_left hM₃ (sq_nonneg b)]

private lemma latticeTheta_quad_lower_bound {Xmax y₀ x y : ℝ} (hy₀ : 0 < y₀) (hx : |x| ≤ Xmax)
    (hy_lo : 3 * y₀ / 4 ≤ y) (hy_hi : y ≤ 5 * y₀ / 4) (m n : ℝ) :
    min (2 / (5 * y₀)) (3 * y₀ / (4 * (2 * Xmax ^ 2 + 1))) * (m ^ 2 + n ^ 2) ≤
      (m * x + n) ^ 2 / y + m ^ 2 * y := by
  let c' : ℝ := min (2 / (5 * y₀)) (3 * y₀ / (4 * (2 * Xmax ^ 2 + 1)))
  have hy_pos : 0 < y := by linarith
  have hX_nn : 0 ≤ Xmax := (abs_nonneg x).trans hx
  have hc' : 0 ≤ c' := by positivity
  have hn_sq : n ^ 2 ≤ 2 * (m * x + n) ^ 2 + 2 * Xmax ^ 2 * m ^ 2 := by
    have hx_sq : x ^ 2 ≤ Xmax ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
    nlinarith [sq_nonneg (2 * (m * x) + n), mul_le_mul_of_nonneg_right hx_sq (sq_nonneg m)]
  have hc1 : 2 * c' ≤ 4 / (5 * y₀) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_eq (by ring)
  have hc2 : c' * (2 * Xmax ^ 2 + 1) ≤ 3 * y₀ / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : (2 * Xmax ^ 2 + 1 : ℝ) ≠ 0)])
  have hinv_lo : 4 / (5 * y₀) ≤ y⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hy_pos, inv_div]; linarith
  have hstep1 : c' * (m ^ 2 + n ^ 2) ≤
      (2 * c') * (m * x + n) ^ 2 + (c' * (2 * Xmax ^ 2 + 1)) * m ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hn_sq (m ^ 2)) hc'
    linarith
  have hstep2 : (2 * c') * (m * x + n) ^ 2 + (c' * (2 * Xmax ^ 2 + 1)) * m ^ 2 ≤
      y⁻¹ * (m * x + n) ^ 2 + y * m ^ 2 := add_le_add
    (mul_le_mul_of_nonneg_right (hc1.trans hinv_lo) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hc2.trans hy_lo) (sq_nonneg _))
  exact (hstep1.trans hstep2).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Joint $C^\infty$ smoothness of $(\alpha, x, y) \mapsto \theta(\alpha; x + i y)$ on
$(0, \infty) \times \mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_latticeTheta :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ ↦
        latticeTheta q.1 (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I)))
      (Ioi 0 ×ˢ univ ×ˢ Ioi 0) := by
  rintro ⟨α₀, x₀, y₀⟩ hmem
  have hα₀ : 0 < α₀ := hmem.1
  have hy₀ : 0 < y₀ := hmem.2.2
  refine ContDiffAt.contDiffWithinAt ?_
  let r : ℝ := min (α₀ / 4) (y₀ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let c : ℝ × ℝ × ℝ := (α₀, x₀, y₀)
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let b₃ : ContDiffBump y₀ := ⟨y₀ / 4, y₀ / 2, by positivity, by linarith⟩
  let invY : ℝ → ℝ := fun y ↦ b₃ y * y⁻¹
  have hinvY_cd : ContDiff ℝ ∞ invY := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : 0 < y
    · exact b₃.contDiff.contDiffAt.mul ((contDiffAt_inv ℝ hy.ne').of_le le_top)
    · have hdist : b₃.rOut < dist y y₀ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; dsimp [b₃]; linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist continuous_const)).mem_nhds hdist] with t ht
      simp [invY, b₃.zero_of_le_dist (le_of_lt (by simpa using ht))]
  have hq3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  let φ₁ : ℝ × ℝ × ℝ → ℝ := fun q ↦ -Real.pi * q.1 * (q.2.1 ^ 2 * invY q.2.2 + q.2.2)
  let φ₂ : ℝ × ℝ × ℝ → ℝ := fun q ↦ -2 * Real.pi * q.1 * q.2.1 * invY q.2.2
  let φ₃ : ℝ × ℝ × ℝ → ℝ := fun q ↦ -Real.pi * q.1 * invY q.2.2
  have hφ₁_cd : ContDiff ℝ ∞ φ₁ := (contDiff_const.mul contDiff_fst).mul
    ((((contDiff_fst.comp contDiff_snd).pow 2).mul (hinvY_cd.comp hq3)).add hq3)
  have hφ₂_cd : ContDiff ℝ ∞ φ₂ := ((contDiff_const.mul contDiff_fst).mul
    (contDiff_fst.comp contDiff_snd)).mul (hinvY_cd.comp hq3)
  have hφ₃_cd : ContDiff ℝ ∞ φ₃ := (contDiff_const.mul contDiff_fst).mul (hinvY_cd.comp hq3)
  let f : ℤ × ℤ → (ℝ × ℝ × ℝ) → ℝ := fun p q ↦
    (p.1 : ℝ) ^ 2 * φ₁ q + ((p.1 : ℝ) * p.2) * φ₂ q + (p.2 : ℝ) ^ 2 * φ₃ q
  have hf_cd : ∀ p : ℤ × ℤ, ContDiff ℝ ∞ (f p) := fun p ↦
    ((contDiff_const.mul hφ₁_cd).add (contDiff_const.mul hφ₂_cd)).add
      (contDiff_const.mul hφ₃_cd)
  let g : ℤ × ℤ → (ℝ × ℝ × ℝ) → ℝ := fun p q ↦ b q * Real.exp (f p q)
  have hg_cd : ∀ p : ℤ × ℤ, ContDiff ℝ ∞ (g p) := fun p ↦
    b.contDiff.mul ((Real.contDiff_exp.of_le le_top).comp (hf_cd p))
  have hM_ex : ∀ j : ℕ, ∃ M : ℝ, 1 ≤ M ∧ (∀ q ∈ closedBall c r,
      ‖iteratedFDeriv ℝ j φ₁ q‖ ≤ M ∧ ‖iteratedFDeriv ℝ j φ₂ q‖ ≤ M ∧
      ‖iteratedFDeriv ℝ j φ₃ q‖ ≤ M) := fun j ↦ by
    obtain ⟨M₁, -, hM₁⟩ := exists_bound_iteratedFDeriv_on_closedBall φ₁ hφ₁_cd c r j
    obtain ⟨M₂, -, hM₂⟩ := exists_bound_iteratedFDeriv_on_closedBall φ₂ hφ₂_cd c r j
    obtain ⟨M₃, -, hM₃⟩ := exists_bound_iteratedFDeriv_on_closedBall φ₃ hφ₃_cd c r j
    exact ⟨max 1 (max M₁ (max M₂ M₃)), le_max_left _ _, fun q hq ↦
      ⟨(hM₁ q hq).trans (by grind), (hM₂ q hq).trans (by grind), (hM₃ q hq).trans (by grind)⟩⟩
  choose M hM_one hM_all using hM_ex
  have hB_ex : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ q, ‖iteratedFDeriv ℝ m b q‖ ≤ B := fun m ↦ by
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_bound_iteratedFDeriv_on_closedBall (⇑b) b.contDiff c r m
    refine ⟨B₀, hB₀_nn, fun q ↦ ?_⟩
    by_cases hq : q ∈ closedBall c r
    · exact hB₀ q hq
    · rw [norm_iteratedFDeriv_eq_zero_of_bump b (not_le.mp (mem_closedBall.not.mp hq)) m
        fun _ h ↦ h]; exact hB₀_nn
  choose B hB_nn hB using hB_ex
  let Xmax : ℝ := |x₀| + r + 1
  let c' : ℝ := min (2 / (5 * y₀)) (3 * y₀ / (4 * (2 * Xmax ^ 2 + 1)))
  let c₀ : ℝ := (3 * Real.pi * α₀ / 4) * c'
  have hc₀ : 0 < c₀ := by positivity
  have hball_bound : ∀ p q, q ∈ closedBall c r →
      f p q ≤ -c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := fun p q hq ↦ by
    have hqd := max_le_iff.mp (mem_closedBall.mp hq)
    have hq1 : |q.1 - α₀| ≤ r := by simpa [Real.dist_eq] using hqd.1
    have hq2 : |q.2.1 - x₀| ≤ r := by simpa [Real.dist_eq] using (max_le_iff.mp hqd.2).1
    have hq3 : |q.2.2 - y₀| ≤ r := by simpa [Real.dist_eq] using (max_le_iff.mp hqd.2).2
    have hx_le : |q.2.1| ≤ Xmax := by linarith [abs_sub_abs_le_abs_sub q.2.1 x₀]
    have hmul := mul_le_mul
      (show 3 * α₀ / 4 ≤ q.1 by linarith [min_le_left (α₀ / 4) (y₀ / 4), (abs_le.mp hq1).1])
      (latticeTheta_quad_lower_bound (x := q.2.1) (y := q.2.2) hy₀ hx_le
        (by linarith [min_le_right (α₀ / 4) (y₀ / 4), (abs_le.mp hq3).1])
        (by linarith [min_le_right (α₀ / 4) (y₀ / 4), (abs_le.mp hq3).2]) p.1 p.2)
      (by positivity) (by linarith [min_le_left (α₀ / 4) (y₀ / 4), (abs_le.mp hq1).1])
    have hb₃_one : b₃ q.2.2 = 1 := b₃.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
      rw [Real.dist_eq]; exact hq3.trans (min_le_right _ _)))
    calc f p q = -Real.pi *
          (q.1 * (((p.1 : ℝ) * q.2.1 + p.2) ^ 2 / q.2.2 + (p.1 : ℝ) ^ 2 * q.2.2)) := by
          simp only [f, φ₁, φ₂, φ₃, invY, hb₃_one, one_mul]; ring
      _ ≤ -Real.pi * (3 * α₀ / 4 * (c' * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonpos_left hmul (neg_nonpos.mpr Real.pi_pos.le)
      _ = -c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by simp only [c₀, c']; ring
  let D : ℕ → ℝ := fun i ↦ 2 * (Finset.range (i + 1)).sup' ⟨0, by simp⟩ M
  have hD_one : ∀ i, 1 ≤ D i := fun i ↦ by
    have := (hM_one 0).trans (Finset.le_sup' M (Finset.mem_range.mpr (Nat.zero_lt_succ i)))
    dsimp only [D]; linarith
  have hD_ge : ∀ i j, j ≤ i → 2 * M j ≤ D i := fun i j hj ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' M (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) zero_le_two
  let v : ℕ → ℤ × ℤ → ℝ := fun k p ↦ ∑ i ∈ Finset.range (k + 1),
    ((k.choose i : ℝ) * B i * (Nat.factorial (k - i) : ℝ) * D (k - i) ^ (k - i)) *
      (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ^ (k - i) *
        Real.exp (-c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v k) := fun k _ ↦
    summable_sum fun i _ ↦ (summable_sq_add_sq_add_one_pow_mul_exp (k - i) hc₀).mul_left _
  have hg_bound : ∀ (k : ℕ) (p : ℤ × ℤ) (q : ℝ × ℝ × ℝ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (g p) q‖ ≤ v k p := fun k p q _ ↦ by
    by_cases hq : q ∈ closedBall c r
    · refine (norm_iteratedFDeriv_mul_le (n := k) b.contDiff
        ((Real.contDiff_exp.of_le le_top).comp (hf_cd p)) q (mod_cast le_top)).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      have hcomp : ‖iteratedFDeriv ℝ (k - i) (fun x ↦ Real.exp (f p x)) q‖ ≤
          (Nat.factorial (k - i) : ℝ) * Real.exp (-c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
            (D (k - i) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1)) ^ (k - i) := by
        refine norm_iteratedFDeriv_comp_le (Real.contDiff_exp.of_le le_top) (hf_cd p)
          (WithTop.coe_le_coe.mpr le_top) q (fun j _ ↦ ?_) (fun j hj1 hj_le ↦ ?_)
        · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
            Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact hball_bound p q hq
        · refine ((norm_iteratedFDeriv_three_smul_le hφ₁_cd hφ₂_cd hφ₃_cd
              (zero_le_one.trans (hM_one j)) (hM_all j q hq).1 (hM_all j q hq).2.1
              (hM_all j q hq).2.2 p.1 p.2).trans (by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (hD_ge (k - i) j hj_le) (by positivity))).trans
            (le_self_pow₀ (by
              nlinarith [hD_one (k - i), sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)])
              (Nat.ne_of_gt hj1))
      have hle := mul_le_mul_of_nonneg_left
        (mul_le_mul (hB i q) hcomp (norm_nonneg _) (hB_nn i)) (Nat.cast_nonneg (k.choose i))
      rw [← mul_assoc] at hle; exact hle.trans_eq (by rw [mul_pow]; ring)
    · rw [norm_iteratedFDeriv_eq_zero_of_bump b (not_le.mp (mem_closedBall.not.mp hq)) k
        fun _ h ↦ by simp [g, h]]
      exact Finset.sum_nonneg fun i _ ↦ by
        have := zero_le_one.trans (hD_one (k - i)); have := hB_nn i; positivity
  refine (contDiff_tsum hg_cd hv_sum hg_bound).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds c (half_pos hr)] with q hq
  have hq3' : |q.2.2 - y₀| ≤ r / 2 := by
    simpa [Real.dist_eq] using (max_le_iff.mp (max_le_iff.mp (mem_closedBall.mp hq)).2).2
  have him : 0 < ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I).im := by
    simp; linarith [min_le_right (α₀ / 4) (y₀ / 4), (abs_le.mp hq3').1]
  have hb₃_one : b₃ q.2.2 = 1 := b₃.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
    rw [Real.dist_eq]; dsimp [b₃]; linarith [min_le_right (α₀ / 4) (y₀ / 4)]))
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, latticeTheta_def]
  refine tsum_congr fun p ↦ ?_
  simp only [g, b.one_of_mem_closedBall hq, one_mul, f, φ₁, φ₂, φ₃, invY, hb₃_one]
  rw [show (⟨(q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I, him⟩ : ℍ).im = q.2.2 by simp,
    norm_sq_div_im_eq p q.2.1 q.2.2]; congr 1; ring

/-- Smoothness of $\alpha \mapsto \theta(\alpha; z)$ on $(0, \infty)$ for fixed
$z \in \mathbb{H}$. -/
theorem contDiffOn_latticeTheta_fst (z : ℍ) :
    ContDiffOn ℝ ∞ (fun α : ℝ ↦ latticeTheta α z) (Ioi 0) :=
  (contDiffOn_latticeTheta.comp
    (contDiff_id.prodMk ((contDiff_const (c := z.re)).prodMk
      (contDiff_const (c := z.im)))).contDiffOn
    fun _ hα ↦ ⟨hα, mem_univ _, z.im_pos⟩).congr fun α _ ↦ by
      simp only [Function.comp_apply, id_eq, UpperHalfPlane.re_add_im z,
        UpperHalfPlane.ofComplex_apply]

/-- Smoothness of $x \mapsto \theta(\alpha; x + i y)$ on $\mathbb{R}$ ($\alpha, y > 0$). -/
theorem contDiff_latticeTheta_re {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + y * Complex.I))) :=
  contDiffOn_univ.mp <| contDiffOn_latticeTheta.comp
    ((contDiff_const (c := α)).prodMk (contDiff_id.prodMk (contDiff_const (c := y)))).contDiffOn
    fun _ _ ↦ ⟨hα, mem_univ _, hy⟩

/-- Smoothness of $y \mapsto \theta(\alpha; x + i y)$ on $(0, \infty)$ for fixed $\alpha > 0$,
$x \in \mathbb{R}$. -/
theorem contDiffOn_latticeTheta_im {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ContDiffOn ℝ ∞
      (fun y : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + y * Complex.I))) (Ioi 0) :=
  contDiffOn_latticeTheta.comp
    ((contDiff_const (c := α)).prodMk ((contDiff_const (c := x)).prodMk contDiff_id)).contDiffOn
    fun _ hy ↦ ⟨hα, mem_univ _, hy⟩

/-- Termwise $\alpha$-derivative of `Real.latticeTheta` ($\alpha > 0$, $z \in \mathbb{H}$). -/
theorem hasDerivAt_latticeTheta_fst {α : ℝ} (hα : 0 < α) (z : ℍ) :
    HasDerivAt (fun t : ℝ ↦ latticeTheta t z)
      (-Real.pi * ∑' p : ℤ × ℤ, (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))) α := by
  let c : ℤ × ℤ → ℝ := fun p ↦ ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im
  let g : ℤ × ℤ → ℝ → ℝ := fun p t ↦ Real.exp (-Real.pi * t * c p)
  let g' : ℤ × ℤ → ℝ → ℝ := fun p t ↦ -Real.pi * (c p * g p t)
  let u : ℤ × ℤ → ℝ := fun p ↦ Real.pi * (c p * Real.exp (-Real.pi * (α / 2) * c p))
  have hg : ∀ p t, t ∈ Ioi (α / 2) → HasDerivAt (g p) (g' p t) t := fun p t _ ↦
    (by simpa only [id_eq, mul_one] using
      ((hasDerivAt_id t).const_mul (-Real.pi)).mul_const (c p) :
      HasDerivAt (fun s : ℝ ↦ -Real.pi * s * c p) (-Real.pi * c p) t).exp.congr_deriv
      (by simp only [g', g]; ring)
  have hg' : ∀ p t, t ∈ Ioi (α / 2) → ‖g' p t‖ ≤ u p := fun p t (ht : α / 2 < t) ↦ by
    have hnn : 0 ≤ c p := by positivity
    simp only [g', g, u, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) hnn)) hnn) Real.pi_pos.le
  simpa only [g, g', c, tsum_mul_left, latticeTheta_def] using
    hasDerivAt_tsum_of_isPreconnected
      (by simpa [u, c, pow_one] using
        (summable_latticeTheta_norm_sq_div_im_pow_mul_exp 1 (half_pos hα) z).mul_left Real.pi)
      isOpen_Ioi isPreconnected_Ioi hg hg' (half_lt_self hα)
      (summable_latticeTheta_term hα z) (half_lt_self hα)

/-- Derivative formula for $\partial_\alpha \theta(\alpha; z)$ ($\alpha > 0$). -/
theorem deriv_latticeTheta_fst {α : ℝ} (hα : 0 < α) (z : ℍ) :
    deriv (fun t : ℝ ↦ latticeTheta t z) α =
      -Real.pi * ∑' p : ℤ × ℤ, (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) :=
  (hasDerivAt_latticeTheta_fst hα z).deriv

/-- Termwise $x$-derivative of Montgomery's expansion via `Real.jacobiTheta₂Cos`:
$\partial_x \theta(\alpha; x + i y) = \sqrt{\frac{y}{\alpha}} \sum_{n \in \mathbb{Z}}
n\, e^{-\alpha \pi y n^2}\,\vartheta_Y\!\left(\frac{y}{\alpha}; n x\right)$. -/
theorem hasDerivAt_latticeTheta_re_jacobiTheta₂Cos {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (t + y * Complex.I)))
      (Real.sqrt (y / α) * ∑' n : ℤ,
        (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * x)) x := by
  have hyα : 0 < y / α := div_pos hy hα
  let C : ℝ := 4 * Real.pi *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))
  have hC_bound : ∀ Y : ℝ, |deriv (Real.jacobiTheta₂Cos (y / α)) Y| ≤ C := fun Y ↦ by
    rw [Real.deriv_jacobiTheta₂Cos_right hyα Y, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsin : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) *
        Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y) := by
      simpa [pow_one] using Real.summable_pow_mul_exp_neg_pi_mul_sq_sin_nat 1 hyα Y
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsin.norm).trans
      (hsin.norm.tsum_le_tsum (fun k ↦ ?_)
        (by simpa [pow_one] using Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hyα))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  let g : ℤ → ℝ → ℝ := fun n t ↦
    Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * t)
  let g' : ℤ → ℝ → ℝ := fun n t ↦ (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
    deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * t)
  let u : ℤ → ℝ := fun n ↦ |(n : ℝ)| * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C
  have hg : ∀ n t, t ∈ univ → HasDerivAt (g n) (g' n t) t := fun n t _ ↦ by
    have ho := Real.hasDerivAt_jacobiTheta₂Cos_right hyα ((n : ℝ) * t); rw [← ho.deriv] at ho
    exact ((ho.comp t (by simpa using (hasDerivAt_id t).const_mul (n : ℝ))).const_mul
      _).congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ n t, t ∈ univ → ‖g' n t‖ ≤ u n := fun n t _ ↦ by
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC_bound _) (by positivity)
  have htsum := (hasDerivAt_tsum_of_isPreconnected
    (((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 1 (mul_pos hα hy)).mul_right C).congr
      fun n ↦ by simp only [u, pow_one, show -Real.pi * (n : ℝ) ^ 2 * (α * y) =
        -α * Real.pi * y * (n : ℝ) ^ 2 by ring])
    isOpen_univ isPreconnected_univ hg hg' (mem_univ x)
    ((Real.summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos hα
      ⟨x + y * Complex.I, by simpa using hy⟩).congr fun n ↦ by simp [g])
    (mem_univ x)).const_mul (Real.sqrt (y / α))
  rwa [show (fun t : ℝ ↦ Real.sqrt (y / α) * ∑' n : ℤ, g n t) =
      fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (t + y * Complex.I)) by
    ext t; have him : 0 < ((t : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him,
      Real.latticeTheta_eq_tsum_jacobiTheta₂Cos hα ⟨t + y * Complex.I, him⟩]; simp [g]] at htsum

/-- Explicit series formula for $\partial_x \theta(\alpha; x + i y)$ via `Real.jacobiTheta₂Cos`. -/
theorem deriv_latticeTheta_re_eq_tsum_jacobiTheta₂Cos {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    deriv (fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (t + y * Complex.I))) x =
      Real.sqrt (y / α) * ∑' n : ℤ,
        (n : ℝ) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          deriv (Real.jacobiTheta₂Cos (y / α)) ((n : ℝ) * x) :=
  (hasDerivAt_latticeTheta_re_jacobiTheta₂Cos hα hy x).deriv

private lemma latticeTheta_re_im_eq (α x : ℝ) {y : ℝ} (hy : 0 < y) :
    latticeTheta α (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∑' p : ℤ × ℤ,
        Real.exp (-Real.pi * α * (((p.1 : ℝ) * x + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y)) := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy), latticeTheta_def]
  exact tsum_congr fun p ↦ by simp [norm_sq_div_im_eq p x y]

/-- Termwise $x$-derivative of `Real.latticeTheta` over $\mathbb{Z}^2$:
$\partial_x \theta(\alpha; x + i y) = -\frac{2\pi \alpha}{y} \sum_{(m, n) \in \mathbb{Z}^2}
m (m x + n) e^{-\pi \alpha |m (x + i y) + n|^2 / y}$. -/
theorem hasDerivAt_latticeTheta_re {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (t + y * Complex.I)))
      (-2 * Real.pi * α / y * ∑' p : ℤ × ℤ, (p.1 : ℝ) * ((p.1 : ℝ) * x + p.2) *
        Real.exp (-Real.pi * α *
          (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y))) x := by
  let z₀ : ℍ := ⟨x + y * Complex.I, by simpa using hy⟩
  let g : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    Real.exp (-Real.pi * α * (((p.1 : ℝ) * t + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y))
  let g' : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    (-2 * Real.pi * α / y) * ((p.1 : ℝ) * ((p.1 : ℝ) * t + p.2) * g p t)
  let δ : ℝ := y / 2
  let u : ℤ × ℤ → ℝ := fun p ↦ (2 * Real.pi * α / y) *
    (|(p.1 : ℝ)| * (|(p.1 : ℝ) * x + p.2| + δ * |(p.1 : ℝ)|) *
      Real.exp (-Real.pi * (α / 2) * (‖(p.1 : ℂ) * (z₀ : ℂ) + p.2‖ ^ 2 / y)))
  have hu : Summable u := by
    refine ((summable_latticeTheta_poly_bound (1 + δ) 1 (by positivity) zero_le_one 1
      (half_pos hα) z₀).mul_left (2 * Real.pi * α / y)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun p ↦ ?_
    simp only [u, pow_one, show z₀.re = x by simp [z₀], show z₀.im = y by simp [z₀]]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (by positivity)
    rw [mul_add, mul_left_comm, ← sq, sq_abs]
    nlinarith [sq_abs (p.1 : ℝ), sq_abs ((p.1 : ℝ) * x + p.2),
      sq_nonneg (|(p.1 : ℝ)| - |(p.1 : ℝ) * x + p.2|), sq_nonneg (p.1 : ℝ)]
  have hg : ∀ p t, t ∈ Ioo (x - δ) (x + δ) → HasDerivAt (g p) (g' p t) t := fun p t _ ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ (p.1 : ℝ) * s + p.2) (p.1 : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (p.1 : ℝ)).add_const (p.2 : ℝ)
    exact ((((hinner.fun_pow 2).div_const y).add_const
      ((p.1 : ℝ) ^ 2 * y)).const_mul (-Real.pi * α)).exp.congr_deriv (by dsimp [g', g]; ring)
  have hg' : ∀ p t, t ∈ Ioo (x - δ) (x + δ) → ‖g' p t‖ ≤ u p := fun p t ht ↦ by
    simp only [g', g, u, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hα,
      abs_of_pos hy, abs_of_pos (Real.exp_pos _)]
    have hlin_bd : |(p.1 : ℝ) * t + p.2| ≤ |(p.1 : ℝ) * x + p.2| + δ * |(p.1 : ℝ)| := by
      rw [show (p.1 : ℝ) * t + p.2 = ((p.1 : ℝ) * x + p.2) + (p.1 : ℝ) * (t - x) by ring]
      have htx : |t - x| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, mul_comm |(p.1 : ℝ)|]; gcongr
    have hexp_le : Real.exp (-Real.pi * α * (((p.1 : ℝ) * t + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y)) ≤
        Real.exp (-Real.pi * (α / 2) * (‖(p.1 : ℂ) * (z₀ : ℂ) + p.2‖ ^ 2 / y)) := by
      rw [Real.exp_le_exp, show ‖(p.1 : ℂ) * (z₀ : ℂ) + p.2‖ ^ 2 / y =
          ((p.1 : ℝ) * x + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y by
        simpa [z₀] using norm_sq_div_im_eq p x y]
      have htx_sq : (t - x) ^ 2 ≤ (y / 2) ^ 2 :=
        sq_le_sq' (by dsimp [δ] at ht; linarith [ht.1]) (by dsimp [δ] at ht; linarith [ht.2])
      have hsq : ((p.1 : ℝ) * x + p.2) ^ 2 ≤
          2 * ((p.1 : ℝ) * t + p.2) ^ 2 + (p.1 : ℝ) ^ 2 * (y ^ 2 / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left htx_sq (sq_nonneg (p.1 : ℝ)),
          sq_nonneg (((p.1 : ℝ) * t + p.2) + (p.1 : ℝ) * (t - x))]
      have hq : ((p.1 : ℝ) * x + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y ≤
          2 * (((p.1 : ℝ) * t + p.2) ^ 2 / y + (p.1 : ℝ) ^ 2 * y) := by
        have hdiv : ((p.1 : ℝ) * x + p.2) ^ 2 / y ≤
            2 * (((p.1 : ℝ) * t + p.2) ^ 2 / y) + (p.1 : ℝ) ^ 2 * (y / 2) :=
          (div_le_div_of_nonneg_right hsq hy.le).trans_eq (by field_simp [hy.ne'])
        linarith [mul_nonneg (sq_nonneg (p.1 : ℝ)) hy.le]
      linarith [mul_le_mul_of_nonneg_left hq (mul_pos Real.pi_pos hα).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hlin_bd (abs_nonneg _))
      hexp_le (Real.exp_pos _).le (by positivity)) (by positivity)
  have hxmem : x ∈ Ioo (x - δ) (x + δ) := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hxmem
    ((summable_latticeTheta_term hα z₀).congr fun p ↦ by simp [g, z₀, norm_sq_div_im_eq p x y])
    hxmem
  refine (htsum.congr_of_eventuallyEq (by
    filter_upwards with t; exact latticeTheta_re_im_eq α t hy)).congr_deriv ?_
  rw [← tsum_mul_left]; exact tsum_congr fun p ↦ by dsimp [g', g]; rw [norm_sq_div_im_eq p x y]

/-- Derivative formula over $\mathbb{Z}^2$ for $\partial_x \theta(\alpha; x + i y)$
($\alpha, y > 0$). -/
theorem deriv_latticeTheta_re {α : ℝ} (hα : 0 < α) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    deriv (fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (t + y * Complex.I))) x =
      -2 * Real.pi * α / y * ∑' p : ℤ × ℤ, (p.1 : ℝ) * ((p.1 : ℝ) * x + p.2) *
        Real.exp (-Real.pi * α *
          (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) :=
  (hasDerivAt_latticeTheta_re hα hy x).deriv

private lemma latticeTheta_im_dom_summable {α : ℝ} (hα : 0 < α) (x : ℝ) {y : ℝ} (hy : 0 < y)
    (k : ℕ) :
    Summable fun p : ℤ × ℤ ↦ ((p.1 : ℝ) ^ 2 + ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ k *
      Real.exp (-Real.pi * (α / 4) *
        (((p.1 : ℝ) * x + p.2) ^ 2 / (2 * y) + (p.1 : ℝ) ^ 2 * (2 * y))) := by
  let z2 : ℍ := ⟨x + (2 * y) * Complex.I, by simpa using mul_pos two_pos hy⟩
  refine (summable_latticeTheta_poly_bound 1 (y ^ 2)⁻¹ zero_le_one (by positivity) k
    (r := α / 4) (by positivity) z2).congr fun p ↦ ?_
  rw [show z2.re = x by simp [z2], show ‖(p.1 : ℂ) * (z2 : ℂ) + p.2‖ ^ 2 / z2.im =
      ((p.1 : ℝ) * x + p.2) ^ 2 / (2 * y) + (p.1 : ℝ) ^ 2 * (2 * y) by
    simpa [z2] using norm_sq_div_im_eq p x (2 * y), one_mul, inv_mul_eq_div]

private lemma latticeTheta_im_exp_le (α x y t : ℝ) (hα : 0 < α) (hy : 0 < y)
    (ht : t ∈ Ioo (y / 2) (2 * y)) (p : ℤ × ℤ) :
    Real.exp (-Real.pi * α * (((p.1 : ℝ) * x + p.2) ^ 2 / t + (p.1 : ℝ) ^ 2 * t)) ≤
      Real.exp (-Real.pi * (α / 4) *
        (((p.1 : ℝ) * x + p.2) ^ 2 / (2 * y) + (p.1 : ℝ) ^ 2 * (2 * y))) := by
  rw [Real.exp_le_exp]
  have h3 : (1 / 4 : ℝ) * (((p.1 : ℝ) * x + p.2) ^ 2 / (2 * y) + (p.1 : ℝ) ^ 2 * (2 * y)) ≤
      ((p.1 : ℝ) * x + p.2) ^ 2 / t + (p.1 : ℝ) ^ 2 * t := by
    linarith [div_le_div_of_nonneg_left (sq_nonneg ((p.1 : ℝ) * x + p.2))
      (lt_trans (half_pos hy) ht.1) ht.2.le,
      mul_le_mul_of_nonneg_left ht.1.le (sq_nonneg (p.1 : ℝ)),
      div_nonneg (sq_nonneg ((p.1 : ℝ) * x + p.2)) (by positivity : (0 : ℝ) ≤ 2 * y)]
  linarith [mul_le_mul_of_nonneg_left h3 (mul_pos Real.pi_pos hα).le]

private lemma abs_sq_sub_div_sq_le (x y t : ℝ) (hy : 0 < y) (ht : y / 2 < t) (p : ℤ × ℤ) :
    |(p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2| ≤
      4 * ((p.1 : ℝ) ^ 2 + ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) := by
  have hdiv : ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2 ≤ 4 * (((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (sq_le_sq' (by linarith) ht.le)).trans_eq (by ring)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]; linarith [sq_nonneg (p.1 : ℝ)]

private lemma hasDerivAt_latticeTheta_im_exp (α x t : ℝ) (ht : t ≠ 0) (p : ℤ × ℤ) :
    HasDerivAt (fun s : ℝ ↦
        Real.exp (-Real.pi * α * (((p.1 : ℝ) * x + p.2) ^ 2 / s + (p.1 : ℝ) ^ 2 * s)))
      (-Real.pi * α * ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2) *
        Real.exp (-Real.pi * α * (((p.1 : ℝ) * x + p.2) ^ 2 / t + (p.1 : ℝ) ^ 2 * t))) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ ((p.1 : ℝ) * x + p.2) ^ 2 / s)
      (-(((p.1 : ℝ) * x + p.2) ^ 2) / t ^ 2) t :=
    ((hasDerivAt_const t (((p.1 : ℝ) * x + p.2) ^ 2)).fun_div
      (hasDerivAt_id t) ht).congr_deriv (by simp only [id_eq]; ring)
  have hlin := (hasDerivAt_id t).const_mul ((p.1 : ℝ) ^ 2)
  exact ((hinv.fun_add (by simpa using hlin)).const_mul (-Real.pi * α)).exp.congr_deriv (by ring)

private lemma summable_latticeTheta_im_poly {α : ℝ} (hα : 0 < α) (x : ℝ) {y : ℝ} (hy : 0 < y)
    (k : ℕ) :
    Summable fun p : ℤ × ℤ ↦ ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ k *
      Real.exp (-Real.pi * α *
        (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) := by
  let zy : ℍ := ⟨x + y * Complex.I, by simpa using hy⟩
  have hpoly := summable_latticeTheta_poly_bound 1 (y ^ 2)⁻¹ zero_le_one (by positivity) k hα zy
  rw [show zy.re = x by simp [zy], show zy.im = y by simp [zy]] at hpoly
  refine hpoly.of_norm_bounded fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), one_mul, inv_mul_eq_div]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ k) (Real.exp_pos _).le
  refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]

/-- Termwise $y$-derivative of `Real.latticeTheta` ($\alpha, y > 0$, $x \in \mathbb{R}$). -/
theorem hasDerivAt_latticeTheta_im {α : ℝ} (hα : 0 < α) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + t * Complex.I)))
      (-Real.pi * α * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) *
          Real.exp (-Real.pi * α *
            (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y))) y := by
  let g : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    Real.exp (-Real.pi * α * (((p.1 : ℝ) * x + p.2) ^ 2 / t + (p.1 : ℝ) ^ 2 * t))
  let g' : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    (-Real.pi * α) * (((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2) * g p t)
  let u : ℤ × ℤ → ℝ := fun p ↦ (4 * Real.pi * α) *
    (((p.1 : ℝ) ^ 2 + ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) * Real.exp (-Real.pi * (α / 4) *
      (((p.1 : ℝ) * x + p.2) ^ 2 / (2 * y) + (p.1 : ℝ) ^ 2 * (2 * y))))
  have hu : Summable u := by
    simpa [u, pow_one] using (latticeTheta_im_dom_summable hα x hy 1).mul_left (4 * Real.pi * α)
  have hg : ∀ p t, t ∈ Ioo (y / 2) (2 * y) → HasDerivAt (g p) (g' p t) t := fun p t ht ↦
    (hasDerivAt_latticeTheta_im_exp α x t (lt_trans (half_pos hy) ht.1).ne' p).congr_deriv
      (by dsimp [g', g]; ring)
  have hg' : ∀ p t, t ∈ Ioo (y / 2) (2 * y) → ‖g' p t‖ ≤ u p := fun p t ht ↦ by
    simp only [g', g, u, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_sq_sub_div_sq_le x y t hy ht.1 p)
      (latticeTheta_im_exp_le α x y t hα hy ht p) (Real.exp_pos _).le (by positivity))
      (by positivity)).trans_eq (by ring)
  have hymem : y ∈ Ioo (y / 2) (2 * y) := ⟨half_lt_self hy, by linarith⟩
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hymem
    ((summable_latticeTheta_term hα ⟨x + y * Complex.I, by simpa using hy⟩).congr
      fun p ↦ by simp [g, norm_sq_div_im_eq p x y]) hymem
  refine (htsum.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact latticeTheta_re_im_eq α x ht)).congr_deriv ?_
  rw [← tsum_mul_left]; exact tsum_congr fun p ↦ by simp [g', g, norm_sq_div_im_eq p x y]

/-- Derivative formula for $\partial_y \theta(\alpha; x + i y)$ ($\alpha, y > 0$). -/
theorem deriv_latticeTheta_im {α : ℝ} (hα : 0 < α) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + t * Complex.I))) y =
      -Real.pi * α * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) *
          Real.exp (-Real.pi * α *
            (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) :=
  (hasDerivAt_latticeTheta_im hα x hy).deriv

/-- Termwise second $y$-derivative of `Real.latticeTheta`
($\alpha, y > 0$, $x \in \mathbb{R}$). -/
theorem hasDerivAt_deriv_latticeTheta_im {α : ℝ} (hα : 0 < α) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦
        deriv (fun u : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + u * Complex.I))) t)
      (∑' p : ℤ × ℤ,
        ((Real.pi * α) ^ 2 * ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ 2 -
          2 * Real.pi * α * ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 3) *
          Real.exp (-Real.pi * α *
            (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y))) y := by
  let E_p : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    Real.exp (-Real.pi * α * (((p.1 : ℝ) * x + p.2) ^ 2 / t + (p.1 : ℝ) ^ 2 * t))
  let g : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    (-Real.pi * α) * (((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2) * E_p p t)
  let g' : ℤ × ℤ → ℝ → ℝ := fun p t ↦
    ((Real.pi * α) ^ 2 * ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2) ^ 2 -
      2 * Real.pi * α * ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 3) * E_p p t
  let C : ℝ := 16 * (Real.pi * α) ^ 2
  let D : ℝ := 16 * Real.pi * α / y
  let Q : ℤ × ℤ → ℝ := fun p ↦ (p.1 : ℝ) ^ 2 + ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2
  let u : ℤ × ℤ → ℝ := fun p ↦ (C * Q p ^ 2 + D * Q p) *
    Real.exp (-Real.pi * (α / 4) *
      (((p.1 : ℝ) * x + p.2) ^ 2 / (2 * y) + (p.1 : ℝ) ^ 2 * (2 * y)))
  have hu : Summable u := by
    simpa [u, Q, add_mul, pow_one, mul_assoc] using
      ((latticeTheta_im_dom_summable hα x hy 2).mul_left C).add
        ((latticeTheta_im_dom_summable hα x hy 1).mul_left D)
  have hg : ∀ p t, t ∈ Ioo (y / 2) (2 * y) → HasDerivAt (g p) (g' p t) t := fun p t ht ↦ by
    have ht0 : t ≠ 0 := (lt_trans (half_pos hy) ht.1).ne'
    have hcoeff : HasDerivAt (fun s : ℝ ↦ (p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / s ^ 2)
        (2 * ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 3) t :=
      ((hasDerivAt_const t ((p.1 : ℝ) ^ 2)).sub ((hasDerivAt_const t _).fun_div
        ((hasDerivAt_id t).fun_pow 2) (pow_ne_zero 2 ht0))).congr_deriv
        (by simp only [id_eq]; field_simp [ht0]; ring)
    exact ((hcoeff.mul (hasDerivAt_latticeTheta_im_exp α x t ht0 p)).const_mul
      (-Real.pi * α)).congr_deriv (by dsimp [g', E_p]; ring)
  have hg' : ∀ p t, t ∈ Ioo (y / 2) (2 * y) → ‖g' p t‖ ≤ u p := fun p t ht ↦ by
    have ht_pos : 0 < t := lt_trans (half_pos hy) ht.1
    have habs_sq : ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2) ^ 2 ≤ 16 * Q p ^ 2 := by
      simpa [Q, sq_abs, mul_pow] using (pow_le_pow_left₀ (abs_nonneg _)
        (abs_sq_sub_div_sq_le x y t hy ht.1 p) 2).trans_eq (by ring)
    have h1 : ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 3 ≤ 8 * (((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) / y :=
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) ht.1.le 3)).trans_eq (by field_simp [hy.ne']; ring)
    have hcube_le : 2 * Real.pi * α * ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 3 ≤ D * Q p := by
      have h2 : 2 * Real.pi * α * ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 3 ≤
          D * (((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) := by
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by simp only [D]; ring)
      exact h2.trans (mul_le_mul_of_nonneg_left
        (by simp [Q]; linarith [sq_nonneg (p.1 : ℝ)]) (by positivity))
    have hcoeff_abs : |(Real.pi * α) ^ 2 * ((p.1 : ℝ) ^ 2 -
        ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 2) ^ 2 -
        2 * Real.pi * α * ((p.1 : ℝ) * x + p.2) ^ 2 / t ^ 3| ≤ C * Q p ^ 2 + D * Q p := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact add_le_add ((mul_le_mul_of_nonneg_left habs_sq (by positivity)).trans_eq
        (by simp only [C]; ring)) hcube_le
    simp only [g', Real.norm_eq_abs, abs_mul]; rw [abs_of_pos (Real.exp_pos _ : 0 < E_p p t)]
    exact mul_le_mul hcoeff_abs (latticeTheta_im_exp_le α x y t hα hy ht p)
      (Real.exp_pos _).le (by positivity)
  have hymem : y ∈ Ioo (y / 2) (2 * y) := ⟨half_lt_self hy, by linarith⟩
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hymem
    (by simpa [g, E_p, pow_one, norm_sq_div_im_eq _ x y] using
      (summable_latticeTheta_im_poly hα x hy 1).mul_left (-Real.pi * α)) hymem
  refine (htsum.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    rw [deriv_latticeTheta_im hα x ht, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by simp [g, E_p, norm_sq_div_im_eq p x t])).congr_deriv
    (tsum_congr fun p ↦ by simp [g', E_p, norm_sq_div_im_eq p x y])

/-- Differential identity for $\partial_{yy}\theta + \frac{2}{y}\partial_y\theta$
($\alpha, y > 0$, $x \in \mathbb{R}$). -/
theorem deriv_deriv_latticeTheta_im_add_two_div_im {α : ℝ} (hα : 0 < α) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦
        deriv (fun u : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + u * Complex.I))) t) y +
      (2 / y) * deriv
        (fun u : ℝ ↦ latticeTheta α (UpperHalfPlane.ofComplex (x + u * Complex.I))) y =
      (Real.pi * α) ^ 2 * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ 2 *
          Real.exp (-Real.pi * α *
            (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) -
      (2 * Real.pi * α / y) * ∑' p : ℤ × ℤ,
        (p.1 : ℝ) ^ 2 * Real.exp (-Real.pi * α *
          (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) := by
  let zy : ℍ := ⟨x + y * Complex.I, by simpa using hy⟩
  let E_xy : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-Real.pi * α *
    (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y))
  have hs_diff : Summable fun p : ℤ × ℤ ↦
      ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) * E_xy p := by
    simpa only [pow_one, E_xy] using summable_latticeTheta_im_poly hα x hy 1
  have hs_sq := summable_latticeTheta_im_poly hα x hy 2
  have hs_lin : Summable fun p : ℤ × ℤ ↦ ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 3 * E_xy p := by
    have hpoly := summable_latticeTheta_poly_bound 0 (y ^ 3)⁻¹ le_rfl (by positivity) 1 hα zy
    rw [show zy.re = x by simp [zy], show zy.im = y by simp [zy]] at hpoly
    exact hpoly.congr fun p ↦ by simp [zy, E_xy, div_eq_mul_inv, mul_comm]
  rw [(hasDerivAt_deriv_latticeTheta_im hα x hy).deriv, deriv_latticeTheta_im hα x hy,
    show (fun p : ℤ × ℤ ↦ ((Real.pi * α) ^ 2 *
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ 2 -
        2 * Real.pi * α * ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 3) * E_xy p) =
      fun p : ℤ × ℤ ↦ (Real.pi * α) ^ 2 * (((p.1 : ℝ) ^ 2 -
        ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ 2 * E_xy p) -
        (2 * Real.pi * α) * (((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 3 * E_xy p) by ext p; ring,
    (hs_sq.mul_left _).tsum_sub (hs_lin.mul_left _), tsum_mul_left, tsum_mul_left,
    show (2 / y) * (-Real.pi * α * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) * E_xy p) =
      -(2 * Real.pi * α / y) * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) * E_xy p by ring]
  have hcomb :
      -(2 * Real.pi * α) * ∑' p : ℤ × ℤ, ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 3 * E_xy p +
      -(2 * Real.pi * α / y) * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) * E_xy p =
      -(2 * Real.pi * α / y) * ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 * E_xy p := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs_lin.mul_left _).tsum_add (hs_diff.mul_left _)]
    refine tsum_congr fun p ↦ ?_; field_simp [hy.ne']; ring
  linarith

private lemma differentiableAt_latticeTheta_hexagonalPoint {α : ℝ} (hα : 0 < α) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      latticeTheta α (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
      (1 / 2, Real.sqrt 3 / 2) := by
  have hmem : (α, (1 / 2 : ℝ), Real.sqrt 3 / 2) ∈ Ioi (0 : ℝ) ×ˢ univ ×ˢ Ioi (0 : ℝ) :=
    ⟨hα, mem_univ _, div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos⟩
  have hcd := (contDiffOn_latticeTheta.contDiffAt
    ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_Ioi)).mem_nhds hmem)).differentiableAt (by simp)
  change DifferentiableAt ℝ ((fun q : ℝ × ℝ × ℝ ↦
    latticeTheta q.1 (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I))) ∘
    fun p : ℝ × ℝ ↦ (α, p)) (1 / 2, Real.sqrt 3 / 2)
  exact hcd.comp (1 / 2, Real.sqrt 3 / 2)
    ((differentiableAt_const α).prodMk differentiableAt_id)

/-- Vanishing of $\partial_x \theta(\alpha; \frac{1}{2} + i \frac{\sqrt{3}}{2}) = 0$ for
$\alpha > 0$. -/
theorem deriv_latticeTheta_re_hexagonalPoint {α : ℝ} (hα : 0 < α) :
    deriv (fun x : ℝ ↦
      latticeTheta α (UpperHalfPlane.ofComplex ((x : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)))
      (1 / 2) = 0 :=
  UpperHalfPlane.deriv_re_eq_zero_at_hexagonalPoint_of_invariant
    (differentiableAt_latticeTheta_hexagonalPoint hα)
    (fun z ↦ latticeTheta_smul α ModularGroup.T z) (fun z ↦ latticeTheta_J_smul α z)

/-- Vanishing of $\partial_y \theta(\alpha; \frac{1}{2} + i \frac{\sqrt{3}}{2}) = 0$ for
$\alpha > 0$. -/
theorem deriv_latticeTheta_im_hexagonalPoint {α : ℝ} (hα : 0 < α) :
    deriv (fun y : ℝ ↦
      latticeTheta α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)))
      (Real.sqrt 3 / 2) = 0 :=
  UpperHalfPlane.deriv_im_eq_zero_at_hexagonalPoint_of_invariant
    (differentiableAt_latticeTheta_hexagonalPoint hα)
    (fun z ↦ latticeTheta_smul α ModularGroup.S z)
    (fun z ↦ latticeTheta_smul α ModularGroup.T z) (fun z ↦ latticeTheta_J_smul α z)

end Real

end
