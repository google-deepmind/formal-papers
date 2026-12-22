module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Analytic Branch of the Determinant Square Root on Complex Symmetric Matrices

This module constructs and characterizes the canonical continuous branch `complexDetSqrt` of
$(\det A)^{1/2}$ on the domain of complex symmetric matrices
$$\{A \in \mathrm{Mat}_{m \times m}(\mathbb{C}) : A^\top = A,\; \det A \ne 0,\;
\mathrm{Re}(A) \succeq 0\},$$
normalized by $\det^{1/2}(I_m) = 1$, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `MeasureTheory.det_ne_zero_of_re_posDef`: if $A^\top = A$ and $\mathrm{Re}(A) \succ 0$, then
  $\det A \ne 0$.
* `MeasureTheory.complexDetSqrt`: defined as $\lim_{\varepsilon \to 0^+} \pi^{m/2} /
  \int_{\mathbb{R}^m} e^{-x^\top (A + \varepsilon I) x}\,dx$.
* `MeasureTheory.complexDetSqrt_sq`, `MeasureTheory.complexDetSqrt_ne_zero`:
  $(\mathrm{complexDetSqrt}\,A)^2 = \det A$ and $\mathrm{complexDetSqrt}\,A \ne 0$.
* `MeasureTheory.complexDetSqrt_ofReal`, `MeasureTheory.complexDetSqrt_one`,
  `MeasureTheory.complexDetSqrt_I_smul`: evaluations at real positive definite $A_0$, at $I_m$,
  and at purely imaginary $i A_0$.
* `MeasureTheory.complexDetSqrt_I_smul_finFour_ne_cpow`: branch-cut witness at $m = 4$,
  $A = i I_4$, where $\mathrm{complexDetSqrt}(i I_4) = -1 \ne 1 = (\det(i I_4))^{1/2}$.
* `MeasureTheory.continuousOn_complexDetSqrt`, `MeasureTheory.complexDetSqrt_unique`:
  continuity and uniqueness of `complexDetSqrt`.
* `MeasureTheory.exists_congruence_diag_and_complexDetSqrt`: simultaneous real congruence
  diagonalization $T^\top A T = \mathrm{diag}(1 + i\mu_j)$ and exact evaluation of
  `complexDetSqrt A` when $\mathrm{Re}(A) \succ 0$.

## References

* Nicola Garofalo, Alessandra Lunardi, *Schrödinger semigroups and the Hörmander hypoellipticity
  condition*, arXiv:2406.04441 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology Matrix
open scoped InnerProductSpace ComplexOrder

namespace MeasureTheory

/-! ### Section 1: Elementary Power, Linear Change-of-Variables, and Basis Helpers -/

private def cvec {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Fin m → ℂ :=
  fun i ↦ (x.ofLp i : ℂ)

private lemma tendsto_finset_prod {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_c {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_natCast_mul]
  have hmul : ((2 : ℕ) : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z := by
    push_cast; ring
  rw [hmul, Complex.exp_log hz]

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have h2 := congrArg (· ^ 2) h
  rw [cpow_half_sq hz, zero_pow two_ne_zero] at h2
  exact hz h2

private lemma cpow_half_ofReal {a : ℝ} (ha : 0 ≤ a) :
    ((a : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]
  norm_num

private lemma cpow_half_div_of_re_pos {a : ℝ} (ha : 0 < a) {b : ℂ} (hb : 0 < b.re) :
    ((a : ℂ) / b) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) / b ^ (1 / 2 : ℂ) := by
  have hb0 : b ≠ 0 := by intro h; rw [h, Complex.zero_re] at hb; exact lt_irrefl 0 hb
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdiv0 : (a : ℂ) / b ≠ 0 := div_ne_zero ha0 hb0
  have harg_b : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hb_arg_ne : b.arg ≠ Real.pi := by linarith [(abs_lt.mp harg_b).2, Real.pi_pos]
  have harg_inv : (b⁻¹).arg = -b.arg := by
    rw [Complex.arg_inv, ite_eq_right hb_arg_ne]
  have harg_sum : (a : ℂ).arg + (b⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add, harg_inv]
    have := abs_lt.mp harg_b
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Complex.cpow_def_of_ne_zero hdiv0, div_eq_mul_inv,
    Complex.log_mul ha0 (inv_ne_zero hb0) harg_sum,
    Complex.log_inv b hb_arg_ne, ← sub_eq_add_neg, sub_mul, Complex.exp_sub,
    ← Complex.cpow_def_of_ne_zero ha0, ← Complex.cpow_def_of_ne_zero hb0,
    cpow_half_ofReal ha.le]

private lemma cpow_half_I_mul {lam : ℝ} (hlam : 0 < lam) :
    (Complex.I * (lam : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.exp (Complex.I * (Real.pi / 4)) * (lam.sqrt : ℂ) := by
  have hlam0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hlam0)]
  have harg : Complex.I.arg + (lam : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I, Complex.arg_ofReal_of_nonneg hlam.le, add_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog : Complex.log (Complex.I * (lam : ℂ)) =
      Complex.I * (Real.pi / 2) + (Real.log lam : ℂ) := by
    rw [Complex.log_mul I_ne_zero hlam0 harg, Complex.log_I, Complex.ofReal_log hlam.le]
    ring
  rw [hlog, add_mul, Complex.exp_add]
  congr 1
  · congr 1; ring
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlam, Complex.ofReal_exp]
    congr 1; push_cast; ring

private lemma dotProduct_mulVec_orthonormalBasis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (B : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ)
    (hB : ∀ j : Fin m, B.mulVec (b j).ofLp = (μ j) • (b j).ofLp)
    (x : EuclideanSpace ℝ (Fin m)) :
    star x.ofLp ⬝ᵥ B.mulVec x.ofLp = ∑ j : Fin m, μ j * ⟪x, b j⟫_ℝ ^ 2 := by
  have hx_eq : x = ∑ j : Fin m, ⟪x, b j⟫_ℝ • b j := by
    apply b.repr.injective; ext j; simp [b.repr_apply_apply, real_inner_comm, Pi.single_apply]
  have hmul : B.mulVec x.ofLp = ∑ j : Fin m, (⟪x, b j⟫_ℝ * μ j) • (b j).ofLp := by
    nth_rw 1 [hx_eq]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hB, mul_smul]
  rw [hmul]; nth_rw 1 [hx_eq]; rw [WithLp.ofLp_sum, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [WithLp.ofLp_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow]; simp only [smul_eq_mul]; ring
  · intro j _ hji
    rw [WithLp.ofLp_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      b.orthonormal.inner_eq_zero hji.symm]; simp only [smul_eq_mul, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private noncomputable def mulVecMeasEquiv {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : W.det ≠ 0) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  let hW_unit : IsUnit W.det := hW.isUnit
  let eL : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := W.mulVec
      invFun := W⁻¹.mulVec
      map_add' := W.mulVec_add
      map_smul' := W.mulVec_smul
      left_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW_unit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_unit, Matrix.one_mulVec] }
  eL.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma integral_comp_matrix_mulVec {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.det ≠ 0) (f : (Fin m → ℝ) → ℂ) :
    ∫ y : Fin m → ℝ, f (W.mulVec y) = (|W.det|⁻¹ : ℝ) • ∫ x : Fin m → ℝ, f x := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin W
  have hdet : LinearMap.det L = W.det := Matrix.det_mulVecLin W
  have hLdet : LinearMap.det L ≠ 0 := hdet ▸ hW
  have hmap : Measure.map (mulVecMeasEquiv W hW) (volume : Measure (Fin m → ℝ)) =
      ENNReal.ofReal |W.det⁻¹| • volume := by
    have hfun : (mulVecMeasEquiv W hW : (Fin m → ℝ) → (Fin m → ℝ)) = L := by
      ext y i; simp [mulVecMeasEquiv, L]
    rw [hfun, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hLdet, hdet]
  have heq : ∫ x : Fin m → ℝ, f (mulVecMeasEquiv W hW x) =
      ∫ y : Fin m → ℝ, f y ∂Measure.map (mulVecMeasEquiv W hW) volume :=
    (integral_map_equiv (μ := (volume : Measure (Fin m → ℝ))) (mulVecMeasEquiv W hW) f).symm
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at heq
  simpa [mulVecMeasEquiv, smul_eq_mul] using heq

private lemma integral_euclidean_comp_mulVec {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.det ≠ 0) (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin m), f x =
      ((|W.det| : ℝ) : ℂ) * ∫ y : Fin m → ℝ, f (WithLp.toLp 2 (W.mulVec y)) := by
  have heq : ∫ x : EuclideanSpace ℝ (Fin m), f x = ∫ y : Fin m → ℝ, f (WithLp.toLp 2 y) := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
    exact (hmp.integral_comp' f).symm
  have hcomp : ∫ y : Fin m → ℝ, f (WithLp.toLp 2 (W.mulVec y)) =
      (|W.det|⁻¹ : ℝ) • ∫ y : Fin m → ℝ, f (WithLp.toLp 2 y) :=
    integral_comp_matrix_mulVec hW (fun y ↦ f (WithLp.toLp 2 y))
  rw [heq, hcomp, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv]
  have hdet_ne : ((|W.det| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hW).ne'
  rw [mul_inv_cancel₀ hdet_ne, one_mul]

/-! ### Section 2: Complex Symmetric Matrices and Congruent Diagonalization -/

private def complexGaussSet (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {A : Matrix (Fin m) (Fin m) ℂ | Aᵀ = A ∧ A.det ≠ 0 ∧ (A.map Complex.re).PosSemidef}

private lemma matrix_map_re_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : Aᵀ = A) : (A.map Complex.re)ᵀ = A.map Complex.re := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Complex.re (congrFun (congrFun hA i) j)

private lemma matrix_map_im_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : Aᵀ = A) : (A.map Complex.im)ᵀ = A.map Complex.im := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Complex.im (congrFun (congrFun hA i) j)

private lemma matrix_eq_re_add_I_im {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    A = (A.map Complex.re).map Complex.ofReal +
      Complex.I • (A.map Complex.im).map Complex.ofReal := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (Complex.re_add_im (A i j)).symm.trans (by ring)

private lemma re_star_dotProduct_mulVec_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : Aᵀ = A) (v : Fin m → ℂ) :
    (star v ⬝ᵥ A.mulVec v).re =
      (fun i ↦ (v i).re) ⬝ᵥ (A.map Complex.re).mulVec (fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (A.map Complex.re).mulVec (fun i ↦ (v i).im) := by
  let a : Fin m → ℝ := fun i ↦ (v i).re
  let b : Fin m → ℝ := fun i ↦ (v i).im
  let R := A.map Complex.re
  let S := A.map Complex.im
  have hS : Sᵀ = S := matrix_map_im_transpose hA
  have hsum_sym : (∑ i : Fin m, ∑ j : Fin m, a i * S i j * b j) =
      ∑ i : Fin m, ∑ j : Fin m, b i * S i j * a j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hSij : S i j = S j i := (congrFun (congrFun hS i) j).symm
    rw [hSij]; ring
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  rw [Complex.re_sum]
  have hre : (∑ i : Fin m, ((∑ j : Fin m, (starRingEnd ℂ) (v i) * (A i j * v j))).re) =
      ∑ i : Fin m, ∑ j : Fin m,
        (a i * R i j * a j + b i * R i j * b j - a i * S i j * b j + b i * S i j * a j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      a, b, R, S, Matrix.map_apply]
    ring
  rw [hre]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_sym, sub_add_cancel]
  simp only [a, b, R]
  refine congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- A complex symmetric matrix `A` with positive definite real part `A.map Complex.re`
is invertible (`A.det ≠ 0`). -/
theorem det_ne_zero_of_re_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hre : (star v ⬝ᵥ A.mulVec v).re = 0 := by
    rw [hv_mul, dotProduct_zero, Complex.zero_re]
  rw [re_star_dotProduct_mulVec_eq hA_sym v] at hre
  let a : Fin m → ℝ := fun i ↦ (v i).re
  let b : Fin m → ℝ := fun i ↦ (v i).im
  have ha_nonneg : 0 ≤ star a ⬝ᵥ (A.map Complex.re).mulVec a :=
    hA_re.posSemidef.dotProduct_mulVec_nonneg a
  have hb_nonneg : 0 ≤ star b ⬝ᵥ (A.map Complex.re).mulVec b :=
    hA_re.posSemidef.dotProduct_mulVec_nonneg b
  simp only [star_trivial] at ha_nonneg hb_nonneg
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    ext i
    · exact Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
  rcases hne with ha | hb
  · have := hA_re.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith
  · have := hA_re.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith

private lemma add_smul_one_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (c : ℂ) : (A + c • (1 : Matrix (Fin m) (Fin m) ℂ))ᵀ = A + c • 1 := by
  rw [Matrix.transpose_add, hA_sym, Matrix.transpose_smul, Matrix.transpose_one]

private lemma add_smul_one_map_re {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (r : ℝ) :
    (A + (r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).map Complex.re = A.map Complex.re + r • 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma add_smul_one_re_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_re : (A.map Complex.re).PosSemidef) {eps : ℝ} (heps : 0 < eps) :
    ((A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).map Complex.re).PosDef := by
  rw [add_smul_one_map_re]
  exact Matrix.PosDef.posSemidef_add hA_re (Matrix.PosDef.one.smul heps)

private lemma re_cvec_dotProduct_mulVec_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (cvec x ⬝ᵥ M.mulVec (cvec x)).re = star x.ofLp ⬝ᵥ (M.map Complex.re).mulVec x.ofLp := by
  simp only [dotProduct, Matrix.mulVec, cvec, star_trivial, Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.map_apply]

private lemma re_cvec_dotProduct_mulVec_ge_of_add_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_re : (A.map Complex.re).PosSemidef) {eps : ℝ}
    (x : EuclideanSpace ℝ (Fin m)) :
    eps * ‖x‖ ^ 2 ≤
      (cvec x ⬝ᵥ (A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (cvec x)).re := by
  rw [re_cvec_dotProduct_mulVec_eq, add_smul_one_map_re, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ star x.ofLp ⬝ᵥ (A.map Complex.re).mulVec x.ofLp :=
    hA_re.dotProduct_mulVec_nonneg x.ofLp
  have h2 : star x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq]
  rw [h2]
  linarith

private lemma exists_congruence_diag_of_re_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) :
    ∃ (T : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      T.det ≠ 0 ∧
      (T.map Complex.ofReal)ᵀ * A * (T.map Complex.ofReal) =
        Matrix.diagonal (fun j ↦ (1 : ℂ) + Complex.I * (μ j : ℂ)) := by
  let R := A.map Complex.re
  let S := A.map Complex.im
  let b₁ := hA_re.1.eigenvectorBasis
  let lam := hA_re.1.eigenvalues
  let W₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (b₁ j).ofLp i * (lam j).sqrt⁻¹
  have hW₀_R : W₀ᵀ * R * W₀ = 1 := by
    ext j k
    have hmul_col : ∀ l : Fin m,
        R.mulVec (fun i ↦ W₀ i l) = (lam l * (lam l).sqrt⁻¹) • (b₁ l).ofLp := by
      intro l
      have hcol : (fun i ↦ W₀ i l) = (lam l).sqrt⁻¹ • (b₁ l).ofLp := by
        ext i; simp [W₀, mul_comm]
      rw [hcol, Matrix.mulVec_smul, hA_re.1.mulVec_eigenvectorBasis, smul_smul, mul_comm]
    have hdot : (W₀ᵀ * R * W₀) j k = (fun i ↦ W₀ i j) ⬝ᵥ R.mulVec (fun i ↦ W₀ i k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot, hmul_col k]
    have hcolj : (fun i ↦ W₀ i j) = (lam j).sqrt⁻¹ • (b₁ j).ofLp := by
      ext i; simp [W₀, mul_comm]
    rw [hcolj, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← star_trivial (b₁ j).ofLp, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    by_cases hjk : j = k
    · subst hjk
      have hlam_pos : 0 < lam j := hA_re.eigenvalues_pos j
      rw [real_inner_comm, real_inner_self_eq_norm_sq, b₁.orthonormal.norm_eq_one, one_pow,
        mul_one, Matrix.one_apply_eq]
      calc (lam j).sqrt⁻¹ * (lam j * (lam j).sqrt⁻¹)
          = lam j / ((lam j).sqrt ^ 2) := by rw [sq]; ring
        _ = lam j / lam j := by rw [Real.sq_sqrt hlam_pos.le]
        _ = 1 := div_self hlam_pos.ne'
    · rw [b₁.orthonormal.inner_eq_zero hjk, mul_zero, mul_zero, Matrix.one_apply_ne hjk]
  let S₁ : Matrix (Fin m) (Fin m) ℝ := W₀ᵀ * S * W₀
  have hS₁ : S₁.IsHermitian := by
    ext i j
    simp only [S₁, Matrix.conjTranspose_apply, star_trivial, Matrix.mul_assoc]
    have hT : (W₀ᵀ * (S * W₀))ᵀ = W₀ᵀ * (S * W₀) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        matrix_map_im_transpose hA_sym, Matrix.mul_assoc]
    exact congrFun (congrFun hT i) j
  let b₂ := hS₁.eigenvectorBasis
  let μ := hS₁.eigenvalues
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (b₂ j).ofLp i
  have hU_orth : Uᵀ * U = 1 := by
    ext j k
    have hdot : (Uᵀ * U) j k = ⟪b₂ j, b₂ k⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp [Matrix.mul_apply, U, dotProduct]
    rw [hdot]
    by_cases hjk : j = k
    · subst hjk
      rw [real_inner_self_eq_norm_sq, b₂.orthonormal.norm_eq_one, one_pow, Matrix.one_apply_eq]
    · rw [b₂.orthonormal.inner_eq_zero hjk, Matrix.one_apply_ne hjk]
  have hU_S₁ : Uᵀ * S₁ * U = Matrix.diagonal μ := by
    ext j k
    have hmul_col : ∀ l : Fin m, S₁.mulVec (fun i ↦ U i l) = μ l • (b₂ l).ofLp :=
      fun l ↦ hS₁.mulVec_eigenvectorBasis l
    have hdot : (Uᵀ * S₁ * U) j k = (fun i ↦ U i j) ⬝ᵥ S₁.mulVec (fun i ↦ U i k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot, hmul_col k, dotProduct_smul, smul_eq_mul,
      show ((fun i ↦ U i j) ⬝ᵥ (b₂ k).ofLp) = ⟪b₂ k, b₂ j⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl]
    by_cases hjk : j = k
    · subst hjk
      rw [real_inner_self_eq_norm_sq, b₂.orthonormal.norm_eq_one, one_pow, mul_one,
        Matrix.diagonal_apply_eq]
    · rw [b₂.orthonormal.inner_eq_zero (Ne.symm hjk), mul_zero, Matrix.diagonal_apply_ne _ hjk]
  let T : Matrix (Fin m) (Fin m) ℝ := W₀ * U
  have hTR : Tᵀ * R * T = 1 := by
    calc Tᵀ * R * T = Uᵀ * (W₀ᵀ * R * W₀) * U := by
          simp only [T, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * 1 * U := by rw [hW₀_R]
      _ = Uᵀ * U := by rw [Matrix.mul_one]
      _ = 1 := hU_orth
  have hTS : Tᵀ * S * T = Matrix.diagonal μ := by
    calc Tᵀ * S * T = Uᵀ * (W₀ᵀ * S * W₀) * U := by
          simp only [T, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * S₁ * U := rfl
      _ = Matrix.diagonal μ := hU_S₁
  have hT_det : T.det ≠ 0 := by
    have hdet := congrArg Matrix.det hTR
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    intro h0
    rw [h0, zero_mul, zero_mul] at hdet
    exact zero_ne_one hdet
  refine ⟨T, μ, hT_det, ?_⟩
  rw [matrix_eq_re_add_I_im A]
  have hmap_mul : ∀ M : Matrix (Fin m) (Fin m) ℝ,
      (T.map Complex.ofReal)ᵀ * (M.map Complex.ofReal) * (T.map Complex.ofReal) =
        (Tᵀ * M * T).map Complex.ofReal := by
    intro M
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hmap_mul R, hmap_mul S,
    hTR, hTS]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

private noncomputable def gaussIntegral {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(cvec x ⬝ᵥ M.mulVec (cvec x)))

private noncomputable def gaussApprox {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (eps : ℝ) : ℂ :=
  ((Real.pi.sqrt : ℂ) ^ m) /
    gaussIntegral (A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))

private lemma gaussIntegral_eq_of_re_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM_sym : Mᵀ = M) (hM_re : (M.map Complex.re).PosDef) :
    ∃ (T : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      T.det ≠ 0 ∧
      (T.map Complex.ofReal)ᵀ * M * (T.map Complex.ofReal) =
        Matrix.diagonal (fun j ↦ (1 : ℂ) + Complex.I * (μ j : ℂ)) ∧
      gaussIntegral M = ((|T.det| : ℝ) : ℂ) *
        ∏ j : Fin m, ((Real.pi : ℂ) / ((1 : ℂ) + Complex.I * (μ j : ℂ))) ^ (1 / 2 : ℂ) ∧
      ((Real.pi.sqrt : ℂ) ^ m / gaussIntegral M) =
        ((|T.det|⁻¹ : ℝ) : ℂ) *
          ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) ∧
      ((Real.pi.sqrt : ℂ) ^ m / gaussIntegral M) ^ 2 = M.det ∧
      gaussIntegral M ≠ 0 := by
  obtain ⟨T, μ, hT_det, hT_diag⟩ := exists_congruence_diag_of_re_posDef hM_sym hM_re
  have hint : gaussIntegral M = ((|T.det| : ℝ) : ℂ) *
      ∏ j : Fin m, ((Real.pi : ℂ) / ((1 : ℂ) + Complex.I * (μ j : ℂ))) ^ (1 / 2 : ℂ) := by
    dsimp only [gaussIntegral]
    rw [integral_euclidean_comp_mulVec hT_det]
    congr 1
    have hquad : ∀ y : Fin m → ℝ,
        cvec (WithLp.toLp 2 (T.mulVec y)) ⬝ᵥ M.mulVec (cvec (WithLp.toLp 2 (T.mulVec y))) =
          ∑ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) * (y j : ℂ) ^ 2 := by
      intro y
      have hvec : cvec (WithLp.toLp 2 (T.mulVec y)) =
          (T.map Complex.ofReal).mulVec (fun i ↦ (y i : ℂ)) := by
        ext i
        simp [cvec, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hvec, Matrix.mulVec_mulVec]
      nth_rw 1 [← Matrix.vecMul_transpose]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hT_diag,
        ← Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hquad]
    have hre_pos : ∀ j : Fin m, 0 < ((1 : ℂ) + Complex.I * (μ j : ℂ)).re := fun j ↦ by simp
    simpa using GaussianFourier.integral_cexp_neg_sum_mul_add hre_pos (fun _ ↦ (0 : ℂ))
  have hdiv : ((Real.pi.sqrt : ℂ) ^ m / gaussIntegral M) =
      ((|T.det|⁻¹ : ℝ) : ℂ) * ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [hint]
    have hprod_div : (∏ j : Fin m, ((Real.pi : ℂ) /
        ((1 : ℂ) + Complex.I * (μ j : ℂ))) ^ (1 / 2 : ℂ)) =
        (Real.pi.sqrt : ℂ) ^ m /
          ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := by
      have hterm : ∀ j : Fin m,
          ((Real.pi : ℂ) / ((1 : ℂ) + Complex.I * (μ j : ℂ))) ^ (1 / 2 : ℂ) =
            (Real.pi.sqrt : ℂ) / ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := fun j ↦
        cpow_half_div_of_re_pos Real.pi_pos (by simp)
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hpi0 : (Real.pi.sqrt : ℂ) ^ m ≠ 0 :=
      pow_ne_zero m (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
    have hprod0 : (∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        cpow_half_ne_zero (fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
    have hT0 : ((|T.det| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hT_det).ne'
    rw [hprod_div, Complex.ofReal_inv]
    field_simp [hpi0, hprod0, hT0]
  have hsq : ((Real.pi.sqrt : ℂ) ^ m / gaussIntegral M) ^ 2 = M.det := by
    rw [hdiv, mul_pow, ← Finset.prod_pow]
    have hdet_eq : (T.det : ℂ) ^ 2 * M.det = ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) := by
      have hd := congrArg Matrix.det hT_diag
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
      have hTmap : (T.map Complex.ofReal).det = (T.det : ℂ) := by
        rw [show T.map Complex.ofReal = Complex.ofRealHom.mapMatrix T from rfl,
          ← RingHom.map_det, Complex.ofRealHom_eq_coe]
      rw [hTmap] at hd
      calc (T.det : ℂ) ^ 2 * M.det = (T.det : ℂ) * M.det * (T.det : ℂ) := by ring
        _ = ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) := hd
    have hterm_sq : ∀ j : Fin m,
        (((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
          (1 : ℂ) + Complex.I * (μ j : ℂ) := fun j ↦
      cpow_half_sq (fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
    simp_rw [hterm_sq, ← hdet_eq]
    have habs_sq : ((|T.det|⁻¹ : ℝ) : ℂ) ^ 2 = ((T.det : ℂ) ^ 2)⁻¹ := by
      rw [← Complex.ofReal_pow, inv_pow, sq_abs, Complex.ofReal_inv, Complex.ofReal_pow]
    have hTc0 : (T.det : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hT_det)
    rw [habs_sq, ← mul_assoc, inv_mul_cancel₀ hTc0, one_mul]
  have hg0 : gaussIntegral M ≠ 0 := by
    intro h0
    rw [h0, div_zero, zero_pow two_ne_zero] at hsq
    exact det_ne_zero_of_re_posDef hM_sym hM_re hsq.symm
  exact ⟨T, μ, hT_det, hT_diag, hint, hdiv, hsq, hg0⟩

private lemma continuousOn_gaussIntegral_along {m : ℕ}
    {γ : ℝ → Matrix (Fin m) (Fin m) ℂ} {a b eps₀ : ℝ}
    (hγ : Continuous γ) (heps₀ : 0 < eps₀)
    (hdom : ∀ t ∈ Set.Icc a b, ∀ x : EuclideanSpace ℝ (Fin m),
      eps₀ * ‖x‖ ^ 2 ≤ (cvec x ⬝ᵥ (γ t).mulVec (cvec x)).re) :
    ContinuousOn (fun t : ℝ ↦ gaussIntegral (γ t)) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : Set.Icc a b → EuclideanSpace ℝ (Fin m) → ℂ := fun t x ↦
    Complex.exp (-(cvec x ⬝ᵥ (γ t.val).mulVec (cvec x)))
  have hc_vec : Continuous (cvec : EuclideanSpace ℝ (Fin m) → Fin m → ℂ) := by
    refine continuous_pi fun i ↦ ?_
    exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp continuous_id)
  have hmeas : ∀ t : Set.Icc a b, AEStronglyMeasurable (F t) volume := by
    intro t
    have hc : Continuous (F t) := by
      dsimp only [F]
      have hci : ∀ i : Fin m, Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ cvec x i :=
        fun i ↦ (continuous_apply i).comp hc_vec
      have hq : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
          cvec x ⬝ᵥ (γ t.val).mulVec (cvec x)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine continuous_finset_sum_c Finset.univ fun i _ ↦
          continuous_finset_sum_c Finset.univ fun j _ ↦ ?_
        exact (hci i).mul (continuous_const.mul (hci j))
      exact Complex.continuous_exp.comp hq.neg
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-eps₀ * ‖x‖ ^ 2)) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin m)) (b := (eps₀ : ℂ))
      (by simpa using heps₀) 0 0).norm.congr
      (.of_forall fun x ↦ by simp [Complex.norm_exp, sq])
  have hbound : ∀ t : Set.Icc a b, ∀ᵐ x : EuclideanSpace ℝ (Fin m) ∂volume,
      ‖F t x‖ ≤ Real.exp (-eps₀ * ‖x‖ ^ 2) := fun t ↦ .of_forall fun x ↦ by
    dsimp only [F]
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith [hdom t.val t.property x])
  have hcont_x : ∀ᵐ x : EuclideanSpace ℝ (Fin m) ∂volume,
      Continuous (fun t : Set.Icc a b ↦ F t x) :=
    .of_forall fun x ↦ by
      dsimp only [F]
      have hγ_elem : ∀ i j : Fin m, Continuous fun t : Set.Icc a b ↦ (γ t.val) i j :=
        fun i j ↦ (hγ.matrix_elem i j).comp continuous_subtypeVal
      have hq : Continuous (fun t : Set.Icc a b ↦ cvec x ⬝ᵥ (γ t.val).mulVec (cvec x)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine continuous_finset_sum_c Finset.univ fun i _ ↦
          continuous_finset_sum_c Finset.univ fun j _ ↦ ?_
        exact continuous_const.mul ((hγ_elem i j).mul continuous_const)
      exact Complex.continuous_exp.comp hq.neg
  exact continuous_of_dominated hmeas hbound hbound_int hcont_x

private lemma continuousOn_gaussApprox_Icc {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosSemidef) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (gaussApprox A) (Set.Icc a b) := by
  have hγ : Continuous (fun t : ℝ ↦ A + (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
    continuous_const.add ((Complex.continuous_ofReal.smul continuous_const))
  have hcont_int : ContinuousOn
      (fun t : ℝ ↦ gaussIntegral (A + (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) (Set.Icc a b) :=
    continuousOn_gaussIntegral_along hγ ha fun t ht x ↦
      (mul_le_mul_of_nonneg_right ht.1 (sq_nonneg ‖x‖)).trans
        (re_cvec_dotProduct_mulVec_ge_of_add_smul hA_re x)
  refine continuousOn_const.div hcont_int fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_le ht.1
  obtain ⟨_, _, _, _, _, _, _, hg0⟩ := gaussIntegral_eq_of_re_posDef
    (add_smul_one_transpose hA_sym _) (add_smul_one_re_posDef hA_re ht_pos)
  exact hg0

private lemma isDiscrete_sq_eq {c : ℂ} : IsDiscrete {w : ℂ | w ^ 2 = c} := by
  by_cases hc : c = 0
  · have hsub : {w : ℂ | w ^ 2 = c} ⊆ ({0} : Set ℂ) := fun w hw ↦ by
      rw [Set.mem_ofPred_eq, hc, sq_eq_zero_iff] at hw
      exact Set.mem_singleton_iff.mpr hw
    exact ((Set.finite_singleton (0 : ℂ)).subset hsub).isDiscrete
  · let w₀ : ℂ := c ^ (1 / 2 : ℂ)
    have hw₀ : w₀ ^ 2 = c := cpow_half_sq hc
    have hsub : {w : ℂ | w ^ 2 = c} ⊆ ({w₀, -w₀} : Set ℂ) := fun w hw ↦ by
      rw [Set.mem_ofPred_eq, ← hw₀, sq_eq_sq_iff_eq_or_eq_neg] at hw
      simpa using hw
    exact (((Set.finite_singleton (-w₀)).insert w₀).subset hsub).isDiscrete

private lemma tendsto_gaussApprox {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef) :
    ∃ L : ℂ, L ^ 2 = A.det ∧ L ≠ 0 ∧ Tendsto (gaussApprox A) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let g : ℝ → ℂ := fun eps ↦ (A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det / A.det
  have hg_cont : Continuous g := by
    have hmat : Continuous (fun eps : ℝ ↦ A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact hmat.matrix_det.div_const A.det
  have hg0 : g 0 = 1 := by simp [g, div_self hA_det]
  obtain ⟨δ, hδ_pos, hδ_re⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp
    (Complex.continuous_re.continuousAt.tendsto.comp hg_cont.continuousAt) (1 / 2) (by norm_num))
  let δ₀ := min (δ / 2) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) zero_lt_one
  have hg_slit : ∀ eps ∈ Set.Icc (0 : ℝ) δ₀, 0 < (g eps).re ∧ g eps ∈ Complex.slitPlane ∧
      g eps ≠ 0 := by
    intro eps heps
    have hdist : dist eps 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg heps.1]
      exact heps.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hclose := hδ_re hdist
    simp only [Function.comp_apply, hg0, Complex.one_re, Real.dist_eq, abs_lt] at hclose
    have hpos : 0 < (g eps).re := by linarith [hclose.1]
    have hslit : g eps ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
    exact ⟨hpos, hslit, Complex.slitPlane_ne_zero hslit⟩
  let r : ℝ → ℂ := fun eps ↦ gaussApprox A eps / (g eps) ^ (1 / 2 : ℂ)
  have hr_const : ∀ eps ∈ Set.Ioc (0 : ℝ) δ₀, r eps = r (δ₀ / 2) := by
    intro eps heps
    let a : ℝ := min eps (δ₀ / 2)
    have ha_pos : 0 < a := lt_min heps.1 (half_pos hδ₀_pos)
    have hr_cont : ContinuousOn r (Set.Icc a δ₀) := by
      refine (continuousOn_gaussApprox_Icc hA_sym hA_re ha_pos).div ?_ fun t ht ↦
        cpow_half_ne_zero (hg_slit t ⟨ha_pos.le.trans ht.1, ht.2⟩).2.2
      intro t ht
      exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
        (continuousAt_cpow_const (hg_slit t ⟨ha_pos.le.trans ht.1, ht.2⟩).2.1)
        hg_cont.continuousAt |>.continuousWithinAt
    have hr_maps : Set.MapsTo r (Set.Icc a δ₀) {w : ℂ | w ^ 2 = A.det} := by
      intro t ht
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      obtain ⟨_, _, _, _, _, _, hsq_num, _⟩ := gaussIntegral_eq_of_re_posDef
        (add_smul_one_transpose hA_sym _) (add_smul_one_re_posDef hA_re ht_pos)
      have hg_ne : g t ≠ 0 := (hg_slit t ⟨ht_pos.le, ht.2⟩).2.2
      have hsq_den : ((g t) ^ (1 / 2 : ℂ)) ^ 2 = g t := cpow_half_sq hg_ne
      dsimp only [r, gaussApprox] at hsq_num ⊢
      rw [Set.mem_ofPred_eq, div_pow, hsq_num, hsq_den]
      dsimp only [g]
      have hdet_gt : (A + (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 :=
        det_ne_zero_of_re_posDef (add_smul_one_transpose hA_sym _)
          (add_smul_one_re_posDef hA_re ht_pos)
      field_simp [hA_det, hdet_gt]
    exact isPreconnected_Icc.constant_of_mapsTo isDiscrete_sq_eq hr_cont hr_maps
      ⟨min_le_left _ _, heps.2⟩ ⟨min_le_right _ _, half_le_self hδ₀_pos.le⟩
  let L : ℂ := r (δ₀ / 2)
  have hL_sq : L ^ 2 = A.det := by
    have ht_pos : 0 < δ₀ / 2 := half_pos hδ₀_pos
    obtain ⟨_, _, _, _, _, _, hsq_num, _⟩ := gaussIntegral_eq_of_re_posDef
      (add_smul_one_transpose hA_sym _) (add_smul_one_re_posDef hA_re ht_pos)
    have hg_ne : g (δ₀ / 2) ≠ 0 := (hg_slit (δ₀ / 2) ⟨ht_pos.le, half_le_self hδ₀_pos.le⟩).2.2
    dsimp only [L, r, gaussApprox] at hsq_num ⊢
    rw [div_pow, hsq_num, cpow_half_sq hg_ne]
    dsimp only [g]
    have hdet_gd : (A + ((δ₀ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 :=
      det_ne_zero_of_re_posDef (add_smul_one_transpose hA_sym _)
        (add_smul_one_re_posDef hA_re ht_pos)
    field_simp [hA_det, hdet_gd]
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hL_sq
    exact hA_det hL_sq.symm
  have hlim : Tendsto (gaussApprox A) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hmul_lim : Tendsto (fun eps : ℝ ↦ L * (g eps) ^ (1 / 2 : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (L * (1 : ℂ) ^ (1 / 2 : ℂ))) := by
      have hcp : ContinuousAt (fun eps : ℝ ↦ (g eps) ^ (1 / 2 : ℂ)) 0 :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
          (continuousAt_cpow_const (by rw [hg0]; exact Complex.one_mem_slitPlane))
          hg_cont.continuousAt
      have hcp' : Tendsto (fun eps : ℝ ↦ (g eps) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝 ((1 : ℂ) ^ (1 / 2 : ℂ))) := by
        have htend : Tendsto (fun eps : ℝ ↦ (g eps) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
            (𝓝 ((g 0) ^ (1 / 2 : ℂ))) :=
          hcp.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hg0] at htend
      exact tendsto_const_nhds.mul hcp'
    rw [Complex.one_cpow, mul_one] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with eps heps
    have hre := hr_const eps ⟨heps.1, heps.2.le⟩
    have hg_ne : g eps ≠ 0 := (hg_slit eps ⟨heps.1.le, heps.2.le⟩).2.2
    dsimp only [r, L] at hre ⊢
    rw [← hre, div_mul_cancel₀ _ (cpow_half_ne_zero hg_ne)]
  exact ⟨L, hL_sq, hL_ne, hlim⟩

/-! ### Section 3: Analytic Branch `complexDetSqrt`, Continuity, Uniqueness, and Evaluations -/

/-- The canonical continuous branch of $(\det A)^{1/2}$ on complex symmetric matrices
$A \in \mathrm{Mat}_{m \times m}(\mathbb{C})$ with $A^\top = A$, $\det A \ne 0$, and
$\mathrm{Re}(A) \succeq 0$, normalized by $\det^{1/2}(I_m) = 1$, defined via the limit
$\lim_{\varepsilon \to 0^+} \pi^{m/2} /
\int_{\mathbb{R}^m} e^{-x^\top (A + \varepsilon I) x}\,dx$. -/
def complexDetSqrt {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (gaussApprox A)

private lemma tendsto_gaussApprox_complexDetSqrt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef) :
    Tendsto (gaussApprox A) (𝓝[>] (0 : ℝ)) (𝓝 (complexDetSqrt A)) := by
  obtain ⟨L, _, _, hlim⟩ := tendsto_gaussApprox hA_sym hA_det hA_re
  have heq : complexDetSqrt A = L := hlim.limUnder_eq
  rwa [heq]

/-- Squaring `complexDetSqrt A` recovers `A.det` whenever `Aᵀ = A`, `A.det ≠ 0`, and
`(A.map Complex.re).PosSemidef`. -/
theorem complexDetSqrt_sq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef) :
    complexDetSqrt A ^ 2 = A.det := by
  obtain ⟨L, hL_sq, _, hlim⟩ := tendsto_gaussApprox hA_sym hA_det hA_re
  have heq : complexDetSqrt A = L := hlim.limUnder_eq
  rw [heq, hL_sq]

/-- Nonvanishing of `complexDetSqrt A` on `{A : Aᵀ = A, A.det ≠ 0, Re(A) ⪰ 0}`. -/
theorem complexDetSqrt_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef) :
    complexDetSqrt A ≠ 0 := by
  intro h0
  have hsq := complexDetSqrt_sq hA_sym hA_det hA_re
  rw [h0, zero_pow two_ne_zero] at hsq
  exact hA_det hsq.symm

private lemma complexDetSqrt_eq_of_re_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) :
    complexDetSqrt A = (Real.pi.sqrt : ℂ) ^ m / gaussIntegral A := by
  have hA_det : A.det ≠ 0 := det_ne_zero_of_re_posDef hA_sym hA_re
  let eps₀ : ℝ := if hm : 0 < m then
    Finset.univ.inf' (⟨⟨0, hm⟩, Finset.mem_univ _⟩) (fun j ↦ hA_re.1.eigenvalues j) else 1
  have heps₀_pos : 0 < eps₀ := by
    dsimp only [eps₀]
    split_ifs with hm
    · exact (Finset.lt_inf'_iff (⟨⟨0, hm⟩, Finset.mem_univ _⟩)).mpr fun j _ ↦
        hA_re.eigenvalues_pos j
    · exact zero_lt_one
  have hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin m),
      eps₀ * ‖x‖ ^ 2 ≤
        (cvec x ⬝ᵥ (A + (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (cvec x)).re := by
    intro t ht x
    have hquad_re : (cvec x ⬝ᵥ A.mulVec (cvec x)).re =
        star x.ofLp ⬝ᵥ (A.map Complex.re).mulVec x.ofLp :=
      re_cvec_dotProduct_mulVec_eq A x
    have hlow : eps₀ * ‖x‖ ^ 2 ≤ (cvec x ⬝ᵥ A.mulVec (cvec x)).re := by
      rw [hquad_re]
      by_cases hm : 0 < m
      · let b := hA_re.1.eigenvectorBasis
        have hq : star x.ofLp ⬝ᵥ (A.map Complex.re).mulVec x.ofLp =
            ∑ j : Fin m, hA_re.1.eigenvalues j * ⟪x, b j⟫_ℝ ^ 2 :=
          dotProduct_mulVec_orthonormalBasis b (A.map Complex.re) hA_re.1.eigenvalues
            hA_re.1.mulVec_eigenvectorBasis x
        have hnorm : ‖x‖ ^ 2 = ∑ j : Fin m, ⟪x, b j⟫_ℝ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map x x, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [b.repr_apply_apply, real_inner_comm, sq]
        rw [hq, hnorm, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simp only [eps₀, hm, ↓reduceDIte]
        exact Finset.inf'_le _ (Finset.mem_univ j)
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        subst hm0; simp [Subsingleton.elim x 0]
    have hnorm_sq : star x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq]
    have hadd_re : (cvec x ⬝ᵥ (A + (t : ℂ) • 1).mulVec (cvec x)).re =
        (cvec x ⬝ᵥ A.mulVec (cvec x)).re + t * ‖x‖ ^ 2 := by
      rw [re_cvec_dotProduct_mulVec_eq, add_smul_one_map_re, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq,
        re_cvec_dotProduct_mulVec_eq]
    rw [hadd_re]
    nlinarith [sq_nonneg ‖x‖, ht.1]
  have hγ_cont : Continuous (fun t : ℝ ↦ A + (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hcont_int : ContinuousOn
      (fun t : ℝ ↦ gaussIntegral (A + (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)))
      (Set.Icc 0 1) :=
    continuousOn_gaussIntegral_along hγ_cont heps₀_pos hdom
  have hcont_app : ContinuousOn (gaussApprox A) (Set.Icc 0 1) := by
    refine continuousOn_const.div hcont_int fun t ht ↦ ?_
    have hre_t : ((A + (t : ℂ) • 1).map Complex.re).PosDef := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa using hA_re
      · exact add_smul_one_re_posDef hA_re.posSemidef ht_pos
    obtain ⟨_, _, _, _, _, _, _, hg0⟩ :=
      gaussIntegral_eq_of_re_posDef (add_smul_one_transpose hA_sym _) hre_t
    exact hg0
  have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 0 := by
    rw [nhdsWithin_le_iff]
    refine Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ⟨ht.1.le, ht.2⟩
  have hlim_0 : Tendsto (gaussApprox A) (𝓝[>] (0 : ℝ)) (𝓝 (gaussApprox A 0)) :=
    (hcont_app.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hnhds_le
  have heq : complexDetSqrt A = gaussApprox A 0 :=
    tendsto_nhds_unique (tendsto_gaussApprox_complexDetSqrt hA_sym hA_det hA_re.posSemidef) hlim_0
  simpa [gaussApprox] using heq

/-- Simultaneous real congruence diagonalization and determinant square-root evaluation for any
complex symmetric matrix `A` with positive definite real part. -/
theorem exists_congruence_diag_and_complexDetSqrt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) :
    ∃ (T : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      T.det ≠ 0 ∧
      (T.map Complex.ofReal)ᵀ * A * (T.map Complex.ofReal) =
        Matrix.diagonal (fun j ↦ (1 : ℂ) + Complex.I * (μ j : ℂ)) ∧
      complexDetSqrt A = ((|T.det|⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := by
  obtain ⟨T, μ, hT_det, hT_diag, _, hdiv, _, _⟩ := gaussIntegral_eq_of_re_posDef hA_sym hA_re
  exact ⟨T, μ, hT_det, hT_diag, (complexDetSqrt_eq_of_re_posDef hA_sym hA_re).trans hdiv⟩

/-- On a real symmetric positive definite matrix `A₀`, `complexDetSqrt (A₀.map Complex.ofReal)`
equals the positive square root `(Real.sqrt A₀.det : ℂ)`. -/
theorem complexDetSqrt_ofReal {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ} (hA₀ : A₀.PosDef) :
    complexDetSqrt (A₀.map Complex.ofReal) = (Real.sqrt A₀.det : ℂ) := by
  let A : Matrix (Fin m) (Fin m) ℂ := A₀.map Complex.ofReal
  have hA_sym : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg Complex.ofReal (congrFun (congrFun hA₀.isHermitian.isSymm.eq i) j)
  have hA_re : (A.map Complex.re).PosDef := by
    have hmap : A.map Complex.re = A₀ := by ext i j; simp [A]
    rwa [hmap]
  rw [complexDetSqrt_eq_of_re_posDef hA_sym hA_re]
  let b := hA₀.1.eigenvectorBasis
  let lam := hA₀.1.eigenvalues
  let φ : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hφ_mp : MeasurePreserving φ volume volume :=
    b.repr.measurePreserving.trans (PiLp.volume_preserving_toLp (Fin m)).symm
  have hφ_apply : ∀ (x : EuclideanSpace ℝ (Fin m)) (j : Fin m), φ x j = ⟪x, b j⟫_ℝ := by
    intro x j; simp [φ, b.repr_apply_apply, real_inner_comm]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin m),
      cvec x ⬝ᵥ A.mulVec (cvec x) = ∑ j : Fin m, (lam j : ℂ) * (φ x j : ℂ) ^ 2 := by
    intro x
    have hreal_dot : cvec x ⬝ᵥ A.mulVec (cvec x) =
        ((star x.ofLp ⬝ᵥ A₀.mulVec x.ofLp : ℝ) : ℂ) := by
      simp only [A, cvec, dotProduct, Matrix.mulVec, star_trivial, Matrix.map_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hreal_dot, dotProduct_mulVec_orthonormalBasis b A₀ lam hA₀.1.mulVec_eigenvectorBasis x,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ_apply]; push_cast; ring
  have hint_eq : gaussIntegral A =
      ∏ j : Fin m, ((Real.pi : ℂ) / (lam j : ℂ)) ^ (1 / 2 : ℂ) := by
    dsimp only [gaussIntegral]
    simp_rw [hquad]
    rw [hφ_mp.integral_comp'
      (fun y : Fin m → ℝ ↦ Complex.exp (-∑ j : Fin m, (lam j : ℂ) * (y j : ℂ) ^ 2))]
    have hre_lam : ∀ j : Fin m, 0 < ((lam j : ℂ)).re := fun j ↦ by
      simpa using hA₀.eigenvalues_pos j
    simpa using GaussianFourier.integral_cexp_neg_sum_mul_add hre_lam (fun _ ↦ (0 : ℂ))
  have hprod_eq : (∏ j : Fin m, ((Real.pi : ℂ) / (lam j : ℂ)) ^ (1 / 2 : ℂ)) =
      (Real.pi.sqrt : ℂ) ^ m / (Real.sqrt A₀.det : ℂ) := by
    have hterm : ∀ j : Fin m,
        ((Real.pi : ℂ) / (lam j : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.pi.sqrt : ℂ) / ((lam j).sqrt : ℂ) := fun j ↦ by
      rw [cpow_half_div_of_re_pos Real.pi_pos (by simpa using hA₀.eigenvalues_pos j),
        cpow_half_ofReal (hA₀.eigenvalues_pos j).le]
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_prod]
    rw [← Real.sqrt_prod _ fun j _ ↦ (hA₀.eigenvalues_pos j).le]
    have hdet_eig : ∏ i : Fin m, lam i = A₀.det := hA₀.1.det_eq_prod_eigenvalues.symm
    rw [hdet_eig]
  rw [hint_eq, hprod_eq]
  have hpi0 : (Real.pi.sqrt : ℂ) ^ m ≠ 0 :=
    pow_ne_zero m (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
  have hA0 : (Real.sqrt A₀.det : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hA₀.det_pos)
  field_simp [hpi0, hA0]

/-- Specialization of `complexDetSqrt` at the identity matrix: `complexDetSqrt 1 = 1`. -/
@[simp]
theorem complexDetSqrt_one (m : ℕ) :
    complexDetSqrt (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  have h1 : ((1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) =
      (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hres := complexDetSqrt_ofReal (Matrix.PosDef.one (n := Fin m) (R := ℝ))
  simpa [h1] using hres

/-- On a purely imaginary matrix `i • A₀` with `A₀` real symmetric positive definite,
`complexDetSqrt (i • A₀) = exp (i π m / 4) * √(det A₀)`. -/
theorem complexDetSqrt_I_smul {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ} (hA₀ : A₀.PosDef) :
    complexDetSqrt (Complex.I • A₀.map Complex.ofReal) =
      Complex.exp (Complex.I * Real.pi * m / 4) * (Real.sqrt A₀.det : ℂ) := by
  let A : Matrix (Fin m) (Fin m) ℂ := Complex.I • A₀.map Complex.ofReal
  have hA_sym : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    congr 1
    rw [Complex.ofReal_inj]
    exact congrFun (congrFun hA₀.isHermitian.isSymm.eq i) j
  have hA_det : A.det ≠ 0 := by
    have hdet : A.det = Complex.I ^ m * (A₀.det : ℂ) := by
      dsimp only [A]
      rw [Matrix.det_smul, Fintype.card_fin,
        show A₀.map Complex.ofReal = Complex.ofRealHom.mapMatrix A₀ from rfl,
        ← RingHom.map_det, Complex.ofRealHom_eq_coe]
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero m I_ne_zero) (ofReal_ne_zero.mpr hA₀.det_pos.ne')
  have hA_re : (A.map Complex.re).PosSemidef := by
    have hmap : A.map Complex.re = 0 := by ext i j; simp [A]
    rw [hmap]
    exact Matrix.PosSemidef.zero
  let b := hA₀.1.eigenvectorBasis
  let lam := hA₀.1.eigenvalues
  let φ : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hφ_mp : MeasurePreserving φ volume volume :=
    b.repr.measurePreserving.trans (PiLp.volume_preserving_toLp (Fin m)).symm
  have hφ_apply : ∀ (x : EuclideanSpace ℝ (Fin m)) (j : Fin m), φ x j = ⟪x, b j⟫_ℝ := by
    intro x j; simp [φ, b.repr_apply_apply, real_inner_comm]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ^ 2 = ∑ j : Fin m, (φ x j) ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map x x, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.repr_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
      real_inner_comm, hφ_apply]
  have heval : ∀ eps : ℝ, 0 < eps →
      gaussApprox A eps = ∏ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ) := by
    intro eps heps
    have hquad : ∀ x : EuclideanSpace ℝ (Fin m),
        cvec x ⬝ᵥ (A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (cvec x) =
          ∑ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) * (φ x j : ℂ) ^ 2 := by
      intro x
      have hdotA : cvec x ⬝ᵥ A.mulVec (cvec x) =
          Complex.I * ((star x.ofLp ⬝ᵥ A₀.mulVec x.ofLp : ℝ) : ℂ) := by
        simp only [A, cvec, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hdot1 : cvec x ⬝ᵥ ((eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (cvec x) =
          (eps : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        have hsum_x : (cvec x ⬝ᵥ
            ((eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (cvec x)) =
            (eps : ℂ) * ((star x.ofLp ⬝ᵥ x.ofLp : ℝ) : ℂ) := by
          simp only [cvec, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum_x, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          real_inner_self_eq_norm_sq]
      rw [Matrix.add_mulVec, dotProduct_add, hdotA, hdot1, hnorm_sq,
        dotProduct_mulVec_orthonormalBasis b A₀ lam hA₀.1.mulVec_eigenvectorBasis x,
        Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hφ_apply]
      push_cast
      ring
    have hint_eq : gaussIntegral (A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
        ∏ j : Fin m, ((Real.pi : ℂ) / ((eps : ℂ) + Complex.I * (lam j : ℂ))) ^ (1 / 2 : ℂ) := by
      dsimp only [gaussIntegral]
      simp_rw [hquad]
      rw [hφ_mp.integral_comp' (fun y : Fin m → ℝ ↦
        Complex.exp (-∑ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) * (y j : ℂ) ^ 2))]
      have hre_pos : ∀ j : Fin m, 0 < ((eps : ℂ) + Complex.I * (lam j : ℂ)).re := fun j ↦ by
        simp [heps]
      simpa using GaussianFourier.integral_cexp_neg_sum_mul_add hre_pos (fun _ ↦ (0 : ℂ))
    have hprod_div :
        (∏ j : Fin m, ((Real.pi : ℂ) / ((eps : ℂ) + Complex.I * (lam j : ℂ))) ^ (1 / 2 : ℂ)) =
          (Real.pi.sqrt : ℂ) ^ m /
            ∏ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ) := by
      have hterm : ∀ j : Fin m,
          ((Real.pi : ℂ) / ((eps : ℂ) + Complex.I * (lam j : ℂ))) ^ (1 / 2 : ℂ) =
            (Real.pi.sqrt : ℂ) / ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ) :=
        fun j ↦ cpow_half_div_of_re_pos Real.pi_pos (by simp [heps])
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hpi0 : (Real.pi.sqrt : ℂ) ^ m ≠ 0 :=
      pow_ne_zero m (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
    have hprod0 : (∏ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        cpow_half_ne_zero (fun h0 ↦ by have := congrArg Complex.re h0; simp [heps.ne'] at this)
    dsimp only [gaussApprox]
    rw [hint_eq, hprod_div]
    field_simp [hpi0, hprod0]
  have hlim_rhs : Tendsto
      (fun eps : ℝ ↦ ∏ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (Complex.I * Real.pi * m / 4) * (Real.sqrt A₀.det : ℂ))) := by
    have hprod_lim : Tendsto
        (fun eps : ℝ ↦ ∏ j : Fin m, ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∏ j : Fin m, Complex.exp (Complex.I * (Real.pi / 4)) * ((lam j).sqrt : ℂ))) := by
      refine tendsto_finset_prod Finset.univ fun j _ ↦ ?_
      rw [← cpow_half_I_mul (hA₀.eigenvalues_pos j)]
      have hslit : Complex.I * (lam j : ℂ) ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, one_mul]
        simpa using (hA₀.eigenvalues_pos j).ne'
      have hcont : ContinuousAt
          (fun eps : ℝ ↦ ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ)) 0 :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
          (continuousAt_cpow_const (by simpa using hslit))
          (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
      have hcont' : Tendsto
          (fun eps : ℝ ↦ ((eps : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (((0 : ℂ) + Complex.I * (lam j : ℂ)) ^ (1 / 2 : ℂ))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hcont'
    convert hprod_lim using 2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_natCast_mul, ← Complex.ofReal_prod,
      ← Real.sqrt_prod _ fun j _ ↦ (hA₀.eigenvalues_pos j).le, hA₀.1.det_eq_prod_eigenvalues]
    congr 2; ring
  exact tendsto_nhds_unique (tendsto_gaussApprox_complexDetSqrt hA_sym hA_det hA_re)
    (hlim_rhs.congr' (eventuallyEq_nhdsWithin_of_eqOn fun eps (heps : 0 < eps) ↦
      (heval eps heps).symm))

/-- Branch-cut witness at `m = 4`, `A = I • 1`: `complexDetSqrt (I • 1) = -1`, whereas the
principal square root `(det (I • 1)) ^ (1 / 2 : ℂ)` equals `1`. -/
theorem complexDetSqrt_I_smul_finFour_ne_cpow :
    complexDetSqrt (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = -1 ∧
      (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det ^ (1 / 2 : ℂ) = 1 ∧
      complexDetSqrt (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ≠
        (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det ^ (1 / 2 : ℂ) := by
  have h1 : ((1 : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal) =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hsqrt := complexDetSqrt_I_smul (Matrix.PosDef.one (n := Fin 4) (R := ℝ))
  rw [h1, Matrix.det_one, Real.sqrt_one, Complex.ofReal_one, mul_one] at hsqrt
  have hexp : Complex.exp (Complex.I * Real.pi * ((4 : ℕ) : ℂ) / 4) = -1 := by
    have heq : Complex.I * Real.pi * ((4 : ℕ) : ℂ) / 4 = Real.pi * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_pi_mul_I]
  rw [hexp] at hsqrt
  have hdet : (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hI2]
      _ = 1 := by norm_num
  have hcpow : (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det ^ (1 / 2 : ℂ) = 1 := by
    rw [hdet, Complex.one_cpow]
  refine ⟨hsqrt, hcpow, ?_⟩
  rw [hsqrt, hcpow]
  norm_num

/-- Continuity of `complexDetSqrt` on
`{A : Aᵀ = A, A.det ≠ 0, (A.map Complex.re).PosSemidef}`. -/
theorem continuousOn_complexDetSqrt (m : ℕ) :
    ContinuousOn (complexDetSqrt : Matrix (Fin m) (Fin m) ℂ → ℂ)
      {A : Matrix (Fin m) (Fin m) ℂ |
        Aᵀ = A ∧ A.det ≠ 0 ∧ (A.map Complex.re).PosSemidef} := by
  intro A hA
  obtain ⟨hA_sym, hA_det, hA_re⟩ := hA
  let fLoc : Matrix (Fin m) (Fin m) ℂ → ℂ := fun M ↦
    complexDetSqrt A * (M.det / A.det) ^ (1 / 2 : ℂ)
  have hf_cont : ContinuousAt fLoc A := by
    have hdet_at : ContinuousAt (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.det / A.det) A :=
      (continuous_id.matrix_det.div_const A.det).continuousAt
    have hslit : A.det / A.det ∈ Complex.slitPlane := by
      rw [div_self hA_det]; exact Complex.one_mem_slitPlane
    exact continuousAt_const.mul
      (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
        (continuousAt_cpow_const hslit) hdet_at)
  let e : (Fin m × Fin m → ℂ) ≃ₜ Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun f i j ↦ f (i, j)
      invFun := fun M p ↦ M p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun p ↦
        (continuous_apply p.2).comp (continuous_apply p.1) }
  let S_nb : Set (Matrix (Fin m) (Fin m) ℂ) :=
    {M : Matrix (Fin m) (Fin m) ℂ | 0 < (M.det / A.det).re}
  have hS_open : IsOpen S_nb :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_id.matrix_det.div_const A.det))
  have hAU : A ∈ S_nb := by
    change 0 < (A.det / A.det).re
    rw [div_self hA_det, Complex.one_re]; exact zero_lt_one
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (hS_open.preimage e.continuous) (e.symm A) hAU
  let V : Set (Matrix (Fin m) (Fin m) ℂ) :=
    {M : Matrix (Fin m) (Fin m) ℂ | ∀ i j : Fin m, dist (M i j) (A i j) < r}
  have hV_open : IsOpen V := by
    have hV_eq : V = ⋂ p : Fin m × Fin m,
        {M : Matrix (Fin m) (Fin m) ℂ | dist (M p.1 p.2) (A p.1 p.2) < r} := by
      ext M; simp [V, Prod.forall]
    rw [hV_eq]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_lt
      (((continuous_apply p.2).comp (continuous_apply p.1)).dist continuous_const)
      continuous_const
  have hAV : A ∈ V := fun _ _ ↦ by simpa using hr_pos
  have hV_sub : V ⊆ S_nb := fun M hM ↦ by
    have hdist : dist (e.symm M) (e.symm A) < r :=
      (dist_pi_lt_iff hr_pos).mpr fun p ↦ hM p.1 p.2
    exact hr_sub hdist
  have hEq : ∀ M ∈ V ∩ complexGaussSet m, complexDetSqrt M = fLoc M := by
    intro M ⟨hMV, hM_sym, hM_det, hM_re⟩
    let γ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ (1 - (t : ℂ)) • A + (t : ℂ) • M
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub Complex.continuous_ofReal).smul continuous_const).add
        (Complex.continuous_ofReal.smul continuous_const)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ complexGaussSet m ∧ γ t ∈ S_nb := by
      intro t ht
      have hsym_t : (γ t)ᵀ = γ t := by
        dsimp only [γ]
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hA_sym, hM_sym]
      have hre_t : ((γ t).map Complex.re).PosSemidef := by
        have hmap : (γ t).map Complex.re =
            (1 - t) • (A.map Complex.re) + t • (M.map Complex.re) := by
          ext i j; simp [γ]
        rw [hmap]
        exact Matrix.PosSemidef.add
          (Matrix.PosSemidef.smul hA_re (sub_nonneg.mpr ht.2))
          (Matrix.PosSemidef.smul hM_re ht.1)
      have hdist_t : γ t ∈ V := fun i j ↦ by
        have hsub : (γ t) i j - A i j = (t : ℂ) * (M i j - A i j) := by
          simp only [γ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hle : t * dist (M i j) (A i j) ≤ 1 * dist (M i j) (A i j) :=
          mul_le_mul_of_nonneg_right ht.2 dist_nonneg
        rw [one_mul, dist_eq_norm] at hle
        exact hle.trans_lt (by simpa [dist_eq_norm] using hMV i j)
      have hS_t : γ t ∈ S_nb := hV_sub hdist_t
      have hdet_t : (γ t).det ≠ 0 := by
        intro h0
        have hre0 : ((γ t).det / A.det).re = 0 := by rw [h0, zero_div, Complex.zero_re]
        have hpos : 0 < ((γ t).det / A.det).re := hS_t
        linarith
      exact ⟨⟨hsym_t, hdet_t, hre_t⟩, hS_t⟩
    let hfun : ℝ × ℝ → ℝ := fun p ↦
      ((γ p.1 + (p.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det / A.det).re
    have hh_cont : Continuous hfun := by
      have hmat : Continuous (fun p : ℝ × ℝ ↦
          γ p.1 + (p.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
        (hγ_cont.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)
      exact Complex.continuous_re.comp (hmat.matrix_det.div_const A.det)
    have ht0_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < hfun (t, 0) := fun t ht ↦ by
      have hmem : (γ t) ∈ S_nb := (hγ_mem t ht).2
      change 0 < ((γ t).det / A.det).re at hmem
      simpa [hfun] using hmem
    obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      (hh_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
    let c₀ : ℝ := hfun (t₀, 0)
    have hc₀_pos : 0 < c₀ := ht0_pos t₀ ht₀
    have hunif : UniformContinuousOn hfun (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hh_cont.continuousOn
    obtain ⟨η, hη_pos, hη_dist⟩ :=
      Metric.uniformContinuousOn_iff.mp hunif (c₀ / 2) (half_pos hc₀_pos)
    let δ : ℝ := min (η / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) zero_lt_one
    have hpos_strip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ eps ∈ Set.Ioc (0 : ℝ) δ,
        0 < hfun (t, eps) := by
      intro t ht eps heps
      have hdist_p : dist (t, eps) (t, (0 : ℝ)) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_pos heps.1]
        exact heps.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos))
      have hclose := hη_dist (t, eps) ⟨ht, ⟨heps.1.le, heps.2.trans (min_le_right _ _)⟩⟩
        (t, 0) ⟨ht, ⟨le_rfl, zero_le_one⟩⟩ hdist_p
      rw [Real.dist_eq, abs_lt] at hclose
      have hmin : c₀ ≤ hfun (t, 0) := ht₀_min ht
      linarith
    have hstep_eps : ∀ eps ∈ Set.Ioc (0 : ℝ) δ,
        gaussApprox M eps / (((M + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)) =
          gaussApprox A eps / (((A + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)) := by
      intro eps heps
      let r_eps : ℝ → ℂ := fun t ↦
        gaussApprox (γ t) eps /
          ((((γ t + (eps : ℂ) • 1).det / A.det) : ℂ) ^ (1 / 2 : ℂ))
      have hr_cont : ContinuousOn r_eps (Set.Icc (0 : ℝ) 1) := by
        have hγ_eps_cont : Continuous (fun t : ℝ ↦ γ t + (eps : ℂ) • 1) :=
          hγ_cont.add continuous_const
        have hint_cont : ContinuousOn
            (fun t : ℝ ↦ gaussIntegral (γ t + (eps : ℂ) • 1)) (Set.Icc 0 1) :=
          continuousOn_gaussIntegral_along hγ_eps_cont heps.1 fun t ht x ↦
            re_cvec_dotProduct_mulVec_ge_of_add_smul (hγ_mem t ht).1.2.2 x
        have hnum_cont : ContinuousOn (fun t : ℝ ↦ gaussApprox (γ t) eps) (Set.Icc 0 1) := by
          refine continuousOn_const.div hint_cont fun t ht ↦ ?_
          obtain ⟨_, _, _, _, _, _, _, hg0⟩ := gaussIntegral_eq_of_re_posDef
            (add_smul_one_transpose (hγ_mem t ht).1.1 _)
            (add_smul_one_re_posDef (hγ_mem t ht).1.2.2 heps.1)
          exact hg0
        have hden_cont : ContinuousOn
            (fun t : ℝ ↦ ((γ t + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)) (Set.Icc 0 1) := by
          intro t ht
          have hdet_at : ContinuousAt
              (fun s : ℝ ↦ (γ s + (eps : ℂ) • 1).det / A.det) t :=
            (hγ_eps_cont.matrix_det.div_const A.det).continuousAt
          exact (hdet_at.cpow continuousAt_const
            (Or.inl (hpos_strip t ht eps heps))).continuousWithinAt
        refine hnum_cont.div hden_cont fun t ht ↦ cpow_half_ne_zero ?_
        have hpos_re : 0 < hfun (t, eps) := hpos_strip t ht eps heps
        dsimp only [hfun] at hpos_re
        intro h0; rw [h0, Complex.zero_re] at hpos_re; exact lt_irrefl 0 hpos_re
      have hr_maps : Set.MapsTo r_eps (Set.Icc 0 1) {w : ℂ | w ^ 2 = A.det} := by
        intro t ht
        obtain ⟨_, _, _, _, _, _, hsq_num, _⟩ := gaussIntegral_eq_of_re_posDef
          (add_smul_one_transpose (hγ_mem t ht).1.1 _)
          (add_smul_one_re_posDef (hγ_mem t ht).1.2.2 heps.1)
        have hdet_ne : (γ t + (eps : ℂ) • 1).det / A.det ≠ 0 := by
          have hpos_re : 0 < hfun (t, eps) := hpos_strip t ht eps heps
          dsimp only [hfun] at hpos_re
          intro h0; rw [h0, Complex.zero_re] at hpos_re; exact lt_irrefl 0 hpos_re
        dsimp only [r_eps, gaussApprox] at hsq_num ⊢
        rw [Set.mem_ofPred_eq, div_pow, hsq_num, cpow_half_sq hdet_ne]
        have hdet_g : (γ t + (eps : ℂ) • 1).det ≠ 0 := by
          intro h0; apply hdet_ne; rw [h0, zero_div]
        field_simp [hA_det, hdet_g]
      have hconst := isPreconnected_Icc.constant_of_mapsTo isDiscrete_sq_eq hr_cont hr_maps
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      have hγ1 : γ 1 = M := by ext i j; simp [γ]
      have hγ0 : γ 0 = A := by ext i j; simp [γ]
      simpa [r_eps, hγ1, hγ0] using hconst
    have hlim_M : Tendsto (fun eps : ℝ ↦
        gaussApprox M eps / (((M + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (complexDetSqrt M / (M.det / A.det) ^ (1 / 2 : ℂ))) := by
      have hslit : M.det / A.det ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (hV_sub hMV))
      have hdet_cont : ContinuousAt
          (fun eps : ℝ ↦ ((M + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)) 0 :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
          (continuousAt_cpow_const (by simpa using hslit))
          (((continuous_const.add
            (Complex.continuous_ofReal.smul continuous_const)).matrix_det.div_const
              A.det).continuousAt)
      have hdet_tendsto : Tendsto
          (fun eps : ℝ ↦ ((M + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 ((M.det / A.det) ^ (1 / 2 : ℂ))) := by
        simpa using (hdet_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      have hden_ne : (M.det / A.det) ^ (1 / 2 : ℂ) ≠ 0 :=
        cpow_half_ne_zero (Complex.slitPlane_ne_zero hslit)
      exact (tendsto_gaussApprox_complexDetSqrt hM_sym hM_det hM_re).div hdet_tendsto hden_ne
    have hlim_A : Tendsto (fun eps : ℝ ↦
        gaussApprox A eps / (((A + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (complexDetSqrt A)) := by
      have hslit : ((A + ((0 : ℝ) : ℂ) • 1).det / A.det) ∈ Complex.slitPlane := by
        simp [div_self hA_det]
      have hdet_cont : ContinuousAt
          (fun eps : ℝ ↦ ((A + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)) 0 :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
          (continuousAt_cpow_const hslit)
          (((continuous_const.add
            (Complex.continuous_ofReal.smul continuous_const)).matrix_det.div_const
              A.det).continuousAt)
      have hdet_tendsto : Tendsto
          (fun eps : ℝ ↦ ((A + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℂ) ^ (1 / 2 : ℂ))) := by
        have htend : Tendsto
            (fun eps : ℝ ↦ ((A + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 (((A + ((0 : ℝ) : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ))) :=
          hdet_cont.tendsto.mono_left nhdsWithin_le_nhds
        simpa [div_self hA_det] using htend
      have hdiv_lim : Tendsto
          (fun eps : ℝ ↦ gaussApprox A eps / (((A + (eps : ℂ) • 1).det / A.det) ^ (1 / 2 : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (complexDetSqrt A / (1 : ℂ) ^ (1 / 2 : ℂ))) :=
        (tendsto_gaussApprox_complexDetSqrt hA_sym hA_det hA_re).div hdet_tendsto (by simp)
      simpa using hdiv_lim
    have heq_ratio : complexDetSqrt M / (M.det / A.det) ^ (1 / 2 : ℂ) = complexDetSqrt A :=
      tendsto_nhds_unique
        (hlim_M.congr' (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsGT hδ_pos) fun eps heps ↦
          hstep_eps eps heps))
        hlim_A
    have hM_slit : M.det / A.det ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hV_sub hMV))
    have hden_ne : (M.det / A.det) ^ (1 / 2 : ℂ) ≠ 0 :=
      cpow_half_ne_zero (Complex.slitPlane_ne_zero hM_slit)
    dsimp only [fLoc]
    exact (div_eq_iff hden_ne).mp heq_ratio
  have hnhds : V ∩ complexGaussSet m ∈ 𝓝[complexGaussSet m] A := by
    rw [Set.inter_comm]
    exact inter_mem_nhdsWithin (complexGaussSet m) (hV_open.mem_nhds hAV)
  exact hf_cont.continuousWithinAt.congr_of_eventuallyEq
    (Eventually.mono hnhds fun M hM ↦ hEq M hM)
    (hEq A ⟨hAV, hA_sym, hA_det, hA_re⟩)

/-- Uniqueness of the continuous branch `complexDetSqrt` on
`{A : Aᵀ = A, A.det ≠ 0, (A.map Complex.re).PosSemidef}` normalized by `g 1 = 1`. -/
theorem complexDetSqrt_unique {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ → ℂ)
    (hg_cont : ContinuousOn g {A : Matrix (Fin m) (Fin m) ℂ |
      Aᵀ = A ∧ A.det ≠ 0 ∧ (A.map Complex.re).PosSemidef})
    (hg_sq : ∀ A : Matrix (Fin m) (Fin m) ℂ,
      Aᵀ = A → A.det ≠ 0 → (A.map Complex.re).PosSemidef → g A ^ 2 = A.det)
    (hg_one : g 1 = 1)
    {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef) :
    g A = complexDetSqrt A := by
  let q : Matrix (Fin m) (Fin m) ℂ → ℂ := fun M ↦ g M / complexDetSqrt M
  have hq_cont : ContinuousOn q (complexGaussSet m) :=
    hg_cont.div (continuousOn_complexDetSqrt m) fun M hM ↦
      complexDetSqrt_ne_zero hM.1 hM.2.1 hM.2.2
  have hq_maps : Set.MapsTo q (complexGaussSet m) {w : ℂ | w ^ 2 = 1} := by
    intro M hM
    dsimp only [q]
    rw [Set.mem_ofPred_eq, div_pow, hg_sq M hM.1 hM.2.1 hM.2.2,
      complexDetSqrt_sq hM.1 hM.2.1 hM.2.2, div_self hM.2.1]
  let γ₁ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ A + (t : ℂ) • 1
  have hγ₁_cont : Continuous γ₁ :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hγ₁_mem : Set.MapsTo γ₁ (Set.Icc 0 1) (complexGaussSet m) := by
    intro t ht
    refine ⟨add_smul_one_transpose hA_sym _, ?_, ?_⟩
    · rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa [γ₁] using hA_det
      · exact det_ne_zero_of_re_posDef (add_smul_one_transpose hA_sym _)
          (add_smul_one_re_posDef hA_re ht_pos)
    · have hmap : (γ₁ t).map Complex.re = A.map Complex.re + t • 1 :=
        add_smul_one_map_re A t
      rw [hmap]
      exact Matrix.PosSemidef.add hA_re (Matrix.PosSemidef.one.smul ht.1)
  let γ₂ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ (1 - (s : ℂ)) • (A + 1) + (s : ℂ) • 1
  have hγ₂_cont : Continuous γ₂ :=
    ((continuous_const.sub Complex.continuous_ofReal).smul continuous_const).add
      (Complex.continuous_ofReal.smul continuous_const)
  have hγ₂_mem : Set.MapsTo γ₂ (Set.Icc 0 1) (complexGaussSet m) := by
    intro s hs
    have hsym : (γ₂ s)ᵀ = γ₂ s := by
      dsimp only [γ₂]
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_add, hA_sym, Matrix.transpose_one]
    have hre_posDef : ((γ₂ s).map Complex.re).PosDef := by
      have hmap : (γ₂ s).map Complex.re = (1 - s) • (A.map Complex.re) + 1 := by
        ext i j
        simp only [γ₂, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul]
        split_ifs <;> simp; ring
      rw [hmap]
      exact Matrix.PosDef.posSemidef_add
        (Matrix.PosSemidef.smul hA_re (sub_nonneg.mpr hs.2)) Matrix.PosDef.one
    exact ⟨hsym, det_ne_zero_of_re_posDef hsym hre_posDef, hre_posDef.posSemidef⟩
  have h1 : q (γ₁ 0) = q (γ₁ 1) :=
    isPreconnected_Icc.constant_of_mapsTo isDiscrete_sq_eq
      (hq_cont.comp hγ₁_cont.continuousOn hγ₁_mem)
      (fun t ht ↦ hq_maps (hγ₁_mem ht))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h2 : q (γ₂ 0) = q (γ₂ 1) :=
    isPreconnected_Icc.constant_of_mapsTo isDiscrete_sq_eq
      (hq_cont.comp hγ₂_cont.continuousOn hγ₂_mem)
      (fun s hs ↦ hq_maps (hγ₂_mem hs))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ₁0 : γ₁ 0 = A := by simp [γ₁]
  have hγ₁1 : γ₁ 1 = A + 1 := by simp [γ₁]
  have hγ₂0 : γ₂ 0 = A + 1 := by simp [γ₂]
  have hγ₂1 : γ₂ 1 = 1 := by simp [γ₂]
  rw [hγ₁0, hγ₁1] at h1
  rw [hγ₂0, hγ₂1] at h2
  have hqA : q A = 1 := by
    calc q A = q (A + 1) := h1
      _ = q 1 := h2
      _ = 1 := by simp [q, hg_one]
  dsimp only [q] at hqA
  exact (div_eq_one_iff_eq (complexDetSqrt_ne_zero hA_sym hA_det hA_re)).mp hqA

end MeasureTheory
