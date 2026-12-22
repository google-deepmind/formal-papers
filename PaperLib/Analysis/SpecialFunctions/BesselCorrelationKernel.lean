module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Positive Semidefiniteness of the Zero-Order Bessel Correlation Kernel

This module defines the zero-order Bessel correlation kernel matrix
$K_{i,j} = J_0(\omega (t_i - t_j))$ (`Real.besselZeroKernelMatrix`) arising in isotropic random
wavefields and Clarke's temporal Rayleigh fading model, and proves its symmetry, unit diagonal,
entrywise contraction $|K_{i,j}| \le 1$, and Bochner positive semidefiniteness over both
$\mathbb{R}$ and $\mathbb{C}$ via the Jacobi--Anger integral representation
$J_0(x) = \frac{1}{2\pi} \int_0^{2\pi} e^{i x \cos\theta}\,d\theta$.

## Main declarations

- `Real.besselZeroKernelMatrix`: the kernel matrix $(J_0(\omega (t_i - t_j)))_{i,j}$.
- `Real.besselZeroKernelMatrix_def`, `Real.besselZeroKernelMatrix_apply`,
  `Real.besselZeroKernelMatrix_abs`, `Real.besselZeroKernelMatrix_diag`: definitional,
  absolute-difference parity, and unit-diagonal identities.
- `Real.abs_besselZeroKernelMatrix_le_one`: uniform contraction bound $|K_{i,j}| \le 1$.
- `Real.isSymm_besselZeroKernelMatrix`, `Real.isHermitian_besselZeroKernelMatrix`: symmetry and
  Hermiticity of `besselZeroKernelMatrix`.
- `Real.posSemidef_besselZeroKernelMatrix`, `Complex.posSemidef_map_ofReal_besselZeroKernelMatrix`:
  positive semidefiniteness over $\mathbb{R}$ and after complexification to $\mathbb{C}$.
- `Real.exists_besselZeroKernelMatrix_posSemidef_not_posDef`: non-vacuity and sharpness witness
  showing that repeated sample times yield a non-positive-definite kernel.

## References

* Shaohan Wu, *Impedance Variation Detection at MISO Receivers*, arXiv:2211.03677 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Real ComplexOrder Matrix

namespace Real

/-- Zero-order Bessel correlation kernel matrix $K_{i,j} = J_0(\omega (t_i - t_j))$ for scalar
frequency/scale parameter $\omega \in \mathbb{R}$ and index evaluation map
$t : \iota \to \mathbb{R}$. By evenness of $J_0$, $K_{i,j} = J_0(\omega |t_i - t_j|)$. -/
@[expose] noncomputable def besselZeroKernelMatrix {ι : Type*} (ω : ℝ) (t : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ besselJ 0 (ω * (t i - t j))

/-- Unfolding formula for `Real.besselZeroKernelMatrix`. -/
lemma besselZeroKernelMatrix_def {ι : Type*} (ω : ℝ) (t : ι → ℝ) :
    besselZeroKernelMatrix ω t = Matrix.of fun i j ↦ besselJ 0 (ω * (t i - t j)) := rfl

/-- Entrywise evaluation of `Real.besselZeroKernelMatrix`. -/
@[simp, grind =]
lemma besselZeroKernelMatrix_apply {ι : Type*} (ω : ℝ) (t : ι → ℝ) (i j : ι) :
    besselZeroKernelMatrix ω t i j = besselJ 0 (ω * (t i - t j)) := rfl

/-- Absolute-difference representation $K_{i,j} = J_0(\omega |t_i - t_j|)$ via evenness of $J_0$.
-/
theorem besselZeroKernelMatrix_abs {ι : Type*} (ω : ℝ) (t : ι → ℝ) (i j : ι) :
    besselZeroKernelMatrix ω t i j = besselJ 0 (ω * |t i - t j|) := by
  rw [besselZeroKernelMatrix_apply]
  rcases le_total (t j) (t i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), mul_neg, even_besselJ_zero (ω * (t i - t j))]

/-- Unit diagonal identity $K_{i,i} = 1$ for `Real.besselZeroKernelMatrix`. -/
theorem besselZeroKernelMatrix_diag {ι : Type*} (ω : ℝ) (t : ι → ℝ) (i : ι) :
    besselZeroKernelMatrix ω t i i = 1 := by
  simp [besselZeroKernelMatrix_apply]

/-- Uniform correlation bound $|K_{i,j}| \le 1$ for all indices $i, j$. -/
theorem abs_besselZeroKernelMatrix_le_one {ι : Type*} (ω : ℝ) (t : ι → ℝ) (i j : ι) :
    |besselZeroKernelMatrix ω t i j| ≤ 1 := by
  simpa [besselZeroKernelMatrix_apply] using abs_besselJ_natCast_le_one 0 (ω * (t i - t j))

/-- Symmetry of `Real.besselZeroKernelMatrix`. -/
theorem isSymm_besselZeroKernelMatrix {ι : Type*} (ω : ℝ) (t : ι → ℝ) :
    (besselZeroKernelMatrix ω t).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, besselZeroKernelMatrix_apply, besselZeroKernelMatrix_apply,
    show ω * (t j - t i) = -(ω * (t i - t j)) by ring, even_besselJ_zero]

/-- Hermiticity of `Real.besselZeroKernelMatrix`. -/
theorem isHermitian_besselZeroKernelMatrix {ι : Type*} (ω : ℝ) (t : ι → ℝ) :
    (besselZeroKernelMatrix ω t).IsHermitian :=
  isSymm_besselZeroKernelMatrix ω t

end Real

namespace Complex

open Real

private lemma intervalIntegral_finset_sum {α : Type*} (s : Finset α) (a b : ℝ)
    {f : α → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    have hk_int : IntervalIntegrable (f k) MeasureTheory.volume a b :=
      hf k (Finset.mem_insert_self k t)
    have ht_int : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
      have heq : (fun x ↦ ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by
        ext x
        simp
      rw [heq]
      exact IntervalIntegrable.sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add hk_int ht_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Positive semidefiniteness of the complexified zero-order Bessel correlation kernel matrix
$(J_0(\omega (t_i - t_j)))_{i,j} \in M_{\iota \times \iota}(\mathbb{C})$ via the Jacobi--Anger
integral representation. -/
theorem posSemidef_map_ofReal_besselZeroKernelMatrix {ι : Type*} [Finite ι]
    (ω : ℝ) (t : ι → ℝ) :
    ((besselZeroKernelMatrix ω t).map Complex.ofReal).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hHerm : ((besselZeroKernelMatrix ω t).map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, besselZeroKernelMatrix_apply]
    rw [show ω * (t j - t i) = -(ω * (t i - t j)) by ring, Real.even_besselJ_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  let f : ι → ℝ → ℂ := fun i θ ↦ Complex.exp (Complex.I * ((ω * t i * Real.cos θ : ℝ) : ℂ))
  have hf_cont : ∀ i : ι, Continuous (f i) := fun i ↦
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul Real.continuous_cos)))
  have hmode_int : ∀ i j : ι,
      (2 * (Real.pi : ℂ)) * (Real.besselJ 0 (ω * (t i - t j)) : ℂ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ * star (f j θ) := by
    intro i j
    have hja := Real.integral_exp_I_mul_cos_sub (ω * (t i - t j)) 0
    simp only [sub_zero] at hja
    rw [← hja]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [f]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hterm_int : ∀ i j : ι,
      IntervalIntegrable (fun θ : ℝ ↦ star (z i) * f i θ * (z j * star (f j θ)))
        MeasureTheory.volume 0 (2 * Real.pi) := fun i j ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ star (z i) * f i θ * (z j * star (f j θ))) :=
      (continuous_const.mul (hf_cont i)).mul
        (continuous_const.mul (continuous_star.comp (hf_cont j)))
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hquad :
      (2 * (Real.pi : ℂ)) * (star z ⬝ᵥ ((besselZeroKernelMatrix ω t).map Complex.ofReal) *ᵥ z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          star (∑ i : ι, z i * star (f i θ)) * (∑ j : ι, z j * star (f j θ)) := by
    rw [dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, besselZeroKernelMatrix_apply,
      Pi.star_apply]
    have hsum_term :
        (2 * (Real.pi : ℂ)) * (∑ i : ι, star (z i) * ∑ j : ι,
          (Real.besselJ 0 (ω * (t i - t j)) : ℂ) * z j) =
          ∑ i : ι, ∑ j : ι,
            ∫ θ in (0 : ℝ)..(2 * Real.pi), star (z i) * f i θ * (z j * star (f j θ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomm :
          (2 * (Real.pi : ℂ)) * (star (z i) * ((Real.besselJ 0 (ω * (t i - t j)) : ℂ) * z j)) =
            star (z i) * z j * ((2 * (Real.pi : ℂ)) * (Real.besselJ 0 (ω * (t i - t j)) : ℂ)) := by
        ring
      rw [hcomm, hmode_int i j, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    rw [hsum_term]
    have hinner : ∀ i : ι,
        (∑ j : ι, ∫ θ in (0 : ℝ)..(2 * Real.pi), star (z i) * f i θ * (z j * star (f j θ))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : ι, star (z i) * f i θ * (z j * star (f j θ)) :=
      fun i ↦ (intervalIntegral_finset_sum Finset.univ 0 (2 * Real.pi) fun j _ ↦
        hterm_int i j).symm
    simp_rw [hinner]
    rw [← intervalIntegral_finset_sum Finset.univ 0 (2 * Real.pi) fun i _ ↦ by
      have heq : (fun θ ↦ ∑ j : ι, star (z i) * f i θ * (z j * star (f j θ))) =
          ∑ j : ι, fun θ ↦ star (z i) * f i θ * (z j * star (f j θ)) := by
        ext θ
        simp
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hterm_int i j]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', star_star]
  have hnorm_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          star (∑ i : ι, z i * star (f i θ)) * (∑ j : ι, z j * star (f j θ))) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∑ i : ι, z i * star (f i θ)‖ ^ 2 : ℝ) : ℂ) := by
    have hintegrand :
        (fun θ : ℝ ↦ star (∑ i : ι, z i * star (f i θ)) * (∑ j : ι, z j * star (f j θ))) =
          fun θ : ℝ ↦ ((‖∑ i : ι, z i * star (f i θ)‖ ^ 2 : ℝ) : ℂ) := by
      funext θ
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hintegrand, intervalIntegral.integral_ofReal]
  rw [hnorm_eq] at hquad
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hval :
      star z ⬝ᵥ ((besselZeroKernelMatrix ω t).map Complex.ofReal) *ᵥ z =
        (((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∑ i : ι, z i * star (f i θ)‖ ^ 2) /
          (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2pi_ne
    rw [hquad]
    push_cast
    field_simp [Real.two_pi_pos.ne']
  rw [hval, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨div_nonneg ?_ Real.two_pi_pos.le, rfl⟩
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _

end Complex

namespace Real

/-- Positive semidefiniteness of the real zero-order Bessel correlation kernel matrix
$(J_0(\omega (t_i - t_j)))_{i,j} \in M_{\iota \times \iota}(\mathbb{R})$. -/
theorem posSemidef_besselZeroKernelMatrix {ι : Type*} [Finite ι] (ω : ℝ) (t : ι → ℝ) :
    (besselZeroKernelMatrix ω t).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_besselZeroKernelMatrix ω t) fun x ↦ ?_
  have hC := (Complex.posSemidef_map_ofReal_besselZeroKernelMatrix ω t).dotProduct_mulVec_nonneg
    (Complex.ofReal ∘ x)
  have hcomplex :
      star (Complex.ofReal ∘ x) ⬝ᵥ
          ((besselZeroKernelMatrix ω t).map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) =
        ((star x ⬝ᵥ (besselZeroKernelMatrix ω t) *ᵥ x : ℝ) : ℂ) := by
    simp [dotProduct, Matrix.mulVec]
  rw [hcomplex, Complex.nonneg_iff] at hC
  exact hC.1

/-- Non-vacuity and sharpness witness: `besselZeroKernelMatrix` is positive semidefinite even when
two evaluation times coincide, in which case it is singular and hence not positive definite. -/
theorem exists_besselZeroKernelMatrix_posSemidef_not_posDef :
    ∃ (ω : ℝ) (t : Fin 2 → ℝ),
      (besselZeroKernelMatrix ω t).PosSemidef ∧
      ¬ (besselZeroKernelMatrix ω t).PosDef := by
  refine ⟨1, fun _ ↦ 0, posSemidef_besselZeroKernelMatrix 1 (fun _ ↦ 0), fun hpd ↦ ?_⟩
  have hquad := hpd.dotProduct_mulVec_pos (x := ![1, -1]) (by
    intro h0
    have h0' := congr_fun h0 0
    norm_num at h0')
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, besselZeroKernelMatrix_apply] at hquad

end Real
