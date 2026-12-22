module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Group.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal Polynomials on the Unit Circle

Theory of monic orthogonal polynomials on the unit circle `Circle` with respect to a finite Borel
measure `μ : Measure Circle`, covering the sesquilinear `L²(Circle, μ)` polynomial inner product,
moment Gram matrices and positive definiteness under infinite support, reversed polynomials `Φ_n^*`,
Verblunsky coefficients, the forward and inverse Szegő recurrences, Verblunsky norm contraction,
strict interior localization of zeros of `Φ_n` (and exterior localization for `Φ_n^*`), and
canonical normalized arc-length, perturbed-density, and Dirac sharpness witnesses.

## Main declarations

* Unit-circle `L²` inner product (`MeasureTheory`): `MeasureTheory.circlePolyInner`,
  `MeasureTheory.integrable_eval_circle`, `MeasureTheory.integrable_mul_star_eval_circle`,
  `MeasureTheory.circlePolyInner_conj_symm`, `MeasureTheory.circlePolyInner_X_mul`,
  `MeasureTheory.circlePolyInner_X_pow_mul`, `MeasureTheory.circlePolyInner_self_re_nonneg`,
  `MeasureTheory.circlePolyInner_self_nonneg`, `MeasureTheory.circlePolyInner_self_pos`,
  `MeasureTheory.circlePolyInner_self_pos_complex`,
  `MeasureTheory.circlePolyInner_self_eq_zero_iff`.
* Moment Gram matrices (`MeasureTheory`): `MeasureTheory.circleGramMatrix`,
  `MeasureTheory.circleGramMatrix_isHermitian`, `MeasureTheory.circleGramMatrix_succ_succ`,
  `MeasureTheory.star_dotProduct_circleGramMatrix_mulVec`,
  `MeasureTheory.circleGramMatrix_posSemidef`, `MeasureTheory.circleGramMatrix_posDef`,
  `MeasureTheory.circleGramMatrix_det_pos`, `MeasureTheory.circleGramMatrix_det_ne_zero`,
  `MeasureTheory.circleGramMatrix_isUnit`.
* Polynomial reversal (`Polynomial`): `Polynomial.circleStar`, `Polynomial.coeff_circleStar`,
  `Polynomial.degree_circleStar_le`, `Polynomial.eval_circleStar_zero`,
  `Polynomial.coeff_circleStar_self`, `Polynomial.circleStar_circleStar`,
  `Polynomial.circleStar_succ_X_mul`, `Polynomial.circleStar_succ_of_degree_le`,
  `Polynomial.eval_circleStar_eq_pow_mul_conj_eval`, `Polynomial.eval_circleStar_circle`,
  `Polynomial.circlePolyInner_circleStar_X_pow`,
  `Polynomial.circlePolyInner_circleStar_circleStar`.
* Monic OPUC & reversed polynomials (`Polynomial`): `Polynomial.opucPhi`, `Polynomial.opucPhiStar`,
  `Polynomial.opucPhi_zero`, `Polynomial.opucPhi_monic`, `Polynomial.degree_opucPhi`,
  `Polynomial.opucPhi_ne_zero`, `Polynomial.opucPhi_orthog_X_pow`,
  `Polynomial.opucPhi_orthog_of_degree_lt`, `Polynomial.opucPhi_inner_self_eq_X_pow`,
  `Polynomial.opucPhi_unique`, `Polynomial.opucPhiStar_zero`,
  `Polynomial.eval_zero_opucPhiStar`, `Polynomial.degree_opucPhiStar_le`,
  `Polynomial.opucPhiStar_orthog_X_pow`, `Polynomial.opucPhiStar_unique`,
  `Polynomial.circlePolyInner_opucPhiStar_self`.
* Verblunsky coefficients, norms, Szegő recurrence, and zeros (`Polynomial`):
  `Polynomial.verblunskyAlpha`, `Polynomial.opucRho`, `Polynomial.opucNormSq`,
  `Polynomial.verblunskyAlpha_zero`, `Polynomial.eval_zero_opucPhi`,
  `Polynomial.coeff_opucPhiStar_self`, `Polynomial.opucRho_zero`, `Polynomial.opucRho_succ_pos`,
  `Polynomial.opucNormSq_zero`, `Polynomial.opucNormSq_pos`, `Polynomial.opucPhi_succ_eq`,
  `Polynomial.opucPhiStar_succ_eq`, `Polynomial.opucPhi_sub_mul_opucPhiStar`,
  `Polynomial.opucPhi_succ_eq_inverse`, `Polynomial.opucPhiStar_succ_eq_inverse`,
  `Polynomial.opucNormSq_succ`, `Polynomial.opucNormSq_succ_eq_opucRho_mul`,
  `Polynomial.norm_verblunskyAlpha_lt_one`, `Polynomial.opucPhi_eval_root_norm_lt_one`,
  `Polynomial.opucPhiStar_eval_ne_zero_of_norm_le_one`.
* Support & witnesses: `MeasureTheory.mem_support_circleDensityMeasure_of_pos`,
  `MeasureTheory.support_circleDensityMeasure_eq_univ`,
  `MeasureTheory.infinite_support_circleDensityMeasure`,
  `MeasureTheory.circlePolyInner_circleDensityMeasure_one_X_pow`,
  `MeasureTheory.not_posDef_circleGramMatrix_dirac_one`,
  `Polynomial.opucPhi_circleDensityMeasure_one`,
  `Polynomial.opucPhi_circleDensityMeasure_two_add_re_one`,
  `Polynomial.opucPhi_dirac_one_one`.

## References

* Marcus Vaktnäs, Rostyslav Kozhan, *Szeg\H{o} Recurrence for Multiple Orthogonal Polynomials on
  the Unit Circle*, arXiv:2404.18666 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory Polynomial
open scoped ComplexOrder ComplexConjugate Matrix

namespace MeasureTheory

/-! ### Section 1: Unit Circle `L²` Polynomial Inner Product -/

/-- The `L²(Circle, μ)` polynomial inner product
`⟨f, g⟩_μ = ∫ z : Circle, f(z) * conj(g(z)) ∂μ`, linear in `f` and conjugate-linear in `g`. -/
def circlePolyInner (μ : Measure Circle) (f g : ℂ[X]) : ℂ :=
  ∫ z : Circle, f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ)) ∂μ

/-- Definitional unfolding of `MeasureTheory.circlePolyInner`. -/
theorem circlePolyInner_def (μ : Measure Circle) (f g : ℂ[X]) :
    circlePolyInner μ f g =
      ∫ z : Circle, f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ)) ∂μ :=
  rfl

private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) :=
  (Isometry.of_dist_eq (fun (_ _ : Circle) ↦ rfl) : Isometry ((↑) : Circle → ℂ)).continuous

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Circle) [IsFiniteMeasure μ] {f : Circle → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ hC z trivial)

/-- On a finite measure on `Circle`, evaluation of any polynomial is `μ`-integrable. -/
theorem integrable_eval_circle (μ : Measure Circle) [IsFiniteMeasure μ] (f : ℂ[X]) :
    Integrable (fun z : Circle ↦ f.eval (z : ℂ)) μ :=
  integrable_of_continuous_circle μ (f.continuous.comp continuous_circle_coe)

/-- On a finite measure on `Circle`, `z ↦ f(z) * conj(g(z))` is `μ`-integrable. -/
theorem integrable_mul_star_eval_circle (μ : Measure Circle) [IsFiniteMeasure μ] (f g : ℂ[X]) :
    Integrable (fun z : Circle ↦ f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ))) μ :=
  integrable_of_continuous_circle μ
    ((f.continuous.comp continuous_circle_coe).mul
      (continuous_star.comp (g.continuous.comp continuous_circle_coe)))

@[simp, grind =]
theorem circlePolyInner_zero_left (μ : Measure Circle) (g : ℂ[X]) :
    circlePolyInner μ 0 g = 0 := by simp [circlePolyInner_def]

@[simp, grind =]
theorem circlePolyInner_zero_right (μ : Measure Circle) (f : ℂ[X]) :
    circlePolyInner μ f 0 = 0 := by simp [circlePolyInner_def]

@[simp, grind =]
theorem circlePolyInner_neg_left (μ : Measure Circle) (f g : ℂ[X]) :
    circlePolyInner μ (-f) g = -circlePolyInner μ f g := by
  simp [circlePolyInner_def, neg_mul, integral_neg]

@[simp, grind =]
theorem circlePolyInner_neg_right (μ : Measure Circle) (f g : ℂ[X]) :
    circlePolyInner μ f (-g) = -circlePolyInner μ f g := by
  simp [circlePolyInner_def, mul_neg, integral_neg]

@[simp, grind =]
theorem circlePolyInner_C_mul_left (μ : Measure Circle) (c : ℂ) (f g : ℂ[X]) :
    circlePolyInner μ (C c * f) g = c * circlePolyInner μ f g := by
  simp only [circlePolyInner_def, eval_mul, eval_C, mul_assoc, integral_const_mul]

@[simp, grind =]
theorem circlePolyInner_C_mul_right (μ : Measure Circle) (c : ℂ) (f g : ℂ[X]) :
    circlePolyInner μ f (C c * g) = starRingEnd ℂ c * circlePolyInner μ f g := by
  simp only [circlePolyInner_def, eval_mul, eval_C, map_mul]
  have hfun : (fun z : Circle ↦
      f.eval (z : ℂ) * (starRingEnd ℂ c * starRingEnd ℂ (g.eval (z : ℂ)))) =
      fun z : Circle ↦ starRingEnd ℂ c * (f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ))) := by
    ext z; ring
  rw [hfun, integral_const_mul]

@[simp, grind =]
theorem circlePolyInner_smul_left (μ : Measure Circle) (c : ℂ) (f g : ℂ[X]) :
    circlePolyInner μ (c • f) g = c * circlePolyInner μ f g := by
  rw [smul_eq_C_mul, circlePolyInner_C_mul_left]

@[simp, grind =]
theorem circlePolyInner_smul_right (μ : Measure Circle) (c : ℂ) (f g : ℂ[X]) :
    circlePolyInner μ f (c • g) = starRingEnd ℂ c * circlePolyInner μ f g := by
  rw [smul_eq_C_mul, circlePolyInner_C_mul_right]

/-- Hermitian conjugate symmetry of `MeasureTheory.circlePolyInner`. -/
theorem circlePolyInner_conj_symm (μ : Measure Circle) (f g : ℂ[X]) :
    starRingEnd ℂ (circlePolyInner μ f g) = circlePolyInner μ g f := by
  simp only [circlePolyInner_def, ← integral_conj]
  congr 1; ext z; simp [mul_comm]

@[simp, grind =]
theorem circlePolyInner_add_left (μ : Measure Circle) [IsFiniteMeasure μ] (f₁ f₂ g : ℂ[X]) :
    circlePolyInner μ (f₁ + f₂) g = circlePolyInner μ f₁ g + circlePolyInner μ f₂ g := by
  simp only [circlePolyInner_def, eval_add, add_mul]
  exact integral_add (integrable_mul_star_eval_circle μ f₁ g)
    (integrable_mul_star_eval_circle μ f₂ g)

@[simp, grind =]
theorem circlePolyInner_add_right (μ : Measure Circle) [IsFiniteMeasure μ] (f g₁ g₂ : ℂ[X]) :
    circlePolyInner μ f (g₁ + g₂) = circlePolyInner μ f g₁ + circlePolyInner μ f g₂ := by
  simp only [circlePolyInner_def, eval_add, map_add, mul_add]
  exact integral_add (integrable_mul_star_eval_circle μ f g₁)
    (integrable_mul_star_eval_circle μ f g₂)

@[simp, grind =]
theorem circlePolyInner_sub_left (μ : Measure Circle) [IsFiniteMeasure μ] (f₁ f₂ g : ℂ[X]) :
    circlePolyInner μ (f₁ - f₂) g = circlePolyInner μ f₁ g - circlePolyInner μ f₂ g := by
  rw [sub_eq_add_neg, circlePolyInner_add_left, circlePolyInner_neg_left, ← sub_eq_add_neg]

@[simp, grind =]
theorem circlePolyInner_sub_right (μ : Measure Circle) [IsFiniteMeasure μ] (f g₁ g₂ : ℂ[X]) :
    circlePolyInner μ f (g₁ - g₂) = circlePolyInner μ f g₁ - circlePolyInner μ f g₂ := by
  rw [sub_eq_add_neg, circlePolyInner_add_right, circlePolyInner_neg_right, ← sub_eq_add_neg]

/-- Linearity of `MeasureTheory.circlePolyInner` over finite sums in the first argument. -/
theorem circlePolyInner_sum_left {ι : Type*} (μ : Measure Circle) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → ℂ[X]) (g : ℂ[X]) :
    circlePolyInner μ (∑ i ∈ s, f i) g = ∑ i ∈ s, circlePolyInner μ (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Conjugate-linearity of `MeasureTheory.circlePolyInner` over finite sums in the second
argument. -/
theorem circlePolyInner_sum_right {ι : Type*} (μ : Measure Circle) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ℂ[X]) (g : ι → ℂ[X]) :
    circlePolyInner μ f (∑ i ∈ s, g i) = ∑ i ∈ s, circlePolyInner μ f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Unitarity of multiplication by `X` on `Circle` (`|z|^2 = 1`). -/
@[simp, grind =]
theorem circlePolyInner_X_mul (μ : Measure Circle) (f g : ℂ[X]) :
    circlePolyInner μ (X * f) (X * g) = circlePolyInner μ f g := by
  simp only [circlePolyInner_def, eval_mul, eval_X, map_mul]
  congr 1; ext z
  have hz : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  calc
    (z : ℂ) * f.eval (z : ℂ) * (starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ)))
        = ((z : ℂ) * starRingEnd ℂ (z : ℂ)) *
            (f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ))) := by ring
    _ = f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ)) := by rw [hz, one_mul]

/-- Unitarity of multiplication by `X ^ k` on `Circle`. -/
@[simp, grind =]
theorem circlePolyInner_X_pow_mul (μ : Measure Circle) (k : ℕ) (f g : ℂ[X]) :
    circlePolyInner μ (X ^ k * f) (X ^ k * g) = circlePolyInner μ f g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, mul_assoc, circlePolyInner_X_mul, ih]

/-- The real part of `circlePolyInner μ f f` is unconditionally nonnegative. -/
theorem circlePolyInner_self_re_nonneg (μ : Measure Circle) (f : ℂ[X]) :
    0 ≤ (circlePolyInner μ f f).re := by
  by_cases hint :
      Integrable (fun z : Circle ↦ f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ))) μ
  · have hre : (∫ z : Circle, f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ)) ∂μ).re =
        ∫ z : Circle, (f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ))).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [circlePolyInner_def, hre]
    refine integral_nonneg fun z ↦ ?_
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · rw [circlePolyInner_def, integral_undef hint, Complex.zero_re]

/-- The imaginary part of `circlePolyInner μ f f` is unconditionally zero. -/
theorem circlePolyInner_self_im (μ : Measure Circle) (f : ℂ[X]) :
    (circlePolyInner μ f f).im = 0 := by
  by_cases hint :
      Integrable (fun z : Circle ↦ f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ))) μ
  · have him : (∫ z : Circle, f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ)) ∂μ).im =
        ∫ z : Circle, (f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ))).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint).symm
    rw [circlePolyInner_def, him]
    have hzero : (fun z : Circle ↦
        (f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ))).im) = 0 := by
      ext z; rw [Complex.mul_conj, Complex.ofReal_im, Pi.zero_apply]
    rw [hzero]
    simp
  · rw [circlePolyInner_def, integral_undef hint, Complex.zero_im]

/-- Under `ComplexOrder`, `0 ≤ circlePolyInner μ f f` unconditionally. -/
theorem circlePolyInner_self_nonneg (μ : Measure Circle) (f : ℂ[X]) :
    0 ≤ circlePolyInner μ f f :=
  Complex.nonneg_iff.mpr ⟨circlePolyInner_self_re_nonneg μ f, (circlePolyInner_self_im μ f).symm⟩

/-- If `μ` is finite with infinite support, then `(circlePolyInner μ p p).re > 0` for every
nonzero polynomial `p : ℂ[X]`. -/
theorem circlePolyInner_self_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {p : ℂ[X]} (hp : p ≠ 0) :
    0 < (circlePolyInner μ p p).re := by
  have hsub : {z : Circle | p.eval (z : ℂ) = 0} ⊆
      Circle.coeHom ⁻¹' (p.roots.toFinset : Set ℂ) := fun z hz ↦ by
    change p.eval (z : ℂ) = 0 at hz
    rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hz
  have hfin : {z : Circle | p.eval (z : ℂ) = 0}.Finite :=
    (p.roots.toFinset.finite_toSet.preimage Circle.coe_injective.injOn).subset hsub
  obtain ⟨z₀, hz₀_supp, hz₀_ne⟩ := (hsupp.sdiff hfin).nonempty
  let g : Circle → ℝ := fun z ↦ Complex.normSq (p.eval (z : ℂ))
  have hg_cont : Continuous g :=
    Complex.continuous_normSq.comp (p.continuous.comp continuous_circle_coe)
  have hg_int : Integrable g μ := integrable_of_continuous_circle μ hg_cont
  have hz₀_mem : z₀ ∈ Function.support g := by simpa [g, Function.mem_support] using hz₀_ne
  have hpos_meas : 0 < μ (Function.support g) :=
    (Measure.mem_support_iff_forall z₀).mp hz₀_supp (Function.support g)
      (hg_cont.isOpen_support.mem_nhds hz₀_mem)
  have hpos_int : 0 < ∫ z : Circle, g z ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ Complex.normSq_nonneg _) hg_int).mpr hpos_meas
  have hre : (∫ z : Circle, p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ)) ∂μ).re =
      ∫ z : Circle, (p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ))).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (integrable_mul_star_eval_circle μ p p)).symm
  rw [circlePolyInner_def, hre]
  have hfun : (fun z : Circle ↦ (p.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ))).re) = g := by
    ext z; simp [g, Complex.mul_conj]
  rwa [hfun]

/-- Under `ComplexOrder`, `0 < circlePolyInner μ p p` for every nonzero `p` when `μ` is finite
with infinite support. -/
theorem circlePolyInner_self_pos_complex {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {p : ℂ[X]} (hp : p ≠ 0) :
    0 < circlePolyInner μ p p :=
  Complex.pos_iff.mpr ⟨circlePolyInner_self_pos hsupp hp, (circlePolyInner_self_im μ p).symm⟩

/-- When `μ` is finite with infinite support, `circlePolyInner μ p p = 0 ↔ p = 0`. -/
theorem circlePolyInner_self_eq_zero_iff {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (p : ℂ[X]) :
    circlePolyInner μ p p = 0 ↔ p = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hp ↦ by simp [hp]⟩
  by_contra hp
  have hpos := circlePolyInner_self_pos hsupp hp
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### Section 2: Moment Gram Matrices on the Unit Circle -/

/-- The `n × n` moment Gram matrix of `μ` on `Circle`, with `(i, j)`-entry `⟨X^j, X^i⟩_μ`. -/
def circleGramMatrix (μ : Measure Circle) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ circlePolyInner μ (X ^ j.val) (X ^ i.val)

/-- Definitional unfolding of `MeasureTheory.circleGramMatrix`. -/
theorem circleGramMatrix_def (μ : Measure Circle) (n : ℕ) :
    circleGramMatrix μ n = Matrix.of fun i j ↦ circlePolyInner μ (X ^ j.val) (X ^ i.val) := rfl

@[simp, grind =]
theorem circleGramMatrix_apply (μ : Measure Circle) (n : ℕ) (i j : Fin n) :
    circleGramMatrix μ n i j = circlePolyInner μ (X ^ j.val) (X ^ i.val) := rfl

/-- Every moment Gram matrix `circleGramMatrix μ n` is unconditionally Hermitian. -/
theorem circleGramMatrix_isHermitian (μ : Measure Circle) (n : ℕ) :
    (circleGramMatrix μ n).IsHermitian := by
  ext i j; simp [circleGramMatrix_apply, circlePolyInner_conj_symm]

/-- Toeplitz shift invariance of `circleGramMatrix`: `G_{n+1}(i+1, j+1) = G_n(i, j)`. -/
theorem circleGramMatrix_succ_succ (μ : Measure Circle) (n : ℕ) (i j : Fin n) :
    circleGramMatrix μ (n + 1) i.succ j.succ = circleGramMatrix μ n i j := by
  simp only [circleGramMatrix_apply, Fin.val_succ, pow_succ']
  exact circlePolyInner_X_mul μ (X ^ j.val) (X ^ i.val)

/-- Quadratic form identity for `circleGramMatrix`:
`star x ⬝ᵥ (G_n(μ) *ᵥ x) = ⟨∑ j, C (x j) * X^j, ∑ i, C (x i) * X^i⟩_μ`. -/
theorem star_dotProduct_circleGramMatrix_mulVec (μ : Measure Circle) [IsFiniteMeasure μ]
    (n : ℕ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (circleGramMatrix μ n *ᵥ x) =
      circlePolyInner μ (∑ j : Fin n, C (x j) * X ^ j.val)
        (∑ i : Fin n, C (x i) * X ^ i.val) := by
  rw [circlePolyInner_sum_left]
  simp_rw [circlePolyInner_sum_right, circlePolyInner_C_mul_left, circlePolyInner_C_mul_right,
    dotProduct, Matrix.mulVec, dotProduct, circleGramMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change starRingEnd ℂ (x i) * (circlePolyInner μ (X ^ j.val) (X ^ i.val) * x j) =
    x j * (starRingEnd ℂ (x i) * circlePolyInner μ (X ^ j.val) (X ^ i.val))
  ring

/-- For every finite measure `μ` on `Circle`, `circleGramMatrix μ n` is positive semidefinite. -/
theorem circleGramMatrix_posSemidef (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    (circleGramMatrix μ n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (circleGramMatrix_isHermitian μ n) fun x ↦ ?_
  rw [star_dotProduct_circleGramMatrix_mulVec]
  exact circlePolyInner_self_nonneg μ _

/-- For every finite measure `μ` on `Circle` with infinite support, `circleGramMatrix μ n` is
strictly positive definite. -/
theorem circleGramMatrix_posDef {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (circleGramMatrix μ n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (circleGramMatrix_isHermitian μ n) fun x hx ↦ ?_
  rw [star_dotProduct_circleGramMatrix_mulVec]
  have hp_ne : (∑ j : Fin n, C (x j) * X ^ j.val) ≠ 0 := fun hzero ↦ hx <| funext fun j ↦ by
    have hj := congrArg (fun q : ℂ[X] ↦ q.coeff j.val) hzero
    simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using hj
  exact circlePolyInner_self_pos_complex hsupp hp_ne

/-- Under infinite support, `(circleGramMatrix μ n).det > 0` in `ComplexOrder`. -/
theorem circleGramMatrix_det_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < (circleGramMatrix μ n).det :=
  (circleGramMatrix_posDef hsupp n).det_pos

/-- Under infinite support, `(circleGramMatrix μ n).det ≠ 0`. -/
theorem circleGramMatrix_det_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (circleGramMatrix μ n).det ≠ 0 :=
  (circleGramMatrix_det_pos hsupp n).ne'

/-- Under infinite support, `circleGramMatrix μ n` is a unit in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem circleGramMatrix_isUnit {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    IsUnit (circleGramMatrix μ n) :=
  (circleGramMatrix_posDef hsupp n).isUnit

end MeasureTheory

namespace Polynomial

/-! ### Section 3: Reversed Polynomials `circleStar` -/

private lemma eq_sum_range_of_degree_le {p : ℂ[X]} {n : ℕ}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ k := by
  ext m
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hm
  · rfl
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_le hm)))

private lemma eq_sum_range_of_degree_lt {p : ℂ[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) :
    p = ∑ k ∈ Finset.range n, C (p.coeff k) * X ^ k := by
  ext m
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))

/-- The `n`-th reversed polynomial `p^{*, n}(X) = ∑_{k=0}^n conj(p.coeff (n - k)) * X^k`.
When `p.degree ≤ n`, this realizes `z^n * conj(p(1 / conj z))` (and `z^n * conj(p(z))` on the
unit circle). -/
def circleStar (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (starRingEnd ℂ (p.coeff (n - k))) * X ^ k

/-- Definitional unfolding of `Polynomial.circleStar`. -/
theorem circleStar_def (n : ℕ) (p : ℂ[X]) :
    circleStar n p = ∑ k ∈ Finset.range (n + 1), C (starRingEnd ℂ (p.coeff (n - k))) * X ^ k :=
  rfl

@[simp, grind =]
theorem circleStar_zero (n : ℕ) : circleStar n 0 = 0 := by simp [circleStar_def]

@[simp, grind =]
theorem coeff_circleStar (n : ℕ) (p : ℂ[X]) (k : ℕ) :
    (circleStar n p).coeff k = if k ≤ n then starRingEnd ℂ (p.coeff (n - k)) else 0 := by
  simp only [circleStar_def, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem circleStar_zero_deg (p : ℂ[X]) :
    circleStar 0 p = C (starRingEnd ℂ (p.coeff 0)) := by simp [circleStar_def]

/-- The degree of `circleStar n p` is at most `n`. -/
theorem degree_circleStar_le (n : ℕ) (p : ℂ[X]) :
    (circleStar n p).degree ≤ (n : WithBot ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [Nat.cast_lt] at hm
  rw [coeff_circleStar, ite_eq_right (not_le_of_gt hm)]

/-- Evaluating `circleStar n p` at `0` recovers the conjugate of the `n`-th coefficient of `p`. -/
theorem eval_circleStar_zero (n : ℕ) (p : ℂ[X]) :
    (circleStar n p).eval 0 = starRingEnd ℂ (p.coeff n) := by
  rw [← coeff_zero_eq_eval_zero, coeff_circleStar, ite_eq_left (Nat.zero_le n), Nat.sub_zero]

/-- The `n`-th coefficient of `circleStar n p` equals `conj(p.coeff 0)`. -/
theorem coeff_circleStar_self (n : ℕ) (p : ℂ[X]) :
    (circleStar n p).coeff n = starRingEnd ℂ (p.coeff 0) := by
  rw [coeff_circleStar, ite_eq_left le_rfl, Nat.sub_self]

@[simp, grind =]
theorem circleStar_add (n : ℕ) (p q : ℂ[X]) :
    circleStar n (p + q) = circleStar n p + circleStar n q := by
  ext k; simp only [coeff_add, coeff_circleStar]; split_ifs <;> simp

@[simp, grind =]
theorem circleStar_neg (n : ℕ) (p : ℂ[X]) :
    circleStar n (-p) = -circleStar n p := by
  ext k; simp only [coeff_neg, coeff_circleStar]; split_ifs <;> simp

@[simp, grind =]
theorem circleStar_sub (n : ℕ) (p q : ℂ[X]) :
    circleStar n (p - q) = circleStar n p - circleStar n q := by
  rw [sub_eq_add_neg, circleStar_add, circleStar_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem circleStar_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    circleStar n (C c * p) = C (starRingEnd ℂ c) * circleStar n p := by
  ext k; simp only [coeff_C_mul, coeff_circleStar]; split_ifs <;> simp

@[simp, grind =]
theorem circleStar_smul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    circleStar n (c • p) = starRingEnd ℂ c • circleStar n p := by
  rw [smul_eq_C_mul, smul_eq_C_mul, circleStar_C_mul]

@[simp, grind =]
theorem circleStar_C (n : ℕ) (c : ℂ) :
    circleStar n (C c) = C (starRingEnd ℂ c) * X ^ n := by
  ext k
  simp only [coeff_circleStar, coeff_C, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h1 h2 h3 <;> simp_all ; omega

/-- `circleStar n` is an involution on polynomials of degree at most `n`. -/
theorem circleStar_circleStar {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ)) :
    circleStar n (circleStar n p) = p := by
  ext k
  rw [coeff_circleStar]
  split_ifs with hk
  · rw [coeff_circleStar, ite_eq_left (Nat.sub_le n k), Nat.sub_sub_self hk,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  · exact (coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_le hk)))).symm

/-- Reversing `X * p` at order `n + 1` unconditionally equals `circleStar n p`. -/
theorem circleStar_succ_X_mul (n : ℕ) (p : ℂ[X]) :
    circleStar (n + 1) (X * p) = circleStar n p := by
  ext k
  rw [coeff_circleStar, coeff_circleStar]
  by_cases hk : k ≤ n
  · rw [ite_eq_left (Nat.le_succ_of_le hk), ite_eq_left hk,
      show n + 1 - k = (n - k) + 1 by omega, coeff_X_mul]
  · rw [ite_eq_right hk]
    split_ifs with hk1
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq; simp
    · rfl

/-- When `p.degree ≤ n`, reversing `p` at order `n + 1` shifts by `X`:
`circleStar (n + 1) p = X * circleStar n p`. -/
theorem circleStar_succ_of_degree_le {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ)) :
    circleStar (n + 1) p = X * circleStar n p := by
  ext k
  cases k with
  | zero =>
    rw [coeff_circleStar, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_X_mul_zero,
      coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))),
      map_zero]
  | succ m =>
    rw [coeff_X_mul, coeff_circleStar, coeff_circleStar]
    by_cases hm : m ≤ n
    · rw [ite_eq_left (Nat.succ_le_succ hm), ite_eq_left hm, Nat.succ_sub_succ_eq_sub]
    · rw [ite_eq_right (by omega : ¬ m + 1 ≤ n + 1), ite_eq_right hm]

/-- Pointwise evaluation formula for `circleStar n p` away from `0`:
for `p.degree ≤ n` and `w ≠ 0`, `(circleStar n p).eval w = w^n * conj(p.eval (conj w)⁻¹)`. -/
theorem eval_circleStar_eq_pow_mul_conj_eval (n : ℕ) {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) {w : ℂ} (hw : w ≠ 0) :
    (circleStar n p).eval w = w ^ n * starRingEnd ℂ (p.eval (starRingEnd ℂ w)⁻¹) := by
  rw [circleStar_def, eval_finsetSum]
  simp_rw [eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_range_reflect (fun k ↦ starRingEnd ℂ (p.coeff (n - k)) * w ^ k) (n + 1)]
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      starRingEnd ℂ (p.coeff (n - (n - j))) * w ^ (n - j) =
        w ^ n * starRingEnd ℂ (p.coeff j * ((starRingEnd ℂ w)⁻¹) ^ j) := fun j hj ↦ by
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hw_pow : w ^ (n - j) = w ^ n * (w⁻¹) ^ j := by
      rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ w hw hj_le, div_eq_mul_inv]
    rw [Nat.sub_sub_self hj_le, map_mul, map_pow, map_inv₀, RingHomCompTriple.comp_apply,
      RingHom.id_apply, hw_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum (starRingEnd ℂ)]
  congr 2
  conv_rhs => rw [eq_sum_range_of_degree_le hp]
  simp [eval_finsetSum]

/-- On `Circle`, `(circleStar n p).eval z = z^n * conj(p.eval z)` whenever `p.degree ≤ n`. -/
theorem eval_circleStar_circle (n : ℕ) {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ))
    (z : Circle) :
    (circleStar n p).eval (z : ℂ) = (z : ℂ) ^ n * starRingEnd ℂ (p.eval (z : ℂ)) := by
  rw [eval_circleStar_eq_pow_mul_conj_eval n hp z.coe_ne_zero]
  have hz : (starRingEnd ℂ (z : ℂ))⁻¹ = (z : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
  rw [hz]

/-- Reversal symmetry against monomials: for `p.degree ≤ n` and `k ≤ n`,
`⟨circleStar n p, X^k⟩_μ = conj ⟨p, X^(n-k)⟩_μ`. -/
theorem circlePolyInner_circleStar_X_pow (μ : Measure Circle) {n : ℕ} {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) {k : ℕ} (hk : k ≤ n) :
    circlePolyInner μ (circleStar n p) (X ^ k) =
      starRingEnd ℂ (circlePolyInner μ p (X ^ (n - k))) := by
  simp only [circlePolyInner_def, eval_pow, eval_X, map_pow, ← integral_conj]
  congr 1; ext z
  rw [eval_circleStar_circle n hp z]
  have hz : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  have hpow : (z : ℂ) ^ n * (starRingEnd ℂ (z : ℂ)) ^ k = (z : ℂ) ^ (n - k) := calc
    (z : ℂ) ^ n * (starRingEnd ℂ (z : ℂ)) ^ k
        = (z : ℂ) ^ (n - k + k) * (starRingEnd ℂ (z : ℂ)) ^ k := by rw [Nat.sub_add_cancel hk]
    _ = (z : ℂ) ^ (n - k) * ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ k := by
          rw [pow_add, mul_assoc, ← mul_pow]
    _ = (z : ℂ) ^ (n - k) := by rw [hz, one_pow, mul_one]
  calc
    (z : ℂ) ^ n * starRingEnd ℂ (p.eval (z : ℂ)) * (starRingEnd ℂ (z : ℂ)) ^ k
        = starRingEnd ℂ (p.eval (z : ℂ)) * ((z : ℂ) ^ n * (starRingEnd ℂ (z : ℂ)) ^ k) := by ring
    _ = starRingEnd ℂ (p.eval (z : ℂ)) * (z : ℂ) ^ (n - k) := by rw [hpow]
    _ = starRingEnd ℂ (p.eval (z : ℂ) * (starRingEnd ℂ (z : ℂ)) ^ (n - k)) := by
          simp [mul_comm, map_pow]

/-- Reversing both arguments preserves the inner product up to argument swap:
for `p.degree ≤ n` and `q.degree ≤ n`, `⟨circleStar n p, circleStar n q⟩_μ = ⟨q, p⟩_μ`. -/
theorem circlePolyInner_circleStar_circleStar (μ : Measure Circle) {n : ℕ} {p q : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) (hq : q.degree ≤ (n : WithBot ℕ)) :
    circlePolyInner μ (circleStar n p) (circleStar n q) = circlePolyInner μ q p := by
  simp only [circlePolyInner_def]
  congr 1; ext z
  rw [eval_circleStar_circle n hp z, eval_circleStar_circle n hq z, map_mul, map_pow,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hzn : (z : ℂ) ^ n * starRingEnd ℂ (z : ℂ) ^ n = 1 := by
    rw [← mul_pow, Complex.mul_conj]; simp
  calc
    (z : ℂ) ^ n * starRingEnd ℂ (p.eval (z : ℂ)) * (starRingEnd ℂ (z : ℂ) ^ n * q.eval (z : ℂ))
        = ((z : ℂ) ^ n * starRingEnd ℂ (z : ℂ) ^ n) *
            (q.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ))) := by ring
    _ = q.eval (z : ℂ) * starRingEnd ℂ (p.eval (z : ℂ)) := by rw [hzn, one_mul]

/-! ### Section 4: Monic Orthogonal Polynomials on the Unit Circle (`opucPhi`, `opucPhiStar`) -/

/-- The `n`-th monic orthogonal polynomial on the unit circle `Φ_n(μ)`, constructed by solving
the moment system `circleGramMatrix μ n *ᵥ c = b` against `(circleGramMatrix μ n)⁻¹`. -/
def opucPhi (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  let b : Fin n → ℂ := fun i ↦ circlePolyInner μ (X ^ n) (X ^ i.val)
  let c : Fin n → ℂ := (circleGramMatrix μ n)⁻¹ *ᵥ b
  X ^ n - ∑ i : Fin n, C (c i) * X ^ i.val

/-- The `n`-th reversed orthogonal polynomial `Φ_n^*(μ) = circleStar n (opucPhi μ n)`. -/
def opucPhiStar (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  circleStar n (opucPhi μ n)

/-- Definitional unfolding of `Polynomial.opucPhi`. -/
theorem opucPhi_def (μ : Measure Circle) (n : ℕ) :
    opucPhi μ n =
      X ^ n - ∑ i : Fin n,
        C (((circleGramMatrix μ n)⁻¹ *ᵥ
          fun j : Fin n ↦ circlePolyInner μ (X ^ n) (X ^ j.val)) i) * X ^ i.val := rfl

/-- Definitional unfolding of `Polynomial.opucPhiStar`. -/
theorem opucPhiStar_def (μ : Measure Circle) (n : ℕ) :
    opucPhiStar μ n = circleStar n (opucPhi μ n) := rfl

@[simp, grind =]
theorem opucPhi_zero (μ : Measure Circle) : opucPhi μ 0 = 1 := by simp [opucPhi_def]

private lemma degree_sum_fin_C_mul_X_pow_lt (n : ℕ) (c : Fin n → ℂ) :
    (∑ i : Fin n, C (c i) * X ^ i.val).degree < ((X : ℂ[X]) ^ n).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_)
  calc
    (C (c i) * X ^ i.val).degree ≤ (C (c i)).degree + (X ^ i.val : ℂ[X]).degree := degree_mul_le _ _
    _ ≤ 0 + (i.val : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (i.val : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt

/-- Every `opucPhi μ n` is monic. -/
theorem opucPhi_monic (μ : Measure Circle) (n : ℕ) : (opucPhi μ n).Monic :=
  (monic_X_pow n).sub_of_left (degree_sum_fin_C_mul_X_pow_lt n _)

/-- Every `opucPhi μ n` has exact degree `n`. -/
theorem degree_opucPhi (μ : Measure Circle) (n : ℕ) :
    (opucPhi μ n).degree = (n : WithBot ℕ) := by
  rw [opucPhi_def, degree_sub_eq_left_of_degree_lt (degree_sum_fin_C_mul_X_pow_lt n _),
    degree_X_pow]

/-- Every `opucPhi μ n` is nonzero. -/
theorem opucPhi_ne_zero (μ : Measure Circle) (n : ℕ) : opucPhi μ n ≠ 0 :=
  (opucPhi_monic μ n).ne_zero

/-- Orthogonality of `opucPhi μ n` to `X ^ k` for all `k < n`. -/
theorem opucPhi_orthog_X_pow {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {k : ℕ} (hk : k < n) :
    circlePolyInner μ (opucPhi μ n) (X ^ k) = 0 := by
  let b : Fin n → ℂ := fun j ↦ circlePolyInner μ (X ^ n) (X ^ j.val)
  let c : Fin n → ℂ := (circleGramMatrix μ n)⁻¹ *ᵥ b
  let k₀ : Fin n := ⟨k, hk⟩
  have hlin : circlePolyInner μ (opucPhi μ n) (X ^ k) =
      b k₀ - (circleGramMatrix μ n *ᵥ c) k₀ := by
    rw [opucPhi_def, circlePolyInner_sub_left, circlePolyInner_sum_left]
    congr 1
    simp only [Matrix.mulVec, dotProduct, circleGramMatrix_apply, circlePolyInner_C_mul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * circlePolyInner μ (X ^ i.val) (X ^ k) =
      circlePolyInner μ (X ^ i.val) (X ^ k₀.val) * c i
    ring
  have hunit : IsUnit (circleGramMatrix μ n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (circleGramMatrix_isUnit hsupp n)
  have hsolve : circleGramMatrix μ n *ᵥ c = b := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hlin, hsolve, sub_self]

/-- Orthogonality of `opucPhi μ n` to every polynomial `q` of degree strictly less than `n`. -/
theorem opucPhi_orthog_of_degree_lt {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {q : ℂ[X]} (hq : q.degree < (n : WithBot ℕ)) :
    circlePolyInner μ (opucPhi μ n) q = 0 := by
  rw [eq_sum_range_of_degree_lt hq, circlePolyInner_sum_right]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [circlePolyInner_C_mul_right, opucPhi_orthog_X_pow hsupp n (Finset.mem_range.mp hk), mul_zero]

/-- Monic projection identity: `⟨opucPhi μ n, opucPhi μ n⟩_μ = ⟨X ^ n, opucPhi μ n⟩_μ`. -/
theorem opucPhi_inner_self_eq_X_pow {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    circlePolyInner μ (opucPhi μ n) (opucPhi μ n) = circlePolyInner μ (X ^ n) (opucPhi μ n) := by
  have hdiff_deg : (X ^ n - opucPhi μ n).degree < (n : WithBot ℕ) := by
    rw [opucPhi_def, sub_sub_cancel]
    simpa [degree_X_pow] using degree_sum_fin_C_mul_X_pow_lt n _
  have horth : circlePolyInner μ (X ^ n - opucPhi μ n) (opucPhi μ n) = 0 := by
    rw [← circlePolyInner_conj_symm, opucPhi_orthog_of_degree_lt hsupp n hdiff_deg, map_zero]
  rw [circlePolyInner_sub_left] at horth
  exact (sub_eq_zero.mp horth).symm

/-- Uniqueness of monic orthogonal polynomials on the unit circle: any monic polynomial `q` of
degree `n` orthogonal to `X^k` for all `k < n` equals `opucPhi μ n`. -/
theorem opucPhi_unique {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} {q : ℂ[X]} (hqm : q.Monic)
    (hqd : q.degree = (n : WithBot ℕ))
    (hqo : ∀ k < n, circlePolyInner μ q (X ^ k) = 0) :
    q = opucPhi μ n := by
  let r : ℂ[X] := q - opucPhi μ n
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    rw [← hqd]
    exact degree_sub_lt_left (hqd.trans (degree_opucPhi μ n).symm) hqm.ne_zero
      (hqm.leadingCoeff.trans (opucPhi_monic μ n).leadingCoeff.symm)
  have hqr : circlePolyInner μ q r = 0 := by
    rw [eq_sum_range_of_degree_lt hr_deg, circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [circlePolyInner_C_mul_right, hqo k (Finset.mem_range.mp hk), mul_zero]
  have hpr : circlePolyInner μ (opucPhi μ n) r = 0 := opucPhi_orthog_of_degree_lt hsupp n hr_deg
  have hrr : circlePolyInner μ r r = 0 := by
    simp only [r, circlePolyInner_sub_left, hqr, hpr, sub_self]
  exact sub_eq_zero.mp ((circlePolyInner_self_eq_zero_iff hsupp r).mp hrr)

@[simp, grind =]
theorem opucPhiStar_zero (μ : Measure Circle) : opucPhiStar μ 0 = 1 := by simp [opucPhiStar_def]

@[simp, grind =]
theorem eval_zero_opucPhiStar (μ : Measure Circle) (n : ℕ) : (opucPhiStar μ n).eval 0 = 1 := by
  rw [opucPhiStar_def, eval_circleStar_zero]
  have hc : (opucPhi μ n).coeff n = 1 := by
    have hlc := (opucPhi_monic μ n).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)] at hlc
  rw [hc, map_one]

/-- The degree of `opucPhiStar μ n` is at most `n`. -/
theorem degree_opucPhiStar_le (μ : Measure Circle) (n : ℕ) :
    (opucPhiStar μ n).degree ≤ (n : WithBot ℕ) :=
  degree_circleStar_le n (opucPhi μ n)

/-- Every `opucPhiStar μ n` is nonzero (its value at `0` is `1`). -/
theorem opucPhiStar_ne_zero (μ : Measure Circle) (n : ℕ) : opucPhiStar μ n ≠ 0 := fun hzero ↦ by
  have h1 := eval_zero_opucPhiStar μ n
  rw [hzero, eval_zero] at h1
  exact zero_ne_one h1

/-- Dual orthogonality of `opucPhiStar μ n`: `⟨Φ_n^*, X ^ k⟩_μ = 0` for `1 ≤ k ≤ n`. -/
theorem opucPhiStar_orthog_X_pow {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    circlePolyInner μ (opucPhiStar μ n) (X ^ k) = 0 := by
  rw [opucPhiStar_def, circlePolyInner_circleStar_X_pow μ (degree_opucPhi μ n).le hkn,
    opucPhi_orthog_X_pow hsupp n (by omega), map_zero]

private lemma eq_zero_of_degree_le_of_coeff_zero_of_orth {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} {r : ℂ[X]}
    (hr_deg : r.degree ≤ (n : WithBot ℕ)) (hr0 : r.coeff 0 = 0)
    (hr_orth : ∀ k, 1 ≤ k → k ≤ n → circlePolyInner μ r (X ^ k) = 0) :
    r = 0 := by
  have hr_sum : r = ∑ k ∈ Finset.Ico 1 (n + 1), C (r.coeff k) * X ^ k := by
    ext k
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_Ico]
    split_ifs with hk
    · rfl
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact hr0
      · have hkn : n < k := by omega
        exact coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hr_deg (WithBot.coe_lt_coe.mpr hkn))
  have hrr : circlePolyInner μ r r = 0 := by
    conv_lhs => rhs; rw [hr_sum]
    rw [circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_mem := Finset.mem_Ico.mp hk
    rw [circlePolyInner_C_mul_right, hr_orth k hk_mem.1 (Nat.lt_succ_iff.mp hk_mem.2), mul_zero]
  exact (circlePolyInner_self_eq_zero_iff hsupp r).mp hrr

/-- Uniqueness of reversed orthogonal polynomials on the unit circle: any polynomial `q` of
degree at most `n` with `q(0) = 1` orthogonal to `X^k` for `1 ≤ k ≤ n` equals `opucPhiStar μ n`. -/
theorem opucPhiStar_unique {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} {q : ℂ[X]}
    (hqd : q.degree ≤ (n : WithBot ℕ)) (hq0 : q.eval 0 = 1)
    (hqo : ∀ k, 1 ≤ k → k ≤ n → circlePolyInner μ q (X ^ k) = 0) :
    q = opucPhiStar μ n := by
  refine sub_eq_zero.mp (eq_zero_of_degree_le_of_coeff_zero_of_orth hsupp
    ((degree_sub_le _ _).trans (max_le hqd (degree_opucPhiStar_le μ n))) ?_ ?_)
  · rw [coeff_zero_eq_eval_zero, eval_sub, hq0, eval_zero_opucPhiStar, sub_self]
  · intro k hk1 hkn
    rw [circlePolyInner_sub_left, hqo k hk1 hkn, opucPhiStar_orthog_X_pow hsupp n hk1 hkn,
      sub_zero]

/-- Reversal preserves the squared `L²(μ)` norm: `⟨Φ_n^*, Φ_n^*⟩_μ = ⟨Φ_n, Φ_n⟩_μ`. -/
theorem circlePolyInner_opucPhiStar_self (μ : Measure Circle) (n : ℕ) :
    circlePolyInner μ (opucPhiStar μ n) (opucPhiStar μ n) =
      circlePolyInner μ (opucPhi μ n) (opucPhi μ n) :=
  circlePolyInner_circleStar_circleStar μ (degree_opucPhi μ n).le (degree_opucPhi μ n).le

/-! ### Section 5: Verblunsky Coefficients, Norms, Szegő Recurrence, and Zeros -/

/-- The constant-term Verblunsky parameter `verblunskyAlpha μ n = Φ_n(μ; 0)`.
At `n = 0`, `verblunskyAlpha μ 0 = 1`; for `n ≥ 1`, Simon's standard Verblunsky coefficient
`α_{n-1} = -conj(Φ_n(0))` is `-starRingEnd ℂ (verblunskyAlpha μ n)`. -/
def verblunskyAlpha (μ : Measure Circle) (n : ℕ) : ℂ := (opucPhi μ n).eval 0

/-- Definitional unfolding of `Polynomial.verblunskyAlpha`. -/
theorem verblunskyAlpha_def (μ : Measure Circle) (n : ℕ) :
    verblunskyAlpha μ n = (opucPhi μ n).eval 0 := rfl

@[simp, grind =]
theorem verblunskyAlpha_zero (μ : Measure Circle) : verblunskyAlpha μ 0 = 1 := by
  simp [verblunskyAlpha_def]

@[simp, grind =]
theorem eval_zero_opucPhi (μ : Measure Circle) (n : ℕ) :
    (opucPhi μ n).eval 0 = verblunskyAlpha μ n := rfl

/-- The `n`-th coefficient of `opucPhiStar μ n` equals `conj(verblunskyAlpha μ n)`. -/
theorem coeff_opucPhiStar_self (μ : Measure Circle) (n : ℕ) :
    (opucPhiStar μ n).coeff n = starRingEnd ℂ (verblunskyAlpha μ n) := by
  rw [opucPhiStar_def, coeff_circleStar_self, coeff_zero_eq_eval_zero, eval_zero_opucPhi]

/-- The `n`-th squared Verblunsky factor `opucRho μ n = 1 - ‖verblunskyAlpha μ n‖ ^ 2`. -/
def opucRho (μ : Measure Circle) (n : ℕ) : ℝ :=
  1 - ‖verblunskyAlpha μ n‖ ^ 2

/-- Definitional unfolding of `Polynomial.opucRho`. -/
theorem opucRho_def (μ : Measure Circle) (n : ℕ) :
    opucRho μ n = 1 - ‖verblunskyAlpha μ n‖ ^ 2 := rfl

@[simp, grind =]
theorem opucRho_zero (μ : Measure Circle) : opucRho μ 0 = 0 := by
  simp [opucRho_def]

/-- The squared `L²(Circle, μ)` norm of the `n`-th monic orthogonal polynomial `Φ_n(μ)`. -/
def opucNormSq (μ : Measure Circle) (n : ℕ) : ℝ :=
  (circlePolyInner μ (opucPhi μ n) (opucPhi μ n)).re

/-- Definitional unfolding of `Polynomial.opucNormSq`. -/
theorem opucNormSq_def (μ : Measure Circle) (n : ℕ) :
    opucNormSq μ n = (circlePolyInner μ (opucPhi μ n) (opucPhi μ n)).re := rfl

/-- Every squared norm `opucNormSq μ n` is unconditionally nonnegative. -/
theorem opucNormSq_nonneg (μ : Measure Circle) (n : ℕ) : 0 ≤ opucNormSq μ n :=
  circlePolyInner_self_re_nonneg μ (opucPhi μ n)

/-- Embedding `opucNormSq μ n` into `ℂ` recovers `circlePolyInner μ (opucPhi μ n) (opucPhi μ n)`. -/
theorem coe_opucNormSq (μ : Measure Circle) (n : ℕ) :
    (opucNormSq μ n : ℂ) = circlePolyInner μ (opucPhi μ n) (opucPhi μ n) := by
  apply Complex.ext <;> simp [opucNormSq_def, circlePolyInner_self_im]

/-- At `n = 0`, `opucNormSq μ 0` equals the total measure `μ.real Set.univ`. -/
theorem opucNormSq_zero (μ : Measure Circle) : opucNormSq μ 0 = μ.real Set.univ := by
  rw [opucNormSq_def, opucPhi_zero, circlePolyInner_def]; simp [integral_const]

/-- Under `[IsFiniteMeasure μ]` and infinite support, `opucNormSq μ n > 0` for every `n`. -/
theorem opucNormSq_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < opucNormSq μ n :=
  circlePolyInner_self_pos hsupp (opucPhi_ne_zero μ n)

private lemma degree_le_of_lt_succ {p : ℂ[X]} {n : ℕ}
    (hp : p.degree < ((n + 1 : ℕ) : WithBot ℕ)) : p.degree ≤ (n : WithBot ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  have hm' : n < m := by exact_mod_cast hm
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr hm'))

/-- Forward Szegő recurrence for monic orthogonal polynomials on the unit circle:
`Φ_{n+1}(μ) = X * Φ_n(μ) + C (verblunskyAlpha μ (n + 1)) * Φ_n^*(μ)`. -/
theorem opucPhi_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhi μ (n + 1) =
      X * opucPhi μ n + C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ n := by
  let α : ℂ := verblunskyAlpha μ (n + 1)
  let r : ℂ[X] := opucPhi μ (n + 1) - (X * opucPhi μ n + C α * opucPhiStar μ n)
  have hXΦ_monic : (X * opucPhi μ n).Monic := monic_X.mul (opucPhi_monic μ n)
  have hXΦ_deg : (X * opucPhi μ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X, degree_opucPhi, add_comm]; simp [Nat.cast_add]
  have hdiff_deg : (opucPhi μ (n + 1) - X * opucPhi μ n).degree ≤ (n : WithBot ℕ) := by
    refine degree_le_of_lt_succ ?_
    rw [← degree_opucPhi μ (n + 1)]
    exact degree_sub_lt_left ((degree_opucPhi μ (n + 1)).trans hXΦ_deg.symm)
      (opucPhi_ne_zero μ (n + 1))
      ((opucPhi_monic μ (n + 1)).leadingCoeff.trans hXΦ_monic.leadingCoeff.symm)
  have hr_deg : r.degree ≤ (n : WithBot ℕ) := by
    rw [show r = (opucPhi μ (n + 1) - X * opucPhi μ n) - C α * opucPhiStar μ n by dsimp [r]; ring]
    have hCstar : (C α * opucPhiStar μ n).degree ≤ (n : WithBot ℕ) :=
      (degree_mul_le _ _).trans (by
        simpa using add_le_add degree_C_le (degree_opucPhiStar_le μ n))
    exact (degree_sub_le _ _).trans (max_le hdiff_deg hCstar)
  have hr_coeff0 : r.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [r, α]
  have hr_orth : ∀ k, 1 ≤ k → k ≤ n → circlePolyInner μ r (X ^ k) = 0 := fun k hk1 hkn ↦ by
    have h1 := opucPhi_orthog_X_pow hsupp (n + 1) (Nat.lt_succ_of_le hkn)
    have h2 : circlePolyInner μ (X * opucPhi μ n) (X ^ k) = 0 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ', circlePolyInner_X_mul]
      exact opucPhi_orthog_X_pow hsupp n (by omega)
    have h3 : circlePolyInner μ (C α * opucPhiStar μ n) (X ^ k) = 0 := by
      rw [circlePolyInner_C_mul_left, opucPhiStar_orthog_X_pow hsupp n hk1 hkn, mul_zero]
    simp only [r, circlePolyInner_sub_left, circlePolyInner_add_left, h1, h2, h3,
      add_zero, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_degree_le_of_coeff_zero_of_orth hsupp hr_deg hr_coeff0 hr_orth)

/-- Dual forward Szegő recurrence for reversed polynomials:
`Φ_{n+1}^*(μ) = Φ_n^*(μ) + C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * Φ_n(μ)`. -/
theorem opucPhiStar_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhiStar μ (n + 1) =
      opucPhiStar μ n + C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n := by
  rw [opucPhiStar_def, opucPhi_succ_eq hsupp n, circleStar_add, circleStar_succ_X_mul,
    circleStar_C_mul, ← opucPhiStar_def, opucPhiStar_def μ n,
    circleStar_succ_of_degree_le (degree_circleStar_le n _),
    circleStar_circleStar (degree_opucPhi μ n).le, ← opucPhiStar_def, mul_assoc]

/-- Inverse Szegő relation eliminating `opucPhiStar μ n`:
`Φ_{n+1}(μ) - α_{n+1} * Φ_{n+1}^*(μ) = (1 - ‖α_{n+1}‖^2) * X * Φ_n(μ)`. -/
theorem opucPhi_sub_mul_opucPhiStar {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhi μ (n + 1) - C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ (n + 1) =
      C (((1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ)) * X * opucPhi μ n := by
  rw [opucPhi_succ_eq hsupp n, opucPhiStar_succ_eq hsupp n]
  have hnorm : verblunskyAlpha μ (n + 1) * starRingEnd ℂ (verblunskyAlpha μ (n + 1)) =
      ((‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    X * opucPhi μ n + C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ n -
        C (verblunskyAlpha μ (n + 1)) *
          (opucPhiStar μ n + C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n)
        = (1 - C (verblunskyAlpha μ (n + 1) * starRingEnd ℂ (verblunskyAlpha μ (n + 1)))) *
            X * opucPhi μ n := by rw [map_mul]; ring
    _ = C (((1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ)) * X * opucPhi μ n := by
          rw [hnorm]; simp [map_sub]

/-- Inverse Szegő recurrence for `opucPhi`:
`Φ_{n+1}(μ) = α_{n+1} * Φ_{n+1}^*(μ) + ρ_{n+1} * X * Φ_n(μ)`. -/
theorem opucPhi_succ_eq_inverse {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhi μ (n + 1) =
      C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ (n + 1) +
        C (opucRho μ (n + 1) : ℂ) * X * opucPhi μ n := by
  have h := opucPhi_sub_mul_opucPhiStar hsupp n
  rw [← opucRho_def] at h
  exact eq_add_of_sub_eq' h

/-- Inverse Szegő recurrence for `opucPhiStar`:
`Φ_{n+1}^*(μ) = conj(α_{n+1}) * Φ_{n+1}(μ) + ρ_{n+1} * Φ_n^*(μ)`. -/
theorem opucPhiStar_succ_eq_inverse {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhiStar μ (n + 1) =
      C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * opucPhi μ (n + 1) +
        C (opucRho μ (n + 1) : ℂ) * opucPhiStar μ n := by
  rw [opucPhi_succ_eq hsupp n, opucPhiStar_succ_eq hsupp n, opucRho_def]
  have hnorm : starRingEnd ℂ (verblunskyAlpha μ (n + 1)) * verblunskyAlpha μ (n + 1) =
      ((‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  calc
    opucPhiStar μ n + C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * X * opucPhi μ n
        = C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) * (X * opucPhi μ n) +
            C (starRingEnd ℂ (verblunskyAlpha μ (n + 1)) * verblunskyAlpha μ (n + 1) +
              (1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ)) * opucPhiStar μ n := by
          rw [hnorm]; norm_num; ring
    _ = C (starRingEnd ℂ (verblunskyAlpha μ (n + 1))) *
            (X * opucPhi μ n + C (verblunskyAlpha μ (n + 1)) * opucPhiStar μ n) +
          C ((1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 : ℝ) : ℂ) * opucPhiStar μ n := by
          rw [map_add, map_mul]; ring

/-- Verblunsky norm recursion:
`opucNormSq μ (n + 1) = (1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2) * opucNormSq μ n`. -/
theorem opucNormSq_succ {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNormSq μ (n + 1) = (1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2) * opucNormSq μ n := by
  let α : ℂ := verblunskyAlpha μ (n + 1)
  have hX_eq : X * opucPhi μ n = opucPhi μ (n + 1) - C α * opucPhiStar μ n :=
    eq_sub_of_add_eq (opucPhi_succ_eq hsupp n).symm
  have horth1 : circlePolyInner μ (opucPhi μ (n + 1)) (opucPhiStar μ n) = 0 :=
    opucPhi_orthog_of_degree_lt hsupp (n + 1)
      (lt_of_le_of_lt (degree_opucPhiStar_le μ n) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
  have horth2 : circlePolyInner μ (opucPhiStar μ n) (opucPhi μ (n + 1)) = 0 := by
    rw [← circlePolyInner_conj_symm, horth1, map_zero]
  have hpyth : circlePolyInner μ (opucPhi μ n) (opucPhi μ n) =
      circlePolyInner μ (opucPhi μ (n + 1)) (opucPhi μ (n + 1)) +
        (α * starRingEnd ℂ α) * circlePolyInner μ (opucPhi μ n) (opucPhi μ n) := by
    calc
      circlePolyInner μ (opucPhi μ n) (opucPhi μ n)
          = circlePolyInner μ (X * opucPhi μ n) (X * opucPhi μ n) :=
            (circlePolyInner_X_mul μ _ _).symm
      _ = circlePolyInner μ (opucPhi μ (n + 1) - C α * opucPhiStar μ n)
            (opucPhi μ (n + 1) - C α * opucPhiStar μ n) := by rw [hX_eq]
      _ = circlePolyInner μ (opucPhi μ (n + 1)) (opucPhi μ (n + 1)) +
            (α * starRingEnd ℂ α) * circlePolyInner μ (opucPhiStar μ n) (opucPhiStar μ n) := by
          simp [horth1, horth2]; ring
      _ = circlePolyInner μ (opucPhi μ (n + 1)) (opucPhi μ (n + 1)) +
            (α * starRingEnd ℂ α) * circlePolyInner μ (opucPhi μ n) (opucPhi μ n) := by
          rw [circlePolyInner_opucPhiStar_self]
  have hre := congrArg Complex.re hpyth
  rw [← coe_opucNormSq μ n, ← coe_opucNormSq μ (n + 1), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
    Complex.ofReal_re] at hre
  linarith

/-- Verblunsky norm recursion written via `opucRho`:
`opucNormSq μ (n + 1) = opucRho μ (n + 1) * opucNormSq μ n`. -/
theorem opucNormSq_succ_eq_opucRho_mul {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNormSq μ (n + 1) = opucRho μ (n + 1) * opucNormSq μ n :=
  opucNormSq_succ hsupp n

/-- Strict contraction of the Verblunsky parameters: for every finite measure `μ` on `Circle`
with infinite support and every `n`, `‖verblunskyAlpha μ (n + 1)‖ < 1`. -/
theorem norm_verblunskyAlpha_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ‖verblunskyAlpha μ (n + 1)‖ < 1 := by
  have hpos1 : 0 < opucNormSq μ (n + 1) := opucNormSq_pos hsupp (n + 1)
  rw [opucNormSq_succ hsupp n] at hpos1
  have hfactor : 0 < 1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 :=
    (mul_pos_iff_of_pos_right (opucNormSq_pos hsupp n)).mp hpos1
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith : ‖verblunskyAlpha μ (n + 1)‖ ^ 2 < 1 ^ 2)

/-- Positivity of the squared Verblunsky factor `opucRho μ (n + 1) > 0` under infinite support. -/
theorem opucRho_succ_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < opucRho μ (n + 1) := by
  have hlt := norm_verblunskyAlpha_lt_one hsupp n
  have hsq : ‖verblunskyAlpha μ (n + 1)‖ ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  rw [opucRho_def]
  linarith

/-! ### Section 6: Zeros inside the Open Unit Disk -/

/-- Every complex root `w` of `opucPhi μ n` lies strictly inside the open unit disk `‖w‖ < 1`. -/
theorem opucPhi_eval_root_norm_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {w : ℂ} (hroot : (opucPhi μ n).eval w = 0) :
    ‖w‖ < 1 := by
  cases n with
  | zero =>
    rw [opucPhi_zero, eval_one] at hroot
    exact absurd hroot one_ne_zero
  | succ m =>
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    have hq_ne : q ≠ 0 := fun hq0 ↦ opucPhi_ne_zero μ (m + 1) (by simpa [hq0] using hq)
    have hq_deg : q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      have hdeg := degree_opucPhi μ (m + 1)
      rw [hq, degree_mul, degree_X_sub_C, degree_eq_natDegree hq_ne] at hdeg
      norm_cast at hdeg
      have hnd : q.natDegree = m := by omega
      rw [degree_eq_natDegree hq_ne, hnd]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    have hXq : X * q = opucPhi μ (m + 1) + C w * q := by
      have h1 : (X - C w) * q = X * q - C w * q := sub_mul X (C w) q
      rw [← hq] at h1
      exact eq_add_of_sub_eq h1.symm
    have horth1 : circlePolyInner μ (opucPhi μ (m + 1)) q = 0 :=
      opucPhi_orthog_of_degree_lt hsupp (m + 1) hq_deg
    have horth2 : circlePolyInner μ q (opucPhi μ (m + 1)) = 0 := by
      rw [← circlePolyInner_conj_symm, horth1, map_zero]
    have hpyth : circlePolyInner μ q q =
        circlePolyInner μ (opucPhi μ (m + 1)) (opucPhi μ (m + 1)) +
          (w * starRingEnd ℂ w) * circlePolyInner μ q q := calc
      circlePolyInner μ q q
          = circlePolyInner μ (X * q) (X * q) := (circlePolyInner_X_mul μ q q).symm
      _ = circlePolyInner μ (opucPhi μ (m + 1) + C w * q)
            (opucPhi μ (m + 1) + C w * q) := by rw [hXq]
      _ = circlePolyInner μ (opucPhi μ (m + 1)) (opucPhi μ (m + 1)) +
            (w * starRingEnd ℂ w) * circlePolyInner μ q q := by
          simp [horth1, horth2]; ring
    have hre := congrArg Complex.re hpyth
    have hqq_pos : 0 < (circlePolyInner μ q q).re := circlePolyInner_self_pos hsupp hq_ne
    have hphi_pos : 0 < opucNormSq μ (m + 1) := opucNormSq_pos hsupp (m + 1)
    have hprod_re : ((w * starRingEnd ℂ w) * circlePolyInner μ q q).re =
        ‖w‖ ^ 2 * (circlePolyInner μ q q).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    rw [Complex.add_re, hprod_re, ← opucNormSq_def] at hre
    have hlt : ‖w‖ ^ 2 * (circlePolyInner μ q q).re < (circlePolyInner μ q q).re := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one
      (by simpa using (mul_lt_iff_lt_one_left hqq_pos).mp hlt)

/-- `opucPhi μ n` does not vanish on `{w : ℂ | 1 ≤ ‖w‖}`. -/
theorem opucPhi_eval_ne_zero_of_one_le_norm {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    (opucPhi μ n).eval w ≠ 0 :=
  fun hroot ↦ (opucPhi_eval_root_norm_lt_one hsupp n hroot).not_ge hw

/-- The reversed polynomial `opucPhiStar μ n` does not vanish on the closed unit disk `‖w‖ ≤ 1`. -/
theorem opucPhiStar_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (opucPhiStar μ n).eval w ≠ 0 := by
  by_cases hw0 : w = 0
  · rw [hw0, eval_zero_opucPhiStar]; exact one_ne_zero
  · rw [opucPhiStar_def, eval_circleStar_eq_pow_mul_conj_eval n (degree_opucPhi μ n).le hw0]
    have hnorm_inv : 1 ≤ ‖(starRingEnd ℂ w)⁻¹‖ := by
      rw [norm_inv, Complex.norm_conj]
      exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
    have hphi := opucPhi_eval_ne_zero_of_one_le_norm hsupp n hnorm_inv
    exact mul_ne_zero (pow_ne_zero n hw0)
      ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hphi)

/-- Every complex root `w` of `opucPhiStar μ n` lies strictly outside the closed unit disk. -/
theorem opucPhiStar_eval_root_one_lt_norm {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {w : ℂ} (hroot : (opucPhiStar μ n).eval w = 0) :
    1 < ‖w‖ :=
  lt_of_not_ge fun hw ↦ opucPhiStar_eval_ne_zero_of_norm_le_one hsupp n hw hroot

end Polynomial

namespace MeasureTheory

/-! ### Section 7: Support of Circle-Density Measures and Non-Vacuity / Sharpness Witnesses -/

private lemma isFiniteMeasure_circleDensityMeasure_of_continuous {φ : ℂ → ℝ} (hφc : Continuous φ) :
    IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure
    ((hφc.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi))

/-- Any point `z₀ : Circle` where a continuous nonnegative weight `φ` is strictly positive lies in
the topological support of `TauCeti.circleDensityMeasure φ`. -/
theorem mem_support_circleDensityMeasure_of_pos {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_nonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z)
    {z₀ : Circle} (hz₀ : 0 < φ (z₀ : ℂ)) :
    z₀ ∈ (TauCeti.circleDensityMeasure φ).support := by
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
    isFiniteMeasure_circleDensityMeasure_of_continuous hφc
  rw [Measure.support_eq_forall_isOpen]
  intro U hz₀U hUopen
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀U
  let g : ℂ → ℝ := fun ζ ↦ max 0 (1 - dist ζ (z₀ : ℂ) / r)
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hg_le_ind : ∀ z : Circle, g (z : ℂ) ≤ U.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU]
      refine max_le zero_le_one ?_
      have hdiv : 0 ≤ dist (z : ℂ) (z₀ : ℂ) / r :=
        div_nonneg (dist_nonneg (x := (z : ℂ)) (y := (z₀ : ℂ))) hr_pos.le
      linarith
    · rw [Set.indicator_of_notMem hzU]
      have hdist : r ≤ dist (z : ℂ) (z₀ : ℂ) := by
        rw [← not_lt]
        intro hlt
        exact hzU (hr_ball hlt)
      exact max_le le_rfl (sub_nonpos.mpr ((one_le_div hr_pos).mpr hdist))
  have havg_eq : ∫ z : Circle, g (z : ℂ) ∂TauCeti.circleDensityMeasure φ =
      Real.circleAverage (fun ζ ↦ φ ζ * g ζ) 0 1 := by
    simpa [smul_eq_mul] using TauCeti.integral_circleDensityMeasure (E := ℝ)
      (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable hφ_nonneg g
  let θ₀ : ℝ := if 0 ≤ Complex.arg (z₀ : ℂ) then Complex.arg (z₀ : ℂ) else
    Complex.arg (z₀ : ℂ) + 2 * Real.pi
  have hθ₀_mem : θ₀ ∈ Set.Icc 0 (2 * Real.pi) := by
    have hlt := Complex.neg_pi_lt_arg (z₀ : ℂ)
    have hle := Complex.arg_le_pi (z₀ : ℂ)
    dsimp [θ₀]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  have hθ₀_map : circleMap 0 1 θ₀ = (z₀ : ℂ) := by
    have hcirc : ∀ θ : ℝ, circleMap 0 1 θ = (Circle.exp θ : ℂ) := fun θ ↦ by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Circle.coe_exp]
    rw [hcirc]
    dsimp [θ₀]
    split_ifs
    · exact congrArg ((↑) : Circle → ℂ) (Circle.exp_arg z₀)
    · exact congrArg ((↑) : Circle → ℂ) ((Circle.exp_add_two_pi _).trans (Circle.exp_arg z₀))
  have hprod_cont : Continuous (fun θ ↦ φ (circleMap 0 1 θ) * g (circleMap 0 1 θ)) :=
    (hφc.comp (continuous_circleMap 0 1)).mul (hg_cont.comp (continuous_circleMap 0 1))
  have hprod_pos : 0 < ∫ θ in 0..2 * Real.pi, φ (circleMap 0 1 θ) * g (circleMap 0 1 θ) :=
    intervalIntegral.integral_pos Real.two_pi_pos hprod_cont.continuousOn
      (fun θ _ ↦ mul_nonneg (hφ_nonneg _ (circleMap_mem_sphere 0 zero_le_one θ)) (le_max_left 0 _))
      ⟨θ₀, hθ₀_mem, by simpa [g, hθ₀_map] using hz₀⟩
  have hint_pos : 0 < ∫ z : Circle, g (z : ℂ) ∂TauCeti.circleDensityMeasure φ := by
    rw [havg_eq, Real.circleAverage_def, smul_eq_mul]
    exact mul_pos (inv_pos.mpr Real.two_pi_pos) hprod_pos
  have hg_int : Integrable (fun z : Circle ↦ g (z : ℂ)) (TauCeti.circleDensityMeasure φ) :=
    integrable_of_continuous_circle _ (hg_cont.comp continuous_circle_coe)
  have hind_int : Integrable (U.indicator fun _ ↦ (1 : ℝ)) (TauCeti.circleDensityMeasure φ) :=
    (integrable_const (1 : ℝ)).indicator hUopen.measurableSet
  have hreal_pos : 0 < (TauCeti.circleDensityMeasure φ).real U := by
    have hmono := integral_mono hg_int hind_int hg_le_ind
    have hind_eq : ∫ z : Circle, U.indicator (fun _ ↦ (1 : ℝ)) z ∂TauCeti.circleDensityMeasure φ =
        (TauCeti.circleDensityMeasure φ).real U := by
      simp [integral_indicator hUopen.measurableSet, integral_const]
    linarith
  rw [Measure.real] at hreal_pos
  exact (ENNReal.toReal_pos_iff.mp hreal_pos).1

/-- A continuous strictly positive density on the unit sphere produces full support `Set.univ`
on `Circle`. -/
theorem support_circleDensityMeasure_eq_univ {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z) :
    (TauCeti.circleDensityMeasure φ).support = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  exact mem_support_circleDensityMeasure_of_pos hφc (fun w hw ↦ (hφ_pos w hw).le)
    (hφ_pos (z : ℂ) (mem_sphere_zero_iff_norm.mpr z.norm_coe))

/-- A continuous strictly positive density on the unit sphere has infinite support on `Circle`. -/
theorem infinite_support_circleDensityMeasure {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z) :
    (TauCeti.circleDensityMeasure φ).support.Infinite := by
  rw [support_circleDensityMeasure_eq_univ hφc hφ_pos]
  exact ((Set.Ioc_infinite Real.two_pi_pos).image
    (Circle.exp_injOn_Ioc (by norm_num : 2 * Real.pi - 0 ≤ 2 * Real.pi))).mono (Set.subset_univ _)

private lemma circlePolyInner_circleDensityMeasure_eq {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_nonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z) (f g : ℂ[X]) :
    circlePolyInner (TauCeti.circleDensityMeasure φ) f g =
      Real.circleAverage (fun ζ ↦ ((φ ζ : ℂ) * f.eval ζ * starRingEnd ℂ (g.eval ζ))) 0 1 := by
  rw [circlePolyInner_def]
  have havg := TauCeti.integral_circleDensityMeasure (E := ℂ)
    (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable hφ_nonneg
    (fun ζ ↦ f.eval ζ * starRingEnd ℂ (g.eval ζ))
  simpa [Complex.real_smul, mul_assoc] using havg

/-- Positive witness (Haar / normalized arc-length measure `φ = 1`): monomials form an
orthonormal basis `⟨X^m, X^n⟩ = δ_{m, n}`. -/
theorem circlePolyInner_circleDensityMeasure_one_X_pow (m n : ℕ) :
    circlePolyInner (TauCeti.circleDensityMeasure (fun _ ↦ 1)) (X ^ m) (X ^ n) =
      if m = n then 1 else 0 := by
  rw [circlePolyInner_circleDensityMeasure_eq continuous_const (fun _ _ ↦ zero_le_one)]
  have heq : Set.EqOn
      (fun ζ : ℂ ↦ ((1 : ℝ) : ℂ) * (X ^ m).eval ζ * starRingEnd ℂ ((X ^ n).eval ζ))
      (fun ζ : ℂ ↦ (ζ - 0) ^ ((m : ℤ) - (n : ℤ))) (Metric.sphere (0 : ℂ) |1|) := by
    intro ζ hζ
    dsimp only
    rw [abs_one, mem_sphere_zero_iff_norm] at hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp
    rw [Complex.ofReal_one, one_mul, eval_pow, eval_X, eval_pow, eval_X, map_pow, hconj,
      sub_zero, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hζ_ne, sub_eq_add_neg]
  rw [Real.circleAverage_congr_sphere heq, TauCeti.circleAverage_sub_zpow]
  simp [sub_eq_zero]

/-- Negative / sharpness witness (`μ = Measure.dirac 1`): `dirac 1` does not have infinite
support, vanishes on `X - 1`, and fails positive definiteness of `circleGramMatrix _ 2`. -/
theorem not_posDef_circleGramMatrix_dirac_one :
    let μ := Measure.dirac (1 : Circle)
    ¬ μ.support.Infinite ∧ ¬ (0 < (circlePolyInner μ (X - 1) (X - 1)).re) ∧
      ¬ (circleGramMatrix μ 2).PosDef := by
  let μ := Measure.dirac (1 : Circle)
  have hfin : ¬ μ.support.Infinite := fun hinf ↦
    (Set.finite_singleton (1 : Circle)).not_infinite
      (hinf.mono (Measure.support_subset_of_isClosed isClosed_singleton (by simp [μ])))
  have hinner0 : circlePolyInner μ (X - 1) (X - 1) = 0 := by simp [μ, circlePolyInner_def]
  have hnot_pos : ¬ (0 < (circlePolyInner μ (X - 1) (X - 1)).re) := by
    rw [hinner0, Complex.zero_re]; exact lt_irrefl 0
  have hnot_pd : ¬ (circleGramMatrix μ 2).PosDef := fun hpd ↦ by
    let x : Fin 2 → ℂ := ![-1, 1]
    have hx : x ≠ 0 := fun hx0 ↦ by have h1 := congrFun hx0 1; simp [x] at h1
    have hpos := hpd.dotProduct_mulVec_pos hx
    rw [star_dotProduct_circleGramMatrix_mulVec] at hpos
    have hsum : (∑ j : Fin 2, C (x j) * X ^ j.val) = X - 1 := by
      rw [Fin.sum_univ_two]; simp [x]; ring
    rw [hsum, hinner0] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hfin, hnot_pos, hnot_pd⟩

end MeasureTheory

namespace Polynomial

private lemma circleIntegrable_zpow (c : ℂ) (k : ℤ) :
    CircleIntegrable (fun ζ : ℂ ↦ c * (ζ - 0) ^ k) 0 1 := by
  have hcont : Continuous (fun θ : ℝ ↦ c * (circleMap 0 1 θ - 0) ^ k) :=
    continuous_const.mul ((continuous_circleMap 0 1).sub continuous_const |>.zpow₀ k
      fun θ ↦ by simp)
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

private lemma circleAverage_three_zpow (a b c : ℂ) (i j k : ℤ) :
    Real.circleAverage (fun ζ : ℂ ↦ a * (ζ - 0) ^ i + b * (ζ - 0) ^ j + c * (ζ - 0) ^ k) 0 1 =
      (if i = 0 then a else 0) + (if j = 0 then b else 0) + (if k = 0 then c else 0) := by
  have ha := circleIntegrable_zpow a i
  have hb := circleIntegrable_zpow b j
  have hc := circleIntegrable_zpow c k
  rw [Real.circleAverage_fun_add
      (f₁ := fun ζ ↦ a * (ζ - 0) ^ i + b * (ζ - 0) ^ j)
      (f₂ := fun ζ ↦ c * (ζ - 0) ^ k) (ha.add hb) hc,
    Real.circleAverage_fun_add
      (f₁ := fun ζ ↦ a * (ζ - 0) ^ i)
      (f₂ := fun ζ ↦ b * (ζ - 0) ^ j) ha hb]
  simp only [show ∀ (d : ℂ) (m : ℤ), (fun ζ : ℂ ↦ d * (ζ - 0) ^ m) = d • fun ζ ↦ (ζ - 0) ^ m
    from fun _ _ ↦ rfl, Real.circleAverage_smul, TauCeti.circleAverage_sub_zpow, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- Positive witness (Haar measure `φ = 1`): `opucPhi` reduces to monomials `X ^ n`,
`opucPhiStar` is `1`, `verblunskyAlpha (n + 1) = 0`, and `opucNormSq = 1`. -/
theorem opucPhi_circleDensityMeasure_one (n : ℕ) :
    let μ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
    opucPhi μ n = X ^ n ∧ opucPhiStar μ n = 1 ∧
      verblunskyAlpha μ (n + 1) = 0 ∧ opucNormSq μ n = 1 := by
  let μ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
  have : IsFiniteMeasure μ :=
    TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const 1 0 1)
  have hsupp : μ.support.Infinite :=
    infinite_support_circleDensityMeasure continuous_const (fun _ _ ↦ zero_lt_one)
  have hphi : opucPhi μ n = X ^ n := by
    refine (opucPhi_unique hsupp (monic_X_pow n) (degree_X_pow n) fun k hk ↦ ?_).symm
    rw [circlePolyInner_circleDensityMeasure_one_X_pow, ite_eq_right hk.ne']
  have hstar : opucPhiStar μ n = 1 := by
    rw [opucPhiStar_def, hphi]
    ext k
    rw [coeff_circleStar]
    split_ifs with hk
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hlt : n - k < n := Nat.sub_lt_self (Nat.pos_of_ne_zero hk0) hk
        rw [coeff_X_pow, ite_eq_right hlt.ne, map_zero, coeff_one, ite_eq_right hk0]
    · rw [coeff_one, ite_eq_right (by omega)]
  have halpha : verblunskyAlpha μ (n + 1) = 0 := by
    have hphi1 : opucPhi μ (n + 1) = X ^ (n + 1) := by
      refine (opucPhi_unique hsupp (monic_X_pow (n + 1)) (degree_X_pow (n + 1)) fun k hk ↦ ?_).symm
      rw [circlePolyInner_circleDensityMeasure_one_X_pow, ite_eq_right hk.ne']
    rw [verblunskyAlpha_def, hphi1, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n)]
  have hnorm : opucNormSq μ n = 1 := by
    rw [opucNormSq_def, hphi, circlePolyInner_circleDensityMeasure_one_X_pow, ite_eq_left rfl,
      Complex.one_re]
  exact ⟨hphi, hstar, halpha, hnorm⟩

/-- Positive witness with nontrivial Verblunsky coefficient (`φ(z) = 2 + z.re`):
`μ` has infinite support, `opucPhi μ 1 = X - C (1 / 4)`, `verblunskyAlpha μ 1 = -1 / 4 ≠ 0`,
`‖verblunskyAlpha μ 1‖ < 1`, and `opucNormSq μ 1 = 15 / 8`. -/
theorem opucPhi_circleDensityMeasure_two_add_re_one :
    let μ := TauCeti.circleDensityMeasure (fun z : ℂ ↦ 2 + z.re)
    μ.support.Infinite ∧ opucPhi μ 1 = X - C (1 / 4) ∧
      verblunskyAlpha μ 1 = -(1 / 4) ∧ verblunskyAlpha μ 1 ≠ 0 ∧
      ‖verblunskyAlpha μ 1‖ < 1 ∧ opucNormSq μ 1 = 15 / 8 := by
  let φ : ℂ → ℝ := fun z ↦ 2 + z.re
  let μ := TauCeti.circleDensityMeasure φ
  have hφc : Continuous φ := continuous_const.add Complex.continuous_re
  have hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    have hre : -1 ≤ z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    dsimp [φ]; linarith
  have : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_circleDensityMeasure
    ((hφc.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi))
  have hsupp : μ.support.Infinite := infinite_support_circleDensityMeasure hφc hφ_pos
  have hφ_nonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z := fun z hz ↦ (hφ_pos z hz).le
  have h00 : circlePolyInner μ 1 1 = 2 := by
    have havg : ∫ z : Circle, (1 : ℂ) ∂μ = Real.circleAverage (fun ζ ↦ ((φ ζ : ℂ) * 1)) 0 1 := by
      simpa [Complex.real_smul] using TauCeti.integral_circleDensityMeasure (E := ℂ)
        (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable hφ_nonneg (fun _ ↦ (1 : ℂ))
    have hsimp : circlePolyInner μ 1 1 = ∫ z : Circle, (1 : ℂ) ∂μ := by
      simp [circlePolyInner_def]
    rw [hsimp, havg]
    have heq : Set.EqOn (fun ζ : ℂ ↦ ((φ ζ : ℂ) * 1))
        (fun ζ : ℂ ↦ (2 : ℂ) * (ζ - 0) ^ (0 : ℤ) + (1 / 2 : ℂ) * (ζ - 0) ^ (1 : ℤ) +
          (1 / 2 : ℂ) * (ζ - 0) ^ (-1 : ℤ)) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp
      have hre_eq : (ζ.re : ℂ) = (ζ + ζ⁻¹) / 2 := by
        rw [← hconj, Complex.add_conj]; push_cast; ring
      simp [φ, hre_eq]; ring
    rw [Real.circleAverage_congr_sphere heq, circleAverage_three_zpow]; norm_num
  have h10 : circlePolyInner μ X 1 = 1 / 2 := by
    have havg : ∫ z : Circle, (z : ℂ) ∂μ =
        Real.circleAverage (fun ζ ↦ ((φ ζ : ℂ) * ζ)) 0 1 := by
      simpa [Complex.real_smul] using TauCeti.integral_circleDensityMeasure (E := ℂ)
        (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable hφ_nonneg (fun ζ : ℂ ↦ ζ)
    have hsimp : circlePolyInner μ X 1 = ∫ z : Circle, (z : ℂ) ∂μ := by
      simp [circlePolyInner_def]
    rw [hsimp, havg]
    have heq : Set.EqOn (fun ζ : ℂ ↦ ((φ ζ : ℂ) * ζ))
        (fun ζ : ℂ ↦ (2 : ℂ) * (ζ - 0) ^ (1 : ℤ) + (1 / 2 : ℂ) * (ζ - 0) ^ (2 : ℤ) +
          (1 / 2 : ℂ) * (ζ - 0) ^ (0 : ℤ)) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
      have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp
      have hre_eq : (ζ.re : ℂ) = (ζ + ζ⁻¹) / 2 := by
        rw [← hconj, Complex.add_conj]; push_cast; ring
      simp only [φ, Complex.ofReal_add, Complex.ofReal_ofNat, hre_eq, sub_zero, zpow_one, zpow_zero]
      rw [show (ζ : ℂ) ^ (2 : ℤ) = ζ * ζ by norm_num [sq]]
      field_simp [hζ_ne]
      ring
    rw [Real.circleAverage_congr_sphere heq, circleAverage_three_zpow]; norm_num
  have hphi1 : opucPhi μ 1 = X - C (1 / 4) := by
    refine (opucPhi_unique hsupp (monic_X_sub_C (1 / 4))
      (by simp [degree_X_sub_C]) fun k hk ↦ ?_).symm
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [pow_zero, circlePolyInner_sub_left, ← mul_one (C (1 / 4 : ℂ)),
      circlePolyInner_C_mul_left, h10, h00]
    norm_num
  have halpha1 : verblunskyAlpha μ 1 = -(1 / 4) := by rw [verblunskyAlpha_def, hphi1]; simp
  have hnorm0 : opucNormSq μ 0 = 2 := by
    rw [opucNormSq_def, opucPhi_zero, h00, Complex.re_ofNat]
  have hnorm1 : opucNormSq μ 1 = 15 / 8 := by
    rw [opucNormSq_succ hsupp 0, hnorm0, halpha1, norm_neg]; norm_num
  exact ⟨hsupp, hphi1, halpha1, by rw [halpha1]; norm_num,
    norm_verblunskyAlpha_lt_one hsupp 0, hnorm1⟩

/-- Sharpness witness for `norm_verblunskyAlpha_lt_one`, `opucPhi_eval_root_norm_lt_one`, and
`opucPhiStar_eval_ne_zero_of_norm_le_one` at the Dirac mass `Measure.dirac 1`:
`opucPhi μ 1 = X - 1` has root `1` of norm `1`, `‖verblunskyAlpha μ 1‖ = 1`, and
`opucPhiStar μ 1` vanishes at `1`. -/
theorem opucPhi_dirac_one_one :
    let μ := Measure.dirac (1 : Circle)
    opucPhi μ 1 = X - 1 ∧ ‖verblunskyAlpha μ 1‖ = 1 ∧
      (opucPhi μ 1).eval 1 = 0 ∧ (opucPhiStar μ 1).eval 1 = 0 := by
  let μ := Measure.dirac (1 : Circle)
  have hG1 : circleGramMatrix μ 1 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [μ, circleGramMatrix_apply, circlePolyInner_def]
  have hb1 : (fun j : Fin 1 ↦ circlePolyInner μ (X ^ 1) (X ^ j.val)) = fun _ ↦ 1 := by
    ext j; fin_cases j; simp [μ, circlePolyInner_def]
  have hphi : opucPhi μ 1 = X - 1 := by
    rw [opucPhi_def, hG1, inv_one, hb1, Matrix.one_mulVec, Fin.sum_univ_one]; simp
  have halpha : ‖verblunskyAlpha μ 1‖ = 1 := by rw [verblunskyAlpha_def, hphi]; simp
  have hroot : (opucPhi μ 1).eval 1 = 0 := by rw [hphi]; simp
  have hstar_root : (opucPhiStar μ 1).eval 1 = 0 := by
    rw [opucPhiStar_def, hphi, circleStar_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_one]
  exact ⟨hphi, halpha, hroot, hstar_root⟩

end Polynomial
