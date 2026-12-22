module

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Probability.RandomMatrixUniversality.GaussianDivisible
public import PaperLib.Probability.RandomMatrixUniversality.SmoothGapObservable
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Unitary Invariance and Trace-Shift Anti-Concentration for GUE

This module establishes the spectral symmetry and trace-shift anti-concentration estimates needed
for the coupled Dyson Brownian motion analysis of bulk eigenvalue gaps:

1. **General orthogonal invariance of product standard Gaussians**
   (`measurePreserving_pi_gaussianReal_of_sum_sq_eq`), together with unnormalized GUE coordinates
   `gueMat` / `gueCoords`, Frobenius norm isometry (`frobenius_norm_sq_gueMat`), and exact unitary
   invariance of `gaussianEnsemble 2 N` (`map_conj_gaussianEnsemble_two`,
   `map_eigAsc_matrixOUMix_eq_diag`), plus Weyl inequality and monotonicity for `eigAsc`.
2. **Trace-shift anti-concentration** (`prob_exists_eigAsc_gue_close_le`): via a Householder
   reflection swapping the `(0, 0)` coordinate with the normalized trace direction, the probability
   that any eigenvalue of `GUE(N)` lies within `δ` of any entry of a deterministic vector
   `y : Fin N → ℝ` is at most `N ^ 3 * δ`.
-/

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

public section

noncomputable section

namespace ProbabilityTheory

/-! ### Section 1: Orthogonal invariance of product Gaussians and unitary invariance of GUE -/

section OrthogonalAndUnitaryInvariance

/-- **Orthogonal invariance of finite i.i.d. standard Gaussians**: every `ℝ`-linear map
`Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)` preserving the Euclidean squared norm `∑ p, g p ^ 2` preserves the
product measure `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`. -/
theorem measurePreserving_pi_gaussianReal_of_sum_sq_eq {ι : Type*} [Fintype ι]
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hQ : ∀ g : ι → ℝ, ∑ p : ι, (Q g p) ^ 2 = ∑ p : ι, g p ^ 2) :
    MeasurePreserving Q (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let Qli : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    { toLinearMap := e.symm.toLinearMap.comp (Q.comp e.toLinearMap)
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        simpa [e, Real.norm_eq_abs, sq_abs] using hQ x.ofLp }
  let Qe : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := Qli.toLinearIsometryEquiv rfl
  have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable
  refine ⟨Q.continuous_of_finiteDimensional.measurable, ?_⟩
  have hcomp : Q = WithLp.ofLp ∘ Qe ∘ WithLp.toLp 2 := rfl
  rw [hcomp, ← Measure.map_map hofLp_meas (Qe.continuous.measurable.comp htoLp_meas),
    ← Measure.map_map Qe.continuous.measurable htoLp_meas,
    map_pi_eq_stdGaussian, stdGaussian_map Qe, ← map_pi_eq_stdGaussian,
    Measure.map_map hofLp_meas htoLp_meas]
  exact Measure.map_id

/-- Unnormalized `N × N` GUE Hermitian matrix built from `N²` real coordinates `g`, satisfying
`gaussianEnsemble 2 N g = ((Real.sqrt N)⁻¹ : ℂ) • gueMat g`. -/
@[expose] def gueMat {N : ℕ} (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (g (i, i) : ℂ)
    else if i < j then
      ((g (i, j) / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((g (j, i) / Real.sqrt 2 : ℝ) : ℂ)
    else
      ((g (j, i) / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((g (i, j) / Real.sqrt 2 : ℝ) : ℂ)

/-- Real `N²`-coordinate extraction inverse to `gueMat` on Hermitian matrices. -/
@[expose] def gueCoords {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Fin N × Fin N → ℝ :=
  fun p ↦
    if p.1 = p.2 then (A p.1 p.1).re
    else if p.1 < p.2 then Real.sqrt 2 * (A p.1 p.2).re
    else Real.sqrt 2 * (A p.2 p.1).im

/-- Entrywise evaluation of `gueMat`. -/
theorem gueMat_apply {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    gueMat g i j =
      if i = j then (g (i, i) : ℂ)
      else if i < j then
        ((g (i, j) / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((g (j, i) / Real.sqrt 2 : ℝ) : ℂ)
      else
        ((g (j, i) / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((g (i, j) / Real.sqrt 2 : ℝ) : ℂ) := rfl

/-- Coordinatewise evaluation of `gueCoords`. -/
theorem gueCoords_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    gueCoords A p =
      if p.1 = p.2 then (A p.1 p.1).re
      else if p.1 < p.2 then Real.sqrt 2 * (A p.1 p.2).re
      else Real.sqrt 2 * (A p.2 p.1).im := rfl

/-- `gueMat g` is always Hermitian. -/
theorem isHermitian_gueMat {N : ℕ} (g : Fin N × Fin N → ℝ) : (gueMat g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gueMat, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hne' : j ≠ i := hij.ne'
    have hnlt : ¬ j < i := hij.not_gt
    simp only [hne, hne', hij, hnlt, ↓reduceIte, map_sub, map_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_neg_eq_add]
  · simp
  · have hne : i ≠ j := hji.ne'
    have hne' : j ≠ i := hji.ne
    have hnlt : ¬ i < j := hji.not_gt
    simp only [hne, hne', hji, hnlt, ↓reduceIte, map_add, map_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]

/-- `gueCoords` is left inverse to `gueMat`. -/
@[simp] theorem gueCoords_gueMat {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gueCoords (gueMat g) = g := by
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext ⟨i, j⟩
  simp only [gueCoords, gueMat, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    field_simp [hsq2]
  · simp
  · simp only [hji.ne', hji.not_gt, hji, hji.ne, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      zero_add]
    field_simp [hsq2]

/-- `gueMat` is left inverse to `gueCoords` on Hermitian matrices. -/
theorem gueMat_gueCoords {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    gueMat (gueCoords A) = A := by
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  simp only [gueMat, gueCoords, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hne' : j ≠ i := hij.ne'
    have hnlt : ¬ j < i := hij.not_gt
    simp only [hne, hne', hij, hnlt, ↓reduceIte, mul_div_cancel_left₀ _ hsq2]
    rw [mul_comm Complex.I]; exact Complex.re_add_im (A i j)
  · simp only [↓reduceIte]
    have hdiag : star (A i i) = A i i := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) i
    have him : (A i i).im = 0 := by
      have := congr_arg Complex.im hdiag
      simp only [Complex.star_def, Complex.conj_im] at this; linarith
    exact Complex.ext rfl (by simp [him])
  · have hne : i ≠ j := hji.ne'
    have hne' : j ≠ i := hji.ne
    have hnlt : ¬ i < j := hji.not_gt
    simp only [hne, hne', hji, hnlt, ↓reduceIte, mul_div_cancel_left₀ _ hsq2]
    have hsym : A i j = star (A j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA i) j).symm
    rw [hsym]
    exact Complex.ext (by simp) (by simp)

/-- `gaussianEnsemble 2 N` is `((Real.sqrt N)⁻¹ : ℂ) • gueMat`. -/
theorem gaussianEnsemble_two_eq_smul_gueMat {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 2 N g = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • gueMat g := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, gueMat, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte,
      gaussianEnsemble_apply_of_lt_of_ne_one (β := 2) g (by decide) hij]
    push_cast; ring
  · simp only [↓reduceIte, gaussianEnsemble_apply_self_of_ne_one (β := 2) g (by decide) i]
    push_cast; rfl
  · simp only [hji.ne', hji.not_gt, ↓reduceIte,
      gaussianEnsemble_apply_of_gt_of_ne_one (β := 2) g (by decide) hji]
    push_cast; ring

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of `gueMat g` equals the Euclidean squared norm `∑ p, g p ^ 2`. -/
theorem frobenius_norm_sq_gueMat {N : ℕ} (g : Fin N × Fin N → ℝ) :
    ‖gueMat g‖ ^ 2 = ∑ p : Fin N × Fin N, g p ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ a b : ℝ,
      ‖((a / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((b / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 =
        (a ^ 2 + b ^ 2) / 2 := fun a b ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, one_mul, sub_self,
      add_zero, zero_add]
    field_simp [hsq2]; nlinarith [hsq2]
  have hnorm_sub : ∀ a b : ℝ,
      ‖((a / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((b / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 =
        (a ^ 2 + b ^ 2) / 2 := fun a b ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_im, zero_mul, mul_zero, one_mul, sub_self,
      sub_zero, zero_add, zero_sub]
    field_simp [hsq2]; nlinarith [hsq2]
  have hhalf : ∀ i j : Fin N,
      ‖gueMat g i j‖ ^ 2 = (g (i, j) ^ 2 + g (j, i) ^ 2) / 2 := fun i j ↦ by
    simp only [gueMat, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, hij, ↓reduceIte]; exact hnorm (g (i, j)) (g (j, i))
    · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    · simp only [hji.ne', hji.not_gt, ↓reduceIte]
      rw [hnorm_sub (g (j, i)) (g (i, j))]; ring
  rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Fintype.sum_prod_type]
  simp_rw [hhalf, add_div, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, g (j, i) ^ 2 / 2 =
      ∑ i : Fin N, ∑ j : Fin N, g (i, j) ^ 2 / 2 := Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Real-linear map `g ↦ gueCoords (U * gueMat g * Uᴴ)` induced by unitary conjugation. -/
private def gueConjLin {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (Fin N × Fin N → ℝ) →ₗ[ℝ] (Fin N × Fin N → ℝ) where
  toFun g := gueCoords ((U : Matrix (Fin N) (Fin N) ℂ) * gueMat g *
    (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
  map_add' g₁ g₂ := by
    have hadd : gueMat (g₁ + g₂) = gueMat g₁ + gueMat g₂ := by
      ext i j; simp only [gueMat, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
      · simp
      · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring
    have hcoords : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
        gueCoords (A + B) = gueCoords A + gueCoords B := fun A B ↦ by
      ext ⟨i, j⟩; simp only [gueCoords, Pi.add_apply, Matrix.add_apply]
      split_ifs <;> simp [mul_add]
    rw [hadd, Matrix.mul_add, Matrix.add_mul, hcoords]
  map_smul' c g := by
    have hsmul : gueMat (c • g) = (c : ℂ) • gueMat g := by
      ext i j; simp only [gueMat, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
      · simp
      · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring
    have hcoords : ∀ A : Matrix (Fin N) (Fin N) ℂ,
        gueCoords ((c : ℂ) • A) = c • gueCoords A := fun A ↦ by
      ext ⟨i, j⟩; simp only [gueCoords, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      split_ifs <;> simp <;> ring
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, hcoords]; rfl

open scoped Matrix.Norms.Frobenius in
/-- Unitary conjugation of `gueMat` induces a measure-preserving map on
`gaussianMatrixMeasure N`. -/
theorem bulk_mp_gueConj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    MeasurePreserving (fun g : Fin N × Fin N → ℝ ↦
      gueCoords ((U : Matrix (Fin N) (Fin N) ℂ) * gueMat g *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))
      (gaussianMatrixMeasure N) (gaussianMatrixMeasure N) := by
  rw [gaussianMatrixMeasure_def]
  refine measurePreserving_pi_gaussianReal_of_sum_sq_eq (gueConjLin U) fun g ↦ ?_
  have hherm : ((U : Matrix (Fin N) (Fin N) ℂ) * gueMat g *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix (Fin N) (Fin N) ℂ) (isHermitian_gueMat g)
  rw [← frobenius_norm_sq_gueMat, ← frobenius_norm_sq_gueMat, gueConjLin, LinearMap.coe_mk,
    AddHom.coe_mk, gueMat_gueCoords hherm, Matrix.UnitaryGroup.frobenius_norm_conj]

/-- **Unitary invariance of `GUE(N)`**: conjugating `gaussianEnsemble 2 N` by any deterministic
unitary matrix `U` leaves its law unchanged. -/
theorem map_conj_gaussianEnsemble_two {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (gaussianMatrixMeasure N).map (fun g ↦
      (U : Matrix (Fin N) (Fin N) ℂ) * gaussianEnsemble 2 N g *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
    (gaussianMatrixMeasure N).map (gaussianEnsemble 2 N) := by
  have hcomp : (fun g ↦ (U : Matrix (Fin N) (Fin N) ℂ) * gaussianEnsemble 2 N g *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      gaussianEnsemble 2 N ∘ (fun g ↦ gueCoords ((U : Matrix (Fin N) (Fin N) ℂ) * gueMat g *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by
    ext g i j
    have hherm : ((U : Matrix (Fin N) (Fin N) ℂ) * gueMat g *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).IsHermitian :=
      Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix (Fin N) (Fin N) ℂ) (isHermitian_gueMat g)
    simp only [Function.comp_apply, gaussianEnsemble_two_eq_smul_gueMat, gueMat_gueCoords hherm,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hcomp, ← Measure.map_map (measurable_gaussianEnsemble_two N)
    (bulk_mp_gueConj U).measurable, (bulk_mp_gueConj U).map_eq]

/-- Conjugating a Hermitian matrix by a unitary matrix leaves `eigAsc` unchanged. -/
theorem eigAsc_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hUA : ((U : Matrix (Fin N) (Fin N) ℂ) * A * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).IsHermitian :=
      Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix (Fin N) (Fin N) ℂ) hA) :
    eigAsc ((U : Matrix (Fin N) (Fin N) ℂ) * A * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) hUA =
      eigAsc A hA := by
  have heig := hA.eigenvalues₀_mul_mul_star U.property hUA
  ext k
  simp only [eigAsc_def, heig]

/-- `eigAsc` of a monotone real diagonal matrix equals its diagonal vector. -/
theorem eigAsc_diagonal_of_monotone {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x)
    (hD : (Matrix.diagonal fun i : Fin N ↦ (x i : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)) :
    eigAsc (Matrix.diagonal fun i : Fin N ↦ (x i : ℂ)) hD = x := by
  have hchar : (Matrix.diagonal fun i : Fin N ↦ (x i : ℂ)).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (x i : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hroots : ((Matrix.diagonal fun i : Fin N ↦ (x i : ℂ)).charpoly.roots.map RCLike.re).sort
      (· ≥ ·) =
      List.ofFn (fun j : Fin (Fintype.card (Fin N)) ↦ x (j.cast (Fintype.card_fin N)).rev) := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hmap : (Multiset.map (fun i : Fin N ↦ (x i : ℂ)) Finset.univ.val).map RCLike.re =
          (List.ofFn (fun j : Fin (Fintype.card (Fin N)) ↦
            x (j.cast (Fintype.card_fin N)).rev) : Multiset ℝ) := by
        rw [Multiset.map_map]
        have heq : (RCLike.re (K := ℂ) ∘ fun i : Fin N ↦ (x i : ℂ)) = x := funext fun _ ↦ rfl
        rw [heq]
        let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
          (Fin.castOrderIso (Fintype.card_fin N)).toEquiv.trans Fin.revPerm
        have hperm : Multiset.map x Finset.univ.val =
            Multiset.map (x ∘ e) (Finset.univ : Finset (Fin (Fintype.card (Fin N)))).val := by
          rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
          rfl
        rw [hperm, Fin.univ_val_map]; rfl
      rw [hmap, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, List.pairwise_ofFn]
      intro a b hab
      exact hx (Fin.rev_le_rev.mpr (Fin.mk_le_mk.mpr (Nat.le_of_lt hab)))
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have heig0 : hD.eigenvalues₀ =
      fun j : Fin (Fintype.card (Fin N)) ↦ x (j.cast (Fintype.card_fin N)).rev := by
    rw [← List.ofFn_inj, ← hD.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  ext k; simp [eigAsc_def, heig0]

/-- Every Hermitian matrix `A` admits a unitary diagonalization in ascending eigenvalue order:
`A = U * Matrix.diagonal (fun i ↦ (eigAsc A hA i : ℂ)) * Uᴴ`. -/
theorem exists_unitary_eq_conj_diagonal_eigAsc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      A = (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (eigAsc A hA i : ℂ)) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  let e : Fin N ≃ Fin N :=
    Fin.revPerm.trans
      ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))
  have he_eig : ∀ k : Fin N, hA.eigenvalues (e k) = eigAsc A hA k := fun k ↦ by
    simp only [Matrix.IsHermitian.eigenvalues, eigAsc_def, e, Equiv.trans_apply,
      RelIso.coe_fn_toEquiv, Fin.revPerm_apply, Fin.castOrderIso_apply, Equiv.symm_apply_apply]
  let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if i = e j then 1 else 0
  have hP_u : P ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : e a ≠ e b := fun h ↦ hab (e.injective h)
        simp [hab, hne]
    · intro i _ hia; simp [hia]
    · intro h; exact absurd (Finset.mem_univ (e a)) h
  have hP_diag : P * Matrix.diagonal (fun i ↦ (eigAsc A hA i : ℂ)) * Pᴴ =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hrow : ∀ k : Fin N, (P * Matrix.diagonal (fun i ↦ (eigAsc A hA i : ℂ))) a k =
        if a = e k then (eigAsc A hA k : ℂ) else 0 := fun k ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp only [P, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, ite_mul, one_mul,
          zero_mul]
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hrow, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, star_one, mul_one, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, ← he_eig (e.symm a), Equiv.apply_symm_apply]
      · simp [hab, Ne.symm hab]
    · intro k _ hka
      have hne : a ≠ e k := fun h ↦ hka (e.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (e.symm a)) h
  let U : Matrix.unitaryGroup (Fin N) ℂ := hA.eigenvectorUnitary * ⟨P, hP_u⟩
  refine ⟨U, ?_⟩
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec]
  rw [← hP_diag]
  simp only [U, Submonoid.coe_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- **Diagonal reduction for `matrixOUMix`**: the law of `eigAsc (matrixOUMix s A g)` depends on
`A` only through its ascending eigenvalue vector `eigAsc A hA`. -/
theorem map_eigAsc_matrixOUMix_eq_diag {N : ℕ} (s : ℝ) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    (gaussianMatrixMeasure N).map
      (fun g ↦ eigAsc (matrixOUMix s A g) (isHermitian_matrixOUMix s hA g)) =
    (gaussianMatrixMeasure N).map
      (fun g ↦ eigAsc (matrixOUMix s (Matrix.diagonal fun i ↦ (eigAsc A hA i : ℂ)) g)
        (isHermitian_matrixOUMix s
          (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _))
          g)) := by
  obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagonal_eigAsc hA
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ (eigAsc A hA i : ℂ)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)
  let Uc : Matrix (Fin N) (Fin N) ℂ := U
  have hconj : ∀ g : Fin N × Fin N → ℝ,
      eigAsc (matrixOUMix s A g) (isHermitian_matrixOUMix s hA g) =
      eigAsc (matrixOUMix s D (gueCoords (Ucᴴ * gueMat g * Uc)))
        (isHermitian_matrixOUMix s hD _) := fun g ↦ by
    have hherm : (Ucᴴ * gueMat g * Uc).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul Uc (isHermitian_gueMat g)
    have hUu : Uc * Ucᴴ = 1 := by
      simpa [Uc, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
    have hmat : matrixOUMix s A g =
        Uc * matrixOUMix s D (gueCoords (Ucᴴ * gueMat g * Uc)) * Ucᴴ := by
      rw [matrixOUMix_def, matrixOUMix_def, gaussianEnsemble_two_eq_smul_gueMat,
        gaussianEnsemble_two_eq_smul_gueMat, gueMat_gueCoords hherm]
      simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← hU]
      congr 1; congr 1; congr 1
      calc gueMat g = 1 * gueMat g * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Uc * Ucᴴ) * gueMat g * (Uc * Ucᴴ) := by rw [hUu]
        _ = Uc * (Ucᴴ * gueMat g * Uc) * Ucᴴ := by simp only [Matrix.mul_assoc]
    have heig := eigAsc_conj_unitary U
      (isHermitian_matrixOUMix s hD (gueCoords (Ucᴴ * gueMat g * Uc)))
    have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
        B = C → eigAsc B hB = eigAsc C hC := by rintro B _ hB hC rfl; rfl
    exact (hsub _ _ hmat).trans heig
  have hmeas_eig : Measurable (fun g : Fin N × Fin N → ℝ ↦
      eigAsc (matrixOUMix s D g) (isHermitian_matrixOUMix s hD g)) := by
    have hcont : Continuous (fun B : {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian} ↦
        fun k : Fin N ↦ eigAsc B.val B.property k) := by
      rw [continuous_pi_iff]; intro k
      exact (continuous_apply _).comp Matrix.continuous_eigenvalues₀
    have hsub : Measurable (fun g : Fin N × Fin N → ℝ ↦
        (⟨matrixOUMix s D g, isHermitian_matrixOUMix s hD g⟩ :
          {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian})) := by
      refine Measurable.subtype_mk (Matrix.measurable_iff.mpr fun i j ↦ ?_)
      simp only [matrixOUMix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.add
        (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
    exact hcont.measurable.comp hsub
  have hmp : MeasurePreserving
      (fun g : Fin N × Fin N → ℝ ↦ gueCoords (Ucᴴ * gueMat g * Uc))
      (gaussianMatrixMeasure N) (gaussianMatrixMeasure N) := by
    have h := bulk_mp_gueConj (star U)
    simpa [Uc, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using h
  rw [show (fun g ↦ eigAsc (matrixOUMix s A g) (isHermitian_matrixOUMix s hA g)) =
      (fun g ↦ eigAsc (matrixOUMix s D g) (isHermitian_matrixOUMix s hD g)) ∘
        (fun g ↦ gueCoords (Ucᴴ * gueMat g * Uc)) from funext hconj,
    ← Measure.map_map hmeas_eig hmp.measurable, hmp.map_eq]

open scoped Matrix.Norms.L2Operator in
/-- **Weyl's inequality** for ascending eigenvalues `eigAsc`. -/
theorem abs_eigAsc_sub_le_norm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin N) :
    |eigAsc A hA k - eigAsc B hB k| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB (k.rev.cast (Fintype.card_fin N).symm)

/-- **Weyl monotonicity** for `eigAsc`: adding a positive semidefinite Hermitian matrix does not
decrease any ascending eigenvalue. -/
theorem eigAsc_le_eigAsc_add_of_posSemidef {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (k : Fin N) :
    eigAsc A hA k ≤ eigAsc (A + B) (hA.add hB.isHermitian) k := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 k
  · have hNpos : 0 < Fintype.card (Fin N) := by rw [Fintype.card_fin]; exact Nat.pos_of_ne_zero hN
    let j : Fin (Fintype.card (Fin N)) := k.rev.cast (Fintype.card_fin N).symm
    let lastIdx : Fin (Fintype.card (Fin N)) := ⟨Fintype.card (Fin N) - 1, by omega⟩
    have hk : (j : ℕ) + Fintype.card (Fin N) ≤ (j : ℕ) + (lastIdx : ℕ) + 1 := by
      simp [lastIdx]; omega
    have hweyl := hA.le_eigenvalues₀_add hB.isHermitian hk
    have hBnn : 0 ≤ hB.isHermitian.eigenvalues₀ lastIdx := by
      have h1 := hB.eigenvalues_nonneg
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) lastIdx)
      simpa [Matrix.IsHermitian.eigenvalues] using h1
    simp only [eigAsc_def]
    linarith

/-- Diagonal Weyl monotonicity: if `x ≤ y` entrywise and `B` is Hermitian, then
`eigAsc (Matrix.diagonal (fun i ↦ (x i : ℂ)) + B) k` is monotone in `x`. -/
theorem eigAsc_add_diagonal_mono {N : ℕ} {x y : Fin N → ℝ} (hxy : ∀ j, x j ≤ y j)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (k : Fin N)
    (hxB : (Matrix.diagonal (fun i : Fin N ↦ (x i : ℂ)) + B).IsHermitian :=
      (Matrix.isHermitian_diagonal_of_self_adjoint _
        (funext fun _ ↦ Complex.conj_ofReal _)).add hB)
    (hyB : (Matrix.diagonal (fun i : Fin N ↦ (y i : ℂ)) + B).IsHermitian :=
      (Matrix.isHermitian_diagonal_of_self_adjoint _
        (funext fun _ ↦ Complex.conj_ofReal _)).add hB) :
    eigAsc (Matrix.diagonal (fun i : Fin N ↦ (x i : ℂ)) + B) hxB k ≤
      eigAsc (Matrix.diagonal (fun i : Fin N ↦ (y i : ℂ)) + B) hyB k := by
  have hdiff : Matrix.diagonal (fun i : Fin N ↦ (y i : ℂ)) + B =
      (Matrix.diagonal (fun i : Fin N ↦ (x i : ℂ)) + B) +
        Matrix.diagonal (fun j : Fin N ↦ ((y j - x j : ℝ) : ℂ)) := by
    ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> push_cast <;> ring
  have hpsd : (Matrix.diagonal fun j : Fin N ↦ ((y j - x j : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro j; exact_mod_cast sub_nonneg.mpr (hxy j)
  have h := eigAsc_le_eigAsc_add_of_posSemidef hxB hpsd k
  simpa only [← hdiff] using h

end OrthogonalAndUnitaryInvariance

/-! ### Section 2: Trace-shift anti-concentration via Householder reflection -/

section TraceShiftAntiConcentration

/-- Small-ball anti-concentration for a 1D real Gaussian `N(μ, σ²)`:
`P(|X - c| < δ) ≤ δ / σ` (using `2 / √(2 π) ≤ 1`). -/
theorem gaussianReal_abs_sub_lt_le {μ σ c δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real {x : ℝ | |x - c| < δ} ≤ δ / σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h; have h0 : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact pow_ne_zero 2 hσ.ne' h0
  have hset : {x : ℝ | |x - c| < δ} = Set.Ioo (c - δ) (c + δ) := by
    ext x; simp only [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  change (gaussianReal μ v).real {x : ℝ | |x - c| < δ} ≤ δ / σ
  rw [Measure.real, hset, gaussianReal_apply_eq_integral μ hv_ne,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      fun x _ ↦ gaussianPDFReal_nonneg _ _ x)]
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal μ v x ≤ (2 * σ)⁻¹ := fun x ↦ by
    refine (gaussianPDFReal_le μ v x).trans (inv_anti₀ (by positivity) ?_)
    have h1 : (2 * σ) ^ 2 ≤ 2 * Real.pi * (v : ℝ) := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      change (2 * σ) ^ 2 ≤ 2 * Real.pi * σ ^ 2
      nlinarith [sq_nonneg σ]
    calc 2 * σ = Real.sqrt ((2 * σ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := Real.sqrt_le_sqrt h1
  have hvol : volume.real (Set.Ioo (c - δ) (c + δ)) = 2 * δ := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  calc ∫ x in Set.Ioo (c - δ) (c + δ), gaussianPDFReal μ v x
      ≤ ∫ _x in Set.Ioo (c - δ) (c + δ), (2 * σ)⁻¹ := by
        refine setIntegral_mono_on ((integrable_gaussianPDFReal _ _).integrableOn)
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun x _ ↦ hpdf_le x
    _ = (2 * δ) * (2 * σ)⁻¹ := by rw [setIntegral_const, smul_eq_mul, hvol]
    _ = δ / σ := by field_simp [hσ.ne']

/-- Same 1D Gaussian small-ball bound for closed balls `{x | |x - c| ≤ δ}`. -/
theorem gaussianReal_abs_sub_le_le {μ σ c δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real {x : ℝ | |x - c| ≤ δ} ≤ δ / σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h; have h0 : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact pow_ne_zero 2 hσ.ne' h0
  have hset : {x : ℝ | |x - c| ≤ δ} = Set.Icc (c - δ) (c + δ) := by
    ext x; simp only [Set.mem_ofPred_eq, abs_le, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hdiff : (gaussianReal μ v) (Set.Icc (c - δ) (c + δ)) =
      (gaussianReal μ v) (Set.Ioo (c - δ) (c + δ)) := by
    rw [gaussianReal_apply_eq_integral μ hv_ne, gaussianReal_apply_eq_integral μ hv_ne,
      MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hopen : {x : ℝ | |x - c| < δ} = Set.Ioo (c - δ) (c + δ) := by
    ext x; simp only [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Measure.real, hset, hdiff, ← hopen]
  exact gaussianReal_abs_sub_lt_le hσ hδ

/-- Householder reflection on `Fin N × Fin N → ℝ` mapping `Pi.single (0, 0) 1` to the normalized
trace direction `p ↦ if p.1 = p.2 then (Real.sqrt N)⁻¹ else 0`. -/
private def traceHouseholder {N : ℕ} (hN : 1 ≤ N) :
    (Fin N × Fin N → ℝ) →ₗ[ℝ] (Fin N × Fin N → ℝ) :=
  let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let u : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then (Real.sqrt N)⁻¹ else 0
  let v : Fin N × Fin N → ℝ := fun p ↦ (Pi.single p₀ (1 : ℝ) : Fin N × Fin N → ℝ) p - u p
  let nv : ℝ := ∑ p : Fin N × Fin N, v p ^ 2
  if nv = 0 then LinearMap.id
  else
    { toFun := fun g p ↦ g p - (2 * (∑ q, g q * v q) / nv) * v p
      map_add' := fun g₁ g₂ ↦ by
        ext p; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c g ↦ by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring }

private lemma sum_sq_traceHouseholder {N : ℕ} (hN : 1 ≤ N) (g : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, (traceHouseholder hN g p) ^ 2 = ∑ p : Fin N × Fin N, g p ^ 2 := by
  dsimp only [traceHouseholder]
  set p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  set u : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then (Real.sqrt N)⁻¹ else 0
  set v : Fin N × Fin N → ℝ := fun p ↦ (Pi.single p₀ (1 : ℝ) : Fin N × Fin N → ℝ) p - u p
  set nv : ℝ := ∑ p : Fin N × Fin N, v p ^ 2
  split_ifs with h0
  · rfl
  · simp only [LinearMap.coe_mk, AddHom.coe_mk]
    set s : ℝ := ∑ q : Fin N × Fin N, g q * v q
    have hexp : ∀ p : Fin N × Fin N,
        (g p - (2 * s / nv) * v p) ^ 2 =
          g p ^ 2 - (4 * s / nv) * (g p * v p) + (4 * s ^ 2 / nv ^ 2) * v p ^ 2 := fun p ↦ by
      ring
    have h0' : nv ≠ 0 := h0
    calc ∑ p : Fin N × Fin N, (g p - (2 * s / nv) * v p) ^ 2
        = ∑ p : Fin N × Fin N,
            (g p ^ 2 - (4 * s / nv) * (g p * v p) + (4 * s ^ 2 / nv ^ 2) * v p ^ 2) :=
          Finset.sum_congr rfl fun p _ ↦ hexp p
      _ = (∑ p, g p ^ 2) - (4 * s / nv) * s + (4 * s ^ 2 / nv ^ 2) * nv := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      _ = ∑ p, g p ^ 2 := by field_simp [h0']; ring


private lemma traceHouseholder_single_zero {N : ℕ} (hN : 1 ≤ N) :
    traceHouseholder hN (Pi.single (⟨0, hN⟩, ⟨0, hN⟩) 1) =
      fun p : Fin N × Fin N ↦ if p.1 = p.2 then (Real.sqrt N)⁻¹ else 0 := by
  dsimp only [traceHouseholder]
  set p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  set e₀ : Fin N × Fin N → ℝ := Pi.single p₀ (1 : ℝ)
  set uVec : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then (Real.sqrt N)⁻¹ else 0
  set v : Fin N × Fin N → ℝ := fun p ↦ e₀ p - uVec p
  set nv : ℝ := ∑ p : Fin N × Fin N, v p ^ 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu_sq : ∑ p : Fin N × Fin N, uVec p ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin N, ∑ j : Fin N, uVec (i, j) ^ 2 = (N : ℝ)⁻¹ := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [uVec, inv_pow, Real.sq_sqrt hN_pos.le]
      · intro j _ hji; simp [uVec, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN_pos.ne'
  have he_sq : ∑ p : Fin N × Fin N, e₀ p ^ 2 = 1 := by
    rw [Finset.sum_eq_single p₀]
    · simp [e₀]
    · intro p _ hp; simp [e₀, Pi.single_eq_of_ne hp]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have heu : ∑ p : Fin N × Fin N, e₀ p * uVec p = (Real.sqrt N)⁻¹ := by
    rw [Finset.sum_eq_single p₀]
    · simp [e₀, uVec, p₀]
    · intro p _ hp; simp [e₀, Pi.single_eq_of_ne hp]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hnv : nv = 2 * (1 - (Real.sqrt N)⁻¹) := by
    have hexp : ∀ p, v p ^ 2 = e₀ p ^ 2 - 2 * (e₀ p * uVec p) + uVec p ^ 2 := fun p ↦ by
      dsimp only [v]; ring
    simp_rw [nv, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      he_sq, hu_sq, heu]; ring
  have hev : ∑ p : Fin N × Fin N, e₀ p * v p = 1 - (Real.sqrt N)⁻¹ := by
    have hexp : ∀ p, e₀ p * v p = e₀ p ^ 2 - e₀ p * uVec p := fun p ↦ by dsimp only [v]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, he_sq, heu]
  split_ifs with h0
  · have hnv0 : nv = 0 := h0
    ext p
    have hvp : v p = 0 := by
      have hle : v p ^ 2 ≤ nv :=
        Finset.single_le_sum (fun q _ ↦ sq_nonneg (v q)) (Finset.mem_univ p)
      rw [hnv0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    dsimp only [v] at hvp; simp only [LinearMap.id_apply]; linarith
  · have hnv0 : nv ≠ 0 := h0
    ext p
    change e₀ p - (2 * (∑ q, e₀ q * v q) / nv) * v p = uVec p
    rw [hev, hnv]
    have h1 : 1 - (Real.sqrt N)⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at hnv; exact hnv0 hnv
    have hcoef : 2 * (1 - (Real.sqrt N)⁻¹) / (2 * (1 - (Real.sqrt N)⁻¹)) = 1 :=
      div_self (mul_ne_zero two_ne_zero h1)
    rw [hcoef, one_mul]; dsimp only [v]; ring

/-- Adding a real scalar multiple of the identity shifts every ascending eigenvalue by that
scalar. -/
theorem eigAsc_add_real_smul_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (c : ℝ) (k : Fin N)
    (hAc : (A + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
      hA.add (Matrix.isHermitian_one.smul (Complex.conj_ofReal c))) :
    eigAsc (A + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) hAc k = eigAsc A hA k + c := by
  have hsmul : A + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      A + c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp [Complex.real_smul]
  have hAc' : (A + c • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := hsmul ▸ hAc
  have heig := congr_fun (hA.eigenvalues₀_add_smul_one c hAc')
    (k.rev.cast (Fintype.card_fin N).symm)
  simpa only [eigAsc_def, Pi.add_apply, ← hsmul] using heig

/-- **Trace-shift anti-concentration for `GUE(N)`**: for any deterministic vector `y : Fin N → ℝ`
and `δ ≥ 0`, the probability that some eigenvalue of `gaussianEnsemble 2 N` lies within `δ` of
some coordinate `y a` is at most `N ^ 3 * δ`. -/
theorem prob_exists_eigAsc_gue_close_le {N : ℕ} (hN : 1 ≤ N) (y : Fin N → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianMatrixMeasure N).real
      {g | ∃ a b : Fin N,
        |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) b - y a| < δ} ≤
      (N : ℝ) ^ 3 * δ := by
  let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let H := traceHouseholder hN
  have hH_mp : MeasurePreserving H (gaussianMatrixMeasure N) (gaussianMatrixMeasure N) := by
    rw [gaussianMatrixMeasure_def]
    exact measurePreserving_pi_gaussianReal_of_sum_sq_eq H (sum_sq_traceHouseholder hN)
  have hmeas_eig : ∀ b : Fin N, Measurable (fun g : Fin N × Fin N → ℝ ↦
      eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) b) := fun b ↦ by
    have hcont : Continuous (fun B : {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian} ↦
        eigAsc B.val B.property b) := (continuous_apply _).comp Matrix.continuous_eigenvalues₀
    have hsub : Measurable (fun g : Fin N × Fin N → ℝ ↦
        (⟨gaussianEnsemble 2 N g, isHermitian_gaussianEnsemble 2 N g⟩ :
          {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian})) :=
      (measurable_gaussianEnsemble_two N).subtype_mk
    exact hcont.measurable.comp hsub
  have hpair : ∀ a b : Fin N,
      (gaussianMatrixMeasure N).real
        {g | |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) b - y a| < δ} ≤
        (N : ℝ) * δ := fun a b ↦ by
    let S : Set (Fin N × Fin N → ℝ) :=
      {g | |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) b - y a| < δ}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt (continuous_abs.measurable.comp ((hmeas_eig b).sub measurable_const))
        measurable_const
    rw [Measure.real, ← hH_mp.measure_preimage hS_meas.nullMeasurableSet]
    let e : (Fin N × Fin N) ≃ (Unit ⊕ {p : Fin N × Fin N // p ≠ p₀}) :=
      { toFun := fun p ↦ if hp : p = p₀ then Sum.inl () else Sum.inr ⟨p, hp⟩
        invFun := Sum.elim (fun _ ↦ p₀) Subtype.val
        left_inv := fun p ↦ by by_cases hp : p = p₀ <;> simp [hp]
        right_inv := fun s ↦ by
          rcases s with ⟨⟩ | ⟨p, hp⟩
          · simp
          · simp [hp] }
    let ePi : (Fin N × Fin N → ℝ) ≃ᵐ (ℝ × ({p : Fin N × Fin N // p ≠ p₀} → ℝ)) :=
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ))
          (MeasurableEquiv.refl _))
    let μRest : Measure ({p : Fin N × Fin N // p ≠ p₀} → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 1
    have hmp_ePi : MeasurePreserving ePi (gaussianMatrixMeasure N)
        ((gaussianReal 0 1).prod μRest) := by
      rw [gaussianMatrixMeasure_def]
      have h1 := measurePreserving_piCongrLeft
        (fun _ : Unit ⊕ {p : Fin N × Fin N // p ≠ p₀} ↦ gaussianReal 0 1) e
      have h2 := measurePreserving_sumPiEquivProdPi
        (fun _ : Unit ⊕ {p : Fin N × Fin N // p ≠ p₀} ↦ gaussianReal 0 1)
      have h3 := (measurePreserving_piUnique (fun _ : Unit ↦ gaussianReal 0 1)).prod
        (MeasurePreserving.id μRest)
      exact h3.comp (h2.comp h1)
    have hpre_meas : MeasurableSet (H ⁻¹' S) := hH_mp.measurable hS_meas
    rw [← hmp_ePi.symm.measure_preimage hpre_meas.nullMeasurableSet,
      show ePi.symm ⁻¹' (H ⁻¹' S) = ePi '' (H ⁻¹' S) by
        ext x; constructor
        · intro hx; exact ⟨ePi.symm x, hx, ePi.apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy]
    have hIm_meas : MeasurableSet (ePi '' (H ⁻¹' S)) :=
      ePi.measurableEmbedding.measurableSet_image.mpr hpre_meas
    rw [Measure.prod_apply_symm hIm_meas]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hfiber : ∀ r : {p : Fin N × Fin N // p ≠ p₀} → ℝ,
        gaussianReal 0 1 {x : ℝ | (x, r) ∈ ePi '' (H ⁻¹' S)} ≤ ENNReal.ofReal ((N : ℝ) * δ) := by
      intro r
      let g₀ : Fin N × Fin N → ℝ := ePi.symm (0, r)
      have hsplit : ∀ x : ℝ, ePi.symm (x, r) = x • Pi.single p₀ 1 + g₀ := fun x ↦ by
        ext p
        by_cases hp : p = p₀
        · subst hp
          have h1 : ePi.symm (x, r) p₀ = x := by
            simp [ePi, e, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr]
          have h2 : g₀ p₀ = 0 := by
            simp [g₀, ePi, e, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr]
          simp [h1, h2]
        · have h1 : ePi.symm (x, r) p = r ⟨p, hp⟩ := by
            simp [ePi, e, hp, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.prodCongr]
          have h2 : g₀ p = r ⟨p, hp⟩ := by
            simp [g₀, ePi, e, hp, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.prodCongr]
          simp [h1, h2, Pi.single_eq_of_ne hp]
      have hGshift : ∀ x : ℝ,
          gaussianEnsemble 2 N (H (ePi.symm (x, r))) =
            gaussianEnsemble 2 N (H g₀) +
              ((x / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := fun x ↦ by
        rw [hsplit x, map_add, map_smul, traceHouseholder_single_zero hN]
        have hlin : ∀ f₁ f₂ : Fin N × Fin N → ℝ,
            gaussianEnsemble 2 N (f₁ + f₂) =
              gaussianEnsemble 2 N f₁ + gaussianEnsemble 2 N f₂ := fun f₁ f₂ ↦ by
          ext i j; simp only [gaussianEnsemble_two_eq_smul_gueMat, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, gueMat, Matrix.of_apply, Pi.add_apply]
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
          · simp only [↓reduceIte]; push_cast; ring
          · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring
        rw [hlin, add_comm]
        congr 1
        ext i j
        simp only [gaussianEnsemble_two_eq_smul_gueMat, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, gueMat, Matrix.of_apply, Pi.smul_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij.ne, hij, hij.ne']
        · simp only [↓reduceIte, mul_one]
          push_cast; field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
          rw [← Complex.ofReal_pow, Real.sq_sqrt hN_pos.le, Complex.ofReal_natCast, mul_comm]
        · simp [hji.ne', hji.not_gt, hji.ne]
      let μ₀ : ℝ := eigAsc (gaussianEnsemble 2 N (H g₀)) (isHermitian_gaussianEnsemble 2 N _) b
      have hset_eq : {x : ℝ | (x, r) ∈ ePi '' (H ⁻¹' S)} =
          {x : ℝ | |x - (N : ℝ) * (y a - μ₀)| < (N : ℝ) * δ} := by
        ext x
        have hmem : (x, r) ∈ ePi '' (H ⁻¹' S) ↔ H (ePi.symm (x, r)) ∈ S := by
          constructor
          · rintro ⟨g, hg, hgx⟩; rw [← hgx, ePi.symm_apply_apply]; exact hg
          · intro hg; exact ⟨ePi.symm (x, r), hg, ePi.apply_symm_apply (x, r)⟩
        rw [Set.mem_ofPred_eq, hmem]
        simp only [S, Set.mem_ofPred_eq]
        have heig : eigAsc (gaussianEnsemble 2 N (H (ePi.symm (x, r))))
            (isHermitian_gaussianEnsemble 2 N _) b = μ₀ + x / (N : ℝ) := by
          have h := eigAsc_add_real_smul_one (isHermitian_gaussianEnsemble 2 N (H g₀))
            (x / (N : ℝ)) b
          simpa only [← hGshift x, μ₀] using h
        rw [heig]
        have halg : |μ₀ + x / (N : ℝ) - y a| = |x - (N : ℝ) * (y a - μ₀)| / (N : ℝ) := by
          rw [show μ₀ + x / (N : ℝ) - y a = (x - (N : ℝ) * (y a - μ₀)) / (N : ℝ) by
              field_simp [hN_pos.ne']; ring,
            abs_div, abs_of_pos hN_pos]
        rw [halg, div_lt_iff₀ hN_pos, mul_comm δ (N : ℝ)]
      rw [hset_eq]
      have h1 := gaussianReal_abs_sub_lt_le (μ := 0) (σ := 1) (c := (N : ℝ) * (y a - μ₀))
        (δ := (N : ℝ) * δ) one_pos (mul_nonneg hN_pos.le hδ)
      have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := NNReal.eq (one_pow 2)
      rw [hv1, div_one] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _)]
      exact ENNReal.ofReal_le_ofReal h1
    have hle : ∫⁻ r, gaussianReal 0 1 {x : ℝ | (x, r) ∈ ePi '' (H ⁻¹' S)} ∂μRest ≤
        ENNReal.ofReal ((N : ℝ) * δ) := by
      calc ∫⁻ r, gaussianReal 0 1 {x : ℝ | (x, r) ∈ ePi '' (H ⁻¹' S)} ∂μRest
          ≤ ∫⁻ _r, ENNReal.ofReal ((N : ℝ) * δ) ∂μRest := lintegral_mono hfiber
        _ = ENNReal.ofReal ((N : ℝ) * δ) := by
            rw [lintegral_const]; dsimp only [μRest]; rw [measure_univ, mul_one]
    calc (∫⁻ r, gaussianReal 0 1 {x : ℝ | (x, r) ∈ ePi '' (H ⁻¹' S)} ∂μRest).toReal
        ≤ (ENNReal.ofReal ((N : ℝ) * δ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = (N : ℝ) * δ := ENNReal.toReal_ofReal (mul_nonneg hN_pos.le hδ)
  have hsub : {g | ∃ a b : Fin N,
      |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) b - y a| < δ} =
      ⋃ p : Fin N × Fin N,
        {g | |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) p.2 -
          y p.1| < δ} := by
    ext g; simp [Prod.exists]
  rw [hsub]
  calc (gaussianMatrixMeasure N).real
        (⋃ p : Fin N × Fin N,
          {g | |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) p.2 -
            y p.1| < δ})
      ≤ ∑ p : Fin N × Fin N, (gaussianMatrixMeasure N).real
          {g | |eigAsc (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) p.2 -
            y p.1| < δ} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin N × Fin N, (N : ℝ) * δ :=
        Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2
    _ = (N : ℝ) ^ 3 * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

end TraceShiftAntiConcentration

/-! ### Section 3: Gaussian Lebesgue dominance and exponential Frobenius tail -/

section GaussianTail

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  refine (gaussianPDFReal_le 0 1 x).trans (inv_le_one_of_one_le₀ ?_)
  have h1 : (1 : ℝ) ≤ 2 * Real.pi * ((1 : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_one, mul_one]; linarith [Real.two_le_pi]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := Real.sqrt_le_sqrt h1

/-- The standard Gaussian product measure `gaussianMatrixMeasure N` is dominated by Lebesgue
measure `volume` on `Fin N × Fin N → ℝ`. -/
theorem gaussianMatrixMeasure_le_volume (N : ℕ) :
    gaussianMatrixMeasure N ≤ (volume : Measure (Fin N × Fin N → ℝ)) := by
  rw [gaussianMatrixMeasure_def,
    pi_gaussianReal_eq_withDensity_prod_gaussianPDF (fun _ ↦ one_ne_zero)]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [withDensity_apply _ hs]
  have hle : ∀ g : Fin N × Fin N → ℝ,
      ∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p) ≤ 1 := fun g ↦ by
    calc ∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p)
        ≤ ∏ _p : Fin N × Fin N, (1 : ℝ≥0∞) := by
          gcongr with p _
          rw [gaussianPDF_def, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_zero_one_le_one (g p))
      _ = 1 := Finset.prod_const_one
  calc ∫⁻ g in s, ∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p) ∂volume
      ≤ ∫⁻ _g in s, (1 : ℝ≥0∞) ∂volume := setLIntegral_mono' hs fun g _ ↦ hle g
    _ = volume s := by rw [setLIntegral_const, one_mul]

/-- Exponential tail bound for the Euclidean squared norm under `gaussianMatrixMeasure N`. -/
theorem prob_sum_sq_gt_le {N : ℕ} (R : ℝ) :
    (gaussianMatrixMeasure N).real {g | R ^ 2 < ∑ p : Fin N × Fin N, g p ^ 2} ≤
      (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-(R ^ 2) / 4) := by
  let f : (Fin N × Fin N → ℝ) → ℝ≥0∞ :=
    fun g ↦ ENNReal.ofReal (Real.exp ((∑ p : Fin N × Fin N, g p ^ 2) / 4))
  have hf_meas : Measurable f :=
    (Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum Finset.univ fun p _ ↦
        (measurable_pi_apply p).pow_const 2).div_const 4)).ennreal_ofReal
  have hf_prod : ∀ g : Fin N × Fin N → ℝ,
      f g = ∏ p : Fin N × Fin N, ENNReal.ofReal (Real.exp (g p ^ 2 / 4)) := fun g ↦ by
    dsimp only [f]
    rw [Finset.sum_div, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  have hlint : ∫⁻ g, f g ∂gaussianMatrixMeasure N = ENNReal.ofReal ((Real.sqrt 2) ^ (N ^ 2)) := by
    rw [gaussianMatrixMeasure_def,
      pi_gaussianReal_eq_withDensity_prod_gaussianPDF (fun _ ↦ one_ne_zero),
      show (Measure.pi fun _ : Fin N × Fin N ↦ (volume : Measure ℝ)) = volume from rfl]
    have hdens_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
        ∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p)) :=
      Finset.measurable_prod Finset.univ fun p _ ↦
        (measurable_gaussianPDF 0 1).comp (measurable_pi_apply p)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf_meas]
    have hpt : ∀ g : Fin N × Fin N → ℝ,
        (∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p)) * f g =
          ENNReal.ofReal (∏ p : Fin N × Fin N,
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * g p ^ 2)) := fun g ↦ by
      rw [hf_prod g, ← Finset.prod_mul_distrib,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 (g p))]
      congr 1; rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp only [Pi.mul_apply, hpt]
    have h1_int : Integrable (fun x : ℝ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    have hint : Integrable (fun g : Fin N × Fin N → ℝ ↦
        ∏ p : Fin N × Fin N,
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * g p ^ 2)) volume :=
      Integrable.fintype_prod fun _ ↦ h1_int
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun g ↦ Finset.prod_nonneg fun _ _ ↦ by positivity),
      integral_fintype_prod_volume_eq_prod
        (f := fun (_ : Fin N × Fin N) (t : ℝ) ↦
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * t ^ 2))]
    congr 1
    have h1_val : ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) =
        Real.sqrt 2 := by
      rw [integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
      have h4 : Real.pi / (1 / 4 : ℝ) = 2 * Real.pi * 2 := by ring
      rw [h4, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    simp only [h1_val, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [sq]
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (R ^ 2 / 4))
  have hsub : {g : Fin N × Fin N → ℝ | R ^ 2 < ∑ p, g p ^ 2} ⊆ {g | c ≤ f g} := fun g hg ↦ by
    rw [Set.mem_ofPred_eq] at hg ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have hmarkov : c * gaussianMatrixMeasure N {g | R ^ 2 < ∑ p, g p ^ 2} ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ (N ^ 2)) := by
    calc c * gaussianMatrixMeasure N {g | R ^ 2 < ∑ p, g p ^ 2}
        ≤ c * gaussianMatrixMeasure N {g | c ≤ f g} := by gcongr
      _ ≤ ∫⁻ g, f g ∂gaussianMatrixMeasure N :=
          mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable c
      _ = ENNReal.ofReal ((Real.sqrt 2) ^ (N ^ 2)) := hlint
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hexp_pos : 0 < Real.exp (R ^ 2 / 4) := Real.exp_pos _
  have hdiv : (gaussianMatrixMeasure N).real {g | R ^ 2 < ∑ p, g p ^ 2} ≤
      (Real.sqrt 2) ^ (N ^ 2) / Real.exp (R ^ 2 / 4) := by
    rw [le_div_iff₀ hexp_pos, mul_comm]; exact hreal
  rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_div] at hdiv
  exact hdiv

open scoped Matrix.Norms.Frobenius in
/-- Exponential tail bound for the squared Frobenius norm of `gueMat g` under
`gaussianMatrixMeasure N`. -/
theorem prob_frobenius_norm_sq_gueMat_gt_le {N : ℕ} (R : ℝ) :
    (gaussianMatrixMeasure N).real {g | R ^ 2 < ‖gueMat g‖ ^ 2} ≤
      (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-(R ^ 2) / 4) := by
  simpa only [frobenius_norm_sq_gueMat] using prob_sum_sq_gt_le (N := N) R

open scoped Matrix.Norms.Frobenius in
/-- Triangle-inequality bound for the squared Frobenius norm of `A + τ • B`. -/
theorem frobenius_norm_add_smul_sq_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (τ : ℝ) :
    ‖A + (τ : ℂ) • B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * τ ^ 2 * ‖B‖ ^ 2 := by
  have h1 : ‖A + (τ : ℂ) • B‖ ≤ ‖A‖ + |τ| * ‖B‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (‖A‖ + |τ| * ‖B‖) ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * τ ^ 2 * ‖B‖ ^ 2 := by
    have := sq_nonneg (‖A‖ - |τ| * ‖B‖)
    nlinarith [sq_abs τ]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end GaussianTail

end ProbabilityTheory

end
