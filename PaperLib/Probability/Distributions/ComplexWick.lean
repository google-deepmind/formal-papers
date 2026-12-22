module

public import PaperLib.Probability.Distributions.WickComplex
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Complex Gaussian Wick Formula and Norm-Squared Covariance

This module establishes the 4-factor Wick / Isserlis moment identity and the squared-norm
covariance identity for jointly centered complex Gaussian random variables, together with
integrability/moment helpers and concrete non-circular vs. circular separation witnesses.

## Main declarations

- **Integrability and moment helpers**:
  - `ProbabilityTheory.HasGaussianLaw.star_complex`: conjugation invariance of complex Gaussian
    laws.
  - `ProbabilityTheory.HasGaussianLaw.integrable_mul_complex`: Bochner integrability of products of
    jointly complex Gaussian random variables.
  - `ProbabilityTheory.HasGaussianLaw.integrable_mul_conj_complex`: Bochner integrability of
    `Z * star W` for jointly complex Gaussian `(Z, W)`.
  - `ProbabilityTheory.HasGaussianLaw.integrable_mul_four_complex`: Bochner integrability of
    four-fold products of jointly complex Gaussian random variables.
  - `ProbabilityTheory.HasGaussianLaw.integrable_normSq_complex`: Bochner integrability of `‖Z‖ ^ 2`
    for a complex Gaussian random variable `Z`.
  - `ProbabilityTheory.HasGaussianLaw.memLp_two_normSq_complex`: `L²` membership of `‖Z‖ ^ 2` for a
    complex Gaussian random variable `Z`.
- **Four-factor complex Wick formula and norm-squared covariance**:
  - `ProbabilityTheory.HasGaussianLaw.integral_mul_four_complex`: for jointly centered complex
    Gaussian `(Z₁, Z₂, Z₃, Z₄)`,
    `∫ Z₁ Z₂ Z₃ Z₄ = (∫ Z₁ Z₂)(∫ Z₃ Z₄) + (∫ Z₁ Z₃)(∫ Z₂ Z₄) + (∫ Z₁ Z₄)(∫ Z₂ Z₃)`.
  - `ProbabilityTheory.HasGaussianLaw.integral_normSq_mul_normSq_complex`: for jointly centered
    complex Gaussian `(Z, W)`,
    `∫ ‖Z‖^2 ‖W‖^2 = (∫ ‖Z‖^2)(∫ ‖W‖^2) + ‖∫ Z star W‖^2 + ‖∫ Z W‖^2`.
  - `ProbabilityTheory.HasGaussianLaw.covariance_normSq_complex`: for jointly centered complex
    Gaussian `(Z, W)`,
    `cov[‖Z‖^2, ‖W‖^2] = ‖∫ Z star W‖^2 + ‖∫ Z W‖^2`.
  - `ProbabilityTheory.HasGaussianLaw.variance_normSq_complex`: for centered complex Gaussian `Z`,
    `Var[‖Z‖^2] = (∫ ‖Z‖^2)^2 + ‖∫ Z^2‖^2`.
- **Non-vacuity and non-circular vs. circular witnesses**:
  - `ProbabilityTheory.isGaussian_stdRealGaussianPi`: `IsGaussian (stdRealGaussianPi r)`.
  - `ProbabilityTheory.exists_noncircular_complexGaussian_covariance_normSq`: witness on
    `stdRealGaussianPi 2` with `∫ Z * star W = 0` yet `∫ Z * W = 2` and `cov[‖Z‖^2, ‖W‖^2] = 4`.
  - `ProbabilityTheory.exists_circular_complexGaussian_variance_normSq`: circular witness on
    `stdRealGaussianPi 2` with `∫ Z ^ 2 = 0` and `Var[‖Z‖^2] = 4`.
  - `ProbabilityTheory.exists_complexGaussian_integral_mul_four`: four-factor complex Wick witness.

## References

* Natesh S. Pillai, *Microergodicity implies orthogonality of Matérn fields on bounded domains
  in $\mathbb{R}^4$*, arXiv:2603.23959 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Matrix WithLp
open scoped BigOperators ComplexConjugate MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Integrability and Moment Helpers for Complex Gaussians -/

section Integrability

private def conjCLE : ℂ ≃L[ℝ] ℂ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' r z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def pairToFourConjCLM : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ × ℂ) where
  toFun p := (p.1, star p.1, p.2, star p.2)
  map_add' p q := by simp [star_add]
  map_smul' r p := by simp
  cont := by fun_prop

/-- If `Z : Ω → ℂ` has a Gaussian law under `P`, then its complex conjugate `fun ω ↦ star (Z ω)`
also has a Gaussian law under `P`. -/
theorem HasGaussianLaw.star_complex {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℂ} (hZ : HasGaussianLaw Z P) :
    HasGaussianLaw (fun ω ↦ star (Z ω)) P :=
  hZ.map_equiv_fun conjCLE

/-- The product of two jointly complex Gaussian random variables is Bochner integrable. -/
theorem HasGaussianLaw.integrable_mul_complex {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z W : Ω → ℂ} (hZW : HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P) :
    Integrable (fun ω ↦ Z ω * W ω) P :=
  hZW.fst.memLp_two.integrable_mul hZW.snd.memLp_two

/-- For jointly complex Gaussian `(Z, W)`, the Hermitian product `Z * star W` is Bochner
integrable. -/
theorem HasGaussianLaw.integrable_mul_conj_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z W : Ω → ℂ} (hZW : HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P) :
    Integrable (fun ω ↦ Z ω * star (W ω)) P :=
  hZW.fst.memLp_two.integrable_mul hZW.snd.star_complex.memLp_two

/-- The four-fold product of jointly complex Gaussian random variables is Bochner integrable. -/
theorem HasGaussianLaw.integrable_mul_four_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z₁ Z₂ Z₃ Z₄ : Ω → ℂ}
    (hZ : HasGaussianLaw (fun ω ↦ (Z₁ ω, Z₂ ω, Z₃ ω, Z₄ ω)) P) :
    Integrable (fun ω ↦ Z₁ ω * Z₂ ω * Z₃ ω * Z₄ ω) P := by
  have : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have h1 : MemLp Z₁ 4 P := hZ.fst.memLp (by simp)
  have h2 : MemLp Z₂ 4 P := hZ.snd.fst.memLp (by simp)
  have h3 : MemLp Z₃ 4 P := hZ.snd.snd.fst.memLp (by simp)
  have h4 : MemLp Z₄ 4 P := hZ.snd.snd.snd.memLp (by simp)
  have h12 : MemLp (fun ω ↦ Z₁ ω * Z₂ ω) 2 P := h1.fun_mul h2
  have h34 : MemLp (fun ω ↦ Z₃ ω * Z₄ ω) 2 P := h3.fun_mul h4
  exact (MemLp.integrable_mul h12 h34).congr
    (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)

/-- For a complex Gaussian random variable `Z`, `fun ω ↦ ‖Z ω‖ ^ 2` is Bochner integrable. -/
theorem HasGaussianLaw.integrable_normSq_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : HasGaussianLaw Z P) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
  hZ.memLp_two.norm.integrable_sq

/-- For a complex Gaussian random variable `Z`, `fun ω ↦ ‖Z ω‖ ^ 2` belongs to `L²(P)`. -/
theorem HasGaussianLaw.memLp_two_normSq_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : HasGaussianLaw Z P) :
    MemLp (fun ω ↦ ‖Z ω‖ ^ 2) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have h4 : MemLp (fun ω ↦ ‖Z ω‖) 4 P := (hZ.memLp (by simp)).norm
  simpa only [sq] using h4.fun_mul h4

end Integrability

/-! ### 2. Four-Factor Complex Wick Formula and Norm-Squared Covariance -/

section ComplexWick

private lemma sum_isPairing_empty {α : Type*} [DecidableEq α] (g : Finset α → ℂ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing),
      ∏ B ∈ P.parts, g B) = 1 := by
  have huniq : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
      {Finpartition.empty (Finset α)} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hP : P = Finpartition.empty (Finset α) := by
      ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    subst hP; simp [Finpartition.isPairing_iff]
  rw [huniq]; simp

private lemma sum_isPairing_pair {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v)
    (g : Finset α → ℂ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition ({u, v} : Finset α) ↦ P.IsPairing),
      ∏ B ∈ P.parts, g B) = g {u, v} := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self u {v}) g]
  have herase : ({u, v} : Finset α).erase u = {v} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr huv)
  rw [herase, Finset.sum_singleton]
  have herase2 : ({v} : Finset α).erase v = ∅ := Finset.erase_singleton v
  rw [herase2, sum_isPairing_empty, mul_one]

private lemma sum_isPairing_of_eq {α : Type*} [DecidableEq α] {s : Finset α} {u v : α}
    (huv : u ≠ v) (hs : s = {u, v}) (g : Finset α → ℂ) :
    (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition s ↦ Q.IsPairing),
      ∏ B ∈ Q.parts, g B) = g {u, v} := by
  subst hs
  exact sum_isPairing_pair huv g

private lemma sum_isPairing_fin_four (g : Finset (Fin 4) → ℂ) :
    (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ P.IsPairing),
      ∏ B ∈ P.parts, g B) =
      g {0, 1} * g {2, 3} + g {0, 2} * g {1, 3} + g {0, 3} * g {1, 2} := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (0 : Fin 4)) g]
  have hu0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  rw [hu0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sum_isPairing_of_eq (by decide)
      (by decide : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3}) g,
    sum_isPairing_of_eq (by decide)
      (by decide : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3}) g,
    sum_isPairing_of_eq (by decide)
      (by decide : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2}) g]
  ring

private lemma integral_mul_linForm_stdRealGaussianPi {r : ℕ} (u v : Fin r → ℂ) :
    ∫ g : Fin r → ℝ, linForm (fun t : Fin 2 ↦ if t = 0 then u else v) 0 g *
        linForm (fun t : Fin 2 ↦ if t = 0 then u else v) 1 g ∂(stdRealGaussianPi r) =
      ∑ a : Fin r, u a * v a := by
  let c : Fin (2 * 1) → Fin r → ℂ := fun t ↦ if t = 0 then u else v
  have h := integral_prod_linForm_stdRealGaussianPi_even (E := 1) (r := r) c
  have hprod : ∀ g : Fin r → ℝ,
      (∏ j : Fin (2 * 1), linForm c j g) = linForm c 0 g * linForm c 1 g := fun g ↦ by
    rw [Fin.prod_univ_two]
  simp_rw [hprod] at h
  rw [h]
  have huniv : (Finset.univ : Finset (Fin (2 * 1))) = {0, 1} := by decide
  rw [huniv, sum_isPairing_pair (by decide), blockPairCov_pair _ (by decide), pairCov_apply]
  simp [c]

private def complexFourEquivEuclideanEight :
    (ℂ × ℂ × ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun z := toLp 2
    ![z.1.re, z.1.im, z.2.1.re, z.2.1.im, z.2.2.1.re, z.2.2.1.im, z.2.2.2.re, z.2.2.2.im]
  invFun v :=
    ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I, (v 2 : ℂ) + (v 3 : ℂ) * Complex.I,
      (v 4 : ℂ) + (v 5 : ℂ) * Complex.I, (v 6 : ℂ) + (v 7 : ℂ) * Complex.I)
  left_inv z := by rcases z with ⟨z₁, z₂, z₃, z₄⟩; simp [Complex.re_add_im]
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def coordPairToComplex (j : Fin 4) (x : EuclideanSpace ℝ (Fin 8)) : ℂ :=
  (x ⟨2 * j.val, by omega⟩ : ℂ) + (x ⟨2 * j.val + 1, by omega⟩ : ℂ) * Complex.I

@[fun_prop]
private lemma continuous_coordPairToComplex (j : Fin 4) : Continuous (coordPairToComplex j) := by
  unfold coordPairToComplex
  fun_prop

/-- **Four-factor complex Wick / Isserlis formula**: for jointly centered complex Gaussian random
variables `(Z₁, Z₂, Z₃, Z₄)` on `(Ω, P)`,
`∫ ω, Z₁ ω * Z₂ ω * Z₃ ω * Z₄ ω ∂P = (∫ ω, Z₁ ω * Z₂ ω ∂P) * (∫ ω, Z₃ ω * Z₄ ω ∂P) +`
`(∫ ω, Z₁ ω * Z₃ ω ∂P) * (∫ ω, Z₂ ω * Z₄ ω ∂P) + (∫ ω, Z₁ ω * Z₄ ω ∂P) * (∫ ω, Z₂ ω * Z₃ ω ∂P)`. -/
theorem HasGaussianLaw.integral_mul_four_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z₁ Z₂ Z₃ Z₄ : Ω → ℂ}
    (hZ : HasGaussianLaw (fun ω ↦ (Z₁ ω, Z₂ ω, Z₃ ω, Z₄ ω)) P)
    (h₁ : ∫ ω, Z₁ ω ∂P = 0) (h₂ : ∫ ω, Z₂ ω ∂P = 0)
    (h₃ : ∫ ω, Z₃ ω ∂P = 0) (h₄ : ∫ ω, Z₄ ω ∂P = 0) :
    ∫ ω, Z₁ ω * Z₂ ω * Z₃ ω * Z₄ ω ∂P =
      (∫ ω, Z₁ ω * Z₂ ω ∂P) * (∫ ω, Z₃ ω * Z₄ ω ∂P) +
      (∫ ω, Z₁ ω * Z₃ ω ∂P) * (∫ ω, Z₂ ω * Z₄ ω ∂P) +
      (∫ ω, Z₁ ω * Z₄ ω ∂P) * (∫ ω, Z₂ ω * Z₃ ω ∂P) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let X : Ω → EuclideanSpace ℝ (Fin 8) :=
    fun ω ↦ complexFourEquivEuclideanEight (Z₁ ω, Z₂ ω, Z₃ ω, Z₄ ω)
  have hX : HasGaussianLaw X P := hZ.map_equiv_fun complexFourEquivEuclideanEight
  have hZ₁ : HasGaussianLaw Z₁ P := hZ.fst
  have hZ₂ : HasGaussianLaw Z₂ P := hZ.snd.fst
  have hZ₃ : HasGaussianLaw Z₃ P := hZ.snd.snd.fst
  have hZ₄ : HasGaussianLaw Z₄ P := hZ.snd.snd.snd
  have hX_mean : ∫ ω, X ω ∂P = 0 := by
    ext i
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, X ω ∂P) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX.integrable]
    fin_cases i
    · simpa [X, complexFourEquivEuclideanEight, h₁] using
        Complex.reCLM.integral_comp_comm hZ₁.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₁] using
        Complex.imCLM.integral_comp_comm hZ₁.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₂] using
        Complex.reCLM.integral_comp_comm hZ₂.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₂] using
        Complex.imCLM.integral_comp_comm hZ₂.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₃] using
        Complex.reCLM.integral_comp_comm hZ₃.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₃] using
        Complex.imCLM.integral_comp_comm hZ₃.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₄] using
        Complex.reCLM.integral_comp_comm hZ₄.integrable
    · simpa [X, complexFourEquivEuclideanEight, h₄] using
        Complex.imCLM.integral_comp_comm hZ₄.integrable
  let S : Matrix (Fin 8) (Fin 8) ℝ := fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]
  have hX_memLp : ∀ i : Fin 8, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦
    (hX.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  have hcovBilin : ∀ u w : EuclideanSpace ℝ (Fin 8),
      covarianceBilin (P.map X) u w = u.ofLp ⬝ᵥ S *ᵥ w.ofLp := fun u w ↦ by
    have hpi : P.map X = P.map (fun ω ↦ toLp 2 (fun i : Fin 8 ↦ X ω i)) := rfl
    rw [hpi, covarianceBilin_apply_pi hX_memLp]
    simp only [dotProduct, Matrix.mulVec, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      exact covariance_comm _ _
    · have hnonneg := covarianceBilin_self_nonneg (μ := P.map X) (toLp 2 v)
      rw [hcovBilin] at hnonneg
      simpa using hnonneg
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_eq : P.map X = multivariateGaussian 0 S := by
    refine IsGaussian.ext ?_ ?_
    · simp only [id_eq]
      rw [integral_id_multivariateGaussian]
      change ∫ x, id x ∂Measure.map X P = 0
      rw [integral_map hX.aemeasurable aestronglyMeasurable_id]
      exact hX_mean
    · ext u w
      rw [hcovBilin, covarianceBilin_multivariateGaussian hS]
  let M : Matrix (Fin 8) (Fin 8) ℝ := CFC.sqrt S
  let T : (Fin 8 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 ↦ ℝ)).symm.toContinuousLinearMap
  have hmg_eq : multivariateGaussian 0 S = (stdRealGaussianPi 8).map T := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, stdRealGaussianPi_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext g; simp [T, M]
  let c : Fin 4 → Fin 8 → ℂ := fun j a ↦
    (M ⟨2 * j.val, by omega⟩ a : ℂ) + Complex.I * (M ⟨2 * j.val + 1, by omega⟩ a : ℂ)
  have hcoord_T : ∀ (j : Fin 4) (g : Fin 8 → ℝ), coordPairToComplex j (T g) = linForm c j g := by
    intro j g
    have hT_apply : ∀ i : Fin 8, (T g) i = ∑ a : Fin 8, M i a * g a := fun i ↦ by
      simp [T, Matrix.mulVec, dotProduct]
    simp only [coordPairToComplex, hT_apply, linForm_apply]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [c]; ring
  have hcoord_X : ∀ (j : Fin 4) (ω : Ω), coordPairToComplex j (X ω) =
      match j with | 0 => Z₁ ω | 1 => Z₂ ω | 2 => Z₃ ω | 3 => Z₄ ω := fun j ω ↦ by
    fin_cases j <;>
      simp [coordPairToComplex, X, complexFourEquivEuclideanEight, Complex.re_add_im]
  have h2_eq : ∀ j k : Fin 4,
      ∫ x : EuclideanSpace ℝ (Fin 8),
          coordPairToComplex j x * coordPairToComplex k x ∂(P.map X) =
        pairCov c j k := fun j k ↦ by
    rw [hmap_eq, hmg_eq, integral_map (f := fun x ↦ coordPairToComplex j x * coordPairToComplex k x)
      (by fun_prop) (by fun_prop)]
    have hcongr : (fun g : Fin 8 → ℝ ↦ coordPairToComplex j (T g) * coordPairToComplex k (T g)) =
        fun g ↦ linForm (fun t : Fin 2 ↦ if t = 0 then c j else c k) 0 g *
          linForm (fun t : Fin 2 ↦ if t = 0 then c j else c k) 1 g := by
      ext g; simp [hcoord_T j g, hcoord_T k g]
    rw [hcongr, integral_mul_linForm_stdRealGaussianPi, pairCov_apply]
  have hpair_int : ∀ j k : Fin 4,
      ∫ ω, coordPairToComplex j (X ω) * coordPairToComplex k (X ω) ∂P = pairCov c j k := by
    intro j k
    rw [← h2_eq j k, integral_map (f := fun x ↦ coordPairToComplex j x * coordPairToComplex k x)
      hX.aemeasurable (by fun_prop)]
  have h12 : ∫ ω, Z₁ ω * Z₂ ω ∂P = pairCov c 0 1 := by
    simpa [hcoord_X 0, hcoord_X 1] using hpair_int 0 1
  have h34 : ∫ ω, Z₃ ω * Z₄ ω ∂P = pairCov c 2 3 := by
    simpa [hcoord_X 2, hcoord_X 3] using hpair_int 2 3
  have h13 : ∫ ω, Z₁ ω * Z₃ ω ∂P = pairCov c 0 2 := by
    simpa [hcoord_X 0, hcoord_X 2] using hpair_int 0 2
  have h24 : ∫ ω, Z₂ ω * Z₄ ω ∂P = pairCov c 1 3 := by
    simpa [hcoord_X 1, hcoord_X 3] using hpair_int 1 3
  have h14 : ∫ ω, Z₁ ω * Z₄ ω ∂P = pairCov c 0 3 := by
    simpa [hcoord_X 0, hcoord_X 3] using hpair_int 0 3
  have h23 : ∫ ω, Z₂ ω * Z₃ ω ∂P = pairCov c 1 2 := by
    simpa [hcoord_X 1, hcoord_X 2] using hpair_int 1 2
  have h4_eq : ∫ ω, Z₁ ω * Z₂ ω * Z₃ ω * Z₄ ω ∂P =
      ∫ g : Fin 8 → ℝ, ∏ j : Fin (2 * 2), linForm c j g ∂(stdRealGaussianPi 8) := by
    have hprod : (fun ω ↦ Z₁ ω * Z₂ ω * Z₃ ω * Z₄ ω) =
        fun ω ↦ ∏ j : Fin (2 * 2), coordPairToComplex j (X ω) := by
      ext ω
      simp only [Nat.reduceMul, Fin.prod_univ_four, hcoord_X 0 ω, hcoord_X 1 ω, hcoord_X 2 ω,
        hcoord_X 3 ω, mul_assoc]
    rw [hprod, ← integral_map (f := fun x ↦ ∏ j : Fin (2 * 2), coordPairToComplex j x)
      hX.aemeasurable (by fun_prop), hmap_eq, hmg_eq,
      integral_map (f := fun x ↦ ∏ j : Fin (2 * 2), coordPairToComplex j x)
        (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun g ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
    exact hcoord_T j g
  rw [h4_eq, integral_prod_linForm_stdRealGaussianPi_even (E := 2) (r := 8) c,
    sum_isPairing_fin_four, blockPairCov_pair _ (by decide), blockPairCov_pair _ (by decide),
    blockPairCov_pair _ (by decide), blockPairCov_pair _ (by decide),
    blockPairCov_pair _ (by decide), blockPairCov_pair _ (by decide),
    h12, h34, h13, h24, h14, h23]

/-- **Complex Gaussian squared-norm product expectation**: for jointly centered complex Gaussian
random variables `(Z, W)` on `(Ω, P)`,
`∫ ω, ‖Z ω‖ ^ 2 * ‖W ω‖ ^ 2 ∂P =`
`(∫ ω, ‖Z ω‖ ^ 2 ∂P) * (∫ ω, ‖W ω‖ ^ 2 ∂P) +`
`‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 + ‖∫ ω, Z ω * W ω ∂P‖ ^ 2`. -/
theorem HasGaussianLaw.integral_normSq_mul_normSq_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z W : Ω → ℂ}
    (hZW : HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P)
    (hZ : ∫ ω, Z ω ∂P = 0) (hW : ∫ ω, W ω ∂P = 0) :
    ∫ ω, ‖Z ω‖ ^ 2 * ‖W ω‖ ^ 2 ∂P =
      (∫ ω, ‖Z ω‖ ^ 2 ∂P) * (∫ ω, ‖W ω‖ ^ 2 ∂P) +
      ‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 + ‖∫ ω, Z ω * W ω ∂P‖ ^ 2 := by
  have h4 : HasGaussianLaw (fun ω ↦ (Z ω, star (Z ω), W ω, star (W ω))) P :=
    hZW.map_fun pairToFourConjCLM
  have hZs : ∫ ω, star (Z ω) ∂P = 0 := by
    change ∫ ω, starRingEnd ℂ (Z ω) ∂P = 0
    rw [integral_conj, hZ, map_zero]
  have hWs : ∫ ω, star (W ω) ∂P = 0 := by
    change ∫ ω, starRingEnd ℂ (W ω) ∂P = 0
    rw [integral_conj, hW, map_zero]
  have hwick := h4.integral_mul_four_complex hZ hZs hW hWs
  have hmul_star : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.mul_conj]
    push_cast
    rfl
  have hlhs : ∫ ω, Z ω * star (Z ω) * W ω * star (W ω) ∂P =
      ((∫ ω, ‖Z ω‖ ^ 2 * ‖W ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have hfn : (fun ω ↦ Z ω * star (Z ω) * W ω * star (W ω)) =
        fun ω ↦ ((‖Z ω‖ ^ 2 * ‖W ω‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      rw [mul_assoc (Z ω * star (Z ω)), hmul_star (Z ω), hmul_star (W ω), Complex.ofReal_mul]
    rw [hfn, integral_complex_ofReal]
  have hZZs : ∫ ω, Z ω * star (Z ω) ∂P = ((∫ ω, ‖Z ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have hfn : (fun ω ↦ Z ω * star (Z ω)) = fun ω ↦ ((‖Z ω‖ ^ 2 : ℝ) : ℂ) :=
      funext fun ω ↦ hmul_star (Z ω)
    rw [hfn, integral_complex_ofReal]
  have hWWs : ∫ ω, W ω * star (W ω) ∂P = ((∫ ω, ‖W ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have hfn : (fun ω ↦ W ω * star (W ω)) = fun ω ↦ ((‖W ω‖ ^ 2 : ℝ) : ℂ) :=
      funext fun ω ↦ hmul_star (W ω)
    rw [hfn, integral_complex_ofReal]
  have hZsWs : (∫ ω, Z ω * W ω ∂P) * (∫ ω, star (Z ω) * star (W ω) ∂P) =
      ((‖∫ ω, Z ω * W ω ∂P‖ ^ 2 : ℝ) : ℂ) := by
    have hstar : (fun ω ↦ star (Z ω) * star (W ω)) = fun ω ↦ starRingEnd ℂ (Z ω * W ω) := by
      ext ω
      change star (Z ω) * star (W ω) = star (Z ω * W ω)
      rw [star_mul, mul_comm]
    rw [hstar, integral_conj]
    exact hmul_star _
  have hZsW : (∫ ω, Z ω * star (W ω) ∂P) * (∫ ω, star (Z ω) * W ω ∂P) =
      ((‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 : ℝ) : ℂ) := by
    have hstar : (fun ω ↦ star (Z ω) * W ω) = fun ω ↦ starRingEnd ℂ (Z ω * star (W ω)) := by
      ext ω
      change star (Z ω) * W ω = star (Z ω * star (W ω))
      simp [mul_comm]
    rw [hstar, integral_conj]
    exact hmul_star _
  rw [hlhs, hZZs, hWWs, hZsWs, hZsW] at hwick
  have hre := congrArg Complex.re hwick
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  linarith

/-- **Complex Gaussian Wick covariance formula**: for jointly centered complex Gaussian random
variables `(Z, W)` on `(Ω, P)`,
`cov[fun ω ↦ ‖Z ω‖ ^ 2, fun ω ↦ ‖W ω‖ ^ 2; P] =`
`‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 + ‖∫ ω, Z ω * W ω ∂P‖ ^ 2`. -/
theorem HasGaussianLaw.covariance_normSq_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z W : Ω → ℂ}
    (hZW : HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P)
    (hZ : ∫ ω, Z ω ∂P = 0) (hW : ∫ ω, W ω ∂P = 0) :
    cov[fun ω ↦ ‖Z ω‖ ^ 2, fun ω ↦ ‖W ω‖ ^ 2; P] =
      ‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 + ‖∫ ω, Z ω * W ω ∂P‖ ^ 2 := by
  have : IsProbabilityMeasure P := hZW.isProbabilityMeasure
  rw [covariance_eq_sub hZW.fst.memLp_two_normSq_complex hZW.snd.memLp_two_normSq_complex]
  change (∫ ω, ‖Z ω‖ ^ 2 * ‖W ω‖ ^ 2 ∂P) - (∫ ω, ‖Z ω‖ ^ 2 ∂P) * (∫ ω, ‖W ω‖ ^ 2 ∂P) = _
  rw [hZW.integral_normSq_mul_normSq_complex hZ hW]
  ring

/-- **Complex Gaussian squared-norm variance formula**: for a centered complex Gaussian random
variable `Z` on `(Ω, P)`,
`Var[fun ω ↦ ‖Z ω‖ ^ 2; P] = (∫ ω, ‖Z ω‖ ^ 2 ∂P) ^ 2 + ‖∫ ω, Z ω ^ 2 ∂P‖ ^ 2`. -/
theorem HasGaussianLaw.variance_normSq_complex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    Var[fun ω ↦ ‖Z ω‖ ^ 2; P] =
      (∫ ω, ‖Z ω‖ ^ 2 ∂P) ^ 2 + ‖∫ ω, Z ω ^ 2 ∂P‖ ^ 2 := by
  have hZZ : HasGaussianLaw (fun ω ↦ (Z ω, Z ω)) P :=
    hZ.map_fun ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
  rw [← covariance_self hZ.integrable_normSq_complex.aemeasurable,
    hZZ.covariance_normSq_complex hmean hmean]
  have hhm : ∫ ω, Z ω * star (Z ω) ∂P = ((∫ ω, ‖Z ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have hfn : (fun ω ↦ Z ω * star (Z ω)) = fun ω ↦ ((‖Z ω‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ by
      change Z ω * starRingEnd ℂ (Z ω) = ((‖Z ω‖ ^ 2 : ℝ) : ℂ)
      rw [RCLike.mul_conj]
      push_cast
      rfl
    rw [hfn, integral_complex_ofReal]
  rw [hhm, Complex.norm_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg _)]
  simp_rw [sq]

end ComplexWick

/-! ### 3. Non-Vacuity and Non-Circular vs. Circular Separation Witnesses -/

section Witnesses

/-- The standard `r`-dimensional real Gaussian product measure `stdRealGaussianPi r` is a Gaussian
measure on `Fin r → ℝ`. -/
theorem isGaussian_stdRealGaussianPi (r : ℕ) : IsGaussian (stdRealGaussianPi r) := by
  have hpi : stdRealGaussianPi r =
      (stdGaussian (EuclideanSpace ℝ (Fin r))).map
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ)) := by
    rw [← map_pi_eq_stdGaussian, ← stdRealGaussianPi_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ)) ∘
        (toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r))) = id := by
      ext x i; rfl
    rw [hid, Measure.map_id]
  rw [hpi]
  infer_instance

private def witnessPairCLM : (Fin 2 → ℝ) →L[ℝ] (ℂ × ℂ) where
  toFun g := ((g 0 : ℂ) + Complex.I * (g 1 : ℂ), (g 0 : ℂ) - Complex.I * (g 1 : ℂ))
  map_add' g h := by ext <;> simp <;> ring
  map_smul' r g := by ext <;> simp <;> ring
  cont := by fun_prop

private def witnessSingleCLM : (Fin 2 → ℝ) →L[ℝ] ℂ where
  toFun g := (g 0 : ℂ) + Complex.I * (g 1 : ℂ)
  map_add' g h := by simp; ring
  map_smul' r g := by simp; ring
  cont := by fun_prop

private noncomputable def witnessZ (g : Fin 2 → ℝ) : ℂ :=
  (g 0 : ℂ) + Complex.I * (g 1 : ℂ)

private noncomputable def witnessW (g : Fin 2 → ℝ) : ℂ :=
  (g 0 : ℂ) - Complex.I * (g 1 : ℂ)

private lemma integral_witness_coord_linear (a₀ a₁ : ℂ) :
    ∫ g : Fin 2 → ℝ, (a₀ * (g 0 : ℂ) + a₁ * (g 1 : ℂ)) ∂(stdRealGaussianPi 2) = 0 := by
  have h := integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0) (r := 2) (fun _ ↦ ![a₀, a₁])
  have hcongr : (fun g : Fin 2 → ℝ ↦ ∏ j : Fin (2 * 0 + 1), linForm (fun _ ↦ ![a₀, a₁]) j g) =
      fun g ↦ a₀ * (g 0 : ℂ) + a₁ * (g 1 : ℂ) := by
    ext g; simp [linForm_apply, Fin.sum_univ_two]
  rwa [hcongr] at h

private lemma integral_witness_bilinear (a₀ a₁ b₀ b₁ : ℂ) :
    ∫ g : Fin 2 → ℝ,
        (a₀ * (g 0 : ℂ) + a₁ * (g 1 : ℂ)) * (b₀ * (g 0 : ℂ) + b₁ * (g 1 : ℂ))
      ∂(stdRealGaussianPi 2) = a₀ * b₀ + a₁ * b₁ := by
  simpa [linForm_apply, Fin.sum_univ_two] using
    integral_mul_linForm_stdRealGaussianPi ![a₀, a₁] ![b₀, b₁]

private lemma hasGaussianLaw_witnessPair :
    HasGaussianLaw (fun g ↦ (witnessZ g, witnessW g)) (stdRealGaussianPi 2) :=
  ((isGaussian_stdRealGaussianPi 2).hasGaussianLaw_id).map_fun witnessPairCLM

private lemma integral_witnessZ : ∫ g, witnessZ g ∂(stdRealGaussianPi 2) = 0 := by
  simpa [witnessZ] using integral_witness_coord_linear 1 Complex.I

private lemma integral_witnessW : ∫ g, witnessW g ∂(stdRealGaussianPi 2) = 0 := by
  simpa [witnessW, sub_eq_add_neg, neg_mul] using
    integral_witness_coord_linear 1 (-Complex.I)

private lemma integral_witnessZ_mul_star_witnessW :
    ∫ g, witnessZ g * star (witnessW g) ∂(stdRealGaussianPi 2) = 0 := by
  have hstar : (fun g : Fin 2 → ℝ ↦ witnessZ g * star (witnessW g)) =
      fun g ↦ (1 * (g 0 : ℂ) + Complex.I * (g 1 : ℂ)) *
        (1 * (g 0 : ℂ) + Complex.I * (g 1 : ℂ)) := by
    ext g; simp [witnessZ, witnessW, sub_eq_add_neg]
  rw [hstar, integral_witness_bilinear]
  simp [Complex.I_mul_I]

private lemma integral_witnessZ_mul_witnessW :
    ∫ g, witnessZ g * witnessW g ∂(stdRealGaussianPi 2) = 2 := by
  have hprod : (fun g : Fin 2 → ℝ ↦ witnessZ g * witnessW g) =
      fun g ↦ (1 * (g 0 : ℂ) + Complex.I * (g 1 : ℂ)) *
        (1 * (g 0 : ℂ) + (-Complex.I) * (g 1 : ℂ)) := by
    ext g; simp [witnessZ, witnessW, sub_eq_add_neg]
  rw [hprod, integral_witness_bilinear]
  simp [Complex.I_mul_I]; norm_num

private lemma integral_normSq_witnessZ :
    ∫ g, ‖witnessZ g‖ ^ 2 ∂(stdRealGaussianPi 2) = 2 := by
  have hZZs : ∫ g, witnessZ g * star (witnessZ g) ∂(stdRealGaussianPi 2) = 2 := by
    have hcongr : (fun g : Fin 2 → ℝ ↦ witnessZ g * star (witnessZ g)) =
        fun g ↦ (1 * (g 0 : ℂ) + Complex.I * (g 1 : ℂ)) *
          (1 * (g 0 : ℂ) + (-Complex.I) * (g 1 : ℂ)) := by
      ext g; simp [witnessZ]
    rw [hcongr, integral_witness_bilinear]
    simp [Complex.I_mul_I]; norm_num
  have hofReal : ∫ g, witnessZ g * star (witnessZ g) ∂(stdRealGaussianPi 2) =
      ((∫ g, ‖witnessZ g‖ ^ 2 ∂(stdRealGaussianPi 2) : ℝ) : ℂ) := by
    have hfn : (fun g : Fin 2 → ℝ ↦ witnessZ g * star (witnessZ g)) =
        fun g ↦ ((‖witnessZ g‖ ^ 2 : ℝ) : ℂ) := funext fun g ↦ by
      change witnessZ g * starRingEnd ℂ (witnessZ g) = ((‖witnessZ g‖ ^ 2 : ℝ) : ℂ)
      rw [RCLike.mul_conj]
      push_cast
      rfl
    rw [hfn, integral_complex_ofReal]
  rw [hofReal] at hZZs
  simpa using congrArg Complex.re hZZs

private lemma integral_normSq_witnessW :
    ∫ g, ‖witnessW g‖ ^ 2 ∂(stdRealGaussianPi 2) = 2 := by
  have hnorm : ∀ g : Fin 2 → ℝ, ‖witnessW g‖ = ‖witnessZ g‖ := fun g ↦ by
    have hconj : witnessW g = star (witnessZ g) := by simp [witnessZ, witnessW, sub_eq_add_neg]
    rw [hconj, norm_star]
  simp_rw [hnorm]
  exact integral_normSq_witnessZ

/-- **Non-circular correlated complex Gaussian witness**: under `stdRealGaussianPi 2`, the pair
`Z g = g 0 + I * g 1`, `W g = g 0 - I * g 1` is jointly centered complex Gaussian with vanishing
Hermitian covariance `∫ Z * star W = 0` yet nonzero pseudo-covariance `∫ Z * W = 2`, giving
`cov[‖Z‖^2, ‖W‖^2] = 4 ≠ 0`. -/
theorem exists_noncircular_complexGaussian_covariance_normSq :
    ∃ (Z W : (Fin 2 → ℝ) → ℂ),
      HasGaussianLaw (fun g ↦ (Z g, W g)) (stdRealGaussianPi 2) ∧
      (∫ g, Z g ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, W g ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, Z g * star (W g) ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, Z g * W g ∂(stdRealGaussianPi 2) = 2) ∧
      cov[fun g ↦ ‖Z g‖ ^ 2, fun g ↦ ‖W g‖ ^ 2; stdRealGaussianPi 2] = 4 := by
  refine ⟨witnessZ, witnessW, hasGaussianLaw_witnessPair, integral_witnessZ, integral_witnessW,
    integral_witnessZ_mul_star_witnessW, integral_witnessZ_mul_witnessW, ?_⟩
  rw [hasGaussianLaw_witnessPair.covariance_normSq_complex integral_witnessZ integral_witnessW,
    integral_witnessZ_mul_star_witnessW, integral_witnessZ_mul_witnessW]
  norm_num

/-- **Standard circular complex Gaussian witness**: under `stdRealGaussianPi 2`,
`Z g = g 0 + I * g 1` is a centered circular complex Gaussian with `∫ Z ^ 2 = 0`, `∫ ‖Z‖ ^ 2 = 2`,
and `Var[‖Z‖ ^ 2] = 4`. -/
theorem exists_circular_complexGaussian_variance_normSq :
    ∃ (Z : (Fin 2 → ℝ) → ℂ),
      HasGaussianLaw Z (stdRealGaussianPi 2) ∧
      (∫ g, Z g ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, Z g ^ 2 ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, ‖Z g‖ ^ 2 ∂(stdRealGaussianPi 2) = 2) ∧
      Var[fun g ↦ ‖Z g‖ ^ 2; stdRealGaussianPi 2] = 4 := by
  have hZ : HasGaussianLaw witnessZ (stdRealGaussianPi 2) :=
    ((isGaussian_stdRealGaussianPi 2).hasGaussianLaw_id).map_fun witnessSingleCLM
  have hsq : ∫ g, witnessZ g ^ 2 ∂(stdRealGaussianPi 2) = 0 := by
    have hcongr : (fun g : Fin 2 → ℝ ↦ witnessZ g ^ 2) =
        fun g ↦ (1 * (g 0 : ℂ) + Complex.I * (g 1 : ℂ)) *
          (1 * (g 0 : ℂ) + Complex.I * (g 1 : ℂ)) := by
      ext g; simp [witnessZ, sq]
    rw [hcongr, integral_witness_bilinear]
    simp [Complex.I_mul_I]
  refine ⟨witnessZ, hZ, integral_witnessZ, hsq, integral_normSq_witnessZ, ?_⟩
  rw [hZ.variance_normSq_complex integral_witnessZ, integral_normSq_witnessZ, hsq]
  norm_num

/-- **Four-factor complex Wick witness**: concrete evaluation of the four-fold product integral
`∫ g, Z g * star (Z g) * W g * star (W g) ∂(stdRealGaussianPi 2) = 8` via
`HasGaussianLaw.integral_mul_four_complex`. -/
theorem exists_complexGaussian_integral_mul_four :
    ∃ (Z₁ Z₂ Z₃ Z₄ : (Fin 2 → ℝ) → ℂ),
      HasGaussianLaw (fun g ↦ (Z₁ g, Z₂ g, Z₃ g, Z₄ g)) (stdRealGaussianPi 2) ∧
      (∫ g, Z₁ g ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, Z₂ g ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, Z₃ g ∂(stdRealGaussianPi 2) = 0) ∧
      (∫ g, Z₄ g ∂(stdRealGaussianPi 2) = 0) ∧
      ∫ g, Z₁ g * Z₂ g * Z₃ g * Z₄ g ∂(stdRealGaussianPi 2) = 8 := by
  have h4 : HasGaussianLaw
      (fun g ↦ (witnessZ g, star (witnessZ g), witnessW g, star (witnessW g)))
      (stdRealGaussianPi 2) :=
    hasGaussianLaw_witnessPair.map_fun pairToFourConjCLM
  have hZs : ∫ g, star (witnessZ g) ∂(stdRealGaussianPi 2) = 0 := by
    change ∫ g, starRingEnd ℂ (witnessZ g) ∂(stdRealGaussianPi 2) = 0
    rw [integral_conj, integral_witnessZ, map_zero]
  have hWs : ∫ g, star (witnessW g) ∂(stdRealGaussianPi 2) = 0 := by
    change ∫ g, starRingEnd ℂ (witnessW g) ∂(stdRealGaussianPi 2) = 0
    rw [integral_conj, integral_witnessW, map_zero]
  refine ⟨witnessZ, fun g ↦ star (witnessZ g), witnessW, fun g ↦ star (witnessW g),
    h4, integral_witnessZ, hZs, integral_witnessW, hWs, ?_⟩
  have hmul_star : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.mul_conj]
    push_cast
    rfl
  have hprod :
      (fun g : Fin 2 → ℝ ↦ witnessZ g * star (witnessZ g) * witnessW g * star (witnessW g)) =
      fun g ↦ ((‖witnessZ g‖ ^ 2 * ‖witnessW g‖ ^ 2 : ℝ) : ℂ) := by
    ext g
    rw [mul_assoc (witnessZ g * star (witnessZ g)), hmul_star (witnessZ g),
      hmul_star (witnessW g), Complex.ofReal_mul]
  rw [hprod, integral_complex_ofReal,
    hasGaussianLaw_witnessPair.integral_normSq_mul_normSq_complex
      integral_witnessZ integral_witnessW,
    integral_normSq_witnessZ, integral_normSq_witnessW, integral_witnessZ_mul_star_witnessW,
    integral_witnessZ_mul_witnessW]
  norm_num

end Witnesses

end ProbabilityTheory
