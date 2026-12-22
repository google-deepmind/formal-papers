/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.GegenbauerCoeff
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Schoenberg's and Chen--Menegatto--Sun's Theorems on Spheres

This file establishes Schoenberg's (1942) and Chen--Menegatto--Sun's (2003) characterizations of
continuous positive-semidefinite and strictly positive-definite zonal kernels
$(ξ, η) \mapsto f(\langle ξ, η \rangle)$ on the unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$
($d \ge 2$), together with real isotropic harmonic polynomials, nodal positivity criteria, and
concrete sharpness witnesses on $\mathbb{S}^2$.

## Main declarations

* `InnerProductSpace.posSemidef_gegenbauerPoly_sphere`,
  `InnerProductSpace.gegenbauerCoeff_nonneg_of_posSemidef_zonal`,
  `InnerProductSpace.posSemidef_zonal_sphere_tfae`,
  `InnerProductSpace.posSemidef_zonal_sphere_iff`: Schoenberg's theorem on $\mathbb{S}^d$.
* `MvPolynomial.isotropicHarmonicRe`, `MvPolynomial.isotropicHarmonicIm`,
  `MvPolynomial.isotropicHarmonicRe_def`, `MvPolynomial.isotropicHarmonicIm_def`,
  `MvPolynomial.isotropicHarmonicRe_zero`, `MvPolynomial.isotropicHarmonicIm_zero`,
  `MvPolynomial.isotropicHarmonicRe_succ`, `MvPolynomial.isotropicHarmonicIm_succ`,
  `MvPolynomial.eval_isotropicHarmonic_complex`,
  `MvPolynomial.isotropicHarmonicRe_mem_harmonicSubmodule`,
  `MvPolynomial.isotropicHarmonicIm_mem_harmonicSubmodule`: real isotropic harmonic polynomials.
* `InnerProductSpace.sum_gegenbauerPoly_eq_zero_iff_forall_harmonicSubmodule`,
  `InnerProductSpace.posDef_zonal_submatrix_of_antipodeFree`,
  `InnerProductSpace.posDef_zonal_submatrix_of_atMostOneAntipodalPair`,
  `InnerProductSpace.not_isStrictlyPosDef_zonal_poly_of_infinite`: harmonic annihilation, nodal
  strict positivity, and polynomial zonal rank obstruction.
* `InnerProductSpace.equatorCircle`, `InnerProductSpace.equatorCircle_def`,
  `InnerProductSpace.equatorCircle_apply_zero`, `InnerProductSpace.equatorCircle_apply_one`,
  `InnerProductSpace.equatorCircle_apply_of_two_le`, `InnerProductSpace.equatorCircle_add_pi`,
  `InnerProductSpace.infinite_even_and_odd_gegenbauerCoeff_of_isStrictlyPosDef_on_equator`,
  `InnerProductSpace.isStrictlyPosDef_zonal_sphere_of_posSemidef_iff`,
  `InnerProductSpace.isStrictlyPosDef_zonal_sphere_iff`: equator-circle necessity and
  Chen--Menegatto--Sun's theorem on $\mathbb{S}^d$.
* `Polynomial.gegenbauerCoeff_exp_pos`, `InnerProductSpace.isStrictlyPosDef_exp_inner_sphere`,
  `InnerProductSpace.posSemidef_cosh_inner_sphere`,
  `Polynomial.infinite_even_gegenbauerCoeff_cosh`,
  `InnerProductSpace.not_isStrictlyPosDef_cosh_inner_sphere`,
  `Polynomial.gegenbauerCoeff_half_neg_two_add_zero`,
  `InnerProductSpace.not_posSemidef_neg_two_add_inner_sphere`,
  `InnerProductSpace.not_isStrictlyPosDef_neg_three_add_exp_inner_sphere`: positive and negative
  witnesses on $\mathbb{S}^2$.

## References

* Martin Buhmann, Yuan Xu, *Positive definite functions on a regular domain*, arXiv:2204.05696
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Nat RealInnerProductSpace Topology

/-! ### Section 1: Schoenberg's theorem (1942) on $\mathbb{S}^d$ ($d \ge 2$) -/

namespace InnerProductSpace

section Schoenberg

private lemma inner_sphere_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ η : sphere (0 : E) 1) : ⟪(ξ : E), (η : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
  change -1 ≤ ⟪(ξ : E), (η : E)⟫ ∧ ⟪(ξ : E), (η : E)⟫ ≤ 1
  rw [← abs_le]
  calc |⟪(ξ : E), (η : E)⟫| ≤ ‖(ξ : E)‖ * ‖(η : E)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [mem_sphere_zero_iff_norm.mp ξ.property, mem_sphere_zero_iff_norm.mp
        η.property, mul_one]

/-- **Schoenberg atom positivity**: for `2 ≤ d` and `n : ℕ`, `(ξ, η) ↦ C_n^{(d-1)/2}(⟪ξ, η⟫)` is
positive semidefinite on $\mathbb{S}^d$. -/
theorem posSemidef_gegenbauerPoly_sphere {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
  set E := EuclideanSpace ℝ (Fin (d + 1))
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hD : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun _ _ ↦ by simp [real_inner_comm],
    fun {ι} _ v x ↦ ?_⟩
  have hq := sum_sphericalGegenbauerPoly_nonneg hD n Finset.univ x (fun i ↦ (v i : E))
    fun i _ ↦ mem_sphere_zero_iff_norm.mp (v i).property
  rw [finrank_euclideanSpace_fin,
    Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ (by omega) n,
    show (((d + 1 : ℕ) : ℝ) - 2) / 2 = lam by dsimp only [lam]; push_cast; ring] at hq
  have hev_pos := Polynomial.eval_one_gegenbauerPoly_pos hlam n
  refine (mul_nonneg hev_pos.le hq).trans_eq ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, star_trivial]
  field_simp [hev_pos.ne']

/-- **Schoenberg necessity**: if `(ξ, η) ↦ f ⟪ξ, η⟫` is positive semidefinite on $\mathbb{S}^d$
($d \ge 2$) and `f` is continuous on `[-1, 1]`, then `0 ≤ gegenbauerCoeff ((d - 1) / 2) f n`. -/
theorem gegenbauerCoeff_nonneg_of_posSemidef_zonal {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hK : Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫))
    (n : ℕ) :
    0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  set E := EuclideanSpace ℝ (Fin (d + 1))
  set S := sphere (0 : E) 1
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  let H : S → S → ℝ := fun ξ η ↦
    f ⟪(ξ : E), (η : E)⟫ * (Polynomial.gegenbauerPoly ℝ lam n).eval ⟪(ξ : E), (η : E)⟫
  have hcont_inner : Continuous (fun p : S × S ↦ ⟪(p.1 : E), (p.2 : E)⟫) :=
    continuous_inner.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hH_cont : Continuous (Function.uncurry H) :=
    (hf.comp_continuous hcont_inner fun p ↦ inner_sphere_mem_Icc p.1 p.2).mul
      ((Polynomial.gegenbauerPoly ℝ lam n).continuous.comp hcont_inner)
  let μS : Measure S := (volume : Measure E).toSphere
  have hμS_eq : μS = ENNReal.ofReal (TauCeti.roundSphereVolume d) •
      TauCeti.Probability.uniformSphereMeasure E :=
    MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure d
  have hfin : IsFiniteMeasure μS := by
    rw [hμS_eq]; exact ⟨by simp⟩
  have hdbl :=
    (hK.hadamard (posSemidef_gegenbauerPoly_sphere hd n)).double_integral_nonneg_of_continuous
      μS hH_cont
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))
      volume (-1) 1 := by
    rw [show ((d : ℝ) - 2) / 2 = lam - 1 / 2 by dsimp only [lam]; ring]
    exact (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam hf).congr
      fun t _ ↦ mul_comm _ _
  have hslice (ξ : S) : ∫ η : S, H ξ η ∂μS =
      TauCeti.roundSphereVolume (d - 1) * Polynomial.gegenbauerNormSq lam n *
        Polynomial.gegenbauerCoeff lam f n := by
    have h := Polynomial.gegenbauerCoeff_eq_integral_toSphere (by omega : 1 ≤ d) ξ hf_int n
    have hc_ne := mul_ne_zero (TauCeti.roundSphereVolume_pos (d - 1)).ne'
      (Polynomial.gegenbauerNormSq_pos hlam n).ne'
    dsimp only [H, μS, lam] at h ⊢
    rw [h, mul_inv_cancel_left₀ hc_ne]
  have hdbl' : 0 ≤ ∫ _ξ : S,
      (TauCeti.roundSphereVolume (d - 1) * Polynomial.gegenbauerNormSq lam n *
        Polynomial.gegenbauerCoeff lam f n) ∂μS :=
    hdbl.trans_eq (integral_congr_ae (ae_of_all _ fun ξ ↦ hslice ξ))
  rw [hμS_eq, integral_smul_measure, integral_const, probReal_univ, one_smul, smul_eq_mul,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le] at hdbl'
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hdbl' (TauCeti.roundSphereVolume_pos d))
    (mul_pos (TauCeti.roundSphereVolume_pos (d - 1)) (Polynomial.gegenbauerNormSq_pos hlam n))

/-- **Schoenberg's Theorem (1942), TFAE** on $\mathbb{S}^d$ ($d \ge 2$). -/
theorem posSemidef_zonal_sphere_tfae {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    List.TFAE
      [Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫),
        ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n,
        ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a n) ∧
          Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1) ∧
          ∀ t ∈ Icc (-1 : ℝ) 1,
            HasSum (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t)
              (f t)] := by
  set E := EuclideanSpace ℝ (Fin (d + 1))
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  tfae_have 1 → 2 := fun hK n ↦ gegenbauerCoeff_nonneg_of_posSemidef_zonal hd hf hK n
  tfae_have 2 → 3 := fun hnn ↦ by
    have hsum := Polynomial.summable_gegenbauerCoeff_mul_eval_one hlam hf hnn
    have habs : Summable (fun n : ℕ ↦
        |Polynomial.gegenbauerCoeff lam f n| * (Polynomial.gegenbauerPoly ℝ lam n).eval 1) :=
      hsum.congr fun n ↦ by rw [abs_of_nonneg (hnn n)]
    exact ⟨Polynomial.gegenbauerCoeff lam f, hnn, hsum, fun t ht ↦
      Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs ht⟩
  tfae_have 3 → 1 := by
    rintro ⟨a, ha_nn, -, hhas⟩
    let Kseq (N : ℕ) (ξ η : sphere (0 : E) 1) : ℝ :=
      ∑ n ∈ Finset.range N, a n * (Polynomial.gegenbauerPoly ℝ lam n).eval ⟪(ξ : E), (η : E)⟫
    have hKseq_psd (N : ℕ) : Matrix.PosSemidef (Kseq N) := by
      induction N with
      | zero =>
        exact TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
          ⟨fun _ _ ↦ by simp [Kseq], fun _ x ↦ by simp [Kseq]⟩
      | succ N ih =>
        have hterm : Matrix.PosSemidef (fun ξ η : sphere (0 : E) 1 ↦
            a N * (Polynomial.gegenbauerPoly ℝ lam N).eval ⟪(ξ : E), (η : E)⟫) := by
          change Matrix.PosSemidef (a N • fun ξ η : sphere (0 : E) 1 ↦
            (Polynomial.gegenbauerPoly ℝ lam N).eval ⟪(ξ : E), (η : E)⟫)
          exact (posSemidef_gegenbauerPoly_sphere hd N).smul (ha_nn N)
        have hsum_eq : Kseq (N + 1) =
            Kseq N + fun ξ η : sphere (0 : E) 1 ↦
              a N * (Polynomial.gegenbauerPoly ℝ lam N).eval ⟪(ξ : E), (η : E)⟫ := by
          ext ξ η; simp [Kseq, Finset.sum_range_succ]
        rw [hsum_eq]
        exact ih.add hterm
    exact Matrix.PosSemidef.of_forall_tendsto hKseq_psd fun ξ η ↦
      (hhas _ (inner_sphere_mem_Icc ξ η)).tendsto_sum_nat
  tfae_finish

/-- **Schoenberg's Theorem (1942), `iff` form** on $\mathbb{S}^d$ ($d \ge 2$). -/
theorem posSemidef_zonal_sphere_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) ↔
      ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n :=
  (posSemidef_zonal_sphere_tfae hd hf).out 1 2

end Schoenberg

end InnerProductSpace

/-! ### Section 2: Isotropic harmonics, nodal positivity, and Chen--Menegatto--Sun (2003) -/

namespace MvPolynomial

section IsotropicHarmonic

/-- Auxiliary pair `(A_n(u, v), B_n(u, v))` computing the real and imaginary parts of
`(\langle u, X \rangle + i \langle v, X \rangle)^n`. -/
def isotropicHarmonicPair {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) :
    ℕ → MvPolynomial (Fin D) ℝ × MvPolynomial (Fin D) ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let p := isotropicHarmonicPair u v n
    let Lu : MvPolynomial (Fin D) ℝ := ∑ i : Fin D, C (u i) * X i
    let Lv : MvPolynomial (Fin D) ℝ := ∑ i : Fin D, C (v i) * X i
    (Lu * p.1 - Lv * p.2, Lu * p.2 + Lv * p.1)

/-- Real-part isotropic polynomial $A_n(u, v) = \mathrm{Re}(\langle u, X \rangle +
i \langle v, X \rangle)^n$. -/
def isotropicHarmonicRe {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    MvPolynomial (Fin D) ℝ :=
  (isotropicHarmonicPair u v n).1

/-- Imaginary-part isotropic polynomial $B_n(u, v) = \mathrm{Im}(\langle u, X \rangle +
i \langle v, X \rangle)^n$. -/
def isotropicHarmonicIm {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    MvPolynomial (Fin D) ℝ :=
  (isotropicHarmonicPair u v n).2

/-- Definitional unfolding of `MvPolynomial.isotropicHarmonicRe`. -/
theorem isotropicHarmonicRe_def {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    isotropicHarmonicRe u v n = (isotropicHarmonicPair u v n).1 := rfl

/-- Definitional unfolding of `MvPolynomial.isotropicHarmonicIm`. -/
theorem isotropicHarmonicIm_def {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    isotropicHarmonicIm u v n = (isotropicHarmonicPair u v n).2 := rfl

@[simp, grind =]
theorem isotropicHarmonicRe_zero {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) :
    isotropicHarmonicRe u v 0 = 1 := rfl

@[simp, grind =]
theorem isotropicHarmonicIm_zero {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) :
    isotropicHarmonicIm u v 0 = 0 := rfl

@[simp, grind =]
theorem isotropicHarmonicRe_succ {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    isotropicHarmonicRe u v (n + 1) =
      (∑ i : Fin D, C (u i) * X i) * isotropicHarmonicRe u v n -
        (∑ i : Fin D, C (v i) * X i) * isotropicHarmonicIm u v n := rfl

@[simp, grind =]
theorem isotropicHarmonicIm_succ {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    isotropicHarmonicIm u v (n + 1) =
      (∑ i : Fin D, C (u i) * X i) * isotropicHarmonicIm u v n +
        (∑ i : Fin D, C (v i) * X i) * isotropicHarmonicRe u v n := rfl

/-- Complex evaluation identity: `eval x A_n + i * eval x B_n = (⟪u, x⟫ + i * ⟪v, x⟫) ^ n`. -/
theorem eval_isotropicHarmonic_complex {D : ℕ} (u v x : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    ((eval x (isotropicHarmonicRe u v n) : ℝ) : ℂ) +
        Complex.I * ((eval x (isotropicHarmonicIm u v n) : ℝ) : ℂ) =
      (((⟪u, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪v, x⟫ : ℝ) : ℂ)) ^ n := by
  have hlin (w : EuclideanSpace ℝ (Fin D)) :
      eval x (∑ i : Fin D, C (w i) * X i) = ⟪w, x⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [isotropicHarmonicRe_succ, isotropicHarmonicIm_succ, map_sub, map_add, map_mul,
      hlin, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, pow_succ']
    rw [← ih]
    linear_combination
      (-(⟪v, x⟫ : ℂ) * (eval x (isotropicHarmonicIm u v m) : ℂ)) * Complex.I_sq

private lemma pderiv_isotropicHarmonic {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ)
    (i : Fin D) :
    pderiv i (isotropicHarmonicRe u v (n + 1)) =
        ((n + 1 : ℕ) : MvPolynomial (Fin D) ℝ) *
          (C (u i) * isotropicHarmonicRe u v n - C (v i) * isotropicHarmonicIm u v n) ∧
      pderiv i (isotropicHarmonicIm u v (n + 1)) =
        ((n + 1 : ℕ) : MvPolynomial (Fin D) ℝ) *
          (C (u i) * isotropicHarmonicIm u v n + C (v i) * isotropicHarmonicRe u v n) := by
  have hpL (w : EuclideanSpace ℝ (Fin D)) :
      pderiv i (∑ j : Fin D, C (w j) * X j) = C (w i) := by
    simp [map_sum, pderiv_X, Pi.single_apply]
  induction n with
  | zero => simp [hpL]
  | succ m ih =>
    obtain ⟨ihRe, ihIm⟩ := ih
    constructor
    · rw [isotropicHarmonicRe_succ, map_sub, Derivation.leibniz, Derivation.leibniz,
        hpL u, hpL v, ihRe, ihIm]
      simp only [smul_eq_mul, isotropicHarmonicRe_succ, isotropicHarmonicIm_succ, Nat.cast_add,
        Nat.cast_one]
      ring
    · rw [isotropicHarmonicIm_succ, map_add, Derivation.leibniz, Derivation.leibniz,
        hpL u, hpL v, ihRe, ihIm]
      simp only [smul_eq_mul, isotropicHarmonicRe_succ, isotropicHarmonicIm_succ, Nat.cast_add,
        Nat.cast_one]
      ring

private lemma isHomogeneous_isotropicHarmonic {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    (isotropicHarmonicRe u v n).IsHomogeneous n ∧
      (isotropicHarmonicIm u v n).IsHomogeneous n := by
  have hL (w : EuclideanSpace ℝ (Fin D)) : (∑ i : Fin D, C (w i) * X i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (isHomogeneous_C _ (w i)).mul (isHomogeneous_X ℝ i)
  induction n with
  | zero =>
    rw [isotropicHarmonicRe_zero, isotropicHarmonicIm_zero]
    exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ 0⟩
  | succ m ih =>
    rw [isotropicHarmonicRe_succ, isotropicHarmonicIm_succ, Nat.add_comm]
    exact ⟨((hL u).mul ih.1).sub ((hL v).mul ih.2), ((hL u).mul ih.2).add ((hL v).mul ih.1)⟩

private lemma laplacian_isotropicHarmonic_eq_zero {D : ℕ} {u v : EuclideanSpace ℝ (Fin D)}
    (hnorm : ‖u‖ = ‖v‖) (horth : ⟪u, v⟫ = 0) (n : ℕ) :
    laplacian (isotropicHarmonicRe u v n) = 0 ∧ laplacian (isotropicHarmonicIm u v n) = 0 := by
  have hsq : ∑ i : Fin D, u i ^ 2 = ∑ i : Fin D, v i ^ 2 := by
    have hu : ‖u‖ ^ 2 = ∑ i : Fin D, u i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u
    have hv : ‖v‖ ^ 2 = ∑ i : Fin D, v i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq v
    rw [← hu, ← hv, hnorm]
  have huv : ∑ i : Fin D, u i * v i = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
  rcases n with _ | _ | m
  · simp [laplacian_apply]
  · have hp1 (i : Fin D) := pderiv_isotropicHarmonic u v 0 i
    simp only [isotropicHarmonicRe_zero, isotropicHarmonicIm_zero, mul_one, mul_zero, sub_zero,
      zero_add, Nat.cast_one, one_mul] at hp1
    constructor <;> rw [laplacian_apply]
    · simp_rw [(hp1 _).1, pderiv_C, Finset.sum_const_zero]
    · simp_rw [(hp1 _).2, pderiv_C, Finset.sum_const_zero]
  · have hconst (i : Fin D) : pderiv i (((m + 2 : ℕ) : MvPolynomial (Fin D) ℝ)) = 0 := by
      rw [← C_eq_natCast, pderiv_C]
    have h2Re (i : Fin D) :
        pderiv i (pderiv i (isotropicHarmonicRe u v (m + 2))) =
          ((m + 2 : ℕ) : MvPolynomial (Fin D) ℝ) * ((m + 1 : ℕ) : MvPolynomial (Fin D) ℝ) *
            ((C (u i ^ 2) - C (v i ^ 2)) * isotropicHarmonicRe u v m -
              C (2 * (u i * v i)) * isotropicHarmonicIm u v m) := by
      rw [(pderiv_isotropicHarmonic u v (m + 1) i).1, Derivation.leibniz, hconst i, smul_zero,
        add_zero, smul_eq_mul, map_sub, pderiv_C_mul, pderiv_C_mul,
        (pderiv_isotropicHarmonic u v m i).1, (pderiv_isotropicHarmonic u v m i).2]
      simp only [map_pow, map_mul, map_ofNat]; ring
    have h2Im (i : Fin D) :
        pderiv i (pderiv i (isotropicHarmonicIm u v (m + 2))) =
          ((m + 2 : ℕ) : MvPolynomial (Fin D) ℝ) * ((m + 1 : ℕ) : MvPolynomial (Fin D) ℝ) *
            ((C (u i ^ 2) - C (v i ^ 2)) * isotropicHarmonicIm u v m +
              C (2 * (u i * v i)) * isotropicHarmonicRe u v m) := by
      rw [(pderiv_isotropicHarmonic u v (m + 1) i).2, Derivation.leibniz, hconst i, smul_zero,
        add_zero, smul_eq_mul, map_add, pderiv_C_mul, pderiv_C_mul,
        (pderiv_isotropicHarmonic u v m i).1, (pderiv_isotropicHarmonic u v m i).2]
      simp only [map_pow, map_mul, map_ofNat]; ring
    have hsqC : (∑ i : Fin D, (C (u i ^ 2) - C (v i ^ 2) : MvPolynomial (Fin D) ℝ)) = 0 := by
      simp_rw [← map_sub, ← map_sum, Finset.sum_sub_distrib, hsq, sub_self, map_zero]
    have huvC : (∑ i : Fin D, (C (2 * (u i * v i)) : MvPolynomial (Fin D) ℝ)) = 0 := by
      simp_rw [← map_sum, ← Finset.mul_sum, huv, mul_zero, map_zero]
    constructor
    · rw [laplacian_apply]
      simp_rw [h2Re, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsqC, huvC,
        zero_mul, sub_self, mul_zero]
    · rw [laplacian_apply]
      simp_rw [h2Im, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsqC, huvC,
        zero_mul, add_zero, mul_zero]

/-- Whenever `‖u‖ = ‖v‖` and `⟪u, v⟫ = 0`, `isotropicHarmonicRe u v n` is a homogeneous
harmonic polynomial of degree `n`. -/
theorem isotropicHarmonicRe_mem_harmonicSubmodule {D : ℕ} {u v : EuclideanSpace ℝ (Fin D)}
    (hnorm : ‖u‖ = ‖v‖) (horth : ⟪u, v⟫ = 0) (n : ℕ) :
    isotropicHarmonicRe u v n ∈ harmonicSubmodule (Fin D) ℝ n :=
  mem_harmonicSubmodule_iff.mpr
    ⟨(isHomogeneous_isotropicHarmonic u v n).1,
      (laplacian_isotropicHarmonic_eq_zero hnorm horth n).1⟩

/-- Whenever `‖u‖ = ‖v‖` and `⟪u, v⟫ = 0`, `isotropicHarmonicIm u v n` is a homogeneous
harmonic polynomial of degree `n`. -/
theorem isotropicHarmonicIm_mem_harmonicSubmodule {D : ℕ} {u v : EuclideanSpace ℝ (Fin D)}
    (hnorm : ‖u‖ = ‖v‖) (horth : ⟪u, v⟫ = 0) (n : ℕ) :
    isotropicHarmonicIm u v n ∈ harmonicSubmodule (Fin D) ℝ n :=
  mem_harmonicSubmodule_iff.mpr
    ⟨(isHomogeneous_isotropicHarmonic u v n).2,
      (laplacian_isotropicHarmonic_eq_zero hnorm horth n).2⟩

end IsotropicHarmonic

end MvPolynomial

namespace InnerProductSpace

section ChenMenegattoSun

/-- **Harmonic annihilation characterization**: on $\mathbb{S}^d$ ($d \ge 2$), the degree-`n`
Gegenbauer quadratic form on `ξ : Fin N → 𝕊^d` with weights `c : Fin N → ℝ` vanishes if and only if
`∑ j, c j • δ_{ξ j}` annihilates every homogeneous harmonic polynomial of degree `n`. -/
theorem sum_gegenbauerPoly_eq_zero_iff_forall_harmonicSubmodule {d N : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (c : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, c i * c j *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
          ⟪(ξ i : EuclideanSpace ℝ (Fin (d + 1))), (ξ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0) ↔
      ∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n,
        ∑ j : Fin N, c j * MvPolynomial.eval (ξ j : EuclideanSpace ℝ (Fin (d + 1))) Q = 0 := by
  set κ : ℝ := (2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ_pos : 0 < κ := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  let Z : MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) n :=
    ∑ i : Fin N, c i • MvPolynomial.sphericalHarmonicEquivLp n (MvPolynomial.zonalHarmonic n (ξ i))
  have hinner_Y (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) n) :
      ⟪Z, MvPolynomial.sphericalHarmonicEquivLp n Y⟫ = ∑ j : Fin N, c j * Y.val (ξ j) := by
    simp only [Z, sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic]
  have hnorm_Z : ⟪Z, Z⟫ = κ * ∑ i : Fin N, ∑ j : Fin N, c i * c j *
      (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval ⟪(ξ i).val, (ξ j).val⟫ := by
    simp only [Z, inner_sum]
    calc ∑ j : Fin N, ⟪∑ i : Fin N, c i • MvPolynomial.sphericalHarmonicEquivLp n
            (MvPolynomial.zonalHarmonic n (ξ i)),
            c j • MvPolynomial.sphericalHarmonicEquivLp n (MvPolynomial.zonalHarmonic n (ξ j))⟫
        = ∑ j : Fin N, c j * (∑ i : Fin N, c i *
            (MvPolynomial.zonalHarmonic n (ξ j)).val (ξ i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right, hinner_Y]
      _ = ∑ j : Fin N, ∑ i : Fin N, c j * (c i * (MvPolynomial.zonalHarmonic n (ξ j)).val (ξ i)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, ∑ j : Fin N, c j * (c i * (MvPolynomial.zonalHarmonic n (ξ j)).val (ξ i)) :=
          Finset.sum_comm
      _ = κ * ∑ i : Fin N, ∑ j : Fin N, c i * c j *
            (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval ⟪(ξ i).val, (ξ j).val⟫ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MvPolynomial.zonalHarmonic_fin_succ_apply hd n (ξ j) (ξ i),
            real_inner_comm (ξ j).val (ξ i).val]
          dsimp only [κ]; ring
  constructor
  · intro hsum Q hQ
    have hZ0 : Z = 0 := inner_self_eq_zero.mp (by rw [hnorm_Z, hsum, mul_zero])
    let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) n :=
      ⟨MvPolynomial.sphereEval Q, MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨Q, hQ, rfl⟩⟩
    have h := hinner_Y Y
    rw [hZ0, inner_zero_left] at h
    simpa [Y, MvPolynomial.sphereEval_apply] using h.symm
  · intro hvan
    have hZ0 : Z = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      obtain ⟨Y, hY⟩ := (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) n).surjective Z
      obtain ⟨Q, hQ, hYQ⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.property
      calc ⟪Z, Z⟫ = ⟪Z, MvPolynomial.sphericalHarmonicEquivLp n Y⟫ := by rw [hY]
        _ = ∑ j : Fin N, c j * Y.val (ξ j) := hinner_Y Y
        _ = ∑ j : Fin N, c j * MvPolynomial.eval (ξ j : EuclideanSpace ℝ (Fin (d + 1))) Q := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [← hYQ, MvPolynomial.sphereEval_apply, Algebra.algebraMap_self,
            RingHom.id_apply]
        _ = 0 := hvan Q hQ
    rw [hZ0, inner_zero_left] at hnorm_Z
    exact (mul_eq_zero.mp hnorm_Z.symm).resolve_left hκ_pos.ne'

private lemma exists_decay_bound_of_pole {d N : ℕ} (hd : 2 ≤ d)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (c : Fin N → ℝ) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧
      ((∀ j : Fin N, (ξ j).val ≠ e.val → (ξ j).val ≠ -e.val → c j = 0) → ∀ n : ℕ, R n = 0) ∧
      ∀ n : ℕ,
        (∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n,
          ∑ j : Fin N, c j * MvPolynomial.eval (ξ j).val Q = 0) →
        |(∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (ξ j).val = e.val), c j) +
            (-1 : ℝ) ^ n * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (ξ j).val = -e.val), c j)| ≤
          R n := by
  classical
  set E := EuclideanSpace ℝ (Fin (d + 1))
  have he_norm : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have he_ne_zero : (e : E) ≠ 0 := fun h0 ↦ by simp [h0] at he_norm
  set W : Submodule ℝ E := (ℝ ∙ (e : E))ᗮ
  have hfinW : 2 ≤ Module.finrank ℝ W := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e : E))
    rw [finrank_span_singleton he_ne_zero, finrank_euclideanSpace_fin] at hsum
    change 1 + Module.finrank ℝ W = d + 1 at hsum
    omega
  let ob := stdOrthonormalBasis ℝ W
  let b₁ : E := (ob ⟨0, by omega⟩ : E)
  let b₂ : E := (ob ⟨1, by omega⟩ : E)
  have hb₁_norm : ‖b₁‖ = 1 := by simp [b₁, Submodule.norm_coe, ob.orthonormal.1]
  have hb₂_norm : ‖b₂‖ = 1 := by simp [b₂, Submodule.norm_coe, ob.orthonormal.1]
  have hb₁₂ : ⟪b₁, b₂⟫ = 0 :=
    ob.orthonormal.2 (show (⟨0, by omega⟩ : Fin (Module.finrank ℝ W)) ≠ ⟨1, by omega⟩ by simp)
  have heb₁ : ⟪(e : E), b₁⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ob ⟨0, by omega⟩).property
  have heb₂ : ⟪(e : E), b₂⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ob ⟨1, by omega⟩).property
  let Frest : Finset (Fin N) :=
    Finset.univ.filter fun j : Fin N ↦ (ξ j : E) ≠ (e : E) ∧ (ξ j : E) ≠ -(e : E)
  let w (j : Fin N) : E := (ξ j : E) - ⟪(e : E), (ξ j : E)⟫ • (e : E)
  have hw_ne {j : Fin N} (hj : j ∈ Frest) : w j ≠ 0 := by
    obtain ⟨hne1, hne2⟩ := (Finset.mem_filter.mp hj).2
    intro hw0
    have hξ_eq : (ξ j : E) = ⟪(e : E), (ξ j : E)⟫ • (e : E) := sub_eq_zero.mp hw0
    have hnorm1 : |⟪(e : E), (ξ j : E)⟫| = 1 := by
      have h := (congrArg norm hξ_eq).symm
      rwa [mem_sphere_zero_iff_norm.mp (ξ j).property, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs] at h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm1 with h1 | hm1
    · exact hne1 (by rw [hξ_eq, h1, one_smul])
    · exact hne2 (by rw [hξ_eq, hm1, neg_one_smul])
  let vvec (t : ℝ) : E :=
    ((1 - t ^ 2) / (1 + t ^ 2)) • b₁ + ((2 * t) / (1 + t ^ 2)) • b₂
  have hv_norm (t : ℝ) : ‖vvec t‖ = 1 := by
    have hsq : ‖vvec t‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hb₁₂, mul_zero, mul_zero, mul_zero,
        add_zero, norm_smul, norm_smul, hb₁_norm, hb₂_norm, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]; ring
    nlinarith [norm_nonneg (vvec t)]
  have hev_orth (t : ℝ) : ⟪(e : E), vvec t⟫ = 0 := by
    simp [vvec, inner_add_right, inner_smul_right, heb₁, heb₂]
  have hbad_sub {j : Fin N} (hj : j ∈ Frest) :
      {t : ℝ | 0 < t ∧ |⟪vvec t, w j⟫| = ‖w j‖}.Subsingleton := by
    rintro t₁ ⟨ht₁_pos, ht₁_eq⟩ t₂ ⟨ht₂_pos, ht₂_eq⟩
    have hcol {t : ℝ} (ht : |⟪vvec t, w j⟫| = ‖w j‖) : w j = ⟪vvec t, w j⟫ • vvec t := by
      have hsq : ‖w j - ⟪vvec t, w j⟫ • vvec t‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (w j) (vvec t), norm_smul,
          hv_norm t, mul_one, Real.norm_eq_abs, sq_abs]
        have hsq1 : ⟪w j, vvec t⟫ ^ 2 = ‖w j‖ ^ 2 := by
          calc ⟪w j, vvec t⟫ ^ 2 = ⟪vvec t, w j⟫ ^ 2 := by rw [real_inner_comm]
            _ = |⟪vvec t, w j⟫| ^ 2 := (sq_abs _).symm
            _ = ‖w j‖ ^ 2 := by rw [ht]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hc1 : w j = ⟪vvec t₁, w j⟫ • vvec t₁ := hcol ht₁_eq
    have hc2 : w j = ⟪vvec t₂, w j⟫ • vvec t₂ := hcol ht₂_eq
    have habs_eq : |⟪vvec t₁, w j⟫| = |⟪vvec t₂, w j⟫| := ht₁_eq.trans ht₂_eq.symm
    have hc_ne : ⟪vvec t₁, w j⟫ ≠ 0 := fun h0 ↦ hw_ne hj (by rw [hc1, h0, zero_smul])
    have hv_pm : vvec t₁ = vvec t₂ ∨ vvec t₁ = -vvec t₂ := by
      rcases abs_eq_abs.mp habs_eq with hpos | hneg
      · left; exact smul_right_injective E hc_ne (by
          calc ⟪vvec t₁, w j⟫ • vvec t₁ = w j := hc1.symm
            _ = ⟪vvec t₂, w j⟫ • vvec t₂ := hc2
            _ = ⟪vvec t₁, w j⟫ • vvec t₂ := by rw [← hpos])
      · right; exact smul_right_injective E hc_ne (by
          calc ⟪vvec t₁, w j⟫ • vvec t₁ = w j := hc1.symm
            _ = ⟪vvec t₂, w j⟫ • vvec t₂ := hc2
            _ = ⟪vvec t₁, w j⟫ • (-vvec t₂) := by
              rw [hneg, neg_smul, smul_neg, neg_neg])
    rcases hv_pm with heq | hneq
    · have h1 := congrArg (⟪b₁, ·⟫) heq
      simp only [vvec, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hb₁_norm,
        hb₁₂, one_pow, mul_one, mul_zero, add_zero] at h1
      have hsq_eq : t₁ ^ 2 = t₂ ^ 2 := by
        field_simp [show (1 + t₁ ^ 2 : ℝ) ≠ 0 by positivity,
          show (1 + t₂ ^ 2 : ℝ) ≠ 0 by positivity] at h1
        linarith
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq]
    · exfalso
      have h2 := congrArg (⟪b₂, ·⟫) hneq
      have hb21 : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm]; exact hb₁₂
      simp only [vvec, inner_neg_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hb₂_norm, hb21, one_pow, mul_one, mul_zero, zero_add] at h2
      have hp1 : 0 < (2 * t₁) / (1 + t₁ ^ 2) := by positivity
      have hp2 : 0 < (2 * t₂) / (1 + t₂ ^ 2) := by positivity
      linarith
  let Tcand : Finset ℝ := (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℝ) + 1)
  have hTcard : Tcand.card = N + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective this), Finset.card_range]
  let Tbad : Finset ℝ := Frest.biUnion fun j ↦
    if hj : j ∈ Frest then Tcand.filter (fun t ↦ |⟪vvec t, w j⟫| = ‖w j‖) else ∅
  have hTbad_card : Tbad.card ≤ N := by
    calc Tbad.card ≤ ∑ j ∈ Frest,
            (if hj : j ∈ Frest then Tcand.filter (fun t ↦ |⟪vvec t, w j⟫| = ‖w j‖) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Frest, 1 := Finset.sum_le_sum fun j hj ↦ by
          rw [dite_eq_left hj]
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          obtain ⟨haT, ha_eq⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbT, hb_eq⟩ := Finset.mem_filter.mp hb
          obtain ⟨ka, -, rfl⟩ := Finset.mem_image.mp haT
          obtain ⟨kb, -, rfl⟩ := Finset.mem_image.mp hbT
          exact hbad_sub hj ⟨by positivity, ha_eq⟩ ⟨by positivity, hb_eq⟩
      _ = Frest.card := by simp
      _ ≤ Fintype.card (Fin N) := Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : Tbad.card < Tcand.card)
  set v : E := vvec t₀
  have hve : ⟪v, (e : E)⟫ = 0 := by rw [real_inner_comm]; exact hev_orth t₀
  let z (j : Fin N) : ℂ := ((⟪(e : E), (ξ j : E)⟫ : ℝ) : ℂ) + Complex.I * ((⟪v, (ξ j : E)⟫ : ℝ) : ℂ)
  have hz_lt_one {j : Fin N} (hj : j ∈ Frest) : ‖z j‖ < 1 := by
    have hnot_eq : |⟪v, w j⟫| ≠ ‖w j‖ := fun heq ↦ ht₀_not (Finset.mem_biUnion.mpr
      ⟨j, hj, by rw [dite_eq_left hj]; exact Finset.mem_filter.mpr ⟨ht₀_mem, heq⟩⟩)
    have hlt_w : |⟪v, w j⟫| < ‖w j‖ :=
      lt_of_le_of_ne ((abs_real_inner_le_norm v (w j)).trans_eq (by rw [hv_norm t₀, one_mul]))
        hnot_eq
    have hvw : ⟪v, (ξ j : E)⟫ = ⟪v, w j⟫ := by
      simp [w, inner_sub_right, inner_smul_right, hve]
    have hw_pyth : ⟪(e : E), (ξ j : E)⟫ ^ 2 + ‖w j‖ ^ 2 = 1 := calc
      ⟪(e : E), (ξ j : E)⟫ ^ 2 + ‖w j‖ ^ 2 = ‖(ξ j : E)‖ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (ξ j : E) (e : E), norm_smul,
          he_norm, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      _ = 1 := by rw [mem_sphere_zero_iff_norm.mp (ξ j).property, one_pow]
    have hcsq : ‖z j‖ ^ 2 = ⟪(e : E), (ξ j : E)⟫ ^ 2 + ⟪v, w j⟫ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [z, hvw, Complex.normSq_apply, sq]
    have hlt_sq : ⟪v, w j⟫ ^ 2 < ‖w j‖ ^ 2 := by
      rw [← sq_abs ⟪v, w j⟫, ← sq_abs ‖w j‖, abs_norm]
      exact sq_lt_sq.mpr (by rwa [abs_abs, abs_norm])
    nlinarith [norm_nonneg (z j)]
  let R (n : ℕ) : ℝ := ∑ j ∈ Frest, |c j| * ‖z j‖ ^ n
  have hR_tend : Tendsto R atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ j ∈ Frest, |c j| * 0 by simp]
    exact tendsto_finsetSum Frest fun j hj ↦
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hz_lt_one hj)).const_mul |c j|
  refine ⟨R, hR_tend, fun hzero n ↦ Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      rw [hzero j h1 h2, abs_zero, zero_mul], fun n hvan ↦ ?_⟩
  have hRe := hvan _ (MvPolynomial.isotropicHarmonicRe_mem_harmonicSubmodule
    (he_norm.trans (hv_norm t₀).symm) (hev_orth t₀) n)
  have hIm := hvan _ (MvPolynomial.isotropicHarmonicIm_mem_harmonicSubmodule
    (he_norm.trans (hv_norm t₀).symm) (hev_orth t₀) n)
  have hsum_c : ∑ j : Fin N, (c j : ℂ) * z j ^ n = 0 := by
    have hiso (j : Fin N) := MvPolynomial.eval_isotropicHarmonic_complex (e : E) v (ξ j : E) n
    have hsplit : ∑ j : Fin N, (c j : ℂ) * z j ^ n =
        ((∑ j : Fin N, c j * MvPolynomial.eval (ξ j : E)
            (MvPolynomial.isotropicHarmonicRe (e : E) v n) : ℝ) : ℂ) +
          Complex.I * ((∑ j : Fin N, c j * MvPolynomial.eval (ξ j : E)
            (MvPolynomial.isotropicHarmonicIm (e : E) v n) : ℝ) : ℂ) := by
      simp_rw [z, ← hiso, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hRe, hIm]; simp
  let Fpos := Finset.univ.filter (fun j : Fin N ↦ (ξ j : E) = (e : E))
  let Fneg := Finset.univ.filter (fun j : Fin N ↦ (ξ j : E) = -(e : E))
  have he_ne_neg : (e : E) ≠ -(e : E) := fun h ↦ by
    have h0 : ‖(e : E) + (e : E)‖ = 0 := by rw [← sub_neg_eq_add, sub_eq_zero.mpr h, norm_zero]
    rw [← two_smul ℝ (e : E), norm_smul, he_norm] at h0; norm_num at h0
  have hdisj12 : Disjoint Fpos Fneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    he_ne_neg (h1.symm.trans h2)
  have hdisj_rest : Disjoint (Fpos ∪ Fneg) Frest := Finset.disjoint_left.mpr fun j hj hr ↦ by
    rcases Finset.mem_union.mp hj with h1 | h2
    · exact (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp h1).2
    · exact (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp h2).2
  have hunion : Fpos ∪ Fneg ∪ Frest = Finset.univ := by
    ext j; simp only [Fpos, Fneg, Frest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; tauto
  rw [← hunion, Finset.sum_union hdisj_rest, Finset.sum_union hdisj12] at hsum_c
  have hz_pos : ∑ j ∈ Fpos, (c j : ℂ) * z j ^ n = ((∑ j ∈ Fpos, c j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hje : (ξ j : E) = (e : E) := (Finset.mem_filter.mp hj).2
    have hzj : z j = 1 := by simp [z, hje, he_norm, hve]
    rw [hzj, one_pow, mul_one]
  have hz_neg : ∑ j ∈ Fneg, (c j : ℂ) * z j ^ n =
      (((-1 : ℝ) ^ n * ∑ j ∈ Fneg, c j : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hje : (ξ j : E) = -(e : E) := (Finset.mem_filter.mp hj).2
    have hzj : z j = -1 := by simp [z, hje, he_norm, hve]
    rw [hzj, mul_comm]
  rw [hz_pos, hz_neg, ← Complex.ofReal_add] at hsum_c
  have hnorm_eq := congrArg norm (eq_neg_of_add_eq_zero_left hsum_c)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm_eq
  rw [hnorm_eq]
  refine (norm_sum_le Frest _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]

private lemma gegenbauerCoeff_vanish_of_quadForm_eq_zero {d N : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (c : Fin N → ℝ)
    (hquad : ∑ i : Fin N, ∑ j : Fin N, c i * f ⟪(ξ i).val, (ξ j).val⟫ * c j = 0)
    {n : ℕ} (hn_pos : 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    ∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n,
      ∑ j : Fin N, c j * MvPolynomial.eval (ξ j).val Q = 0 := by
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have habs : Summable (fun k : ℕ ↦
      |Polynomial.gegenbauerCoeff lam f k| * (Polynomial.gegenbauerPoly ℝ lam k).eval 1) :=
    (Polynomial.summable_gegenbauerCoeff_mul_eval_one hlam hf hnn).congr fun k ↦ by
      rw [abs_of_nonneg (hnn k)]
  let q (k : ℕ) : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    c i * c j * (Polynomial.gegenbauerPoly ℝ lam k).eval ⟪(ξ i).val, (ξ j).val⟫
  have hq_nn (k : ℕ) : 0 ≤ q k :=
    ((TauCeti.posSemidef_iff_finite_sum.mp (posSemidef_gegenbauerPoly_sphere hd k)).2 ξ c).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [star_trivial]; ring)
  have hhas_quad : HasSum (fun k : ℕ ↦ Polynomial.gegenbauerCoeff lam f k * q k)
      (∑ i : Fin N, ∑ j : Fin N, c i * f ⟪(ξ i).val, (ξ j).val⟫ * c j) := by
    have hfin := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
      hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs
            (inner_sphere_mem_Icc (ξ i) (ξ j))).mul_left (c i * c j)
    have hsum_eq : (∑ i : Fin N, ∑ j : Fin N, c i * (c j * f ⟪(ξ i).val, (ξ j).val⟫)) =
        ∑ i : Fin N, ∑ j : Fin N, c i * f ⟪(ξ i).val, (ξ j).val⟫ * c j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq] at hfin
    refine hfin.congr_fun fun k ↦ ?_
    dsimp only [q]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad] at hhas_quad
  have hterm_zero : Polynomial.gegenbauerCoeff lam f n * q n = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (mul_nonneg (hnn n) (hq_nn n)) (Ne.symm hne)
    linarith [hhas_quad.summable.le_tsum n fun k _ ↦ mul_nonneg (hnn k) (hq_nn k),
      hhas_quad.tsum_eq]
  exact (sum_gegenbauerPoly_eq_zero_iff_forall_harmonicSubmodule hd n ξ c).mp
    ((mul_eq_zero.mp hterm_zero).resolve_left hn_pos.ne')

private lemma eq_zero_of_abs_le_tendsto_zero {α : ℝ} {R : ℕ → ℝ} {S : Set ℕ}
    (hR : Tendsto R atTop (𝓝 0)) (hS : S.Infinite) (hle : ∀ n ∈ S, |α| ≤ R n) : α = 0 := by
  by_contra hne
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hR |α| (abs_pos.mpr hne)
  obtain ⟨n, hnS, hn_gt⟩ := hS.exists_gt M₀
  have hd_lt := hM₀ n hn_gt.le
  rw [Real.dist_eq, sub_zero] at hd_lt
  linarith [hle n hnS, le_abs_self (R n)]

private lemma sum_filter_eq_pole {d N : ℕ}
    {ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} (hξ : Function.Injective ξ)
    (c : Fin N → ℝ) (i₀ : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (ξ j).val = (ξ i₀).val), c j) = c i₀ := by
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ (ξ j).val = (ξ i₀).val) = {i₀} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ hξ (Subtype.ext h), fun h ↦ by subst h; rfl⟩
  rw [hfilt, Finset.sum_singleton]

private lemma posDef_zonal_of_quadForm_imp_zero {d N : ℕ} {f : ℝ → ℝ}
    (hpsd : Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫))
    (ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (himp : ∀ c : Fin N → ℝ,
      (∑ i : Fin N, ∑ j : Fin N, c i * f ⟪(ξ i).val, (ξ j).val⟫ * c j = 0) → c = 0) :
    (Matrix.of fun i j : Fin N ↦ f ⟪(ξ i).val, (ξ j).val⟫).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [real_inner_comm], fun c hc ↦ ?_⟩
  refine lt_of_le_of_ne ((hpsd.submatrix ξ).dotProduct_mulVec_nonneg c) fun h0 ↦ hc (himp c ?_)
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using
    h0.symm

/-- **Antipode-free nodal strict positivity**: on $\mathbb{S}^d$ ($d \ge 2$), if `f` is continuous
on `[-1, 1]` with nonnegative Fourier--Gegenbauer coefficients and `{n | 0 < a_n}.Infinite`, then
every injective antipode-free configuration `ξ : Fin N → 𝕊^d` has a positive-definite nodal
matrix. -/
theorem posDef_zonal_submatrix_of_antipodeFree {d N : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (hinf : {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite)
    {ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} (hξ : Function.Injective ξ)
    (hanti : ∀ i j : Fin N, (ξ i).val ≠ -(ξ j).val) :
    (Matrix.of fun i j : Fin N ↦ f ⟪(ξ i).val, (ξ j).val⟫).PosDef := by
  refine posDef_zonal_of_quadForm_imp_zero ((posSemidef_zonal_sphere_iff hd hf).mpr hnn) ξ
    fun c hquad ↦ ?_
  funext i₀
  obtain ⟨R, hR_tend, -, hR_bound⟩ := exists_decay_bound_of_pole hd (ξ i₀) ξ c
  have hneg0 : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (ξ j).val = -(ξ i₀).val), c j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ False.elim (hanti j i₀ (Finset.mem_filter.mp hj).2)
  refine eq_zero_of_abs_le_tendsto_zero hR_tend hinf fun n hn ↦ ?_
  have hle := hR_bound n (gegenbauerCoeff_vanish_of_quadForm_eq_zero hd hf hnn ξ c hquad hn)
  rwa [sum_filter_eq_pole hξ c i₀, hneg0, mul_zero, add_zero] at hle

/-- **Single-antipodal-pair nodal strict positivity**: on $\mathbb{S}^d$ ($d \ge 2$), if `f` is
continuous on `[-1, 1]` with nonnegative Fourier--Gegenbauer coefficients, `{n | 0 < a_n}.Infinite`,
at least one positive even coefficient, and at least one positive odd coefficient, then every
injective configuration `ξ : Fin N → 𝕊^d` containing at most one antipodal pair `±e` has a
positive-definite nodal matrix. -/
theorem posDef_zonal_submatrix_of_atMostOneAntipodalPair {d N : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (hinf : {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite)
    (heven : ∃ n : ℕ, Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (hodd : ∃ n : ℕ, Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} (hξ : Function.Injective ξ)
    (hanti : ∀ i j : Fin N, (ξ i).val = -(ξ j).val → (ξ i).val = e.val ∨ (ξ i).val = -e.val) :
    (Matrix.of fun i j : Fin N ↦ f ⟪(ξ i).val, (ξ j).val⟫).PosDef := by
  refine posDef_zonal_of_quadForm_imp_zero ((posSemidef_zonal_sphere_iff hd hf).mpr hnn) ξ
    fun c hquad ↦ ?_
  have hrest_zero (j : Fin N) (hj1 : (ξ j).val ≠ e.val) (hj2 : (ξ j).val ≠ -e.val) : c j = 0 := by
    obtain ⟨R, hR_tend, -, hR_bound⟩ := exists_decay_bound_of_pole hd (ξ j) ξ c
    have hneg0 : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (ξ k).val = -(ξ j).val), c k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ False.elim <| (hanti j k
        (by rw [(Finset.mem_filter.mp hk).2, neg_neg])).elim hj1 hj2
    refine eq_zero_of_abs_le_tendsto_zero hR_tend hinf fun n hn ↦ ?_
    have hle := hR_bound n (gegenbauerCoeff_vanish_of_quadForm_eq_zero hd hf hnn ξ c hquad hn)
    rwa [sum_filter_eq_pole hξ c j, hneg0, mul_zero, add_zero] at hle
  obtain ⟨R, -, hR_zero, hR_bound⟩ := exists_decay_bound_of_pole hd e ξ c
  obtain ⟨ne, hne_ev, hne_pos⟩ := heven
  obtain ⟨no, hno_od, hno_pos⟩ := hodd
  have hle_e := hR_bound ne (gegenbauerCoeff_vanish_of_quadForm_eq_zero hd hf hnn ξ c hquad hne_pos)
  have hle_o := hR_bound no (gegenbauerCoeff_vanish_of_quadForm_eq_zero hd hf hnn ξ c hquad hno_pos)
  rw [hR_zero hrest_zero ne, hne_ev.neg_one_pow, one_mul, abs_nonpos_iff] at hle_e
  rw [hR_zero hrest_zero no, hno_od.neg_one_pow, neg_one_mul, ← sub_eq_add_neg, abs_nonpos_iff]
    at hle_o
  have hc_pos : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (ξ k).val = e.val), c k) = 0 := by
      linarith
  have hc_neg : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (ξ k).val = -e.val), c k) = 0 := by
      linarith
  funext j
  by_cases hj1 : (ξ j).val = e.val
  · rw [← hj1, sum_filter_eq_pole hξ c j] at hc_pos; exact hc_pos
  · by_cases hj2 : (ξ j).val = -e.val
    · rw [← hj2, sum_filter_eq_pole hξ c j] at hc_neg; exact hc_neg
    · exact hrest_zero j hj1 hj2

/-- **Polynomial zonal rank obstruction**: on any infinite subset `s` of $\mathbb{R}^D$, no
polynomial inner-product kernel `(x, y) ↦ P.eval ⟪x, y⟫` (`P : ℝ[X]`) is strictly positive
definite. -/
theorem not_isStrictlyPosDef_zonal_poly_of_infinite {D : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin D))} (hs : s.Infinite) (P : Polynomial ℝ) :
    ¬ Matrix.IsStrictlyPosDef (fun x y : s ↦
      P.eval ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫) := by
  classical
  intro hspd
  have : Infinite s := hs.to_subtype
  let Idx := Σ k : Fin (P.natDegree + 1), (Fin k.val → Fin D)
  set R : ℕ := Fintype.card Idx
  let x : Fin (R + 1) → s := fun i ↦ Infinite.natEmbedding s i.val
  have hx_inj : Function.Injective x :=
    (Infinite.natEmbedding s).injective.comp Fin.val_injective
  let Φ (y : EuclideanSpace ℝ (Fin D)) (idx : Idx) : ℝ := ∏ t : Fin idx.1.val, y (idx.2 t)
  let L : (Fin (R + 1) → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun c idx ↦ ∑ j : Fin (R + 1), c j * Φ (x j).val idx
      map_add' := fun c₁ c₂ ↦ by ext idx; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext idx; simp [Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrank := L.finrank_range_add_finrank_ker
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ R := by
      simpa [R] using Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at hrank; omega
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp hspd).2 (R + 1) x hx_inj c
    fun h ↦ hc_ne (Subtype.ext h)
  have heval (u v : EuclideanSpace ℝ (Fin D)) :
      P.eval ⟪u, v⟫ = ∑ idx : Idx, P.coeff idx.1.val * Φ u idx * Φ v idx := by
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ P.coeff k * ⟪u, v⟫ ^ k) (P.natDegree + 1), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : ⟪u, v⟫ ^ k.val = ∑ α : Fin k.val → Fin D, (∏ t, u (α t)) * (∏ t, v (α t)) := by
      rw [show ⟪u, v⟫ = ∑ r : Fin D, u r * v r by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm],
        Finset.sum_pow', Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_mul_distrib
    rw [hpow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by dsimp only [Φ]; ring
  have hzero : ∑ i : Fin (R + 1), ∑ j : Fin (R + 1),
      star (c i) * P.eval ⟪(x i).val, (x j).val⟫ * c j = 0 := by
    simp only [star_trivial]
    calc ∑ i : Fin (R + 1), ∑ j : Fin (R + 1), c i * P.eval ⟪(x i).val, (x j).val⟫ * c j
        = ∑ i : Fin (R + 1), ∑ j : Fin (R + 1), ∑ idx : Idx,
            c i * (P.coeff idx.1.val * Φ (x i).val idx * Φ (x j).val idx) * c j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [heval, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin (R + 1), ∑ idx : Idx, ∑ j : Fin (R + 1),
            c i * (P.coeff idx.1.val * Φ (x i).val idx * Φ (x j).val idx) * c j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ idx : Idx, ∑ i : Fin (R + 1), ∑ j : Fin (R + 1),
            c i * (P.coeff idx.1.val * Φ (x i).val idx * Φ (x j).val idx) * c j :=
          Finset.sum_comm
      _ = ∑ idx : Idx, 0 := by
          have hL0 := LinearMap.mem_ker.mp hc_ker
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          have hidx : L c idx = 0 := congrFun hL0 idx
          have hinner (i : Fin (R + 1)) : ∑ j : Fin (R + 1),
              c i * (P.coeff idx.1.val * Φ (x i).val idx * Φ (x j).val idx) * c j =
                (P.coeff idx.1.val * (c i * Φ (x i).val idx)) * L c idx := by
            dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [hinner, hidx, mul_zero, Finset.sum_const_zero]
      _ = 0 := Finset.sum_const_zero
  simp only [RCLike.conj_to_real, star_trivial] at hpos hzero
  linarith

/-- The `(0, 1)`-plane **equator circle** `θ ↦ (cos θ, sin θ, 0, …, 0)` in $\mathbb{S}^d$
($d \ge 1$). -/
def equatorCircle {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨Real.cos θ • EuclideanSpace.single ⟨0, by omega⟩ 1 +
      Real.sin θ • EuclideanSpace.single ⟨1, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖Real.cos θ • EuclideanSpace.single (⟨0, by omega⟩ : Fin (d + 1)) (1 : ℝ) +
        Real.sin θ • EuclideanSpace.single ⟨1, by omega⟩ 1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real]
      simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h01 : ⟪EuclideanSpace.single (⟨0, by omega⟩ : Fin (d + 1)) (1 : ℝ),
          EuclideanSpace.single ⟨1, by omega⟩ 1⟫ = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.single_apply]
      have hn0 : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin (d + 1)) (1 : ℝ)‖ = 1 := by
        rw [PiLp.norm_single]; simp
      have hn1 : ‖EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℝ)‖ = 1 := by
        rw [PiLp.norm_single]; simp
      rw [h01, hn0, hn1]; ring_nf; rw [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos θ • EuclideanSpace.single (⟨0, by omega⟩ : Fin (d + 1))
      (1 : ℝ) + Real.sin θ • EuclideanSpace.single ⟨1, by omega⟩ 1)]⟩

/-- Definitional unfolding of `InnerProductSpace.equatorCircle`. -/
theorem equatorCircle_def {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    (equatorCircle hd θ).val =
      Real.cos θ • EuclideanSpace.single ⟨0, by omega⟩ 1 +
        Real.sin θ • EuclideanSpace.single ⟨1, by omega⟩ 1 := rfl

/-- First coordinate (`0`) of `equatorCircle hd θ` equals `Real.cos θ`. -/
@[simp, grind =]
theorem equatorCircle_apply_zero {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    (equatorCircle hd θ).val 0 = Real.cos θ := by
  simp [equatorCircle_def]

/-- Second coordinate (`1`) of `equatorCircle hd θ` equals `Real.sin θ`. -/
@[simp, grind =]
theorem equatorCircle_apply_one {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    (equatorCircle hd θ).val ⟨1, by omega⟩ = Real.sin θ := by
  simp [equatorCircle_def]

/-- Coordinates of index `2 ≤ i` vanish on `equatorCircle hd θ`. -/
@[simp, grind =]
theorem equatorCircle_apply_of_two_le {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) {i : Fin (d + 1)}
    (hi : 2 ≤ i.val) :
    (equatorCircle hd θ).val i = 0 := by
  have h0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have h1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [equatorCircle_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.single_apply, PiLp.single_apply, ite_eq_right h0, ite_eq_right h1]
  simp

/-- Shifting the angle by `Real.pi` sends `equatorCircle hd θ` to its antipode. -/
theorem equatorCircle_add_pi {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    (equatorCircle hd (θ + Real.pi)).val = -(equatorCircle hd θ).val := by
  ext i; simp [equatorCircle_def, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- **Equator-circle parity-infinitude necessity**: for `2 ≤ d` and `f` continuous on `[-1, 1]`
with `∀ n, 0 ≤ gegenbauerCoeff ((d - 1) / 2) f n`, if `(ξ, η) ↦ f ⟪ξ, η⟫` is strictly positive
definite on any subset `s ⊆ 𝕊^d` containing the `(0, 1)`-equator circle, then `f` has infinitely
many positive even and infinitely many positive odd Fourier--Gegenbauer coefficients. -/
theorem infinite_even_and_odd_gegenbauerCoeff_of_isStrictlyPosDef_on_equator {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (heq_mem : ∀ θ : ℝ, equatorCircle (by omega : 1 ≤ d) θ ∈ s)
    (hspd : Matrix.IsStrictlyPosDef (fun ξ η : s ↦
      f ⟪(ξ.val : EuclideanSpace ℝ (Fin (d + 1))), (η.val : EuclideanSpace ℝ (Fin (d + 1)))⟫)) :
    {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
      {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  classical
  set E := EuclideanSpace ℝ (Fin (d + 1))
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have habs : Summable (fun n : ℕ ↦
      |Polynomial.gegenbauerCoeff lam f n| * (Polynomial.gegenbauerPoly ℝ lam n).eval 1) :=
    (Polynomial.summable_gegenbauerCoeff_mul_eval_one hlam hf hnn).congr fun n ↦ by
      rw [abs_of_nonneg (hnn n)]
  let U : Set E := {v : E | ∃ θ ∈ Ioo (0 : ℝ) Real.pi, v = (equatorCircle (by omega : 1 ≤ d) θ).val}
  have hU_inf : U.Infinite := by
    have : Infinite (Ioo (-1 : ℝ) 1) := (Ioo_infinite (by norm_num)).to_subtype
    refine Set.infinite_coe_iff.mp (Infinite.of_surjective (f := fun v : U ↦
      (⟨(v : E) 0, ?_⟩ : Ioo (-1 : ℝ) 1)) fun t ↦ ?_)
    · obtain ⟨θ, hθ, hv⟩ := v.property
      rw [hv, equatorCircle_apply_zero]
      exact ⟨by linarith [Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2,
          Real.cos_pi],
        by linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1,
          Real.cos_zero]⟩
    · refine ⟨⟨(equatorCircle (by omega : 1 ≤ d) (Real.arccos t.val)).val,
        ⟨Real.arccos t.val, ⟨Real.arccos_pos.mpr t.property.2, Real.arccos_lt_pi.mpr
            t.property.1⟩, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (equatorCircle (by omega : 1 ≤ d) (Real.arccos t.val)).val 0 = t.val
      rw [equatorCircle_apply_zero, Real.cos_arccos t.property.1.le t.property.2.le]
  have hparity (p : ℕ → Prop) (sgn : ℝ) (hsgn_sq : sgn ^ 2 = 1)
      (hp_iff : ∀ n : ℕ, (p n ∧ (-1 : ℝ) ^ n = sgn) ∨ (¬ p n ∧ (-1 : ℝ) ^ n = -sgn)) :
      {n : ℕ | p n ∧ 0 < Polynomial.gegenbauerCoeff lam f n}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let S_p := hfin.toFinset
    let P : Polynomial ℝ := ∑ n ∈ S_p,
      Polynomial.C (Polynomial.gegenbauerCoeff lam f n) * Polynomial.gegenbauerPoly ℝ lam n
    have hP (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f t + sgn * f (-t) = 2 * P.eval t := by
      have hmt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs ht
      have h2 := Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs hmt
      have hP_eq : P.eval t = ∑ n ∈ S_p,
          Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval t := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom t, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      have hsum_single (n : ℕ) (hn : n ∉ S_p) :
          Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval t +
            sgn * (Polynomial.gegenbauerCoeff lam f n *
              (Polynomial.gegenbauerPoly ℝ lam n).eval (-t)) = 0 := by
        rw [Polynomial.gegenbauerPoly_eval_neg]
        rcases hp_iff n with ⟨hpn, _⟩ | ⟨_, hpow⟩
        · have h0 : Polynomial.gegenbauerCoeff lam f n = 0 :=
            le_antisymm (le_of_not_gt fun hp ↦ hn (hfin.mem_toFinset.mpr ⟨hpn, hp⟩)) (hnn n)
          simp [h0]
        · rw [hpow]
          linear_combination -(Polynomial.gegenbauerCoeff lam f n *
            (Polynomial.gegenbauerPoly ℝ lam n).eval t) * hsgn_sq
      rw [← (h1.add (h2.mul_left sgn)).tsum_eq, hP_eq, Finset.mul_sum, tsum_eq_sum hsum_single]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hpn, _⟩ := hfin.mem_toFinset.mp hn
      have hpow : (-1 : ℝ) ^ n = sgn := by
        rcases hp_iff n with ⟨_, hpow⟩ | ⟨hnp, _⟩
        · exact hpow
        · exact False.elim (hnp hpn)
      rw [Polynomial.gegenbauerPoly_eval_neg, hpow]
      linear_combination (Polynomial.gegenbauerCoeff lam f n *
        (Polynomial.gegenbauerPoly ℝ lam n).eval t) * hsgn_sq
    have hnot := not_isStrictlyPosDef_zonal_poly_of_infinite hU_inf P
    rw [Matrix.isStrictlyPosDef_iff_sum_pos] at hnot
    push Not at hnot
    obtain ⟨M, x, hx_inj, w, hw_ne, hw_le⟩ :=
      hnot (fun _ _ ↦ by simp [real_inner_comm])
    choose θ hθ_Ioo hθ_eq using fun r : Fin M ↦ (x r).property
    let ysum : Fin M ⊕ Fin M → s := Sum.elim
      (fun r ↦ ⟨equatorCircle (by omega : 1 ≤ d) (θ r), heq_mem (θ r)⟩)
      (fun r ↦ ⟨equatorCircle (by omega : 1 ≤ d) (θ r + Real.pi), heq_mem (θ r + Real.pi)⟩)
    have hysum_inj : Function.Injective ysum := by
      rintro (r₁ | r₁) (r₂ | r₂) h
      · exact congrArg Sum.inl (hx_inj (Subtype.ext (by
          rw [hθ_eq r₁, hθ_eq r₂]; exact congrArg (fun q : s ↦ (q.val : E)) h)))
      · exfalso
        have hv := congrArg (fun q : s ↦ (q.val : E) ⟨1, by omega⟩) h
        simp only [ysum, Sum.elim_inl, Sum.elim_inr, equatorCircle_add_pi,
          equatorCircle_apply_one] at hv
        change Real.sin (θ r₁) = -(equatorCircle (by omega : 1 ≤ d) (θ r₂)).val ⟨1, by omega⟩ at hv
        rw [equatorCircle_apply_one] at hv
        linarith [Real.sin_pos_of_pos_of_lt_pi (hθ_Ioo r₁).1 (hθ_Ioo r₁).2,
          Real.sin_pos_of_pos_of_lt_pi (hθ_Ioo r₂).1 (hθ_Ioo r₂).2]
      · exfalso
        have hv := congrArg (fun q : s ↦ (q.val : E) ⟨1, by omega⟩) h
        simp only [ysum, Sum.elim_inl, Sum.elim_inr, equatorCircle_add_pi,
          equatorCircle_apply_one] at hv
        change -(equatorCircle (by omega : 1 ≤ d) (θ r₁)).val ⟨1, by omega⟩ = Real.sin (θ r₂) at hv
        rw [equatorCircle_apply_one] at hv
        linarith [Real.sin_pos_of_pos_of_lt_pi (hθ_Ioo r₁).1 (hθ_Ioo r₁).2,
          Real.sin_pos_of_pos_of_lt_pi (hθ_Ioo r₂).1 (hθ_Ioo r₂).2]
      · have hv : -(x r₁ : E) = -(x r₂ : E) := by
          simpa [ysum, equatorCircle_add_pi, ← hθ_eq] using congrArg (fun q : s ↦ (q.val : E)) h
        exact congrArg Sum.inr (hx_inj (Subtype.ext (neg_inj.mp hv)))
    let eqv : Fin (M + M) ≃ Fin M ⊕ Fin M := finSumFinEquiv.symm
    let y : Fin (M + M) → s := ysum ∘ eqv
    let c : Fin (M + M) → ℝ := Sum.elim w (fun r ↦ sgn * w r) ∘ eqv
    have hc_ne : c ≠ 0 := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hw_ne
      exact fun hc0 ↦ hr₀ (by simpa [c] using congrFun hc0 (eqv.symm (Sum.inl r₀)))
    have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp hspd).2 (M + M) y
      (hysum_inj.comp eqv.injective) c hc_ne
    have hquad_eq : ∑ i : Fin (M + M), ∑ j : Fin (M + M),
        c i * f ⟪((y i).val : E), ((y j).val : E)⟫ * c j =
        4 * ∑ r : Fin M, ∑ q : Fin M, w r * P.eval ⟪(x r : E), (x q : E)⟫ * w q := by
      have hsub1 : (∑ i : Fin (M + M), ∑ j : Fin (M + M),
            c i * f ⟪((y i).val : E), ((y j).val : E)⟫ * c j) =
          ∑ a : Fin M ⊕ Fin M, ∑ b : Fin M ⊕ Fin M,
            Sum.elim w (fun r ↦ sgn * w r) a *
              f ⟪((ysum a).val : E), ((ysum b).val : E)⟫ * Sum.elim w (fun r ↦ sgn * w r) b :=
        Fintype.sum_equiv eqv _ _ fun i ↦ Fintype.sum_equiv eqv _ _ fun j ↦ rfl
      rw [hsub1]
      simp only [Fintype.sum_sum_type, ysum, Sum.elim_inl, Sum.elim_inr, equatorCircle_add_pi,
        ← hθ_eq, inner_neg_left, inner_neg_right, neg_neg, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have ht : ⟪(x r : E), (x q : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
        rw [hθ_eq r, hθ_eq q]
        exact inner_sphere_mem_Icc (equatorCircle _ (θ r)) (equatorCircle _ (θ q))
      linear_combination (2 * w r * w q) * hP _ ht +
        (w r * w q * f ⟪(x r : E), (x q : E)⟫) * hsgn_sq
    simp only [RCLike.conj_to_real] at hpos hw_le
    rw [hquad_eq] at hpos
    linarith
  refine ⟨hparity Even 1 (by norm_num) fun n ↦ ?_, hparity Odd (-1) (by norm_num) fun n ↦ ?_⟩
  · rcases Nat.even_or_odd n with hev | hod
    · exact Or.inl ⟨hev, hev.neg_one_pow⟩
    · exact Or.inr ⟨Nat.not_even_iff_odd.mpr hod, hod.neg_one_pow⟩
  · rcases Nat.even_or_odd n with hev | hod
    · exact Or.inr ⟨Nat.not_odd_iff_even.mpr hev, by rw [hev.neg_one_pow, neg_neg]⟩
    · exact Or.inl ⟨hod, hod.neg_one_pow⟩

/-- **Chen--Menegatto--Sun Theorem (2003), assuming `PosSemidef`** on $\mathbb{S}^d$ ($d \ge 2$). -/
theorem isStrictlyPosDef_zonal_sphere_of_posSemidef_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hK : Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫)) :
    Matrix.IsStrictlyPosDef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  have hnn := (posSemidef_zonal_sphere_iff hd hf).mp hK
  constructor
  · intro hspd
    exact infinite_even_and_odd_gegenbauerCoeff_of_isStrictlyPosDef_on_equator hd hf hnn
      (s := univ) (fun _ ↦ mem_univ _) (hspd.comp_injective Subtype.val_injective)
  · rintro ⟨hev_inf, hod_inf⟩
    refine Matrix.isStrictlyPosDef_iff.mpr ⟨hK.isHermitian, fun N ξ hξ ↦
      posDef_zonal_of_quadForm_imp_zero hK ξ fun c hquad ↦ ?_⟩
    funext i₀
    obtain ⟨R, hR_tend, -, hR_bound⟩ := exists_decay_bound_of_pole hd (ξ i₀) ξ c
    set cm : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (ξ j).val = -(ξ i₀).val), c j
    have hev0 : c i₀ + cm = 0 := eq_zero_of_abs_le_tendsto_zero hR_tend hev_inf fun n ⟨hev, hp⟩ ↦ by
      have hle := hR_bound n (gegenbauerCoeff_vanish_of_quadForm_eq_zero hd hf hnn ξ c hquad hp)
      rwa [sum_filter_eq_pole hξ c i₀, hev.neg_one_pow, one_mul] at hle
    have hod0 : c i₀ - cm = 0 := eq_zero_of_abs_le_tendsto_zero hR_tend hod_inf fun n ⟨hod, hp⟩ ↦ by
      have hle := hR_bound n (gegenbauerCoeff_vanish_of_quadForm_eq_zero hd hf hnn ξ c hquad hp)
      rwa [sum_filter_eq_pole hξ c i₀, hod.neg_one_pow, neg_one_mul, ← sub_eq_add_neg] at hle
    change c i₀ = 0
    linarith

/-- **Chen--Menegatto--Sun Theorem (2003)** on $\mathbb{S}^d$ ($d \ge 2$). -/
theorem isStrictlyPosDef_zonal_sphere_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Matrix.IsStrictlyPosDef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) ↔
      (∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) ∧
        {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  constructor
  · intro hspd
    have hK := hspd.posSemidef
    exact ⟨(posSemidef_zonal_sphere_iff hd hf).mp hK,
      (isStrictlyPosDef_zonal_sphere_of_posSemidef_iff hd hf hK).mp hspd⟩
  · rintro ⟨hnn, hev, hod⟩
    exact (isStrictlyPosDef_zonal_sphere_of_posSemidef_iff hd hf
      ((posSemidef_zonal_sphere_iff hd hf).mpr hnn)).mpr ⟨hev, hod⟩

end ChenMenegattoSun

end InnerProductSpace

/-! ### Section 3: Concrete witnesses and hypothesis sharpness on $\mathbb{S}^2$ -/

section Witnesses

private lemma gegenbauerCoeff_pow_eq {lam : ℝ} (hlam : 0 < lam) (k n : ℕ) :
    Polynomial.gegenbauerCoeff lam (fun t ↦ t ^ k) n =
      if n ≤ k ∧ 2 ∣ k - n then
        ((k ! : ℝ) / (2 : ℝ) ^ k) * (((n : ℝ) + lam) * Real.Gamma lam /
          ((((k - n) / 2)! : ℝ) * Real.Gamma (lam + (n : ℝ) + ((k - n) / 2 : ℕ) + 1)))
      else 0 := by
  let S := (Finset.range (k + 1)).filter (fun m ↦ 2 ∣ k - m)
  let coef (m : ℕ) : ℝ := ((m : ℝ) + lam) * Real.Gamma lam /
    ((((k - m) / 2)! : ℝ) * Real.Gamma (lam + ((k + m : ℕ) : ℝ) / 2 + 1))
  have hexp_fn : (fun t : ℝ ↦ t ^ k) = fun t ↦ ((k ! : ℝ) / (2 : ℝ) ^ k) *
      ∑ m ∈ S, coef m * (Polynomial.gegenbauerPoly ℝ lam m).eval t := by
    ext t; exact Polynomial.pow_eq_sum_gegenbauerPoly_filter hlam k t
  rw [hexp_fn, Polynomial.gegenbauerCoeff_const_mul, Polynomial.gegenbauerCoeff_finsetSum lam S]
  · simp_rw [Polynomial.gegenbauerCoeff_const_mul, Polynomial.gegenbauerCoeff_gegenbauerPoly hlam]
    have hmem : n ∈ S ↔ n ≤ k ∧ 2 ∣ k - n := by simp [S]
    by_cases hnS : n ∈ S
    · have hdiv : (n : ℝ) + ((k - n) / 2 : ℕ) = ((k + n : ℕ) : ℝ) / 2 := by
        obtain ⟨hnl, ⟨q, hq⟩⟩ := hmem.mp hnS
        have : k = n + 2 * q := by omega
        subst this
        rw [show n + 2 * q - n = 2 * q by omega, Nat.mul_div_right _ (by omega),
          show n + 2 * q + n = 2 * (n + q) by omega, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
        ring
      have hdiv_arg : lam + (n : ℝ) + ((k - n) / 2 : ℕ) + 1 = lam + ((k + n : ℕ) : ℝ) / 2 + 1 := by
        linear_combination hdiv
      rw [ite_eq_left (hmem.mp hnS), Finset.sum_eq_single n
        (fun m _ hmn ↦ by rw [ite_eq_right hmn, mul_zero])
        (fun hnot ↦ False.elim (hnot hnS)), ite_eq_left rfl, mul_one]
      dsimp only [coef]; rw [hdiv_arg]
    · rw [ite_eq_right (mt hmem.mpr hnS), Finset.sum_eq_zero fun m hm ↦ by
        rw [ite_eq_right (fun hmn ↦ hnS (by subst hmn; exact hm)), mul_zero], mul_zero]
  · intro m _
    exact (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
      (continuousOn_const.mul (Polynomial.gegenbauerPoly ℝ lam m).continuous.continuousOn)).congr
        fun t _ ↦ by
          change (1 - t ^ 2) ^ (lam - 1 / 2) *
              (coef m * (Polynomial.gegenbauerPoly ℝ lam m).eval t) =
            coef m * (Polynomial.gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)
          ring

/-- Every Fourier--Gegenbauer coefficient of `Real.exp` is strictly positive for `0 < lam`. -/
theorem Polynomial.gegenbauerCoeff_exp_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < Polynomial.gegenbauerCoeff lam Real.exp n := by
  have hfac : Summable fun k : ℕ ↦ (k ! : ℝ)⁻¹ := by
    simpa using Real.summable_pow_div_factorial 1
  have hhas := hasSum_gegenbauerCoeff_of_norm_bound hlam
    (g := fun k t ↦ (k ! : ℝ)⁻¹ * t ^ k) (fun _ ↦ by fun_prop) hfac
    (fun k t ht ↦ by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _))
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht))) n
  have hexp_eq : Real.exp = fun t ↦ ∑' k : ℕ, (k ! : ℝ)⁻¹ * t ^ k := by
    ext t
    rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div t]
    exact tsum_congr fun k ↦ by ring
  rw [hexp_eq, ← hhas.tsum_eq]
  have hnn (k : ℕ) : 0 ≤ gegenbauerCoeff lam (fun t ↦ (k ! : ℝ)⁻¹ * t ^ k) n := by
    rw [gegenbauerCoeff_const_mul, gegenbauerCoeff_pow_eq hlam k n]
    refine mul_nonneg (by positivity) ?_
    split_ifs with hkn
    · positivity
    · exact le_rfl
  refine hhas.summable.tsum_pos hnn n ?_
  rw [gegenbauerCoeff_const_mul, gegenbauerCoeff_pow_eq hlam n n,
    ite_eq_left ⟨le_rfl, by simp⟩]
  have hn_cast : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))
    (mul_pos (div_pos (Nat.cast_pos.mpr n.factorial_pos) (by positivity))
      (div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos hlam))
        (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Real.Gamma_pos_of_pos (by linarith)))))

/-- **Positive witness on $\mathbb{S}^2$**: `(ξ, η) ↦ Real.exp ⟪ξ, η⟫` is strictly positive definite
on $\mathbb{S}^2$. -/
theorem InnerProductSpace.isStrictlyPosDef_exp_inner_sphere :
    Matrix.IsStrictlyPosDef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Real.exp ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫) := by
  refine (InnerProductSpace.isStrictlyPosDef_zonal_sphere_iff (d := 2) (by omega)
    Real.continuous_exp.continuousOn).mpr
    ⟨fun n ↦ (Polynomial.gegenbauerCoeff_exp_pos (by norm_num) n).le, ?_, ?_⟩
  · exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦
      ⟨2 * k, ⟨even_two_mul k, Polynomial.gegenbauerCoeff_exp_pos (by norm_num) (2 * k)⟩⟩)
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)
  · exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦
      ⟨2 * k + 1, ⟨⟨k, rfl⟩, Polynomial.gegenbauerCoeff_exp_pos (by norm_num) (2 * k + 1)⟩⟩)
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)

/-- **Hyperbolic cosine witness on $\mathbb{S}^2$**: `(ξ, η) ↦ Real.cosh ⟪ξ, η⟫` is positive
semidefinite on $\mathbb{S}^2$. -/
theorem InnerProductSpace.posSemidef_cosh_inner_sphere :
    Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Real.cosh ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫) :=
  (Matrix.posSemidef_gram ℝ Subtype.val).real_cosh

/-- `Real.cosh` has infinitely many strictly positive even Fourier--Gegenbauer coefficients at
`lam = 1 / 2`. -/
theorem Polynomial.infinite_even_gegenbauerCoeff_cosh :
    {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (1 / 2) Real.cosh n}.Infinite := by
  have hev_pos (k : ℕ) : 0 < Polynomial.gegenbauerCoeff (1 / 2) Real.cosh (2 * k) := by
    have hcosh : Real.cosh = fun t ↦ (1 / 2 : ℝ) * (Real.exp t + Real.exp (-t)) := by
      ext t; rw [Real.cosh_eq]; ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
        volume (-1) 1 := by
      simp [Real.continuous_exp.intervalIntegrable]
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ Real.exp (-t) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)) volume (-1) 1 := by
      have hcomp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume (-1) 1 :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable (-1) 1
      simpa using hcomp
    have hneg_eq : Polynomial.gegenbauerCoeff (1 / 2) (fun t ↦ Real.exp (-t)) (2 * k) =
        Polynomial.gegenbauerCoeff (1 / 2) Real.exp (2 * k) := by
      rw [Polynomial.gegenbauerCoeff_def, Polynomial.gegenbauerCoeff_def]
      congr 1
      have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun t ↦ Real.exp t * (Polynomial.gegenbauerPoly ℝ (1 / 2) (2 * k)).eval t *
          (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
      rw [show -(-1 : ℝ) = 1 by norm_num, show -(1 : ℝ) = -1 by norm_num] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Polynomial.gegenbauerPoly_eval_neg, (even_two_mul k).neg_one_pow, one_mul, neg_sq]
    rw [hcosh, Polynomial.gegenbauerCoeff_const_mul, Polynomial.gegenbauerCoeff_add _ hint1 hint2,
      hneg_eq]
    linarith [Polynomial.gegenbauerCoeff_exp_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * k)]
  exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦
    ⟨2 * k, ⟨even_two_mul k, hev_pos k⟩⟩)
    fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)

/-- **Negative parity witness on $\mathbb{S}^2$**: `(ξ, η) ↦ Real.cosh ⟪ξ, η⟫` is *not* strictly
positive definite on $\mathbb{S}^2$. -/
theorem InnerProductSpace.not_isStrictlyPosDef_cosh_inner_sphere :
    ¬ Matrix.IsStrictlyPosDef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Real.cosh ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫) := by
  rw [InnerProductSpace.isStrictlyPosDef_zonal_sphere_iff (d := 2) (by omega)
    Real.continuous_cosh.continuousOn]
  rintro ⟨-, -, hod_inf⟩
  obtain ⟨n, hn_od, hn_pos⟩ := hod_inf.nonempty
  linarith [Polynomial.gegenbauerCoeff_eq_zero_of_even_odd (((2 : ℝ) - 1) / 2)
    (fun t _ ↦ Real.cosh_neg t) hn_od]

/-- Explicit negative degree-`0` Legendre--Gegenbauer coefficient of `t ↦ -2 + t` at
`lam = 1 / 2`. -/
theorem Polynomial.gegenbauerCoeff_half_neg_two_add_zero :
    Polynomial.gegenbauerCoeff (1 / 2) (fun t ↦ -2 + t) 0 = -2 := by
  have hconst : Polynomial.gegenbauerCoeff (1 / 2) (fun _ ↦ (-2 : ℝ)) 0 = -2 := by
    have h0 : (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 0).eval t) = fun _ ↦ 1 := by
      ext; simp
    have h := Polynomial.gegenbauerCoeff_const_mul (1 / 2) (-2)
      (fun t ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 0).eval t) 0
    rw [Polynomial.gegenbauerCoeff_gegenbauerPoly (by norm_num : (0 : ℝ) < 1 / 2),
      ite_eq_left rfl, mul_one] at h
    simpa [h0] using h
  have hodd : Polynomial.gegenbauerCoeff (1 / 2) (fun t : ℝ ↦ t) 0 = 0 :=
    Polynomial.gegenbauerCoeff_eq_zero_of_odd_even (1 / 2) (fun t _ ↦ by simp) Even.zero
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (-2 : ℝ) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
      volume (-1) 1 := by simp
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
      volume (-1) 1 := by simp [sub_self, Real.rpow_zero, mul_one]
  rw [Polynomial.gegenbauerCoeff_add (1 / 2) h1 h2 0, hconst, hodd, add_zero]

/-- **Sharpness witness (`-2 + t`)**: `(ξ, η) ↦ -2 + ⟪ξ, η⟫` is not positive semidefinite on
$\mathbb{S}^2$. -/
theorem InnerProductSpace.not_posSemidef_neg_two_add_inner_sphere :
    ¬ Matrix.PosSemidef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      -2 + ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫) := by
  rw [InnerProductSpace.posSemidef_zonal_sphere_iff (d := 2) (by omega) (by fun_prop)]
  intro hnn
  have h0 := hnn 0
  rw [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    Polynomial.gegenbauerCoeff_half_neg_two_add_zero] at h0
  linarith

/-- **Sharpness of coefficient nonnegativity in Chen--Menegatto--Sun**: `t ↦ -3 + Real.exp t`
has infinitely many positive even and infinitely many positive odd Fourier--Gegenbauer coefficients
on $\mathbb{S}^2$, yet `(ξ, η) ↦ -3 + Real.exp ⟪ξ, η⟫` is not strictly positive definite on
$\mathbb{S}^2$. -/
theorem InnerProductSpace.not_isStrictlyPosDef_neg_three_add_exp_inner_sphere :
    {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (1 / 2)
        (fun t ↦ -3 + Real.exp t) n}.Infinite ∧
    {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (1 / 2)
        (fun t ↦ -3 + Real.exp t) n}.Infinite ∧
    ¬ Matrix.IsStrictlyPosDef (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      -3 + Real.exp ⟪(ξ : EuclideanSpace ℝ (Fin 3)),
        (η : EuclideanSpace ℝ (Fin 3))⟫) := by
  have hcoeff_pos {n : ℕ} (hn : n ≠ 0) :
      0 < Polynomial.gegenbauerCoeff (1 / 2) (fun t ↦ -3 + Real.exp t) n := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (-3 : ℝ) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
        volume (-1) 1 := by simp
    have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
        volume (-1) 1 := by
      simp [sub_self, Real.rpow_zero, mul_one, Real.continuous_exp.intervalIntegrable]
    have hconst0 : Polynomial.gegenbauerCoeff (1 / 2) (fun _ ↦ (-3 : ℝ)) n = 0 := by
      have h0 : (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 0).eval t) = fun _ ↦ 1 := by
        ext; simp
      have h := Polynomial.gegenbauerCoeff_const_mul (1 / 2) (-3)
        (fun t ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 0).eval t) n
      rw [Polynomial.gegenbauerCoeff_gegenbauerPoly (by norm_num : (0 : ℝ) < 1 / 2),
        ite_eq_right hn.symm, mul_zero] at h
      simpa [h0] using h
    rw [Polynomial.gegenbauerCoeff_add (1 / 2) h1 h2 n, hconst0, zero_add]
    exact Polynomial.gegenbauerCoeff_exp_pos (by norm_num) n
  refine ⟨?_, ?_, ?_⟩
  · exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦
      ⟨2 * (k + 1), ⟨even_two_mul (k + 1), hcoeff_pos (by omega)⟩⟩)
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)
  · exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦
      ⟨2 * k + 1, ⟨⟨k, rfl⟩, hcoeff_pos (by omega)⟩⟩)
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)
  · intro hspd
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hdiag := hspd.diag_pos e₀
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e₀.property, one_pow] at hdiag
    linarith [Real.exp_one_lt_three]

end Witnesses

end
