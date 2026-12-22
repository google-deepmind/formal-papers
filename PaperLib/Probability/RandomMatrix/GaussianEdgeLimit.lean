/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonFredholm
public import PaperLib.Probability.RandomMatrixUniversality.GaussianEdgeBridge

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Edge Tracy--Widom Limits for Perturbed Generalized Gaussian Matrices

Combines the exact finite-`N` deformed-GUE Fredholm determinant expansion (`DysonFredholm`) with
generalized Gaussian divisibility and uniform-in-`D` Johansson steepest-descent good events
(`GaussianEdgeBridge`) to establish uniform-in-`D` soft-edge Tracy--Widom `TW₂` limits and
upper-tail bounds for perturbed generalized Gaussian Wigner matrices under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.tendsto_airyFredholmSeries_atTop`: right-tail normalization
  `airyFredholmSeries s → 1` as `s → +∞`.
- Deformed-GUE CDF identity:
`PaperLib.ProbabilityTheory.measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_johanssonFredholmSum`
  identifies the deformed-GUE top-eigenvalue CDF with `johanssonFredholmSum`.
- `PaperLib.ProbabilityTheory.exists_uniform_perturbed_generalized_gaussian_edge_cdf_close`:
  uniform-in-`D` convergence of the edge-rescaled top-eigenvalue CDF of
  `gaussianProfileMatrix (s_prof N) g + D` to `airyFredholmSeries s` for symmetric variance
  profiles bounded below and above at scale `N⁻¹`.
- `PaperLib.ProbabilityTheory.exists_uniform_perturbed_generalized_gaussian_upper_tail_lt`:
  uniform-in-`D` upper-tail bound `ℙ(λ_max(A_N + D) > 2 + N^{-2/3 + γ}) < η_err` for `γ > 0`.
- `PaperLib.ProbabilityTheory.exists_uniform_perturbed_gue_edge_cdf_close`: uniform-in-`D`
  convergence of the edge-rescaled top-eigenvalue CDF of `gaussianEnsemble 2 N g + D` to
  `airyFredholmSeries s`.

## References

- P. Bourgade, L. Erdős, H.-T. Yau, *Edge Universality of Beta Ensembles*,
  Commun. Math. Phys. 332 (2014), 261–353, doi:10.1007/s00220-014-2120-z.
- E. Brézin, S. Hikami, *Correlations of nearby levels induced by a random potential*,
  Nucl. Phys. B 479 (1996), 697–706, doi:10.1016/0550-3213(96)00394-x.
- L. Erdős, H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  in Mathematics, vol. 28, AMS, 2017, doi:10.1090/cln/028.
- K. Johansson, *Universality of the Local Spacing Distribution in Certain Ensembles of
  Hermitian Wigner Matrices*, Commun. Math. Phys. 215 (2001), 683–705,
  doi:10.1007/s002200000328.
- C. A. Tracy, H. Widom, *Level-spacing distributions and the Airy kernel*,
  Commun. Math. Phys. 159 (1994), 151–174, doi:10.1007/bf02100489.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti.Probability (gaussianEnsemble isHermitian_gaussianEnsemble)
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Right-Tail Limit of `airyFredholmSeries` -/

section AiryRightTail

private lemma pow_half_div_factorial_le_exp_pow (k : ℕ) :
    (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
  have hk_pow : (k : ℝ) ^ ((k : ℝ) / 2) ≤ (k : ℝ) ^ k := by
    cases k with
    | zero => simp
    | succ n =>
      have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
          ≤ ((n + 1 : ℕ) : ℝ) ^ ((n + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        _ = ((n + 1 : ℕ) : ℝ) ^ (n + 1) := Real.rpow_natCast _ _
  have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hexp : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  calc (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)
      ≤ (k : ℝ) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right hk_pow (Nat.cast_nonneg _)
    _ ≤ Real.exp (k : ℝ) := hsingle.trans hexp
    _ = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul, mul_one]

private lemma norm_airyFredholmTerm_le (s : ℝ) (k : ℕ) :
    ‖(-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det‖ ≤
      (Real.exp 1 * ((8 * Real.pi)⁻¹ * Real.exp (2 / 3) / 2) * Real.exp (-2 * s)) ^ k := by
  let B : ℝ := (8 * Real.pi)⁻¹ * Real.exp (2 / 3)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let S : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hK_cont : Continuous (Function.uncurry fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re) :=
    Complex.continuous_re.comp
      (continuous_uncurry_airyKernel.comp
        ((Complex.continuous_ofReal.comp continuous_fst).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)))
  have hdet_meas : Measurable fun x : Fin k → ℝ ↦
      (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.const_smul ?_ _
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    change Measurable fun x : Fin k → ℝ ↦
      (Function.uncurry fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re) (x (σ i), x i)
    exact hK_cont.measurable.comp ((measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i))
  let dom : (Fin k → ℝ) → ℝ := fun x ↦
    (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k * ∏ i : Fin k, Real.exp (-2 * x i)
  have hprod_int :
      IntegrableOn (fun x : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-2 * x i)) S volume := by
    rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ ↦ integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) s
  have hdom_int : IntegrableOn dom S volume :=
    hprod_int.const_mul ((k : ℝ) ^ ((k : ℝ) / 2) * B ^ k)
  have hpt : ∀ᵐ x ∂(volume.restrict S),
      ‖(Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det‖ ≤ dom x := by
    filter_upwards [ae_restrict_mem hS_meas] with x _
    rw [Real.norm_eq_abs]
    have hdet := abs_det_kernel_le_exp (K := fun u v ↦ (airyKernel (u : ℂ) (v : ℂ)).re)
      (B := B) (c := 1) hB (x := x) fun i j ↦ by
        refine (abs_re_airyKernel_le_exp one_pos (x i) (x j)).trans_eq ?_
        dsimp only [B]; simp only [one_pow, mul_one, one_mul]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa [dom] using hdet
  have hint : IntegrableOn (fun x : Fin k → ℝ ↦
      (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det) S volume :=
    hdom_int.mono' hdet_meas.aestronglyMeasurable hpt
  have hprod_eval : ∫ x in S, (∏ i : Fin k, Real.exp (-2 * x i)) =
      (Real.exp (-2 * s) / 2) ^ k := by
    dsimp only [S]
    rw [volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_pow (f := fun u : ℝ ↦ Real.exp (-2 * u)), Fintype.card_fin,
      integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) s]
    congr 1; ring
  have hint_le : ‖∫ x in S, (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det‖ ≤
      (k : ℝ) ^ ((k : ℝ) / 2) * (B / 2 * Real.exp (-2 * s)) ^ k := by
    refine ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint.norm hdom_int hpt)).trans_eq ?_
    dsimp only [dom]
    rw [integral_const_mul, hprod_eval, mul_assoc, ← mul_pow]
    congr 2; ring
  rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]
  calc ‖∫ x in S, (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det‖ /
          (k.factorial : ℝ)
      ≤ ((k : ℝ) ^ ((k : ℝ) / 2) * (B / 2 * Real.exp (-2 * s)) ^ k) / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right hint_le (Nat.cast_nonneg _)
    _ = ((k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * (B / 2 * Real.exp (-2 * s)) ^ k := by ring
    _ ≤ (Real.exp 1) ^ k * (B / 2 * Real.exp (-2 * s)) ^ k :=
        mul_le_mul_of_nonneg_right (pow_half_div_factorial_le_exp_pow k) (by positivity)
    _ = (Real.exp 1 * (B / 2) * Real.exp (-2 * s)) ^ k := by rw [← mul_pow, mul_assoc]

/-- **Right-tail normalization of the Airy Fredholm determinant**:
`airyFredholmSeries s → 1` as `s → +∞`. -/
theorem tendsto_airyFredholmSeries_atTop :
    Filter.Tendsto airyFredholmSeries Filter.atTop (𝓝 1) := by
  let C₀ : ℝ := Real.exp 1 * ((8 * Real.pi)⁻¹ * Real.exp (2 / 3) / 2)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  let r : ℝ → ℝ := fun s ↦ C₀ * Real.exp (-2 * s)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -2 * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    simpa [r, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C₀
  have hterm0 (s : ℝ) : (-1 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) *
      ∫ x in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioi s),
        (Matrix.of fun i j : Fin 0 ↦ (airyKernel (x i) (x j)).re).det = 1 := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Matrix.det_fin_zero]
    have hpi : Set.pi (Set.univ : Set (Fin 0)) (fun _ : Fin 0 ↦ Set.Ioi s) = Set.univ := by
      ext x; simp
    have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    rw [hpi, Measure.restrict_univ, integral_const, smul_eq_mul, mul_one, Measure.real, huniv,
      ENNReal.toReal_one]
  have hbound : ∀ᶠ s : ℝ in atTop, ‖airyFredholmSeries s - 1‖ ≤ 2 * r s := by
    filter_upwards [hr_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    have hr_nn : 0 ≤ r s := by dsimp only [r]; positivity
    have hsplit : airyFredholmSeries s - 1 =
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
          ∫ x in Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Ioi s),
            (Matrix.of fun i j : Fin (n + 1) ↦ (airyKernel (x i) (x j)).re).det := by
      rw [airyFredholmSeries_def, (summable_airyFredholmSeries s).tsum_eq_zero_add, hterm0 s]
      ring
    have hgeom : Summable fun n : ℕ ↦ r s ^ (n + 1) := by
      simpa [pow_succ'] using
        (summable_geometric_of_lt_one hr_nn (by linarith)).mul_left (r s)
    have htsum_norm : ‖airyFredholmSeries s - 1‖ ≤ ∑' n : ℕ, r s ^ (n + 1) := by
      rw [hsplit]
      exact (norm_tsum_le_tsum_norm
        ((summable_airyFredholmSeries s).comp_injective Nat.succ_injective).norm).trans
        (Summable.tsum_le_tsum (fun n ↦ norm_airyFredholmTerm_le s (n + 1))
          ((summable_airyFredholmSeries s).comp_injective Nat.succ_injective).norm hgeom)
    have htsum_eq : ∑' n : ℕ, r s ^ (n + 1) = r s / (1 - r s) := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn (by linarith), div_eq_mul_inv]
    have hdiv_le : r s / (1 - r s) ≤ 2 * r s := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - r s)]
      nlinarith
    exact htsum_norm.trans (htsum_eq ▸ hdiv_le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (by simpa [mul_zero] using hr_tend.const_mul 2)

end AiryRightTail

/-! ### Section 2: Deformed-GUE CDF Bridge and Matrix Top-Eigenvalue Level Sets -/

/-- Exact identification of the deformed-GUE top-eigenvalue CDF with `johanssonFredholmSum`. -/
theorem measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_johanssonFredholmSum
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) (r : ℝ) :
    (gaussianMatrixMeasure N).real
      {g | (isHermitian_perturbedGUE hA t g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} =
    johanssonFredholmSum t hA.eigenvalues r := by
  rw [measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_fredholm hN ht hA hinj r,
    johanssonFredholmSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hind : (fun x : Fin k → ℝ ↦
        (∏ i : Fin k, (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i)) *
          (Matrix.of fun i j : Fin k ↦ johanssonKernel t hA.eigenvalues (x i) (x j)).det) =
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi r)).indicator
        (fun x : Fin k → ℝ ↦
          (Matrix.of fun i j : Fin k ↦ johanssonKernel t hA.eigenvalues (x i) (x j)).det) := by
    funext x
    by_cases hx : x ∈ Set.pi (Set.univ : Set (Fin k)) (fun _ : Fin k ↦ Set.Ioi r)
    · rw [Set.indicator_of_mem hx,
        Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hx i trivial) _, one_mul]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _), zero_mul]
  rw [hind, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]

section TopEigLevelSet

/-- Closed Rayleigh-quotient level set `{M | Mᴴ = M ∧ ∀ v, Re(vᴴ M v) ≤ r ‖v‖²}` of matrices
whose top eigenvalue is `≤ r`. -/
private def topEigLeSet (N : ℕ) (r : ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {M | M.IsHermitian ∧
    ∀ v : Fin N → ℂ, (star v ⬝ᵥ M *ᵥ v).re ≤ r * ∑ i : Fin N, ‖v i‖ ^ 2}

private lemma isClosed_topEigLeSet (N : ℕ) (r : ℝ) : IsClosed (topEigLeSet N r) := by
  have hHerm : IsClosed {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} := by
    let conjLM : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      { toFun := fun M ↦ Mᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun c M ↦ by ext i j; simp [Complex.real_smul] }
    exact isClosed_eq conjLM.continuous_of_finiteDimensional continuous_id
  have hRay (v : Fin N → ℂ) :
      IsClosed {M : Matrix (Fin N) (Fin N) ℂ |
        (star v ⬝ᵥ M *ᵥ v).re ≤ r * ∑ i : Fin N, ‖v i‖ ^ 2} := by
    have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (star v ⬝ᵥ M *ᵥ v).re) := by
      let rayLM : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ (star v ⬝ᵥ M *ᵥ v).re
          map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c A ↦ by
            simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
      exact rayLM.continuous_of_finiteDimensional
    exact isClosed_le hcont continuous_const
  have heq : topEigLeSet N r = {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} ∩
      ⋂ v : Fin N → ℂ, {M | (star v ⬝ᵥ M *ᵥ v).re ≤ r * ∑ i : Fin N, ‖v i‖ ^ 2} := by
    ext M; simp [topEigLeSet]
  rw [heq]
  exact hHerm.inter (isClosed_iInter hRay)

private lemma mem_topEigLeSet_iff {N : ℕ} (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (r : ℝ) :
    M ∈ topEigLeSet N r ↔ hM.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig_eq (k : Fin (Fintype.card (Fin N))) : hM.eigenvalues (e k) = hM.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hre_star_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_dot_self (u : Fin N → ℂ) : (star u ⬝ᵥ u).re = ∑ i : Fin N, ‖u i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hre_star_mul (u i)
  constructor
  · intro ⟨_, hray⟩
    let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, by simpa using hN⟩
    let i₀ : Fin N := e k₀
    let v : Fin N → ℂ := (hM.eigenvectorBasis i₀).ofLp
    have hnorm : ∑ i : Fin N, ‖v i‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (hM.eigenvectorBasis i₀)
      rw [hM.eigenvectorBasis.orthonormal.1 i₀, one_pow] at h1
      simpa [v] using h1.symm
    have hdot_self : (star v ⬝ᵥ v).re = 1 := by rw [hre_dot_self, hnorm]
    have hmv : M *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis i₀
    have hray_v := hray v
    rw [hmv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hdot_self, hnorm, mul_one,
      mul_one, heig_eq k₀] at hray_v
    exact hray_v
  · intro hle
    refine ⟨hM, fun v ↦ ?_⟩
    let U : Matrix (Fin N) (Fin N) ℂ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    let w : Fin N → ℂ := Uᴴ *ᵥ v
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
    have hspec : M = (U * Matrix.diagonal fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ := by
      have hs := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
      exact hs
    have hsw : star w = star v ᵥ* U := by
      dsimp only [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hquad : star v ⬝ᵥ M *ᵥ v = ∑ i : Fin N, (hM.eigenvalues i : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← hsw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, w]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hre_quad : (star v ⬝ᵥ M *ᵥ v).re = ∑ i : Fin N, hM.eigenvalues i * ‖w i‖ ^ 2 := by
      rw [hquad, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_ofReal_mul, hre_star_mul]
    have hnorm_w : ∑ i : Fin N, ‖w i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
      rw [← hre_dot_self w, ← hre_dot_self v]
      congr 1
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [hre_quad, ← hnorm_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi_le : hM.eigenvalues i ≤ hM.eigenvalues₀ ⟨0, by simpa using hN⟩ := by
      rw [← e.apply_symm_apply i, heig_eq]
      exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact hi_le.trans hle

private lemma abs_measureReal_edge_cdf_sub_airy_lt_of_hasLaw_and_good_event
    {N : ℕ} (hN : 0 < N) {t s η_err : ℝ} (ht0 : 0 < t) (hη : 0 < η_err)
    {A_law A_base : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hA_law_herm : ∀ g, (A_law g).IsHermitian) (hA_law_cont : Continuous A_law)
    (hA_base_herm : ∀ g, (A_base g).IsHermitian) (hA_base_cont : Continuous A_base)
    (hLaw : HasLaw
      (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ perturbedGUE (A_base p.1) t p.2)
      ((gaussianMatrixMeasure N).map A_law)
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)))
    {G_good : Set (Fin N × Fin N → ℝ)} (hG_meas : MeasurableSet G_good)
    (hG_prob : (gaussianMatrixMeasure N).real G_goodᶜ <
      η_err / (2 * (2 + |airyFredholmSeries s|)))
    (hG_spec : ∀ g ∈ G_good, Function.Injective (hA_base_herm g).eigenvalues ∧
      |johanssonFredholmSum t (hA_base_herm g).eigenvalues
          (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s) - airyFredholmSeries s| <
        η_err / (2 * (2 + |airyFredholmSeries s|))) :
    |(gaussianMatrixMeasure N).real
        {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
          ((hA_law_herm g).eigenvalues₀ ⟨0, by simpa using hN⟩ - 2) ≤ s} -
      airyFredholmSeries s| < η_err := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s
  let E_mat : Set (Matrix (Fin N) (Fin N) ℂ) := topEigLeSet N r
  have hE_mat_meas : MeasurableSet E_mat := (isClosed_topEigLeSet N r).measurableSet
  have hE_law_eq :
      {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hA_law_herm g).eigenvalues₀ ⟨0, by simpa using hN⟩ - 2) ≤ s} = A_law ⁻¹' E_mat := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_mat, mem_topEigLeSet_iff hN (hA_law_herm g)]
    have hp : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have hinv : ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_neg hNpos.le, neg_div]
    constructor <;> intro h
    · have h1 : (hA_law_herm g).eigenvalues₀ ⟨0, by simpa using hN⟩ - 2 ≤
          s / (N : ℝ) ^ ((2 : ℝ) / 3) := (le_div_iff₀' hp).mpr h
      rw [div_eq_inv_mul, hinv] at h1; dsimp only [r]; linarith
    · have h1 : (hA_law_herm g).eigenvalues₀ ⟨0, by simpa using hN⟩ - 2 ≤
          s / (N : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [div_eq_inv_mul, hinv]; dsimp only [r] at h; linarith
      exact (le_div_iff₀' hp).mp h1
  let P : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun p ↦ perturbedGUE (A_base p.1) t p.2
  have hP_cont : Continuous P := by
    have heq : P = fun p ↦ A_base p.1 + gaussianProfileMatrix (fun _ _ ↦ t / (N : ℝ)) p.2 := by
      funext p
      dsimp only [P]
      rw [perturbedGUE_def, gaussianProfileMatrix_const_eq_smul_gaussianEnsemble ht0.le p.2]
    rw [heq]
    exact (hA_base_cont.comp continuous_fst).add
      ((continuous_gaussianProfileMatrix _).comp continuous_snd)
  let S_prod : Set ((Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) := P ⁻¹' E_mat
  have hS_prod_meas : MeasurableSet S_prod := hE_mat_meas.preimage hP_cont.measurable
  have hmap_eq : (gaussianMatrixMeasure N).real (A_law ⁻¹' E_mat) =
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).real S_prod := by
    have h1 := congr_arg (fun μ : Measure (Matrix (Fin N) (Fin N) ℂ) ↦ μ E_mat) hLaw.map_eq
    rw [Measure.map_apply hP_cont.measurable hE_mat_meas,
      Measure.map_apply hA_law_cont.measurable hE_mat_meas] at h1
    exact congr_arg ENNReal.toReal h1.symm
  let F : (Fin N × Fin N → ℝ) → ℝ := fun g₁ ↦
    (gaussianMatrixMeasure N).real (Prod.mk g₁ ⁻¹' S_prod)
  let oneP : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) → ℝ := 1
  let oneG : (Fin N × Fin N → ℝ) → ℝ := 1
  have hind_int : Integrable (S_prod.indicator oneP)
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
    (integrable_const (1 : ℝ)).indicator hS_prod_meas
  have hF_eq_inner (g₁ : Fin N × Fin N → ℝ) :
      ∫ g₂, S_prod.indicator oneP (g₁, g₂) ∂gaussianMatrixMeasure N = F g₁ := by
    have hrew : (fun g₂ ↦ S_prod.indicator oneP (g₁, g₂)) =
        (Prod.mk g₁ ⁻¹' S_prod).indicator oneG := by
      funext g₂; by_cases h : (g₁, g₂) ∈ S_prod <;> simp [h, oneP, oneG]
    rw [hrew, integral_indicator_one (hS_prod_meas.preimage measurable_prodMk_left)]
  have hF_int : Integrable F (gaussianMatrixMeasure N) := by
    have h1 := hind_int.integral_prod_left
    rwa [show (fun g₁ ↦ ∫ g₂, S_prod.indicator oneP (g₁, g₂)
      ∂gaussianMatrixMeasure N) = F from funext hF_eq_inner] at h1
  have hprob_eq : (gaussianMatrixMeasure N).real (A_law ⁻¹' E_mat) =
      ∫ g₁, F g₁ ∂gaussianMatrixMeasure N := by
    rw [hmap_eq, ← integral_indicator_one hS_prod_meas, integral_prod _ hind_int]
    simp_rw [hF_eq_inner]
  let c : ℝ := airyFredholmSeries s
  let δ_err : ℝ := η_err / (2 * (2 + |c|))
  have hδ_pos : 0 < δ_err := by dsimp only [δ_err]; positivity
  have hF_bd (g₁ : Fin N × Fin N → ℝ) : |F g₁ - c| ≤ 1 + |c| := by
    have h0 : 0 ≤ F g₁ := measureReal_nonneg
    have h1 : F g₁ ≤ 1 := by
      have hm := measureReal_mono (μ := gaussianMatrixMeasure N)
        (Set.subset_univ (Prod.mk g₁ ⁻¹' S_prod))
      rwa [probReal_univ] at hm
    rw [abs_le]; constructor <;> linarith [neg_abs_le c, le_abs_self c]
  have hF_good (g₁ : Fin N × Fin N → ℝ) (hg₁ : g₁ ∈ G_good) : |F g₁ - c| < δ_err := by
    have hpre : Prod.mk g₁ ⁻¹' S_prod =
        {g₂ | (isHermitian_perturbedGUE (hA_base_herm g₁) t g₂).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ r} := by
      ext g₂
      simp only [Set.mem_preimage, S_prod, P, E_mat,
        mem_topEigLeSet_iff hN (isHermitian_perturbedGUE (hA_base_herm g₁) t g₂),
        Set.mem_ofPred_eq]
    have hFg : F g₁ = johanssonFredholmSum t (hA_base_herm g₁).eigenvalues r := by
      dsimp only [F]; rw [hpre]
      exact measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_johanssonFredholmSum hN ht0
        (hA_base_herm g₁) (hG_spec g₁ hg₁).1 r
    rw [hFg]; exact (hG_spec g₁ hg₁).2
  let dom : (Fin N × Fin N → ℝ) → ℝ := fun g₁ ↦
    G_good.indicator (fun _ ↦ δ_err) g₁ + G_goodᶜ.indicator (fun _ ↦ 1 + |c|) g₁
  have hdom_int : Integrable dom (gaussianMatrixMeasure N) :=
    ((integrable_const δ_err).indicator hG_meas).add
      ((integrable_const (1 + |c|)).indicator hG_meas.compl)
  have hpt_le (g₁ : Fin N × Fin N → ℝ) : |F g₁ - c| ≤ dom g₁ := by
    dsimp only [dom]
    by_cases hg₁ : g₁ ∈ G_good
    · rw [Set.indicator_of_mem hg₁, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg₁),
        add_zero]
      exact (hF_good g₁ hg₁).le
    · rw [Set.indicator_of_notMem hg₁, Set.indicator_of_mem hg₁, zero_add]
      exact hF_bd g₁
  have hG_le1 : (gaussianMatrixMeasure N).real G_good ≤ 1 := by
    have hm := measureReal_mono (μ := gaussianMatrixMeasure N) (Set.subset_univ G_good)
    rwa [probReal_univ] at hm
  rw [hE_law_eq, hprob_eq]
  have hsub_int : (∫ g₁, F g₁ ∂gaussianMatrixMeasure N) - c =
      ∫ g₁, (F g₁ - c) ∂gaussianMatrixMeasure N := by
    rw [integral_sub hF_int (integrable_const c), integral_const, probReal_univ, one_smul]
  have hint_dom : ∫ g₁, dom g₁ ∂gaussianMatrixMeasure N =
      δ_err * (gaussianMatrixMeasure N).real G_good +
        (1 + |c|) * (gaussianMatrixMeasure N).real G_goodᶜ := by
    dsimp only [dom]
    rw [integral_add ((integrable_const δ_err).indicator hG_meas)
        ((integrable_const (1 + |c|)).indicator hG_meas.compl),
      integral_indicator_const _ hG_meas, integral_indicator_const _ hG_meas.compl,
      smul_eq_mul, smul_eq_mul, mul_comm _ δ_err, mul_comm _ (1 + |c|)]
  have hfinal_lt : δ_err * (gaussianMatrixMeasure N).real G_good +
      (1 + |c|) * (gaussianMatrixMeasure N).real G_goodᶜ < η_err := by
    have h1 : δ_err * (gaussianMatrixMeasure N).real G_good ≤ δ_err * 1 :=
      mul_le_mul_of_nonneg_left hG_le1 hδ_pos.le
    have h2 : (1 + |c|) * (gaussianMatrixMeasure N).real G_goodᶜ < (1 + |c|) * δ_err :=
      mul_lt_mul_of_pos_left hG_prob (by positivity)
    have hsum_eq : δ_err * 1 + (1 + |c|) * δ_err = η_err / 2 := by
      have hden : 2 + |c| ≠ 0 := by positivity
      dsimp only [δ_err]; field_simp [hden]; ring
    linarith
  calc |(∫ g₁, F g₁ ∂gaussianMatrixMeasure N) - c|
      = |∫ g₁, (F g₁ - c) ∂gaussianMatrixMeasure N| := by rw [hsub_int]
    _ ≤ ∫ g₁, |F g₁ - c| ∂gaussianMatrixMeasure N := abs_integral_le_integral_abs
    _ ≤ ∫ g₁, dom g₁ ∂gaussianMatrixMeasure N :=
        integral_mono (hF_int.sub (integrable_const c)).abs hdom_int hpt_le
    _ = δ_err * (gaussianMatrixMeasure N).real G_good +
          (1 + |c|) * (gaussianMatrixMeasure N).real G_goodᶜ := hint_dom
    _ < η_err := hfinal_lt

end TopEigLevelSet

/-! ### Section 3: Uniform-in-`D` Edge Tracy--Widom Limits and Upper Tails -/

/-- **Uniform-in-`D` Edge Tracy--Widom Limit for Perturbed Generalized Gaussian Matrices**:
for any generalized Wigner variance profile family `s_prof` (`0 < c₁`, `0 ≤ c₂`, `0 ≤ c₃`,
`s_prof N u v = s_prof N v u`, `c₁ / N ≤ s_prof N u v ≤ c₂ / N`,
`|∑_j s_prof N i j - 1| ≤ c₃ / N`) and parameters `C_D > 0`, `δ_D > 0`, `s : ℝ`, `η_err > 0`,
there exist a norm threshold `ε_D > 0` and `N₀ : ℕ` (uniform in `D`) such that for all `N ≥ N₀`
(`0 < N`) and all deterministic Hermitian `D` satisfying `‖D‖ ≤ ε_D`,
`(∑_i ‖D_{ii}‖)/N ≤ C_D N^{-2/3 - δ_D}`, and `(∑_{i,j} ‖D_{ij}‖²)/N ≤ C_D N^{-2/3 - δ_D}`,
the edge-rescaled top-eigenvalue CDF of `gaussianProfileMatrix (s_prof N) g + D` lies within
`η_err` of `airyFredholmSeries s`. -/
theorem exists_uniform_perturbed_generalized_gaussian_edge_cdf_close
    {c₁ c₂ c₃ C_D δ_D : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hCD : 0 < C_D) (hδD : 0 < δ_D)
    (s_prof : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, s_prof N u v = s_prof N v u)
    (hle : ∀ N u v, s_prof N u v ≤ c₂ / (N : ℝ))
    (hge : ∀ (N : ℕ) u v, c₁ / (N : ℝ) ≤ s_prof N u v)
    (hrow : ∀ N i, |∑ j : Fin N, s_prof N i j - 1| ≤ c₃ / (N : ℝ))
    (s : ℝ) {η_err : ℝ} (hη : 0 < η_err) :
    ∃ ε_D > 0, ∃ N₀ : ℕ, ∀ {N : ℕ} (hN : 0 < N), N₀ ≤ N →
      ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
        ‖D‖ ≤ ε_D →
        (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
          C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        |(gaussianMatrixMeasure N).real
            {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
              (((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD).eigenvalues₀
                ⟨0, by simpa using hN⟩ - 2) ≤ s} -
          airyFredholmSeries s| < η_err := by
  let t : ℝ := min (c₁ / 2) (1 / 8)
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have ht_c₁ : t ≤ c₁ / 2 := min_le_left _ _
  have ht1 : t ≤ 1 / 8 := min_le_right _ _
  let ε_D : ℝ := t ^ 2 / 128
  have hε_D : 0 < ε_D := by dsimp only [ε_D]; positivity
  let s_base : (N : ℕ) → Fin N → Fin N → ℝ := fun N i j ↦
    if i = j then s_prof N i i - t / (N : ℝ) else s_prof N i j
  have hsym_base : ∀ N u v, s_base N u v = s_base N v u := fun N u v ↦ by
    dsimp only [s_base]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, hsym N u v]
  have hnn_base : ∀ N u v, 0 ≤ s_base N u v := fun N u v ↦ by
    by_cases hN : 0 < N
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [s_base]
      split_ifs with huv
      · have h1 := hge N u u
        have h2 : t / (N : ℝ) ≤ c₁ / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
      · exact le_trans (div_nonneg hc₁.le hNpos.le) (hge N u v)
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hle_base : ∀ N u v, s_base N u v ≤ c₂ / (N : ℝ) := fun N u v ↦ by
    by_cases hN : 0 < N
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [s_base]
      split_ifs
      · linarith [hle N u u, div_nonneg ht0.le hNpos.le]
      · exact hle N u v
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hge_base : ∀ (N : ℕ) u v, u ≠ v → c₁ / (N : ℝ) ≤ s_base N u v := fun N u v huv ↦ by
    dsimp only [s_base]
    rw [ite_eq_right huv]
    exact hge N u v
  have hrow_base : ∀ N i, |∑ j : Fin N, s_base N i j - 1| ≤ (c₃ + t) / (N : ℝ) := fun N i ↦ by
    by_cases hN : 0 < N
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum : ∑ j : Fin N, s_base N i j = (∑ j : Fin N, s_prof N i j) - t / (N : ℝ) := by
        have hsplit : ∀ j : Fin N, s_base N i j =
            s_prof N i j - (if j = i then t / (N : ℝ) else 0) := fun j ↦ by
          dsimp only [s_base]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
      rw [hsum, show (∑ j : Fin N, s_prof N i j) - t / (N : ℝ) - 1 =
          (∑ j : Fin N, s_prof N i j - 1) - t / (N : ℝ) by ring]
      calc |(∑ j : Fin N, s_prof N i j - 1) - t / (N : ℝ)|
          ≤ |∑ j : Fin N, s_prof N i j - 1| + |t / (N : ℝ)| := abs_sub _ _
        _ ≤ c₃ / (N : ℝ) + t / (N : ℝ) := by
            gcongr
            · exact hrow N i
            · rw [abs_of_nonneg (div_nonneg ht0.le hNpos.le)]
        _ = (c₃ + t) / (N : ℝ) := by rw [add_div]
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ i)
  let δ_err : ℝ := η_err / (2 * (2 + |airyFredholmSeries s|))
  have hδ_pos : 0 < δ_err := by dsimp only [δ_err]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_uniform_johansson_fredholm_good_event hc₁ hc₂
    (by positivity : 0 ≤ c₃ + t) ht0 ht_c₁ ht1 hCD hδD s_base hsym_base hnn_base
    hle_base hge_base hrow_base s hδ_pos
  refine ⟨ε_D, hε_D, N₀, fun {N} hN hNge D hD hD_norm hD_diag hD_frob ↦ ?_⟩
  obtain ⟨G_good, hG_meas, hG_prob, hG_spec⟩ := hN₀ hNge D hD hD_norm hD_diag hD_frob
  let a : Fin N → Fin N → ℝ := fun i j ↦
    if i = j then s_base N i i else s_base N i j - t / (N : ℝ)
  have hs_shift : (fun i j : Fin N ↦
      if i = j then s_base N i i + t / (N : ℝ) else s_base N i j) = s_prof N := by
    ext i j
    dsimp only [s_base]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hLaw := hasLaw_perturbedGUE_add_generalized ht0 (by linarith : t ≤ c₁) (s_base N)
    (fun i ↦ hnn_base N i i) (hge_base N) D
  rw [hs_shift] at hLaw
  exact abs_measureReal_edge_cdf_sub_airy_lt_of_hasLaw_and_good_event hN ht0 hη
    (fun g ↦ (isHermitian_gaussianProfileMatrix (s_prof N) g).add hD)
    ((continuous_gaussianProfileMatrix (s_prof N)).add continuous_const)
    (fun g ↦ (isHermitian_gaussianProfileMatrix a g).add hD)
    ((continuous_gaussianProfileMatrix a).add continuous_const)
    hLaw hG_meas hG_prob hG_spec

/-- **Uniform-in-`D` Upper-Tail Bound for Perturbed Generalized Gaussian Matrices**:
under the same variance profile hypotheses (`0 < c₁`, `0 ≤ c₂`, `0 ≤ c₃`, symmetry,
`c₁ / N ≤ s_prof N u v ≤ c₂ / N`, and `|∑_j s_prof N i j - 1| ≤ c₃ / N`), for any `C_D > 0`,
`δ_D > 0`, `γ > 0`, and `η_err > 0`, there exist `ε_D > 0` and `N₀ : ℕ` (uniform in `D`) such
that for all `N ≥ N₀` (`0 < N`) and all admissible Hermitian `D` with `‖D‖ ≤ ε_D`, the
probability that the top eigenvalue exceeds `2 + N^{-2/3 + γ}` is `< η_err`. -/
theorem exists_uniform_perturbed_generalized_gaussian_upper_tail_lt
    {c₁ c₂ c₃ C_D δ_D : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hCD : 0 < C_D) (hδD : 0 < δ_D)
    (s_prof : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, s_prof N u v = s_prof N v u)
    (hle : ∀ N u v, s_prof N u v ≤ c₂ / (N : ℝ))
    (hge : ∀ (N : ℕ) u v, c₁ / (N : ℝ) ≤ s_prof N u v)
    (hrow : ∀ N i, |∑ j : Fin N, s_prof N i j - 1| ≤ c₃ / (N : ℝ))
    {γ η_err : ℝ} (hγ : 0 < γ) (hη : 0 < η_err) :
    ∃ ε_D > 0, ∃ N₀ : ℕ, ∀ {N : ℕ} (hN : 0 < N), N₀ ≤ N →
      ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
        ‖D‖ ≤ ε_D →
        (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
          C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (gaussianMatrixMeasure N).real
          {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
            ((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD).eigenvalues₀
              ⟨0, by simpa using hN⟩} < η_err := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp tendsto_airyFredholmSeries_atTop (η_err / 2)
    (half_pos hη)
  have hFM : |airyFredholmSeries M - 1| < η_err / 2 := by
    simpa [Real.dist_eq] using hM M le_rfl
  obtain ⟨ε_D, hε_D, N₁, hN₁⟩ := exists_uniform_perturbed_generalized_gaussian_edge_cdf_close
    hc₁ hc₂ hc₃ hCD hδD s_prof hsym hle hge hrow M (half_pos hη)
  have hpow_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp (hpow_tend.eventually (Filter.eventually_ge_atTop M))
  refine ⟨ε_D, hε_D, max N₁ N₂, fun {N} hN hNge D hD hD_norm hD_diag hD_frob ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcdf := hN₁ hN ((le_max_left _ _).trans hNge) D hD hD_norm hD_diag hD_frob
  have hM_le : M ≤ (N : ℝ) ^ γ := hN₂ N ((le_max_right _ _).trans hNge)
  let E_le : Set (Fin N × Fin N → ℝ) :=
    {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
      (((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD).eigenvalues₀
        ⟨0, by simpa using hN⟩ - 2) ≤ M}
  have hE_le_meas : MeasurableSet E_le := by
    let r : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * M
    have heq : E_le = (fun g ↦ gaussianProfileMatrix (s_prof N) g + D) ⁻¹' topEigLeSet N r := by
      ext g
      simp only [E_le, Set.mem_ofPred_eq, Set.mem_preimage,
        mem_topEigLeSet_iff hN ((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD)]
      have hp : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
      have hinv : ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_neg hNpos.le, neg_div]
      constructor <;> intro h
      · have h1 := (le_div_iff₀' hp).mpr h
        rw [div_eq_inv_mul, hinv] at h1; dsimp only [r]; linarith
      · have h1 : ((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD).eigenvalues₀
            ⟨0, by simpa using hN⟩ - 2 ≤ M / (N : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [div_eq_inv_mul, hinv]; dsimp only [r] at h; linarith
        exact (le_div_iff₀' hp).mp h1
    rw [heq]
    exact (isClosed_topEigLeSet N r).measurableSet.preimage
      ((continuous_gaussianProfileMatrix (s_prof N)).add continuous_const).measurable
  have hsub : {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
      ((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD).eigenvalues₀
        ⟨0, by simpa using hN⟩} ⊆ E_leᶜ := by
    intro g hg hg_le
    simp only [Set.mem_ofPred_eq] at hg
    simp only [E_le, Set.mem_ofPred_eq] at hg_le
    have hp : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have hinv : ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_neg hNpos.le, neg_div]
    have h1 := (le_div_iff₀' hp).mpr hg_le
    rw [div_eq_inv_mul, hinv] at h1
    have h2 : (N : ℝ) ^ (-(2 : ℝ) / 3) * M ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
      rw [Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hNpos.le _)
    linarith
  have hle_compl : (gaussianMatrixMeasure N).real
      {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
        ((isHermitian_gaussianProfileMatrix (s_prof N) g).add hD).eigenvalues₀
          ⟨0, by simpa using hN⟩} ≤ 1 - (gaussianMatrixMeasure N).real E_le := by
    calc (gaussianMatrixMeasure N).real _
        ≤ (gaussianMatrixMeasure N).real E_leᶜ := measureReal_mono hsub
      _ = 1 - (gaussianMatrixMeasure N).real E_le := probReal_compl_eq_one_sub hE_le_meas
  have h1 := (abs_lt.mp hcdf).1
  have h2 := (abs_lt.mp hFM).1
  linarith

/-- **Uniform-in-`D` Edge Tracy--Widom Limit for Perturbed GUE**:
for `C_D > 0`, `δ_D > 0`, `s : ℝ`, and `η_err > 0`, there exist `ε_D > 0` and `N₀ : ℕ` (uniform in
`D`) such that for all `N ≥ N₀` (`0 < N`) and all deterministic Hermitian `D` satisfying
`‖D‖ ≤ ε_D`, `(∑_i ‖D_{ii}‖)/N ≤ C_D N^{-2/3 - δ_D}`, and
`(∑_{i,j} ‖D_{ij}‖²)/N ≤ C_D N^{-2/3 - δ_D}`, the edge-rescaled top-eigenvalue CDF of
`gaussianEnsemble 2 N g + D` lies within `η_err` of `airyFredholmSeries s`. -/
theorem exists_uniform_perturbed_gue_edge_cdf_close
    {C_D δ_D : ℝ} (hCD : 0 < C_D) (hδD : 0 < δ_D)
    (s : ℝ) {η_err : ℝ} (hη : 0 < η_err) :
    ∃ ε_D > 0, ∃ N₀ : ℕ, ∀ {N : ℕ} (hN : 0 < N), N₀ ≤ N →
      ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
        ‖D‖ ≤ ε_D →
        (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
          C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        |(gaussianMatrixMeasure N).real
            {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
              (((isHermitian_gaussianEnsemble 2 N g).add hD).eigenvalues₀
                ⟨0, by simpa using hN⟩ - 2) ≤ s} -
          airyFredholmSeries s| < η_err := by
  let t : ℝ := 1 / 8
  have ht0 : 0 < t := by dsimp only [t]; norm_num
  have ht1 : t ≤ 1 / 8 := by dsimp only [t]; norm_num
  let ε_D : ℝ := t ^ 2 / 128
  have hε_D : 0 < ε_D := by dsimp only [ε_D]; positivity
  let δ_err : ℝ := η_err / (2 * (2 + |airyFredholmSeries s|))
  have hδ_pos : 0 < δ_err := by dsimp only [δ_err]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_uniform_johansson_fredholm_good_event_gue ht0 ht1 hCD hδD s hδ_pos
  refine ⟨ε_D, hε_D, N₀, fun {N} hN hNge D hD hD_norm hD_diag hD_frob ↦ ?_⟩
  obtain ⟨G_good, hG_meas, hG_prob, hG_spec⟩ := hN₀ hNge D hD hD_norm hD_diag hD_frob
  have hgue_cont : Continuous (fun g ↦ gaussianEnsemble 2 N g + D) := by
    have heq :
        gaussianEnsemble 2 N = gaussianProfileMatrix (fun _ _ : Fin N ↦ (1 : ℝ) / (N : ℝ)) :=
      funext fun g ↦ by
        rw [gaussianProfileMatrix_const_eq_smul_gaussianEnsemble zero_le_one g, Real.sqrt_one,
          Complex.ofReal_one, one_smul]
    rw [heq]
    exact (continuous_gaussianProfileMatrix _).add continuous_const
  exact abs_measureReal_edge_cdf_sub_airy_lt_of_hasLaw_and_good_event hN ht0 hη
    (fun g ↦ (isHermitian_gaussianEnsemble 2 N g).add hD) hgue_cont
    (fun g ↦ (isHermitian_gaussianProfileMatrix (gueScaledProfile t N) g).add hD)
    ((continuous_gaussianProfileMatrix (gueScaledProfile t N)).add continuous_const)
    (hasLaw_perturbedGUE_add_gueScaledProfile ht0 (by dsimp only [t]; norm_num) D)
    hG_meas hG_prob hG_spec

end PaperLib.ProbabilityTheory
