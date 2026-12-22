module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.PacBayes.Basic
import PaperLib.Probability.PacBayes.CovarianceLowerTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Lower-Tail Concentration for Empirical PSD Quadratic Forms

Uniform non-asymptotic lower-tail concentration for empirical averages of i.i.d. random
positive-semidefinite matrices `(d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ ω).toEuclideanLin u⟫` on
`EuclideanSpace ℝ (Fin n)` under uniform directional `L²`–`L¹` hypercontractivity (Oliveira 2016):

1. **Product-measure and general `iIndepFun` PSD quadratic-form lower tails**:
   `ProbabilityTheory.oliveira_psd_quadratic_lower_tail_pi` and
   `ProbabilityTheory.oliveira_psd_quadratic_lower_tail` establish with probability at least
   `1 - δ` simultaneously for all `u : EuclideanSpace ℝ (Fin n)` that
   `(1 - 7 * h * √((n + 2 * log (2 / δ)) / d)) * ⟪u, Σ u⟫ ≤ d⁻¹ * ∑ ℓ, ⟪u, (A ℓ ω) u⟫`,
   reducing singular population expectations `Σ` via spectral whitening and combining trace-cutoff
   truncation with Bennett/Bernstein concentration and Gaussian Donsker–Varadhan smoothing.
2. **Planar non-vacuity and spiky sharpness witnesses**:
   `ProbabilityTheory.exists_fin_two_psd_lower_tail_witness` constructs a non-degenerate `2 × 2`
   rank-one PSD matrix law with `Σ = I₂`, `h = 2`, and strictly positive lower-tail bound at
   `d = 2000`, while `ProbabilityTheory.exists_fin_two_spiky_psd_lower_tail_counterexample` shows
   that a spiky rank-one PSD law with growing `L²`–`L¹` ratio `√(2 d)` exhibits singular empirical
   averages with probability at least `1 / 2`.

## Main declarations

* `ProbabilityTheory.oliveira_psd_quadratic_lower_tail_pi`
* `ProbabilityTheory.oliveira_psd_quadratic_lower_tail`
* `ProbabilityTheory.exists_fin_two_psd_lower_tail_witness`
* `ProbabilityTheory.exists_fin_two_spiky_psd_lower_tail_counterexample`

## References

* Dave Van Veen, Ajil Jalal, Mahdi Soltanolkotabi, Eric Price, Sriram Vishwanath, et al.,
  *Compressed Sensing with Deep Image Prior and Learned Regularization*, arXiv:1806.06438 (2018)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Finset InformationTheory MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal ProbabilityTheory
  RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Matrix Measurability, Quadratic Moments, and Gaussian Norm Moments -/

section Helpers

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (h0 x)).trans_le (hB x))

private lemma measurableSet_posSemidef (n : ℕ) :
    MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  rw [show {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      (⋂ i : Fin n, ⋂ j : Fin n, {M : Matrix (Fin n) (Fin n) ℝ | M j i = M i j}) ∩
        (⋂ x : Fin n → ℝ, {M : Matrix (Fin n) (Fin n) ℝ | 0 ≤ x ⬝ᵥ M.mulVec x}) by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨fun ⟨hH, hpos⟩ ↦
        ⟨fun i j ↦ by simpa using hH.apply i j, fun x ↦ by simpa using hpos x⟩,
      fun ⟨hs, hpos⟩ ↦ ⟨by ext i j; simp [hs i j], fun x ↦ by simpa using hpos x⟩⟩]
  exact (IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_iInter fun x ↦ isClosed_le continuous_const (by fun_prop))).measurableSet

private lemma inner_toEuclideanLin_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫ = ∑ i : Fin n, ∑ j : Fin n, u.ofLp i * v.ofLp j * M i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_inner_toEuclideanLin {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ⟪u, M.toEuclideanLin v⟫ := by
  simp_rw [inner_toEuclideanLin_eq_sum]; fun_prop

private lemma inner_single_toEuclideanLin_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) :
    ⟪EuclideanSpace.single j (1 : ℝ), M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ =
      M j j := by
  rw [inner_toEuclideanLin_eq_sum]; simp [PiLp.single_apply]

private lemma posSemidef_inner_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  have h := hM.dotProduct_mulVec_nonneg v.ofLp
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simpa only [dotProduct, star_trivial, mul_comm (v.ofLp _)] using h

private lemma inner_toEuclideanLin_le_norm_sq_mul_trace {r : ℕ}
    {N : Matrix (Fin r) (Fin r) ℝ} (hN : N.PosSemidef) (θ : EuclideanSpace ℝ (Fin r)) :
    ⟪θ, N.toEuclideanLin θ⟫ ≤ ‖θ‖ ^ 2 * N.trace := by
  have hH : N.IsHermitian := hN.isHermitian
  let b := hH.eigenvectorBasis
  have hrepr : θ = ∑ j : Fin r, ⟪b j, θ⟫ • b j := (b.sum_repr' θ).symm
  have hquad : ⟪θ, N.toEuclideanLin θ⟫ = ∑ j : Fin r, hH.eigenvalues j * ⟪b j, θ⟫ ^ 2 := by
    conv_lhs => rw [hrepr]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ ⟪b j, θ⟫)
  have hnorm : ‖θ‖ ^ 2 = ∑ j : Fin r, ⟪b j, θ⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hrepr]
    rw [b.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  have htr : N.trace = ∑ j : Fin r, hH.eigenvalues j := by
    simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using
      hH.trace_pow_eq_sum_eigenvalues_pow 1
  rw [hquad, hnorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans_eq (mul_comm _ _)
  rw [htr]; exact Finset.single_le_sum (fun k _ ↦ hN.eigenvalues_nonneg k) (Finset.mem_univ j)

private lemma memLp_inner_toEuclideanLin {n : ℕ} {P_A : Measure (Matrix (Fin n) (Fin n) ℝ)}
    (h_lp : ∀ i j : Fin n, MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) 2 P_A)
    (u v : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ⟪u, M.toEuclideanLin v⟫) 2 P_A := by
  simp_rw [inner_toEuclideanLin_eq_sum]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    memLp_finsetSum Finset.univ fun j _ ↦ (h_lp i j).const_mul (u.ofLp i * v.ofLp j)

private lemma integrable_inner_toEuclideanLin {n : ℕ} {P_A : Measure (Matrix (Fin n) (Fin n) ℝ)}
    [IsFiniteMeasure P_A]
    (h_lp : ∀ i j : Fin n, MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) 2 P_A)
    (u v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ⟪u, M.toEuclideanLin v⟫) P_A :=
  (memLp_inner_toEuclideanLin h_lp u v).integrable one_le_two

private lemma inner_toEuclideanLin_expectedMatrix {n : ℕ}
    {P_A : Measure (Matrix (Fin n) (Fin n) ℝ)} [IsFiniteMeasure P_A]
    (h_lp : ∀ i j : Fin n, MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) 2 P_A)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A).toEuclideanLin v⟫ =
      ∫ N, ⟪u, N.toEuclideanLin v⟫ ∂P_A := by
  have hint : ∀ i j : Fin n, Integrable (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N i j) P_A :=
    fun i j ↦ (h_lp i j).integrable one_le_two
  simp_rw [inner_toEuclideanLin_eq_sum, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two hf0 hg0 (by simpa using hf) (by simpa using hg)
  have hsq : ∀ φ : α → ℝ,
      (∫ x, φ x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x, φ x ^ 2 ∂μ) := fun φ ↦ by
    rw [← Real.sqrt_eq_rpow]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
  rwa [hsq f, hsq g] at h

private lemma multivariateGaussian_smul_one_eq_map_stdGaussian {r : ℕ}
    (u : EuclideanSpace ℝ (Fin r)) {β : ℝ} (hβ : 0 ≤ β) :
    multivariateGaussian u (β • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun g ↦ u + Real.sqrt β • g) := by
  have hsqrt : CFC.sqrt (β • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      Real.sqrt β • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hβ))
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg β)))).mpr
      (by rw [smul_mul_smul_comm, one_mul, Real.mul_self_sqrt hβ])
  rw [multivariateGaussian, hsqrt]; congr 1; ext g i; simp

private lemma integrable_and_integral_norm_pow_four_gaussian_le {r n : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) {u : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) :
    let β2 : ℝ := (2 * (n : ℝ))⁻¹
    let Q := multivariateGaussian u (β2 • (1 : Matrix (Fin r) (Fin r) ℝ))
    Integrable (fun θ ↦ ‖θ‖ ^ 4) Q ∧ ∫ θ, ‖θ‖ ^ 4 ∂Q ≤ (14 : ℝ) := by
  intro β2 Q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hr.trans_le hrn)
  have hβ2_pos : 0 < β2 := by positivity
  let γ : Measure (EuclideanSpace ℝ (Fin r)) := stdGaussian (EuclideanSpace ℝ (Fin r))
  have hγ4 : MemLp id 4 γ := IsGaussian.memLp_id γ 4 (by simp)
  have hQ_int : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ 4) Q := by
    simpa only [id_eq] using (IsGaussian.memLp_id Q 4 (by simp)).integrable_norm_pow
      (p := (4 : ℕ)) (by decide)
  have hγ_int4 : Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦ ‖g‖ ^ 4) γ := by
    simpa only [id_eq] using hγ4.integrable_norm_pow (p := (4 : ℕ)) (by decide)
  have hγ_coord : ∀ j : Fin r, ∫ g : EuclideanSpace ℝ (Fin r), (g.ofLp j) ^ 4 ∂γ = 3 := fun j ↦ by
    dsimp only [γ]
    rw [(map_pi_eq_stdGaussian (ι := Fin r)).symm, integral_map (Measurable.aemeasurable
        (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))]
    have hlaw : HasLaw (fun x : Fin r → ℝ ↦ x j) (gaussianReal 0 1)
        (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin r ↦ gaussianReal 0 1) j).hasLaw
    rw [show (fun x : Fin r → ℝ ↦ ((WithLp.toLp 2 x).ofLp j) ^ 4) =
        (fun t : ℝ ↦ (t - 0) ^ 4) ∘ (fun x : Fin r → ℝ ↦ x j) by ext x; simp,
      hlaw.integral_comp (Continuous.aestronglyMeasurable (by fun_prop)),
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1]; norm_num
  have hγ_bd4 : ∫ g, ‖g‖ ^ 4 ∂γ ≤ 3 * (r : ℝ) ^ 2 :=
    integral_norm_pow_four_le_of_isotropic_fourth_moment hγ4 (by norm_num)
      fun j ↦ (hγ_coord j).le
  refine ⟨hQ_int, ?_⟩
  dsimp only [Q]
  rw [multivariateGaussian_smul_one_eq_map_stdGaussian u hβ2_pos.le, integral_map
    (Measurable.aemeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))]
  have hpt : ∀ g : EuclideanSpace ℝ (Fin r),
      ‖u + Real.sqrt β2 • g‖ ^ 4 ≤ 8 * ‖u‖ ^ 4 + 8 * β2 ^ 2 * ‖g‖ ^ 4 := fun g ↦ by
    have hn : ‖Real.sqrt β2 • g‖ = Real.sqrt β2 * ‖g‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs : (Real.sqrt β2 * ‖g‖) ^ 2 = β2 * ‖g‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hβ2_pos.le]
    have hsq : ‖u + Real.sqrt β2 • g‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * (β2 * ‖g‖ ^ 2) := by
      nlinarith [norm_add_le u (Real.sqrt β2 • g), norm_nonneg (u + Real.sqrt β2 • g),
        norm_nonneg u, norm_nonneg g, sq_nonneg (‖u‖ - Real.sqrt β2 * ‖g‖)]
    have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    have hrew4 : ‖u + Real.sqrt β2 • g‖ ^ 4 = (‖u + Real.sqrt β2 • g‖ ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (‖u‖ ^ 2 - β2 * ‖g‖ ^ 2)]
  have hbd_int : Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦
      8 * ‖u‖ ^ 4 + 8 * β2 ^ 2 * ‖g‖ ^ 4) γ := (integrable_const _).add (hγ_int4.const_mul _)
  have hshift_int : Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦
      ‖u + Real.sqrt β2 • g‖ ^ 4) γ :=
    hbd_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun g ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hpt g)
  have hr_β2 : (r : ℝ) * β2 ≤ (2⁻¹ : ℝ) := by
    dsimp only [β2]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact le_trans (Nat.cast_le.mpr hrn) (by linarith)
  calc ∫ g, ‖u + Real.sqrt β2 • g‖ ^ 4 ∂γ
      ≤ ∫ g, (8 * ‖u‖ ^ 4 + 8 * β2 ^ 2 * ‖g‖ ^ 4) ∂γ := integral_mono hshift_int hbd_int hpt
    _ = 8 * ‖u‖ ^ 4 + 8 * β2 ^ 2 * ∫ g, ‖g‖ ^ 4 ∂γ := by
        rw [integral_add (integrable_const _) (hγ_int4.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ 8 * 1 ^ 4 + 8 * (3 * ((r : ℝ) * β2) ^ 2) := by
        rw [hu]; nlinarith [sq_nonneg β2]
    _ ≤ 14 := by nlinarith [pow_le_pow_left₀ (by positivity) hr_β2 2]

private lemma pi_posSemidef_spec {d n : ℕ} {P : Measure (Matrix (Fin n) (Fin n) ℝ)}
    [IsProbabilityMeasure P] (hP : ∀ᵐ M ∂P, M.PosSemidef) :
    let E : Set (Fin d → Matrix (Fin n) (Fin n) ℝ) := {A | ∀ ℓ, (A ℓ).PosSemidef}
    MeasurableSet E ∧ (Measure.pi fun _ : Fin d ↦ P).real E = 1 := by
  refine ⟨?_, (measureReal_congr ?_).trans probReal_univ⟩
  · rw [show {A : Fin d → Matrix (Fin n) (Fin n) ℝ | ∀ ℓ, (A ℓ).PosSemidef} =
        ⋂ ℓ : Fin d, (fun A : Fin d → Matrix (Fin n) (Fin n) ℝ ↦ A ℓ) ⁻¹' {N | N.PosSemidef} by
      ext A; simp]
    exact MeasurableSet.iInter fun ℓ ↦
      (measurableSet_posSemidef n).preimage (measurable_pi_apply ℓ)
  · have hae : ∀ᵐ A ∂(Measure.pi fun _ : Fin d ↦ P), ∀ ℓ, (A ℓ).PosSemidef := eventually_all.mpr
      fun ℓ ↦ (measurePreserving_eval (fun _ : Fin d ↦ P) ℓ).quasiMeasurePreserving.ae hP
    filter_upwards [hae] with A hA; simp [hA]

private lemma twoPointMatrixMeasure_spec {n : ℕ} (M₀ M₁ : Matrix (Fin n) (Fin n) ℝ)
    (hM₀ : M₀.PosSemidef) (hM₁ : M₁.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ P : Measure (Matrix (Fin n) (Fin n) ℝ), ∃ _ : IsProbabilityMeasure P,
      (∀ᵐ M ∂P, M.PosSemidef) ∧
      (∀ i j : Fin n, MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) 2 P) ∧
      (∀ f : Matrix (Fin n) (Fin n) ℝ → ℝ, Continuous f →
        ∫ M, f M ∂P = (1 - p) * f M₀ + p * f M₁) ∧
      (∀ S : Set (Matrix (Fin n) (Fin n) ℝ), MeasurableSet S → M₀ ∈ S → 1 - p ≤ P.real S) := by
  classical
  let pts : Bool → Matrix (Fin n) (Fin n) ℝ := fun b ↦ if b then M₀ else M₁
  let w₀ : ℝ≥0 := (1 - p).toNNReal; let w₁ : ℝ≥0 := p.toNNReal
  have hw₀ : (w₀ : ℝ) = 1 - p := Real.coe_toNNReal _ (sub_nonneg.mpr hp1)
  have hw₁ : (w₁ : ℝ) = p := Real.coe_toNNReal _ hp0
  let μ₀ : Measure Bool := (w₀ : ℝ≥0∞) • Measure.dirac true + (w₁ : ℝ≥0∞) • Measure.dirac false
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hsum : w₀ + w₁ = 1 := by ext; simp only [NNReal.coe_add, NNReal.coe_one, hw₀, hw₁]; ring
    simp only [← ENNReal.coe_add, hsum, ENNReal.coe_one]⟩
  let P : Measure (Matrix (Fin n) (Fin n) ℝ) := μ₀.map pts
  have hpts_meas : Measurable pts := measurable_of_finite pts
  have hμ₀_apply : ∀ s : Set Bool,
      μ₀.real s = (if true ∈ s then (w₀ : ℝ) else 0) + (if false ∈ s then (w₁ : ℝ) else 0) :=
    fun s ↦ by
      rw [Measure.real_def]
      simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete),
        smul_eq_mul, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [apply_ite ENNReal.toReal, ENNReal.coe_toReal, ENNReal.toReal_zero]
  refine ⟨P, (Measure.isProbabilityMeasure_map_iff hpts_meas.aemeasurable).mpr hμ₀_prob,
    ?_, ?_, ?_, ?_⟩
  · rw [ae_map_iff hpts_meas.aemeasurable (measurableSet_posSemidef n)]
    exact ae_of_all _ fun b ↦ by cases b <;> simp [pts, hM₀, hM₁]
  · intro i j
    rw [memLp_map_measure_iff Matrix.measurable_apply.aestronglyMeasurable hpts_meas.aemeasurable]
    exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (|M₀ i j| + |M₁ i j|)
      (ae_of_all _ fun b ↦ by cases b <;> simp [pts, Real.norm_eq_abs])
  · intro f hf
    rw [integral_map hpts_meas.aemeasurable hf.aestronglyMeasurable,
      integral_fintype (f := fun b ↦ f (pts b)) Integrable.of_finite, Fintype.sum_bool]
    simp only [hμ₀_apply, smul_eq_mul, pts, ↓reduceIte, Set.mem_singleton_iff,
      Bool.true_eq_false, Bool.false_eq_true, hw₀, hw₁]; ring
  · intro S hS hM₀S
    have hpre : ({true} : Set Bool) ⊆ pts ⁻¹' S := fun b hb ↦ by
      rcases hb with rfl; simpa [pts] using hM₀S
    calc 1 - p = μ₀.real ({true} : Set Bool) := by rw [hμ₀_apply]; simp [hw₀]
      _ ≤ μ₀.real (pts ⁻¹' S) := measureReal_mono hpre
      _ = P.real S := by rw [Measure.real_def, Measure.real_def, Measure.map_apply hpts_meas hS]

end Helpers

/-! ### 2. Isotropic PSD Quadratic-Form Lower Tail via Trace Truncation -/

section IsotropicPsdLowerTail

private lemma isotropic_exp_trunc_pi_le_one {r d : ℕ}
    {P_B : Measure (Matrix (Fin r) (Fin r) ℝ)} [IsProbabilityMeasure P_B]
    {B_tr : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hBtr_meas : Measurable B_tr) (hBtr_psd : ∀ N, (B_tr N).PosSemidef)
    {M t η k1 h : ℝ} (ht_pos : 0 < t) (hBtr_tr_le : ∀ N, (B_tr N).trace ≤ M)
    (hBtr_mean_ge : ∀ θ : EuclideanSpace ℝ (Fin r),
      (1 - k1 * η) * ‖θ‖ ^ 2 ≤ ∫ N, ⟪θ, (B_tr N).toEuclideanLin θ⟫ ∂P_B)
    (hBtr_sq_theta : ∀ θ : EuclideanSpace ℝ (Fin r),
      ∫ N, ⟪θ, (B_tr N).toEuclideanLin θ⟫ ^ 2 ∂P_B ≤ h ^ 2 * ‖θ‖ ^ 4)
    (θ : EuclideanSpace ℝ (Fin r)) :
    ∫ B_seq : Fin d → Matrix (Fin r) (Fin r) ℝ,
      Real.exp ((d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 -
        ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4 -
        t * ∑ ℓ : Fin d, ⟪θ, (B_tr (B_seq ℓ)).toEuclideanLin θ⟫)
      ∂(Measure.pi fun _ : Fin d ↦ P_B) ≤ 1 := by
  let Pd : Measure (Fin d → Matrix (Fin r) (Fin r) ℝ) := Measure.pi fun _ : Fin d ↦ P_B
  have hsingle : ∫ N, Real.exp (-t * ⟪θ, (B_tr N).toEuclideanLin θ⟫) ∂P_B ≤
      Real.exp (-t * (1 - k1 * η) * ‖θ‖ ^ 2 + (t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) := by
    let q : Matrix (Fin r) (Fin r) ℝ → ℝ := fun N ↦ ⟪θ, (B_tr N).toEuclideanLin θ⟫
    have hq_meas : Measurable q := (continuous_inner_toEuclideanLin θ θ).measurable.comp hBtr_meas
    have hq_nn : ∀ N, 0 ≤ q N := fun N ↦ posSemidef_inner_nonneg (hBtr_psd N) θ
    have hq_bdd : ∀ N, q N ≤ ‖θ‖ ^ 2 * M := fun N ↦
      (inner_toEuclideanLin_le_norm_sq_mul_trace (hBtr_psd N) θ).trans
        (mul_le_mul_of_nonneg_left (hBtr_tr_le N) (sq_nonneg _))
    have hq_int := integrable_of_nonneg_le hq_meas hq_nn hq_bdd (μ := P_B)
    have hq2_int := integrable_of_nonneg_le (hq_meas.pow_const 2) (fun _ ↦ sq_nonneg _)
      (fun N ↦ pow_le_pow_left₀ (hq_nn N) (hq_bdd N) 2) (μ := P_B)
    have hexp_int := integrable_of_nonneg_le
      (Real.continuous_exp.measurable.comp (measurable_const.mul hq_meas))
      (fun _ ↦ (Real.exp_pos _).le) (fun N ↦ Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) (hq_nn N))) (μ := P_B)
    have h1_int : Integrable (fun N ↦ 1 - t * q N) P_B :=
      (integrable_const (1 : ℝ)).sub (hq_int.const_mul t)
    have h2_int : Integrable (fun N ↦ (t ^ 2 / 2) * (q N) ^ 2) P_B :=
      hq2_int.const_mul (t ^ 2 / 2)
    calc ∫ N, Real.exp (-t * q N) ∂P_B
        ≤ ∫ N, ((1 - t * q N) + (t ^ 2 / 2) * (q N) ^ 2) ∂P_B :=
          integral_mono hexp_int (h1_int.add h2_int) fun N ↦ by
            have hle := Real.exp_le_one_add_add_sq_div_two_of_nonpos
              (x := -(t * q N)) (neg_nonpos.mpr (mul_nonneg ht_pos.le (hq_nn N)))
            rw [show -t * q N = -(t * q N) by ring]
            linarith [show (t * q N) ^ 2 / 2 = (t ^ 2 / 2) * (q N) ^ 2 by ring]
      _ = 1 - t * (∫ N, q N ∂P_B) + (t ^ 2 / 2) * (∫ N, (q N) ^ 2 ∂P_B) := by
          rw [integral_add h1_int h2_int,
            integral_sub (integrable_const (1 : ℝ)) (hq_int.const_mul t),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 - t * ((1 - k1 * η) * ‖θ‖ ^ 2) + (t ^ 2 / 2) * (h ^ 2 * ‖θ‖ ^ 4) := by
          linarith [mul_le_mul_of_nonneg_left (hBtr_mean_ge θ) ht_pos.le,
            mul_le_mul_of_nonneg_left (hBtr_sq_theta θ) (by positivity : 0 ≤ t ^ 2 / 2)]
      _ ≤ Real.exp (-t * (1 - k1 * η) * ‖θ‖ ^ 2 + (t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) := by
          linarith [Real.add_one_le_exp
            (-t * (1 - k1 * η) * ‖θ‖ ^ 2 + (t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4)]
  let φ : Matrix (Fin r) (Fin r) ℝ → ℝ := fun N ↦ -⟪θ, (B_tr N).toEuclideanLin θ⟫
  have hφ_meas : Measurable φ :=
    ((continuous_inner_toEuclideanLin θ θ).measurable.comp hBtr_meas).neg
  let Y : Fin d → (Fin d → Matrix (Fin r) (Fin r) ℝ) → ℝ := fun ℓ B_seq ↦ φ (B_seq ℓ)
  have hY_meas : ∀ ℓ, Measurable (Y ℓ) := fun ℓ ↦ hφ_meas.comp (measurable_pi_apply ℓ)
  have hind : iIndepFun Y Pd := (iIndepFun_pi (μ := fun _ : Fin d ↦ P_B)
    (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hprod_le : mgf (∑ ℓ : Fin d, Y ℓ) Pd t ≤
      Real.exp (-(d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 +
        ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) := by
    rw [iIndepFun.mgf_sum hind hY_meas Finset.univ]
    calc ∏ ℓ : Fin d, mgf (Y ℓ) Pd t
        ≤ ∏ _ : Fin d, Real.exp (-t * (1 - k1 * η) * ‖θ‖ ^ 2 +
            (t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) := by
          gcongr with ℓ _
          · exact fun _ _ ↦ mgf_nonneg
          · rw [mgf_congr_of_identDistrib (Y ℓ) φ
              ⟨(hY_meas ℓ).aemeasurable, hφ_meas.aemeasurable,
                (Measure.map_map hφ_meas (measurable_pi_apply ℓ)).symm.trans
                  (by rw [(measurePreserving_eval (fun _ : Fin d ↦ P_B) ℓ).map_eq])⟩]
            simpa only [mgf, φ, mul_neg, neg_mul] using hsingle
      _ = Real.exp (-(d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 +
            ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) := by
          rw [Finset.prod_const, Finset.card_fin, ← exp_natCast_mul]; congr 1; ring
  have hrew : (fun B_seq : Fin d → Matrix (Fin r) (Fin r) ℝ ↦
      Real.exp ((d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 - ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4 -
        t * ∑ ℓ : Fin d, ⟪θ, (B_tr (B_seq ℓ)).toEuclideanLin θ⟫)) =
      fun B_seq ↦ Real.exp ((d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 -
        ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) * Real.exp (t * (∑ ℓ : Fin d, Y ℓ) B_seq) := by
    ext B_seq; rw [← Real.exp_add, Finset.sum_apply]; congr 1
    simp only [Y, φ, Finset.sum_neg_distrib]; ring
  rw [hrew, integral_const_mul]
  change Real.exp ((d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 -
      ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) * mgf (∑ ℓ : Fin d, Y ℓ) Pd t ≤ 1
  exact (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; convert Real.exp_zero; ring)

private lemma trace_trunc_moments_and_bernstein {r n d : ℕ}
    (hr : 0 < r) (hr_pos : (0 : ℝ) < r) (hn_pos : (0 : ℝ) < n) (hd_pos : (0 : ℝ) < d)
    {P_B : Measure (Matrix (Fin r) (Fin r) ℝ)} [IsProbabilityMeasure P_B]
    (hB_psd : ∀ᵐ B ∂P_B, B.PosSemidef)
    (hB_lp : ∀ k l : Fin r, MemLp (fun B : Matrix (Fin r) (Fin r) ℝ ↦ B k l) 2 P_B)
    (hB_iso : ∀ v : EuclideanSpace ℝ (Fin r), ∫ B, ⟪v, B.toEuclideanLin v⟫ ∂P_B = ‖v‖ ^ 2)
    {h : ℝ} (hh_pos : 0 < h)
    (hB_l2 : ∀ v : EuclideanSpace ℝ (Fin r),
      ∫ B, ⟪v, B.toEuclideanLin v⟫ ^ 2 ∂P_B ≤ h ^ 2 * ‖v‖ ^ 4)
    {δ L η : ℝ} (hδ0 : 0 < δ) (hL_pos : 0 < L) (hL_def : L = Real.log (2 / δ))
    (hη_pos : 0 < η) (hη_sq : η ^ 2 = h ^ 2 * (((n : ℝ) + 2 * L) / (d : ℝ))) :
    let k1 : ℝ := (3 / 10 : ℝ)
    let ku : ℝ := (9 / 5 : ℝ)
    let M : ℝ := (r : ℝ) * h ^ 2 / (k1 * η)
    ∃ B_tr : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ,
      Measurable B_tr ∧ (∀ N, (B_tr N).PosSemidef) ∧ (∀ N, (B_tr N).trace ≤ M) ∧
      (∀ N θ, N.PosSemidef → ⟪θ, (B_tr N).toEuclideanLin θ⟫ ≤ ⟪θ, N.toEuclideanLin θ⟫) ∧
      (∀ θ : EuclideanSpace ℝ (Fin r),
        (1 - k1 * η) * ‖θ‖ ^ 2 ≤ ∫ N, ⟪θ, (B_tr N).toEuclideanLin θ⟫ ∂P_B) ∧
      (∀ θ : EuclideanSpace ℝ (Fin r),
        ∫ N, ⟪θ, (B_tr N).toEuclideanLin θ⟫ ^ 2 ∂P_B ≤ h ^ 2 * ‖θ‖ ^ 4) ∧
      ∃ E₂ : Set (Fin d → Matrix (Fin r) (Fin r) ℝ), MeasurableSet E₂ ∧
        (Measure.pi fun _ : Fin d ↦ P_B).real E₂ᶜ ≤ δ / 2 ∧
        ∀ B_seq ∈ E₂,
          (d : ℝ)⁻¹ * ∑ ℓ : Fin d, (B_tr (B_seq ℓ)).trace ≤ (1 + ku * η) * (r : ℝ) := by
  classical
  intro k1 ku M
  let B_tr : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun N ↦ if N.PosSemidef ∧ N.trace ≤ M then N else 0
  have hk1_pos : 0 < k1 := by norm_num
  have hM_pos : 0 < M := by positivity
  have hBtr_meas : Measurable B_tr := Measurable.ite
    ((measurableSet_posSemidef r).inter
      (measurableSet_le (Continuous.matrix_trace continuous_id).measurable measurable_const))
    measurable_id measurable_const
  have hBtr_psd : ∀ N, (B_tr N).PosSemidef := fun N ↦ by
    dsimp only [B_tr]; split_ifs with hN; exacts [hN.1, Matrix.PosSemidef.zero]
  have hBtr_quad_nn : ∀ N θ, 0 ≤ ⟪θ, (B_tr N).toEuclideanLin θ⟫ := fun N θ ↦
    posSemidef_inner_nonneg (hBtr_psd N) θ
  have hBtr_le : ∀ N θ, N.PosSemidef →
      ⟪θ, (B_tr N).toEuclideanLin θ⟫ ≤ ⟪θ, N.toEuclideanLin θ⟫ := fun N θ hN ↦ by
    dsimp only [B_tr]; split_ifs
    exacts [le_rfl, by simpa using posSemidef_inner_nonneg hN θ]
  have hBtr_tr_nn : ∀ N, 0 ≤ (B_tr N).trace := fun N ↦ Finset.sum_nonneg fun j _ ↦ by
    change 0 ≤ (B_tr N) j j
    rw [← inner_single_toEuclideanLin_single (B_tr N) j]; exact hBtr_quad_nn N _
  have hBtr_tr_le : ∀ N, (B_tr N).trace ≤ M := fun N ↦ by
    dsimp only [B_tr]; split_ifs with hN
    exacts [hN.2, by rw [Matrix.trace_zero]; exact hM_pos.le]
  have htr_lp : MemLp (fun N : Matrix (Fin r) (Fin r) ℝ ↦ N.trace) 2 P_B := by
    simp only [Matrix.trace, Matrix.diag]; exact memLp_finsetSum Finset.univ fun j _ ↦ hB_lp j j
  have htr_eq_sum : ∀ N : Matrix (Fin r) (Fin r) ℝ,
      N.trace = ∑ j : Fin r, ⟪EuclideanSpace.single j (1 : ℝ),
        N.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ := fun N ↦
    Finset.sum_congr rfl fun j _ ↦ (inner_single_toEuclideanLin_single N j).symm
  have htr_sq_int : Integrable (fun N : Matrix (Fin r) (Fin r) ℝ ↦ N.trace ^ 2) P_B :=
    htr_lp.integrable_sq
  have htr_sq_le : ∫ N, N.trace ^ 2 ∂P_B ≤ (r : ℝ) ^ 2 * h ^ 2 := by
    have hpt : ∀ N : Matrix (Fin r) (Fin r) ℝ, N.trace ^ 2 ≤ (r : ℝ) * ∑ j : Fin r,
        ⟪EuclideanSpace.single j (1 : ℝ),
          N.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ ^ 2 := fun N ↦ by
      rw [htr_eq_sum N]
      simpa [Finset.sum_const] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
        (fun j ↦ ⟪EuclideanSpace.single j (1 : ℝ),
          N.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫)
    calc ∫ N, N.trace ^ 2 ∂P_B
        ≤ ∫ N, (r : ℝ) * ∑ j : Fin r, ⟪EuclideanSpace.single j (1 : ℝ),
            N.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ ^ 2 ∂P_B :=
          integral_mono htr_sq_int ((integrable_finsetSum Finset.univ fun j _ ↦
            (memLp_inner_toEuclideanLin hB_lp _ _).integrable_sq).const_mul _) hpt
      _ = (r : ℝ) * ∑ j : Fin r, ∫ N, ⟪EuclideanSpace.single j (1 : ℝ),
            N.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ ^ 2 ∂P_B := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
            (memLp_inner_toEuclideanLin hB_lp _ _).integrable_sq]
      _ ≤ (r : ℝ) * ∑ j : Fin r, h ^ 2 * ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hB_l2 _) hr_pos.le
      _ = (r : ℝ) ^ 2 * h ^ 2 := by simp [PiLp.norm_single, Finset.sum_const]; ring
  have htr_prob_tail : P_B.real {N : Matrix (Fin r) (Fin r) ℝ | M < N.trace} ≤
      (r : ℝ) ^ 2 * h ^ 2 / M ^ 2 := by
    have hsub : {N : Matrix (Fin r) (Fin r) ℝ | M < N.trace} ⊆
        {N : Matrix (Fin r) (Fin r) ℝ | M ^ 2 ≤ N.trace ^ 2} :=
      fun _ (hN : M < _) ↦ pow_le_pow_left₀ hM_pos.le hN.le 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P_B)
      (ae_of_all _ fun N ↦ sq_nonneg N.trace) htr_sq_int (M ^ 2)
    refine (measureReal_mono hsub).trans ?_; rw [le_div_iff₀ (pow_pos hM_pos 2)]; nlinarith
  have hBtr_int_theta : ∀ θ : EuclideanSpace ℝ (Fin r),
      Integrable (fun N ↦ ⟪θ, (B_tr N).toEuclideanLin θ⟫) P_B := fun θ ↦ by
    refine ((integrable_inner_toEuclideanLin hB_lp θ θ).abs).mono'
      ((continuous_inner_toEuclideanLin θ θ).measurable.comp hBtr_meas).aestronglyMeasurable ?_
    filter_upwards [hB_psd] with N hN
    rw [Real.norm_of_nonneg (hBtr_quad_nn N θ)]; exact (hBtr_le N θ hN).trans (le_abs_self _)
  have hBtr_sq_theta : ∀ θ : EuclideanSpace ℝ (Fin r),
      ∫ N, ⟪θ, (B_tr N).toEuclideanLin θ⟫ ^ 2 ∂P_B ≤ h ^ 2 * ‖θ‖ ^ 4 := fun θ ↦ by
    have hsq_int := (memLp_inner_toEuclideanLin hB_lp θ θ).integrable_sq
    have hBtr_sq_int : Integrable (fun N ↦ ⟪θ, (B_tr N).toEuclideanLin θ⟫ ^ 2) P_B := by
      refine hsq_int.mono' (((continuous_inner_toEuclideanLin θ θ).measurable.comp
        hBtr_meas).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hB_psd] with N hN
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hBtr_quad_nn N θ) (hBtr_le N θ hN) 2
    refine (integral_mono_ae hBtr_sq_int hsq_int ?_).trans (hB_l2 θ)
    filter_upwards [hB_psd] with N _; dsimp only [B_tr]; split_ifs
    exacts [le_rfl, by simpa using sq_nonneg ⟪θ, N.toEuclideanLin θ⟫]
  have hBtr_mean_ge : ∀ θ : EuclideanSpace ℝ (Fin r),
      (1 - k1 * η) * ‖θ‖ ^ 2 ≤ ∫ N, ⟪θ, (B_tr N).toEuclideanLin θ⟫ ∂P_B := fun θ ↦ by
    let S_tail : Set (Matrix (Fin r) (Fin r) ℝ) := {N | M < N.trace}
    have hS_meas : MeasurableSet S_tail :=
      measurableSet_lt measurable_const (Continuous.matrix_trace continuous_id).measurable
    let g_ind : Matrix (Fin r) (Fin r) ℝ → ℝ := S_tail.indicator (fun _ ↦ 1)
    have hg_lp : MemLp g_ind 2 P_B :=
      MemLp.of_bound ((measurable_const.indicator hS_meas).aestronglyMeasurable) 1
        (ae_of_all _ fun N ↦ by simp only [g_ind, Set.indicator_apply]; split_ifs <;> norm_num)
    have hg_sq : ∫ N, g_ind N ^ 2 ∂P_B = P_B.real S_tail := by
      rw [show (fun N ↦ g_ind N ^ 2) = g_ind by
          ext N; simp only [g_ind, Set.indicator_apply]; split_ifs <;> norm_num,
        integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hint_diff : ∫ N, (⟪θ, N.toEuclideanLin θ⟫ - ⟪θ, (B_tr N).toEuclideanLin θ⟫) ∂P_B ≤
        ∫ N, ⟪θ, N.toEuclideanLin θ⟫ * g_ind N ∂P_B := by
      refine integral_mono_ae ((integrable_inner_toEuclideanLin hB_lp θ θ).sub
        (hBtr_int_theta θ)) ((memLp_inner_toEuclideanLin hB_lp θ θ).integrable_mul hg_lp) ?_
      filter_upwards [hB_psd] with N hN
      dsimp only [B_tr, g_ind, S_tail, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases htr : N.trace ≤ M
      · simp [hN, htr, not_lt.mpr htr]
      · simp [htr, not_le.mp htr]
    have hcs := integral_mul_le_sqrt_mul_sqrt (memLp_inner_toEuclideanLin hB_lp θ θ) hg_lp
      (by filter_upwards [hB_psd] with N hN; exact posSemidef_inner_nonneg hN θ)
      (ae_of_all _ fun N ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) N)
    have hbd1 : Real.sqrt (∫ N, ⟪θ, N.toEuclideanLin θ⟫ ^ 2 ∂P_B) ≤ h * ‖θ‖ ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (hB_l2 θ).trans_eq (by ring)⟩
    have hbd2 : Real.sqrt (∫ N, g_ind N ^ 2 ∂P_B) ≤ (r : ℝ) * h / M :=
      hg_sq ▸ Real.sqrt_le_iff.mpr ⟨by positivity, by rw [div_pow, mul_pow]; exact htr_prob_tail⟩
    have hmul_bd : Real.sqrt (∫ N, ⟪θ, N.toEuclideanLin θ⟫ ^ 2 ∂P_B) *
        Real.sqrt (∫ N, g_ind N ^ 2 ∂P_B) ≤ k1 * η * ‖θ‖ ^ 2 :=
      (mul_le_mul hbd1 hbd2 (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (by dsimp only [M]; field_simp [hr_pos.ne', hh_pos.ne', hk1_pos.ne', hη_pos.ne'])
    rw [integral_sub (integrable_inner_toEuclideanLin hB_lp θ θ) (hBtr_int_theta θ),
      hB_iso θ] at hint_diff; linarith
  let Pd : Measure (Fin d → Matrix (Fin r) (Fin r) ℝ) := Measure.pi fun _ : Fin d ↦ P_B
  let m_tr : ℝ := ∫ N, (B_tr N).trace ∂P_B
  have hBtr_tr_meas : Measurable fun N : Matrix (Fin r) (Fin r) ℝ ↦ (B_tr N).trace :=
    (Continuous.matrix_trace continuous_id).measurable.comp hBtr_meas
  have hBtr_tr_int := integrable_of_nonneg_le hBtr_tr_meas hBtr_tr_nn hBtr_tr_le (μ := P_B)
  have hm_nn : 0 ≤ m_tr := integral_nonneg hBtr_tr_nn
  have hm_M : m_tr ≤ M :=
    (integral_mono hBtr_tr_int (integrable_const M) hBtr_tr_le).trans_eq (by simp)
  have hm_tr_le_r : m_tr ≤ (r : ℝ) := by
    have htr_eq_r : ∫ N : Matrix (Fin r) (Fin r) ℝ, N.trace ∂P_B = (r : ℝ) := by
      simp_rw [htr_eq_sum]
      rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_inner_toEuclideanLin hB_lp _ _]
      simp_rw [hB_iso, PiLp.norm_single, norm_one, one_pow, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
    refine (integral_mono_ae hBtr_tr_int (htr_lp.integrable one_le_two) ?_).trans_eq htr_eq_r
    filter_upwards [hB_psd] with N hN; dsimp only [B_tr]; split_ifs
    exacts [le_rfl, by
      rw [Matrix.trace_zero, htr_eq_sum]
      exact Finset.sum_nonneg fun j _ ↦ posSemidef_inner_nonneg hN _]
  let ψ_tr : Matrix (Fin r) (Fin r) ℝ → ℝ := fun N ↦ (B_tr N).trace - m_tr
  have hψ_meas : Measurable ψ_tr := hBtr_tr_meas.sub measurable_const
  let Y_tr : Fin d → (Fin d → Matrix (Fin r) (Fin r) ℝ) → ℝ := fun ℓ B_seq ↦ ψ_tr (B_seq ℓ)
  have hYtr_meas : ∀ ℓ, Measurable (Y_tr ℓ) := fun ℓ ↦ hψ_meas.comp (measurable_pi_apply ℓ)
  have hind_tr : iIndepFun Y_tr Pd :=
    (iIndepFun_pi (μ := fun _ : Fin d ↦ P_B) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ ψ_tr) (fun _ ↦ hψ_meas)
  have hYtr_lp : ∀ ℓ : Fin d, MemLp (Y_tr ℓ) 2 Pd := fun ℓ ↦
    MemLp.of_bound (hYtr_meas ℓ).aestronglyMeasurable M (ae_of_all _ fun B_seq ↦ by
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      exact ⟨by linarith [hBtr_tr_le (B_seq ℓ)], by linarith [hBtr_tr_nn (B_seq ℓ)]⟩)
  have hYtr_mean : ∀ ℓ : Fin d, Pd[Y_tr ℓ] = 0 := fun ℓ ↦ by
    have hid_tr : IdentDistrib (Y_tr ℓ) ψ_tr Pd P_B :=
      ⟨(hYtr_meas ℓ).aemeasurable, hψ_meas.aemeasurable,
        (Measure.map_map hψ_meas (measurable_pi_apply ℓ)).symm.trans
          (by rw [(measurePreserving_eval (fun _ : Fin d ↦ P_B) ℓ).map_eq])⟩
    rw [hid_tr.integral_eq]; dsimp only [ψ_tr]
    rw [integral_sub hBtr_tr_int (integrable_const m_tr), integral_const, probReal_univ,
      one_smul, sub_self]
  have hYtr_le_M : ∀ ℓ : Fin d, ∀ᵐ B_seq ∂Pd, Y_tr ℓ B_seq ≤ M := fun ℓ ↦
    ae_of_all _ fun B_seq ↦ by linarith [hBtr_tr_le (B_seq ℓ)]
  have hYtr_var_le : ∀ ℓ : Fin d, ∫ B_seq, Y_tr ℓ B_seq ^ 2 ∂Pd ≤ (r : ℝ) ^ 2 * h ^ 2 :=
    fun ℓ ↦ by
      rw [show (fun B_seq ↦ Y_tr ℓ B_seq ^ 2) = (fun N ↦ (ψ_tr N) ^ 2) ∘ (fun B_seq ↦ B_seq ℓ)
        from rfl, ((measurePreserving_eval (fun _ : Fin d ↦ P_B) ℓ).hasLaw).integral_comp
        (hψ_meas.pow_const 2).aestronglyMeasurable]
      have hBtr_sq_int := integrable_of_nonneg_le (hBtr_tr_meas.pow_const 2) (fun _ ↦ sq_nonneg _)
        (fun N ↦ pow_le_pow_left₀ (hBtr_tr_nn N) (hBtr_tr_le N) 2) (μ := P_B)
      have h1_int : Integrable (fun N ↦ (B_tr N).trace ^ 2 - 2 * m_tr * (B_tr N).trace) P_B :=
        hBtr_sq_int.sub (hBtr_tr_int.const_mul (2 * m_tr))
      rw [show (fun N ↦ (ψ_tr N) ^ 2) = fun N ↦ (B_tr N).trace ^ 2 - 2 * m_tr * (B_tr N).trace +
          m_tr ^ 2 by ext N; dsimp only [ψ_tr]; ring, integral_add h1_int (integrable_const _),
        integral_sub hBtr_sq_int (hBtr_tr_int.const_mul _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      have hsub_le : ∫ N, (B_tr N).trace ^ 2 ∂P_B ≤ ∫ N, N.trace ^ 2 ∂P_B := by
        refine integral_mono_ae hBtr_sq_int htr_sq_int ?_
        filter_upwards [hB_psd] with N _; dsimp only [B_tr]; split_ifs
        exacts [le_rfl, by simpa using sq_nonneg N.trace]
      change ∫ N, (B_tr N).trace ^ 2 ∂P_B - 2 * m_tr * m_tr + m_tr ^ 2 ≤ _
      nlinarith [sq_nonneg m_tr, hsub_le, htr_sq_le]
  let ε_tr : ℝ := (d : ℝ) * ku * η * (r : ℝ)
  let E₂ : Set (Fin d → Matrix (Fin r) (Fin r) ℝ) := {B_seq | ∑ ℓ : Fin d, Y_tr ℓ B_seq < ε_tr}
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_lt (Finset.measurable_sum Finset.univ fun ℓ _ ↦ hYtr_meas ℓ) measurable_const
  have hE₂_compl : Pd.real E₂ᶜ ≤ δ / 2 := by
    rw [show E₂ᶜ = {B_seq | ε_tr ≤ ∑ ℓ : Fin d, Y_tr ℓ B_seq} by ext B_seq; simp [E₂, not_lt]]
    let v_sum : ℝ := ∑ ℓ : Fin d, ∫ B_seq, Y_tr ℓ B_seq ^ 2 ∂Pd
    rcases (Finset.sum_nonneg fun ℓ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg (Y_tr ℓ _)).eq_or_lt with hv0 | hv_pos
    · rw [hind_tr.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun ℓ _ ↦ hYtr_lp ℓ) hv0.symm (by positivity)]; positivity
    · have hv_le : v_sum ≤ (d : ℝ) * (r : ℝ) ^ 2 * h ^ 2 :=
        (Finset.sum_le_sum fun ℓ _ ↦ hYtr_var_le ℓ).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
      have hε_tr_pos : 0 < ε_tr := by positivity
      have hbern := (hind_tr.measureReal_sum_ge_le_exp_bennettRate (ε := ε_tr)
        (fun ℓ _ ↦ hYtr_lp ℓ) (fun ℓ _ ↦ hYtr_mean ℓ) (fun ℓ _ ↦ hYtr_le_M ℓ)
        hM_pos hv_pos hε_tr_pos.le).trans
        (exp_neg_bennettRate_le_exp_neg_bernstein (ε := ε_tr) hM_pos hv_pos hε_tr_pos.le)
      let v_max : ℝ := (d : ℝ) * (r : ℝ) ^ 2 * h ^ 2
      have hexp_mon : -ε_tr ^ 2 / (2 * (v_sum + M * ε_tr / 3)) ≤
          -ε_tr ^ 2 / (2 * (v_max + M * ε_tr / 3)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by dsimp only [v_max]; linarith)
      have hrate_val : ε_tr ^ 2 / (2 * (v_max + M * ε_tr / 3)) =
          (27 / 50 : ℝ) * ((n : ℝ) + 2 * L) := by
        have hden : 2 * (v_max + M * ε_tr / 3) = 6 * ((d : ℝ) * (r : ℝ) ^ 2 * h ^ 2) := by
          dsimp only [v_max, M, ε_tr, k1, ku]; field_simp [hk1_pos.ne', hη_pos.ne']; ring
        have hnum : ε_tr ^ 2 =
            (81 / 25 : ℝ) * ((d : ℝ) * (r : ℝ) ^ 2 * h ^ 2) * ((n : ℝ) + 2 * L) := by
          dsimp only [ε_tr, ku]; rw [mul_pow, mul_pow, mul_pow, hη_sq]
          field_simp [hd_pos.ne']; ring
        rw [hnum, hden]; field_simp [(by positivity : (d : ℝ) * (r : ℝ) ^ 2 * h ^ 2 ≠ 0)]; ring
      have hrate_ge : L ≤ ε_tr ^ 2 / (2 * (v_max + M * ε_tr / 3)) := by
        rw [hrate_val]; nlinarith [hn_pos, hL_pos]
      calc Pd.real {B_seq | ε_tr ≤ ∑ ℓ : Fin d, Y_tr ℓ B_seq}
          ≤ Real.exp (-ε_tr ^ 2 / (2 * (v_max + M * ε_tr / 3))) :=
            hbern.trans (Real.exp_le_exp.mpr hexp_mon)
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        _ = δ / 2 := by rw [hL_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  refine ⟨B_tr, hBtr_meas, hBtr_psd, hBtr_tr_le, hBtr_le, hBtr_mean_ge, hBtr_sq_theta,
    E₂, hE₂_meas, hE₂_compl, fun B_seq hz2 ↦ ?_⟩
  have hsum_y : ∑ ℓ : Fin d, Y_tr ℓ B_seq =
      ∑ ℓ : Fin d, (B_tr (B_seq ℓ)).trace - (d : ℝ) * m_tr := by
    simp only [Y_tr, ψ_tr, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
  have hsum_lt : ∑ ℓ : Fin d, (B_tr (B_seq ℓ)).trace < (d : ℝ) * m_tr + ε_tr := by
    have hz2' : ∑ ℓ : Fin d, Y_tr ℓ B_seq < ε_tr := hz2; linarith
  rw [← div_eq_inv_mul, div_le_iff₀ hd_pos]; dsimp only [ε_tr] at hsum_lt
  linarith [mul_le_mul_of_nonneg_left hm_tr_le_r hd_pos.le]

private lemma oliveira_isotropic_psd_lower_tail_pi {r n d : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) (hd : 0 < d)
    {P_B : Measure (Matrix (Fin r) (Fin r) ℝ)} [IsProbabilityMeasure P_B]
    (hB_psd : ∀ᵐ B ∂P_B, B.PosSemidef)
    (hB_lp : ∀ k l : Fin r, MemLp (fun B : Matrix (Fin r) (Fin r) ℝ ↦ B k l) 2 P_B)
    (hB_iso : ∀ v : EuclideanSpace ℝ (Fin r), ∫ B, ⟪v, B.toEuclideanLin v⟫ ∂P_B = ‖v‖ ^ 2)
    {h : ℝ} (hh : 1 ≤ h)
    (hB_l2 : ∀ v : EuclideanSpace ℝ (Fin r),
      ∫ B, ⟪v, B.toEuclideanLin v⟫ ^ 2 ∂P_B ≤ h ^ 2 * ‖v‖ ^ 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin d → Matrix (Fin r) (Fin r) ℝ), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin d ↦ P_B).real E ∧
      ∀ B ∈ E, ∀ v : EuclideanSpace ℝ (Fin r),
        (1 - 7 * h * Real.sqrt (((n : ℝ) + 2 * Real.log (2 / δ)) / (d : ℝ))) * ‖v‖ ^ 2 ≤
          (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪v, (B ℓ).toEuclideanLin v⟫ := by
  classical
  let Pd : Measure (Fin d → Matrix (Fin r) (Fin r) ℝ) := Measure.pi fun _ : Fin d ↦ P_B
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hr.trans_le hrn)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hh_pos : 0 < h := zero_lt_one.trans_le hh
  let L : ℝ := Real.log (2 / δ)
  have hL_pos : 0 < L := Real.log_pos <|
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_div_iff₀ hδ0).mpr (by linarith))
  let η : ℝ := h * Real.sqrt (((n : ℝ) + 2 * L) / (d : ℝ))
  have hη_pos : 0 < η := mul_pos hh_pos (Real.sqrt_pos.mpr (by positivity))
  have hη_sq : η ^ 2 = h ^ 2 * (((n : ℝ) + 2 * L) / (d : ℝ)) := by
    dsimp only [η]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  let E_psd : Set (Fin d → Matrix (Fin r) (Fin r) ℝ) := {B | ∀ ℓ : Fin d, (B ℓ).PosSemidef}
  obtain ⟨hE_psd_meas, hE_psd_prob⟩ := pi_posSemidef_spec (d := d) hB_psd
  by_cases hreg : 1 ≤ 7 * η
  · refine ⟨E_psd, hE_psd_meas, by rw [hE_psd_prob]; linarith, fun B hB v ↦ ?_⟩
    have hrhs_nn : 0 ≤ (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪v, (B ℓ).toEuclideanLin v⟫ :=
      mul_nonneg (inv_nonneg.mpr hd_pos.le)
        (Finset.sum_nonneg fun ℓ _ ↦ posSemidef_inner_nonneg (hB ℓ) v)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans hrhs_nn
  · push Not at hreg
    let k1 : ℝ := (3 / 10 : ℝ)
    let ku : ℝ := (9 / 5 : ℝ)
    obtain ⟨B_tr, hBtr_meas, hBtr_psd, hBtr_tr_le, hBtr_le, hBtr_mean_ge, hBtr_sq_theta,
      E₂, hE₂_meas, hE₂_compl, hE₂_tr⟩ :=
      trace_trunc_moments_and_bernstein hr hr_pos hn_pos hd_pos hB_psd hB_lp hB_iso hh_pos hB_l2
        hδ0 hL_pos rfl hη_pos hη_sq
    let t : ℝ := Real.sqrt ((2 * ((n : ℝ) + L)) / ((d : ℝ) * h ^ 2 * 14))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = (2 * ((n : ℝ) + L)) / ((d : ℝ) * h ^ 2 * 14) :=
      Real.sq_sqrt (by positivity)
    let β2 : ℝ := (2 * (n : ℝ))⁻¹
    have hβ2_pos : 0 < β2 := by positivity
    let S_cov : Matrix (Fin r) (Fin r) ℝ := β2 • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hS_pd : S_cov.PosDef := Matrix.PosDef.one.smul hβ2_pos
    let P_prior : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian 0 S_cov
    let F : EuclideanSpace ℝ (Fin r) → (Fin d → Matrix (Fin r) (Fin r) ℝ) → ℝ :=
      fun θ B_seq ↦ (d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 -
        ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4 -
        t * ∑ ℓ : Fin d, ⟪θ, (B_tr (B_seq ℓ)).toEuclideanLin θ⟫
    have hF_meas : Measurable (Function.uncurry F) := by
      have heq : Function.uncurry F = fun p :
          EuclideanSpace ℝ (Fin r) × (Fin d → Matrix (Fin r) (Fin r) ℝ) ↦
            (d : ℝ) * t * (1 - k1 * η) * ‖p.1‖ ^ 2 -
              ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖p.1‖ ^ 4 -
              t * ∑ ℓ : Fin d, ∑ i : Fin r, ∑ j : Fin r,
                p.1.ofLp i * p.1.ofLp j * B_tr (p.2 ℓ) i j := by
        ext p; simp only [Function.uncurry, F, inner_toEuclideanLin_eq_sum]
      rw [heq]
      refine ((measurable_const.mul ((measurable_norm.comp measurable_fst).pow_const 2)).sub
        (measurable_const.mul ((measurable_norm.comp measurable_fst).pow_const 4))).sub
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun ℓ _ ↦
          Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
      have hcoord : ∀ k : Fin r, Measurable fun p : EuclideanSpace ℝ (Fin r) ×
          (Fin d → Matrix (Fin r) (Fin r) ℝ) ↦ p.1.ofLp k := fun k ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).measurable.comp measurable_fst
      exact ((hcoord i).mul (hcoord j)).mul (Matrix.measurable_apply.comp
        (hBtr_meas.comp ((measurable_pi_apply ℓ).comp measurable_snd)))
    let C_F : ℝ := ((d : ℝ) * t * (1 - k1 * η)) ^ 2 / (4 * ((d : ℝ) * t ^ 2 * h ^ 2 / 2))
    have hF_upper : ∀ θ B_seq, F θ B_seq ≤ C_F := fun θ B_seq ↦ by
      have hsum_nn : 0 ≤ t * ∑ ℓ : Fin d, ⟪θ, (B_tr (B_seq ℓ)).toEuclideanLin θ⟫ :=
        mul_nonneg ht_pos.le (Finset.sum_nonneg fun ℓ _ ↦ posSemidef_inner_nonneg (hBtr_psd _) θ)
      have hquad : (d : ℝ) * t * (1 - k1 * η) * ‖θ‖ ^ 2 -
          ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4 ≤ C_F := by
        dsimp only [C_F]; rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg
          (2 * ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 2 - (d : ℝ) * t * (1 - k1 * η))]
      dsimp only [F]; linarith
    have hg_int := integrable_of_nonneg_le
      (f := fun p : EuclideanSpace ℝ (Fin r) × (Fin d → Matrix (Fin r) (Fin r) ℝ) ↦
        Real.exp (F p.1 p.2)) hF_meas.exp (fun _ ↦ (Real.exp_pos _).le)
      (fun p ↦ Real.exp_le_exp.mpr (hF_upper p.1 p.2)) (μ := P_prior.prod Pd)
    let Z_part : (Fin d → Matrix (Fin r) (Fin r) ℝ) → ℝ :=
      fun B_seq ↦ ∫ θ, Real.exp (F θ B_seq) ∂P_prior
    have hZ_meas : Measurable Z_part :=
      (StronglyMeasurable.integral_prod_left hF_meas.exp.stronglyMeasurable).measurable
    have hZ_pos : ∀ B_seq, 0 < Z_part B_seq := fun B_seq ↦ integral_exp_pos <|
      integrable_of_nonneg_le ((hF_meas.comp (measurable_id.prodMk measurable_const)).exp)
        (fun _ ↦ (Real.exp_pos _).le) (fun θ ↦ Real.exp_le_exp.mpr (hF_upper θ B_seq))
    have hZ_le1 : ∫ B_seq, Z_part B_seq ∂Pd ≤ 1 := by
      rw [← integral_integral_swap hg_int]
      exact (integral_mono hg_int.integral_prod_left (integrable_const 1)
        (isotropic_exp_trunc_pi_le_one hBtr_meas hBtr_psd ht_pos hBtr_tr_le
          hBtr_mean_ge hBtr_sq_theta)).trans_eq (by simp)
    let E₁ : Set (Fin d → Matrix (Fin r) (Fin r) ℝ) := {B_seq | Z_part B_seq ≤ 2 / δ}
    have hE₁_meas : MeasurableSet E₁ := measurableSet_le hZ_meas measurable_const
    have hE₁_compl : Pd.real E₁ᶜ ≤ δ / 2 := by
      rw [show E₁ᶜ = {B_seq | 2 / δ < Z_part B_seq} by ext B_seq; simp [E₁, not_le]]
      have hsub : {B_seq | 2 / δ < Z_part B_seq} ⊆ {B_seq | 2 / δ ≤ Z_part B_seq} :=
        fun _ hB ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hB))
      refine (measureReal_mono hsub).trans
        (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 / δ))
      exact ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun B_seq ↦ (hZ_pos B_seq).le)
        hg_int.integral_prod_right (2 / δ)).trans hZ_le1).trans_eq (by field_simp [hδ0.ne'])
    refine ⟨(E₁ ∩ E₂) ∩ E_psd, (hE₁_meas.inter hE₂_meas).inter hE_psd_meas, ?_, ?_⟩
    · have hEpsd_compl : Pd.real E_psdᶜ = 0 := by
        rw [measureReal_compl hE_psd_meas, hE_psd_prob, probReal_univ, sub_self]
      have hcompl : Pd.real ((E₁ ∩ E₂) ∩ E_psd)ᶜ ≤ δ := by
        rw [Set.compl_inter, Set.compl_inter]
        have h12 : Pd.real (E₁ᶜ ∪ E₂ᶜ) ≤ δ := (measureReal_union_le _ _).trans
          ((add_le_add hE₁_compl hE₂_compl).trans_eq (add_halves δ))
        exact (measureReal_union_le _ _).trans (by linarith)
      rw [measureReal_compl ((hE₁_meas.inter hE₂_meas).inter hE_psd_meas),
        probReal_univ] at hcompl; linarith
    · rintro B_seq ⟨⟨hz₁, hz₂⟩, hz_psd⟩ v
      rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
      · rw [norm_eq_zero.mp hv0]; simp
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv_ne)
        let u : EuclideanSpace ℝ (Fin r) := ‖v‖⁻¹ • v
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_ne]
        let Q_u : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian u S_cov
        have hkl_val : (klDiv Q_u P_prior).toReal = (n : ℝ) := by
          rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov u 0 hS_pd]
          have hinv : S_cov⁻¹ = (2 * (n : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
            Matrix.inv_eq_right_inv (by
              dsimp only [S_cov, β2]
              rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ (by positivity), one_smul])
          have hlin : ((2 * (n : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin u =
              (2 * (n : ℝ)) • u := by ext k; simp
          rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hinv, hlin,
            real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
        obtain ⟨hQ_int4, hQ_bd4⟩ :=
          integrable_and_integral_norm_pow_four_gaussian_le hr hrn hu_norm
        have hQ_int2 : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ 2) Q_u := by
          simpa only [id_eq] using
            (IsGaussian.memLp_two_id (μ := Q_u)).integrable_norm_pow (p := (2 : ℕ)) (by decide)
        have hcov_Q : TauCeti.covMatrix Q_u = S_cov :=
          TauCeti.Probability.covMatrix_multivariateGaussian u hS_pd.posSemidef
        have hmean_Q : ∫ y, y ∂Q_u = u := integral_id_multivariateGaussian
        have hQ_val2 : ∫ θ, ‖θ‖ ^ 2 ∂Q_u = 1 + (r : ℝ) * β2 := by
          have h := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
            (P := Q_u) IsGaussian.memLp_two_id (Matrix.isHermitian_one (n := Fin r) (α := ℝ)) 0
          have htr : S_cov.trace = (r : ℝ) * β2 := by
            dsimp only [S_cov]; rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; ring
          simp only [sub_zero, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
            Matrix.one_mul, hcov_Q, htr, hmean_Q, hu_norm, one_pow] at h; linarith
        let B_hat : Matrix (Fin r) (Fin r) ℝ := (d : ℝ)⁻¹ • ∑ ℓ : Fin d, B_tr (B_seq ℓ)
        have hBhat_psd : B_hat.PosSemidef :=
          (Finset.sum_induction (fun ℓ ↦ B_tr (B_seq ℓ)) Matrix.PosSemidef
            (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero
            (fun ℓ _ ↦ hBtr_psd (B_seq ℓ))).smul (inv_nonneg.mpr hd_pos.le)
        have hBhat_quad : ∫ θ, ⟪θ, B_hat.toEuclideanLin θ⟫ ∂Q_u =
            β2 * B_hat.trace + ⟪u, B_hat.toEuclideanLin u⟫ := by
          have h := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
            (P := Q_u) IsGaussian.memLp_two_id hBhat_psd.isHermitian 0
          have htr : (B_hat * S_cov).trace = β2 * B_hat.trace := by
            dsimp only [S_cov]
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
          simpa only [sub_zero, hcov_Q, hmean_Q, htr] using h
        have hBhat_sum : ∀ θ : EuclideanSpace ℝ (Fin r),
            ∑ ℓ : Fin d, ⟪θ, (B_tr (B_seq ℓ)).toEuclideanLin θ⟫ =
              (d : ℝ) * ⟪θ, B_hat.toEuclideanLin θ⟫ := fun θ ↦ by
          dsimp only [B_hat]
          rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply,
            inner_sum, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        have hBhat_int : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦
            ⟪θ, B_hat.toEuclideanLin θ⟫) Q_u := by
          simpa only [sub_zero] using
            InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
              (IsGaussian.memLp_two_id (μ := Q_u)) B_hat 0
        have heq_F : (fun θ ↦ F θ B_seq) = fun θ ↦
            ((d : ℝ) * t * (1 - k1 * η)) * ‖θ‖ ^ 2 -
              ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4 -
              ((d : ℝ) * t) * ⟪θ, B_hat.toEuclideanLin θ⟫ := by
          ext θ; dsimp only [F]; rw [hBhat_sum θ]; ring
        have hF_Q_int : Integrable (fun θ ↦ F θ B_seq) Q_u := by
          rw [heq_F]
          exact ((hQ_int2.const_mul _).sub (hQ_int4.const_mul _)).sub (hBhat_int.const_mul _)
        have hexp_P_int : Integrable (fun θ ↦ Real.exp (F θ B_seq)) P_prior :=
          integrable_of_nonneg_le ((hF_meas.comp (measurable_id.prodMk measurable_const)).exp)
            (fun _ ↦ (Real.exp_pos _).le) (fun θ ↦ Real.exp_le_exp.mpr (hF_upper θ B_seq))
        have hdv := donskerVaradhan_integral_le hF_Q_int hexp_P_int
          (klDiv_multivariateGaussian_ne_top hS_pd hS_pd)
        have hlogZ : Real.log (Z_part B_seq) ≤ L := Real.log_le_log (hZ_pos B_seq) hz₁
        have h12_int : Integrable (fun θ ↦ ((d : ℝ) * t * (1 - k1 * η)) * ‖θ‖ ^ 2 -
            ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * ‖θ‖ ^ 4) Q_u :=
          (hQ_int2.const_mul _).sub (hQ_int4.const_mul _)
        have hint_F : ∫ θ, F θ B_seq ∂Q_u =
            (d : ℝ) * t * (1 - k1 * η) * (1 + (r : ℝ) * β2) -
              ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * (∫ θ, ‖θ‖ ^ 4 ∂Q_u) -
              (d : ℝ) * t * (β2 * B_hat.trace + ⟪u, B_hat.toEuclideanLin u⟫) := by
          rw [heq_F, integral_sub h12_int (hBhat_int.const_mul _),
            integral_sub (hQ_int2.const_mul _) (hQ_int4.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, hQ_val2, hBhat_quad]
        rw [hint_F, hkl_val] at hdv
        have hBhat_tr_bd : B_hat.trace ≤ (1 + ku * η) * (r : ℝ) := by
          dsimp only [B_hat]; rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
          exact hE₂_tr B_seq hz₂
        have hstep1 : (1 - k1 * η) * (1 + (r : ℝ) * β2) -
            (t * h ^ 2 / 2) * 14 - ((n : ℝ) + L) / ((d : ℝ) * t) ≤
            β2 * B_hat.trace + ⟪u, B_hat.toEuclideanLin u⟫ := by
          have hdt_pos : 0 < (d : ℝ) * t := mul_pos hd_pos ht_pos
          refine le_of_mul_le_mul_left ?_ hdt_pos
          rw [show (d : ℝ) * t * ((1 - k1 * η) * (1 + (r : ℝ) * β2) -
              (t * h ^ 2 / 2) * 14 - ((n : ℝ) + L) / ((d : ℝ) * t)) =
              (d : ℝ) * t * (1 - k1 * η) * (1 + (r : ℝ) * β2) -
                ((d : ℝ) * t ^ 2 * h ^ 2 / 2) * 14 - ((n : ℝ) + L) by field_simp [hdt_pos.ne']]
          change ∫ θ, ‖θ‖ ^ 4 ∂Q_u ≤ 14 at hQ_bd4
          linarith [mul_le_mul_of_nonneg_left hQ_bd4
            (by positivity : 0 ≤ (d : ℝ) * t ^ 2 * h ^ 2 / 2)]
        have hpac_err : (t * h ^ 2 / 2) * 14 + ((n : ℝ) + L) / ((d : ℝ) * t) ≤
            (53 / 10 : ℝ) * η := by
          have h1 : (t * h ^ 2 / 2) * 14 = ((n : ℝ) + L) / ((d : ℝ) * t) := by
            apply mul_left_cancel₀ ht_pos.ne'
            rw [show t * ((t * h ^ 2 / 2) * 14) = t ^ 2 * (h ^ 2 * 7) by ring,
              show t * (((n : ℝ) + L) / ((d : ℝ) * t)) = ((n : ℝ) + L) / (d : ℝ) by
                field_simp [ht_pos.ne', hd_pos.ne'], ht_sq]
            field_simp [hd_pos.ne', hh_pos.ne']; norm_num
          have h2 : 2 * ((t * h ^ 2 / 2) * 14) =
              Real.sqrt 28 * h * Real.sqrt (((n : ℝ) + L) / (d : ℝ)) := by
            refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
            calc (2 * ((t * h ^ 2 / 2) * 14)) ^ 2 = t ^ 2 * (h ^ 4 * 196) := by ring
              _ = 28 * h ^ 2 * (((n : ℝ) + L) / (d : ℝ)) := by
                  rw [ht_sq]; field_simp [hd_pos.ne']; ring
              _ = (Real.sqrt 28 * h * Real.sqrt (((n : ℝ) + L) / (d : ℝ))) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          have hmon : Real.sqrt (((n : ℝ) + L) / (d : ℝ)) ≤
              Real.sqrt (((n : ℝ) + 2 * L) / (d : ℝ)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
          have hsqrt28 : Real.sqrt 28 ≤ (53 / 10 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
          calc (t * h ^ 2 / 2) * 14 + ((n : ℝ) + L) / ((d : ℝ) * t)
              = 2 * ((t * h ^ 2 / 2) * 14) := by linarith [h1]
            _ = Real.sqrt 28 * h * Real.sqrt (((n : ℝ) + L) / (d : ℝ)) := h2
            _ ≤ Real.sqrt 28 * h * Real.sqrt (((n : ℝ) + 2 * L) / (d : ℝ)) :=
                mul_le_mul_of_nonneg_left hmon (by positivity)
            _ ≤ (53 / 10 : ℝ) * η := by
                dsimp only [η]; rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hsqrt28 (by positivity)
        have hr_β2 : (r : ℝ) * β2 ≤ (2⁻¹ : ℝ) := by
          dsimp only [β2]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          exact le_trans (Nat.cast_le.mpr hrn) (by linarith)
        have hcoef_bd : k1 + (k1 + ku) * ((r : ℝ) * β2) ≤ (27 / 20 : ℝ) := by
          dsimp only [k1, ku]; nlinarith
        have hu_Bhat : 1 - 7 * η ≤ ⟪u, B_hat.toEuclideanLin u⟫ := by
          have h1 := mul_le_mul_of_nonneg_left hBhat_tr_bd hβ2_pos.le
          have h2 : (1 - k1 * η) * (1 + (r : ℝ) * β2) - β2 * ((1 + ku * η) * (r : ℝ)) =
              1 - (k1 + (k1 + ku) * ((r : ℝ) * β2)) * η := by ring
          have h3 := mul_le_mul_of_nonneg_right hcoef_bd hη_pos.le
          have h4 : (27 / 20 : ℝ) * η + (53 / 10 : ℝ) * η ≤ 7 * η :=
            (show (27 / 20 : ℝ) * η + (53 / 10 : ℝ) * η = (133 / 20 : ℝ) * η by ring) ▸
              mul_le_mul_of_nonneg_right (by norm_num) hη_pos.le
          calc 1 - 7 * η ≤ 1 - ((27 / 20 : ℝ) * η + (53 / 10 : ℝ) * η) := sub_le_sub_left h4 1
            _ ≤ (1 - k1 * η) * (1 + (r : ℝ) * β2) - β2 * ((1 + ku * η) * (r : ℝ)) -
                  ((t * h ^ 2 / 2) * 14 + ((n : ℝ) + L) / ((d : ℝ) * t)) := by
                rw [← sub_sub]; exact sub_le_sub (by rw [h2]; exact sub_le_sub_left h3 1) hpac_err
            _ = ((1 - k1 * η) * (1 + (r : ℝ) * β2) - (t * h ^ 2 / 2) * 14 -
                  ((n : ℝ) + L) / ((d : ℝ) * t)) - β2 * ((1 + ku * η) * (r : ℝ)) := by ring
            _ ≤ (β2 * B_hat.trace + ⟪u, B_hat.toEuclideanLin u⟫) - β2 * B_hat.trace :=
                sub_le_sub hstep1 h1
            _ = ⟪u, B_hat.toEuclideanLin u⟫ := by ring
        have hBhat_le_avg : ⟪u, B_hat.toEuclideanLin u⟫ ≤
            (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (B_seq ℓ).toEuclideanLin u⟫ := by
          have hsum_le := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
            hBtr_le (B_seq ℓ) u (hz_psd ℓ)
          rw [hBhat_sum u] at hsum_le
          have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hd_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul] at hmul
        have hunit_bd := hu_Bhat.trans hBhat_le_avg
        dsimp only [η, L] at hunit_bd; rw [← mul_assoc] at hunit_bd
        have hscale : (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪v, (B_seq ℓ).toEuclideanLin v⟫ =
            ((d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (B_seq ℓ).toEuclideanLin u⟫) * ‖v‖ ^ 2 := by
          dsimp only [u]; rw [mul_assoc, Finset.sum_mul]
          refine congrArg ((d : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          field_simp [hv_ne]
        rw [hscale]; exact mul_le_mul_of_nonneg_right hunit_bd (sq_nonneg ‖v‖)

end IsotropicPsdLowerTail

/-! ### 3. General PSD Quadratic-Form Lower Tails via Spectral Whitening -/

section GeneralPsdLowerTail

/-- **Oliveira's PSD quadratic-form lower-tail inequality (product-measure form)**: if `P_A` is a
Borel probability measure on `Matrix (Fin n) (Fin n) ℝ` supported a.e. on positive-semidefinite
matrices with entrywise finite second moments and uniform directional `L²`–`L¹` hypercontractivity
`√(∫ M, ⟪u, M u⟫ ^ 2 ∂P_A) ≤ h * ⟪u, Σ u⟫` (where `Σ := ∫ M, M ∂P_A`), then for `0 < d` and
`δ ∈ (0, 1]`, with `P_A^⊗d`-probability at least `1 - δ`, simultaneously for all
`u : EuclideanSpace ℝ (Fin n)`,
`(1 - 7 * h * √((n + 2 * log (2 / δ)) / d)) * ⟪u, Σ u⟫ ≤ d⁻¹ * ∑ ℓ, ⟪u, (A ℓ) u⟫`. -/
theorem oliveira_psd_quadratic_lower_tail_pi {n d : ℕ} (hd : 0 < d)
    (P_A : Measure (Matrix (Fin n) (Fin n) ℝ)) [IsProbabilityMeasure P_A]
    (h_psd : ∀ᵐ M ∂P_A, M.PosSemidef)
    (h_lp : ∀ i j : Fin n, MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) 2 P_A)
    {h : ℝ}
    (h_l2 : ∀ u : EuclideanSpace ℝ (Fin n),
      Real.sqrt (∫ M, ⟪u, M.toEuclideanLin u⟫ ^ 2 ∂P_A) ≤
        h * ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A).toEuclideanLin u⟫)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin d → Matrix (Fin n) (Fin n) ℝ), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin d ↦ P_A).real E ∧
      ∀ A ∈ E, ∀ u : EuclideanSpace ℝ (Fin n),
        (1 - 7 * h * Real.sqrt (((n : ℝ) + 2 * Real.log (2 / δ)) / (d : ℝ))) *
          ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A).toEuclideanLin u⟫ ≤
          (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ).toEuclideanLin u⟫ := by
  classical
  let Pd : Measure (Fin d → Matrix (Fin n) (Fin n) ℝ) := Measure.pi fun _ : Fin d ↦ P_A
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let Sigma : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ N, N i j ∂P_A
  have hSigma_quad : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, Sigma.toEuclideanLin v⟫ = ∫ N, ⟪u, N.toEuclideanLin v⟫ ∂P_A :=
    inner_toEuclideanLin_expectedMatrix h_lp
  have hSigma_herm : Sigma.IsHermitian := by
    ext i j; rw [Matrix.conjTranspose_apply, star_trivial]; dsimp only [Sigma, Matrix.of_apply]
    refine integral_congr_ae ?_
    filter_upwards [h_psd] with N hN
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hN.isHermitian.apply i j
  have hSigma_psd : Sigma.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hSigma_herm, fun x ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hdot : star x ⬝ᵥ Sigma.mulVec x = ⟪u, Sigma.toEuclideanLin u⟫ := by
      simp only [u, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, hSigma_quad u u]
    exact integral_nonneg_of_ae
      (by filter_upwards [h_psd] with N hN; exact posSemidef_inner_nonneg hN u)
  let E_psd : Set (Fin d → Matrix (Fin n) (Fin n) ℝ) := {A | ∀ ℓ : Fin d, (A ℓ).PosSemidef}
  obtain ⟨hE_psd_meas, hE_psd_prob⟩ := pi_posSemidef_spec (d := d) h_psd
  let L : ℝ := Real.log (2 / δ)
  let η : ℝ := h * Real.sqrt (((n : ℝ) + 2 * L) / (d : ℝ))
  by_cases hreg : 1 ≤ 7 * η
  · refine ⟨E_psd, hE_psd_meas, by rw [hE_psd_prob]; linarith, fun A hA u ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (posSemidef_inner_nonneg hSigma_psd u)).trans (mul_nonneg (inv_nonneg.mpr hd_pos.le)
        (Finset.sum_nonneg fun ℓ _ ↦ posSemidef_inner_nonneg (hA ℓ) u))
  · push Not at hreg
    let b := hSigma_herm.eigenvectorBasis
    let μ_eig := hSigma_herm.eigenvalues
    have hμ_eq : ∀ j : Fin n, μ_eig j = ⟪b j, Sigma.toEuclideanLin (b j)⟫ := fun j ↦ by
      rw [hSigma_herm.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
        real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    have hμ_nn : ∀ j : Fin n, 0 ≤ μ_eig j := fun j ↦
      (hμ_eq j).symm ▸ posSemidef_inner_nonneg hSigma_psd (b j)
    let I_pos := {j : Fin n // 0 < μ_eig j}
    let r : ℕ := Fintype.card I_pos
    have hr_le_n : r ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin n ↦ 0 < μ_eig j)
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · refine ⟨E_psd, hE_psd_meas, by rw [hE_psd_prob]; linarith, fun A hA u ↦ ?_⟩
      have hempty : IsEmpty I_pos := Fintype.card_eq_zero_iff.mp hr0
      have hμ0 : ∀ j : Fin n, μ_eig j = 0 := fun j ↦
        le_antisymm (not_lt.mp fun hj ↦ hempty.false ⟨j, hj⟩) (hμ_nn j)
      have hquad0 : ⟪u, Sigma.toEuclideanLin u⟫ = 0 := by
        rw [← b.sum_repr' u, hSigma_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
        simp [μ_eig, hμ0]
      rw [hquad0, mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hd_pos.le)
        (Finset.sum_nonneg fun ℓ _ ↦ posSemidef_inner_nonneg (hA ℓ) u)
    · let e_idx : Fin r ≃ I_pos := (Fintype.equivFin I_pos).symm
      have hh_ge1 : 1 ≤ h := by
        let j0 : Fin n := (e_idx ⟨0, hr_pos⟩).val
        have hj0_pos : 0 < μ_eig j0 := (e_idx ⟨0, hr_pos⟩).property
        let v0 : EuclideanSpace ℝ (Fin n) := (Real.sqrt (μ_eig j0))⁻¹ • b j0
        have hv0_sig : ⟪v0, Sigma.toEuclideanLin v0⟫ = 1 := by
          dsimp only [v0]
          rw [map_smul, inner_smul_left, inner_smul_right, ← hμ_eq j0, RCLike.conj_to_real]
          field_simp [(Real.sqrt_pos.mpr hj0_pos).ne']; rw [Real.sq_sqrt hj0_pos.le]
        have hv0_int1 := integrable_inner_toEuclideanLin h_lp v0 v0
        have hv0_int2 := (memLp_inner_toEuclideanLin h_lp v0 v0).integrable_sq
        have hv0_diff : Integrable (fun N : Matrix (Fin n) (Fin n) ℝ ↦
            ⟪v0, N.toEuclideanLin v0⟫ ^ 2 - 2 * ⟪v0, N.toEuclideanLin v0⟫) P_A :=
          hv0_int2.sub (hv0_int1.const_mul 2)
        have hsq_nn : 0 ≤ ∫ N, (⟪v0, N.toEuclideanLin v0⟫ - 1) ^ 2 ∂P_A :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp_sq : (fun N : Matrix (Fin n) (Fin n) ℝ ↦ (⟪v0, N.toEuclideanLin v0⟫ - 1) ^ 2) =
            fun N ↦ ⟪v0, N.toEuclideanLin v0⟫ ^ 2 - 2 * ⟪v0, N.toEuclideanLin v0⟫ + 1 := by
          ext N; ring
        rw [hexp_sq, integral_add hv0_diff (integrable_const 1),
          integral_sub hv0_int2 (hv0_int1.const_mul 2), integral_const_mul,
          (hSigma_quad v0 v0).symm.trans hv0_sig, integral_const, probReal_univ,
          one_smul] at hsq_nn
        have hbd := h_l2 v0
        rw [show (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A) = Sigma from rfl, hv0_sig, mul_one] at hbd
        exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt
          (by linarith : (1 : ℝ) ≤ ∫ M, ⟪v0, M.toEuclideanLin v0⟫ ^ 2 ∂P_A)).trans hbd
      let W : Matrix (Fin n) (Fin r) ℝ :=
        Matrix.of fun i k ↦ (b (e_idx k).val).ofLp i * (Real.sqrt (μ_eig (e_idx k).val))⁻¹
      let whitenMat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin r) (Fin r) ℝ := fun N ↦ Wᵀ * N * W
      have hW_quad : ∀ (N : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin r)),
          ⟪v, (whitenMat N).toEuclideanLin v⟫ =
            ⟪W.toEuclideanLin v, N.toEuclideanLin (W.toEuclideanLin v)⟫ := fun N v ↦ by
        dsimp only [whitenMat]
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial W,
          Matrix.inner_toEuclideanLin_toEuclideanLin]
      have hW_apply : ∀ v : EuclideanSpace ℝ (Fin r), W.toEuclideanLin v =
          ∑ k : Fin r, (v.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹) • b (e_idx k).val :=
        fun v ↦ by
          ext i
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, W, Matrix.of_apply,
            WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hW_sig : ∀ v : EuclideanSpace ℝ (Fin r),
          ⟪W.toEuclideanLin v, Sigma.toEuclideanLin (W.toEuclideanLin v)⟫ = ‖v‖ ^ 2 := fun v ↦ by
        rw [hW_apply v]
        have hexp : ∑ k : Fin r, (v.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹) •
              b (e_idx k).val =
            ∑ j : Fin n, (∑ k : Fin r, if j = (e_idx k).val then
              v.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹ else 0) • b j := by
          simp_rw [Finset.sum_smul, ite_smul, zero_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
        rw [hexp, hSigma_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
        simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n ↦ 0 < μ_eig j)]
        have hz0 : ∑ j : {j : Fin n // ¬ 0 < μ_eig j}, hSigma_herm.eigenvalues j.val *
            (∑ k : Fin r, if j.val = (e_idx k).val then
              v.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹ else 0) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            change μ_eig j.val * _ =
                0; rw [le_antisymm (not_lt.mp j.property) (hμ_nn j.val), zero_mul]
        rw [hz0, add_zero, ← e_idx.sum_comp, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hinj : ∀ l : Fin r, ((e_idx k).val = (e_idx l).val) ↔ l = k := fun l ↦
          ⟨fun h ↦ (e_idx.injective (Subtype.ext h)).symm, fun h ↦ by rw [h]⟩
        simp_rw [hinj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; dsimp only [μ_eig]
        have hpos_k : 0 < hSigma_herm.eigenvalues (e_idx k).val := (e_idx k).property
        rw [Real.norm_eq_abs, sq_abs]; field_simp [(Real.sqrt_pos.mpr hpos_k).ne']
        rw [Real.sq_sqrt hpos_k.le]; ring
      have hwh_cont : Continuous whitenMat := by dsimp only [whitenMat]; fun_prop
      let P_B : Measure (Matrix (Fin r) (Fin r) ℝ) := P_A.map whitenMat
      have _ : IsProbabilityMeasure P_B :=
        (Measure.isProbabilityMeasure_map_iff hwh_cont.measurable.aemeasurable).mpr inferInstance
      have hB_psd : ∀ᵐ B ∂P_B, B.PosSemidef := by
        rw [ae_map_iff hwh_cont.measurable.aemeasurable (measurableSet_posSemidef r)]
        filter_upwards [h_psd] with N hN
        dsimp only [whitenMat]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial W]
        exact hN.conjTranspose_mul_mul_same W
      have hB_lp : ∀ k l : Fin r, MemLp (fun B : Matrix (Fin r) (Fin r) ℝ ↦ B k l) 2 P_B :=
        fun k l ↦ by
          dsimp only [P_B]
          rw [memLp_map_measure_iff Matrix.measurable_apply.aestronglyMeasurable
            hwh_cont.measurable.aemeasurable]
          have heq : (fun N : Matrix (Fin n) (Fin n) ℝ ↦ whitenMat N k l) =
              fun N ↦ ∑ i : Fin n, ∑ j : Fin n, (W i k * W j l) * N i j := by
            ext N; simp only [whitenMat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          change MemLp (fun N ↦ whitenMat N k l) 2 P_A; rw [heq]
          exact memLp_finsetSum Finset.univ fun i _ ↦
            memLp_finsetSum Finset.univ fun j _ ↦ (h_lp i j).const_mul _
      have hB_iso : ∀ v : EuclideanSpace ℝ (Fin r),
          ∫ B, ⟪v, B.toEuclideanLin v⟫ ∂P_B = ‖v‖ ^ 2 := fun v ↦ by
        rw [integral_map hwh_cont.measurable.aemeasurable
          (continuous_inner_toEuclideanLin v v).aestronglyMeasurable]
        simp_rw [hW_quad, ← hSigma_quad]; exact hW_sig v
      have hB_l2 : ∀ v : EuclideanSpace ℝ (Fin r),
          ∫ B, ⟪v, B.toEuclideanLin v⟫ ^ 2 ∂P_B ≤ h ^ 2 * ‖v‖ ^ 4 := fun v ↦ by
        rw [integral_map (f := fun B : Matrix (Fin r) (Fin r) ℝ ↦ ⟪v, B.toEuclideanLin v⟫ ^ 2)
          hwh_cont.measurable.aemeasurable
          ((continuous_inner_toEuclideanLin v v).pow 2).aestronglyMeasurable]
        simp_rw [hW_quad]
        have hbd := h_l2 (W.toEuclideanLin v); rw [hW_sig v] at hbd
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd 2
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
          show (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 by ring] at hsq
        exact hsq
      obtain ⟨E_B, hEB_meas, hEB_prob, hEB_bd⟩ :=
        oliveira_isotropic_psd_lower_tail_pi hr_pos hr_le_n hd hB_psd hB_lp hB_iso hh_ge1
          hB_l2 hδ0 hδ1
      have hae_ker : ∀ j : Fin n, ¬ 0 < μ_eig j →
          ∀ᵐ N ∂P_A, ⟪b j, N.toEuclideanLin (b j)⟫ = 0 := fun j hj ↦
        (integral_eq_zero_iff_of_nonneg_ae
          (by filter_upwards [h_psd] with N hN; exact posSemidef_inner_nonneg hN (b j))
          (integrable_inner_toEuclideanLin h_lp (b j) (b j))).mp <| by
          rw [← hSigma_quad (b j) (b j), ← hμ_eq j]; exact le_antisymm (not_lt.mp hj) (hμ_nn j)
      let A₀ : Set (Matrix (Fin n) (Fin n) ℝ) :=
        {N | N.PosSemidef ∧ ∀ j : Fin n, ¬ 0 < μ_eig j → ⟪b j, N.toEuclideanLin (b j)⟫ = 0}
      have hA₀_meas : MeasurableSet A₀ := by
        rw [show A₀ = {N | N.PosSemidef} ∩ ⋂ j : Fin n, {N : Matrix (Fin n) (Fin n) ℝ |
            ¬ 0 < μ_eig j → ⟪b j, N.toEuclideanLin (b j)⟫ = 0} by ext N; simp [A₀]]
        refine (measurableSet_posSemidef n).inter (MeasurableSet.iInter fun j ↦ ?_)
        by_cases hj : 0 < μ_eig j
        · simp [hj]
        · simpa [hj] using measurableSet_eq_fun
            (continuous_inner_toEuclideanLin (b j) (b j)).measurable measurable_const
      have hA₀_ae : ∀ᵐ N ∂P_A, N ∈ A₀ := h_psd.and (eventually_all.mpr fun j ↦ by
        by_cases hj : 0 < μ_eig j
        · exact ae_of_all _ fun _ h ↦ absurd hj h
        · filter_upwards [hae_ker j hj] with N hN _ using hN)
      let Φ : (Fin d → Matrix (Fin n) (Fin n) ℝ) → (Fin d → Matrix (Fin r) (Fin r) ℝ) :=
        fun A ℓ ↦ whitenMat (A ℓ)
      have hΦ_meas : Measurable Φ :=
        Measurable.of_eval fun ℓ ↦ hwh_cont.measurable.comp (measurable_pi_apply ℓ)
      have hΦ_map : Pd.map Φ = Measure.pi fun _ : Fin d ↦ P_B := by
        have _ : ∀ _ : Fin d, SigmaFinite (P_A.map whitenMat) := fun _ ↦ inferInstance
        exact Measure.pi_map_pi fun _ ↦ hwh_cont.measurable.aemeasurable
      let E_ker : Set (Fin d → Matrix (Fin n) (Fin n) ℝ) := {A | ∀ ℓ : Fin d, A ℓ ∈ A₀}
      have hE_ker_meas : MeasurableSet E_ker := by
        rw [show E_ker = ⋂ ℓ : Fin d,
            (fun A : Fin d → Matrix (Fin n) (Fin n) ℝ ↦ A ℓ) ⁻¹' A₀ by ext A; simp [E_ker]]
        exact MeasurableSet.iInter fun ℓ ↦ hA₀_meas.preimage (measurable_pi_apply ℓ)
      have hE_ker_ae : ∀ᵐ A ∂Pd, A ∈ E_ker := eventually_all.mpr fun ℓ ↦
        (measurePreserving_eval (fun _ : Fin d ↦ P_A) ℓ).quasiMeasurePreserving.ae hA₀_ae
      let E : Set (Fin d → Matrix (Fin n) (Fin n) ℝ) := (Φ ⁻¹' E_B) ∩ E_ker
      refine ⟨E, (hEB_meas.preimage hΦ_meas).inter hE_ker_meas, ?_, ?_⟩
      · have hcongr : (Φ ⁻¹' E_B) ∩ E_ker =ᵐ[Pd] Φ ⁻¹' E_B := by
          filter_upwards [hE_ker_ae] with A hA; simp [hA]
        rw [measureReal_congr hcongr, Measure.real_def,
          ← Measure.map_apply hΦ_meas hEB_meas, hΦ_map]; exact hEB_prob
      · rintro A ⟨hA_B, hA_ker⟩ u
        let v_u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun k : Fin r ↦
          Real.sqrt (μ_eig (e_idx k).val) * ⟪b (e_idx k).val, u⟫
        have hW_vu : W.toEuclideanLin v_u =
            ∑ k : Fin r, ⟪b (e_idx k).val, u⟫ • b (e_idx k).val := by
          rw [hW_apply v_u]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ((Real.sqrt (μ_eig (e_idx k).val) * ⟪b (e_idx k).val, u⟫) *
            (Real.sqrt (μ_eig (e_idx k).val))⁻¹) • b (e_idx k).val = _
          congr 1; field_simp [(Real.sqrt_pos.mpr (e_idx k).property).ne']
        have hvu_norm : ‖v_u‖ ^ 2 = ⟪u, Sigma.toEuclideanLin u⟫ := by
          conv_rhs =>
            rw [← b.sum_repr' u, hSigma_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
          simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
          rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n ↦ 0 < μ_eig j)]
          have hz0 : ∑ j : {j : Fin n // ¬ 0 < μ_eig j},
              hSigma_herm.eigenvalues j.val * ⟪b j.val, u⟫ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              change μ_eig j.val * _ =
                  0; rw [le_antisymm (not_lt.mp j.property) (hμ_nn j.val), zero_mul]
          rw [hz0, add_zero, ← e_idx.sum_comp, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [v_u, μ_eig]; simp only [Real.norm_eq_abs, sq_abs, mul_pow]
          rw [Real.sq_sqrt ((e_idx k).property).le]
        have hinner_eq : ∀ ℓ : Fin d, ⟪u, (A ℓ).toEuclideanLin u⟫ =
            ⟪v_u, (whitenMat (A ℓ)).toEuclideanLin v_u⟫ := fun ℓ ↦ by
          obtain ⟨hN_psd, hN_ker⟩ := hA_ker ℓ
          let u_pos := ∑ k : Fin r, ⟪b (e_idx k).val, u⟫ • b (e_idx k).val
          let u_ker := ∑ j : {j : Fin n // ¬ 0 < μ_eig j}, ⟪b j.val, u⟫ • b j.val
          have hu_split : u = u_pos + u_ker := by
            conv_lhs => rw [← b.sum_repr' u]
            rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n ↦ 0 < μ_eig j),
              ← e_idx.sum_comp]
          have hN_bj_zero : ∀ j : Fin n, ¬ 0 < μ_eig j → (A ℓ).toEuclideanLin (b j) = 0 :=
            fun j hj ↦ by
              have hdot : star (b j).ofLp ⬝ᵥ (A ℓ).mulVec (b j).ofLp = 0 := by
                have hkj := hN_ker j hj
                simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
                  conj_trivial] at hkj
                simpa only [dotProduct, star_trivial, mul_comm ((A ℓ).mulVec _ _)] using hkj
              ext i; simp [Matrix.toLpLin_apply, hN_psd.dotProduct_mulVec_zero_iff.mp hdot]
          have hN_uker : (A ℓ).toEuclideanLin u_ker = 0 := by
            dsimp only [u_ker]; rw [map_sum]
            exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hN_bj_zero j.val j.property,
                smul_zero]
          have hcross : ⟪u_ker, (A ℓ).toEuclideanLin u_pos⟫ = 0 := by
            rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hN_psd.isHermitian u_ker u_pos,
              hN_uker, inner_zero_left]
          calc ⟪u, (A ℓ).toEuclideanLin u⟫
              = ⟪u_pos + u_ker, (A ℓ).toEuclideanLin (u_pos + u_ker)⟫ := by rw [hu_split]
            _ = ⟪u_pos, (A ℓ).toEuclideanLin u_pos⟫ := by
                rw [map_add, hN_uker, add_zero, inner_add_left, hcross, add_zero]
            _ = ⟪W.toEuclideanLin v_u, (A ℓ).toEuclideanLin (W.toEuclideanLin v_u)⟫ := by
                rw [hW_vu]
            _ = ⟪v_u, (whitenMat (A ℓ)).toEuclideanLin v_u⟫ := (hW_quad (A ℓ) v_u).symm
        have hiso := hEB_bd (Φ A) hA_B v_u
        simp_rw [Φ, ← hinner_eq, hvu_norm] at hiso; exact hiso

/-- **Oliveira's PSD quadratic-form lower-tail inequality (`iIndepFun` + `IdentDistrib` form)**:
if `A : Fin d → Ω → Matrix (Fin n) (Fin n) ℝ` (`0 < d`) is mutually independent and
identically distributed with `(A ⟨0, hd⟩)` positive semidefinite a.e., entrywise in `L²(μ)`, and
satisfying uniform directional `L²`–`L¹` hypercontractivity
`√(∫ ω, ⟪u, (A ⟨0, hd⟩ ω) u⟫ ^ 2 ∂μ) ≤ h * ⟪u, Σ u⟫` (where `Σ := ∫ ω, A ⟨0, hd⟩ ω ∂μ`), then for
every `δ ∈ (0, 1]`, there exists a measurable event `E : Set Ω` with `1 - δ ≤ μ.real E` on which
simultaneously for all `u : EuclideanSpace ℝ (Fin n)`,
`(1 - 7 * h * √((n + 2 * log (2 / δ)) / d)) * ⟪u, Σ u⟫ ≤ d⁻¹ * ∑ ℓ, ⟪u, (A ℓ ω) u⟫`. -/
theorem oliveira_psd_quadratic_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n d : ℕ} (hd : 0 < d)
    {A : Fin d → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA_ind : iIndepFun A μ) (hA_id : ∀ ℓ : Fin d, IdentDistrib (A ℓ) (A ⟨0, hd⟩) μ μ)
    (hA_psd : ∀ᵐ ω ∂μ, (A ⟨0, hd⟩ ω).PosSemidef)
    (hA_lp : ∀ i j : Fin n, MemLp (fun ω ↦ A ⟨0, hd⟩ ω i j) 2 μ)
    {h : ℝ}
    (h_l2 : ∀ u : EuclideanSpace ℝ (Fin n),
      Real.sqrt (∫ ω, ⟪u, (A ⟨0, hd⟩ ω).toEuclideanLin u⟫ ^ 2 ∂μ) ≤
        h * ⟪u, (Matrix.of fun i j ↦ ∫ ω, A ⟨0, hd⟩ ω i j ∂μ).toEuclideanLin u⟫)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ u : EuclideanSpace ℝ (Fin n),
        (1 - 7 * h * Real.sqrt (((n : ℝ) + 2 * Real.log (2 / δ)) / (d : ℝ))) *
          ⟪u, (Matrix.of fun i j ↦ ∫ ω, A ⟨0, hd⟩ ω i j ∂μ).toEuclideanLin u⟫ ≤
          (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ ω).toEuclideanLin u⟫ := by
  have : IsProbabilityMeasure μ := hA_ind.isProbabilityMeasure
  let ℓ0 : Fin d := ⟨0, hd⟩
  have hA0_ae : AEMeasurable (A ℓ0) μ := (hA_id ℓ0).aemeasurable_fst
  let P_A : Measure (Matrix (Fin n) (Fin n) ℝ) := μ.map (A ℓ0)
  have _ : IsProbabilityMeasure P_A :=
    (Measure.isProbabilityMeasure_map_iff hA0_ae).mpr inferInstance
  have hP_psd : ∀ᵐ M ∂P_A, M.PosSemidef := by rwa [ae_map_iff hA0_ae (measurableSet_posSemidef n)]
  have hP_lp : ∀ i j : Fin n, MemLp (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) 2 P_A :=
    fun i j ↦
      (memLp_map_measure_iff Matrix.measurable_apply.aestronglyMeasurable hA0_ae).mpr (hA_lp i j)
  have hSigma_eq : (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A) =
      Matrix.of fun i j ↦ ∫ ω, A ℓ0 ω i j ∂μ := by
    ext i j; exact integral_map hA0_ae Matrix.measurable_apply.aestronglyMeasurable
  have hP_l2 : ∀ u : EuclideanSpace ℝ (Fin n),
      Real.sqrt (∫ M, ⟪u, M.toEuclideanLin u⟫ ^ 2 ∂P_A) ≤
        h * ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A).toEuclideanLin u⟫ := fun u ↦ by
    rw [integral_map (f := fun M : Matrix (Fin n) (Fin n) ℝ ↦ ⟪u, M.toEuclideanLin u⟫ ^ 2)
      hA0_ae ((continuous_inner_toEuclideanLin u u).pow 2).aestronglyMeasurable, hSigma_eq]
    exact h_l2 u
  obtain ⟨E_pi, hE_pi_meas, hE_pi_prob, hE_pi_bd⟩ :=
    oliveira_psd_quadratic_lower_tail_pi hd P_A hP_psd hP_lp hP_l2 hδ0 hδ1
  let A_mk : Fin d → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun ℓ ↦ (hA_id ℓ).aemeasurable_fst.mk (A ℓ)
  have hmk_meas : ∀ ℓ, Measurable (A_mk ℓ) := fun ℓ ↦ (hA_id ℓ).aemeasurable_fst.measurable_mk
  have hmk_ae : ∀ ℓ, A ℓ =ᵐ[μ] A_mk ℓ := fun ℓ ↦ (hA_id ℓ).aemeasurable_fst.ae_eq_mk
  have hpi_law : HasLaw (fun ω ℓ ↦ A_mk ℓ ω) (Measure.pi fun _ : Fin d ↦ P_A) μ :=
    (hA_ind.congr hmk_ae).hasLaw_pi fun ℓ ↦ ⟨(hmk_meas ℓ).aemeasurable,
      (Measure.map_congr (hmk_ae ℓ)).symm.trans (hA_id ℓ).map_eq⟩
  obtain ⟨S_ae, hS_sub, hS_meas, hS_compl0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (eventually_all.mpr hmk_ae))
  let T_map : Ω → Fin d → Matrix (Fin n) (Fin n) ℝ := fun ω ℓ ↦ A_mk ℓ ω
  have hT_meas : Measurable T_map := Measurable.of_eval hmk_meas
  refine ⟨(T_map ⁻¹' E_pi) \ S_ae, (hE_pi_meas.preimage hT_meas).diff hS_meas, ?_, ?_⟩
  · have hcongr : (T_map ⁻¹' E_pi) \ S_ae =ᵐ[μ] T_map ⁻¹' E_pi := by
      filter_upwards [compl_mem_ae_iff.mpr hS_compl0] with ω hω; exact and_iff_left hω
    rw [measureReal_congr hcongr, Measure.real_def, ← Measure.map_apply hT_meas hE_pi_meas,
      hpi_law.map_eq]
    exact hE_pi_prob
  · rintro ω ⟨hω_pi, hω_notS⟩ u
    have hω_eq : ∀ ℓ : Fin d, A ℓ ω = A_mk ℓ ω := fun ℓ ↦ by
      by_contra hnot; exact hω_notS (hS_sub fun h ↦ hnot (h ℓ))
    rw [Finset.sum_congr rfl (fun ℓ _ ↦ by rw [hω_eq ℓ] :
        ∀ ℓ ∈ Finset.univ, ⟪u, (A ℓ ω).toEuclideanLin u⟫ = ⟪u, (T_map ω ℓ).toEuclideanLin u⟫),
      ← hSigma_eq]
    exact hE_pi_bd (T_map ω) hω_pi u

end GeneralPsdLowerTail

/-! ### 4. Planar Non-Vacuity Witness and Spiky Rank-One Sharpness Counterexample -/

section Witnesses

/-- **Planar `2 × 2` non-vacuity witness for Oliveira's PSD quadratic-form lower tail**:
the uniform two-atom law `P_A = (1 / 2) (δ_{M₀} + δ_{M₁})` on `M₀ = ![1, 1] ⊗ ![1, 1]` and
`M₁ = ![1, -1] ⊗ ![1, -1]` satisfies `M.PosSemidef` everywhere on its support, entrywise
`MemLp 2`, population mean `Σ = 1`, and uniform directional `L²`–`L¹` hypercontractivity with
`h = 2`. At sample size `d = 2000` and `δ = 1 / 2`, the resulting lower-tail coefficient
`c_low = 1 - 14 * √((2 + 2 * log 4) / 2000)` is strictly positive, yielding a measurable event of
`P_A^⊗2000`-probability at least `1 / 2` where
`c_low * ‖u‖ ^ 2 ≤ 2000⁻¹ * ∑ ℓ, ⟪u, (A ℓ) u⟫` simultaneously for all `u`. -/
theorem exists_fin_two_psd_lower_tail_witness :
    ∃ P_A : Measure (Matrix (Fin 2) (Fin 2) ℝ), ∃ _ : IsProbabilityMeasure P_A,
      (∀ᵐ M ∂P_A, M.PosSemidef) ∧
      (∀ i j : Fin 2, MemLp (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) 2 P_A) ∧
      ((Matrix.of fun i j ↦ ∫ N, N i j ∂P_A) = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        Real.sqrt (∫ M, ⟪u, M.toEuclideanLin u⟫ ^ 2 ∂P_A) ≤
          2 * ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A).toEuclideanLin u⟫) ∧
      ∃ c_low : ℝ, 0 < c_low ∧
        ∃ E : Set (Fin 2000 → Matrix (Fin 2) (Fin 2) ℝ), MeasurableSet E ∧
          (2⁻¹ : ℝ) ≤ (Measure.pi fun _ : Fin 2000 ↦ P_A).real E ∧
          ∀ A ∈ E, ∀ u : EuclideanSpace ℝ (Fin 2),
            c_low * ‖u‖ ^ 2 ≤ (2000 : ℝ)⁻¹ * ∑ ℓ : Fin 2000, ⟪u, (A ℓ).toEuclideanLin u⟫ := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 1] ![1, 1]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, -1] ![1, -1]
  have hM₀_psd : M₀.PosSemidef := by
    simpa only [M₀, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
  have hM₁_psd : M₁.PosSemidef := by
    simpa only [M₁, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
  obtain ⟨P_A, hP_prob, hP_psd, hP_lp, hint_P, _⟩ :=
    twoPointMatrixMeasure_spec M₀ M₁ hM₀_psd hM₁_psd (p := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  have hSigma_one : (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [Matrix.of_apply, hint_P (fun N ↦ N i j) (by fun_prop)]
    fin_cases i <;> fin_cases j <;> simp [M₀, M₁] <;> norm_num
  have hP_l2 : ∀ u : EuclideanSpace ℝ (Fin 2),
      Real.sqrt (∫ M, ⟪u, M.toEuclideanLin u⟫ ^ 2 ∂P_A) ≤
        2 * ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_A).toEuclideanLin u⟫ := fun u ↦ by
    rw [hSigma_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hint_P (fun M ↦ ⟪u, M.toEuclideanLin u⟫ ^ 2)
      ((continuous_inner_toEuclideanLin u u).pow 2)]
    have hq0 : ⟪u, M₀.toEuclideanLin u⟫ = (u.ofLp 0 + u.ofLp 1) ^ 2 := by
      rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [M₀]; ring
    have hq1 : ⟪u, M₁.toEuclideanLin u⟫ = (u.ofLp 0 - u.ofLp 1) ^ 2 := by
      rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [M₁]; ring
    rw [hq0, hq1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2), sq_nonneg (u.ofLp 0 + u.ofLp 1)]
  let c_low : ℝ := 1 - 7 * 2 * Real.sqrt (((2 : ℝ) + 2 * Real.log (2 / (2⁻¹ : ℝ))) / (2000 : ℝ))
  have hc_pos : 0 < c_low := by
    have hlog4 : Real.log (2 / (2⁻¹ : ℝ)) < 2 := by
      rw [show (2 : ℝ) / (2⁻¹ : ℝ) = 4 by norm_num, ← Real.log_exp 2]
      refine Real.log_lt_log (by norm_num) ?_
      have h2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one]
      calc (4 : ℝ) < (5 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ = Real.exp 2 := by rw [← exp_natCast_mul]; norm_num
    have hsq : (7 * 2 * Real.sqrt (((2 : ℝ) + 2 * Real.log (2 / (2⁻¹ : ℝ))) / (2000 : ℝ))) ^ 2 <
        1 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    dsimp only [c_low]
    nlinarith [Real.sqrt_nonneg (((2 : ℝ) + 2 * Real.log (2 / (2⁻¹ : ℝ))) / (2000 : ℝ))]
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    oliveira_psd_quadratic_lower_tail_pi (n := 2) (d := 2000) (by norm_num)
      P_A hP_psd hP_lp hP_l2 (δ := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  refine ⟨P_A, hP_prob, hP_psd, hP_lp, hSigma_one, hP_l2, c_low, hc_pos, E, hE_meas,
    by linarith, fun A hA u ↦ by
      have hbd := hE_bd A hA u
      rwa [hSigma_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hbd⟩

/-- **Spiky rank-one PSD sharpness counterexample**: for every sample size `0 < d`, there exists a
probability law `P_d` supported on two rank-one `2 × 2` PSD matrices `M₀ = e₁ e₁ᵀ` (mass
`1 - (2 d)⁻¹`) and `M₁ = 2 d · e₀ e₀ᵀ` (mass `(2 d)⁻¹`) with strictly positive-definite population
mean `Σ = diag(1, 1 - (2 d)⁻¹)` (`2⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, Σ u⟫`), second-moment energy along `e₀`
equal to `∫ M, ⟪e₀, M e₀⟫ ^ 2 ∂P_d = 2 * d` (so the directional `L²`–`L¹` ratio `√(2 d)` grows
unboundedly with `d`), and a measurable event `E₀` of `P_d^⊗d`-probability at least `1 / 2` on
which `⟪e₀, Σ e₀⟫ = 1` yet `d⁻¹ * ∑ ℓ, ⟪e₀, (A ℓ) e₀⟫ = 0`. -/
theorem exists_fin_two_spiky_psd_lower_tail_counterexample {d : ℕ} (hd : 0 < d) :
    ∃ P_d : Measure (Matrix (Fin 2) (Fin 2) ℝ), ∃ _ : IsProbabilityMeasure P_d,
      (∀ᵐ M ∂P_d, M.PosSemidef) ∧
      (∀ i j : Fin 2, MemLp (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) 2 P_d) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        (2⁻¹ : ℝ) * ‖u‖ ^ 2 ≤
          ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_d).toEuclideanLin u⟫) ∧
      (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        (Matrix.of fun i j ↦ ∫ N, N i j ∂P_d).toEuclideanLin
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫ = 1) ∧
      (∫ M, ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          M.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫ ^ 2 ∂P_d =
        2 * (d : ℝ)) ∧
      ∃ E₀ : Set (Fin d → Matrix (Fin 2) (Fin 2) ℝ), MeasurableSet E₀ ∧
        (2⁻¹ : ℝ) ≤ (Measure.pi fun _ : Fin d ↦ P_d).real E₀ ∧
        ∀ A ∈ E₀,
          (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
            (A ℓ).toEuclideanLin (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫ = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let p : ℝ := (2 * (d : ℝ))⁻¹
  have hp_pos : 0 < p := by positivity
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hp_le_half : p ≤ 2⁻¹ := by
    dsimp only [p]; rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![0, 1] ![0, 1]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 * (d : ℝ)) • Matrix.vecMulVec ![1, 0] ![1, 0]
  have hM₀_psd : M₀.PosSemidef := by
    simpa only [M₀, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (![0, 1] : Fin 2 → ℝ)
  have hM₁_psd : M₁.PosSemidef := Matrix.PosSemidef.smul
    (by simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (![1, 0] : Fin 2 → ℝ))
    (by positivity)
  obtain ⟨P_d, hP_prob, hP_psd, hP_lp, hint_P, hprob_M₀⟩ :=
    twoPointMatrixMeasure_spec M₀ M₁ hM₀_psd hM₁_psd hp_pos.le (hp_le_half.trans (by norm_num))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he₀_1 : e₀.ofLp 1 = 0 := by simp [e₀]
  have hM₀_quad : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, M₀.toEuclideanLin u⟫ = u.ofLp 1 ^ 2 :=
    fun u ↦ by
      rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [M₀]; ring
  have hM₁_quad : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, M₁.toEuclideanLin u⟫ = 2 * (d : ℝ) * u.ofLp 0 ^ 2 := fun u ↦ by
    rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [M₁]; ring
  have hSigma_quad : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_d).toEuclideanLin u⟫ =
        u.ofLp 0 ^ 2 + (1 - p) * u.ofLp 1 ^ 2 := fun u ↦ by
    rw [inner_toEuclideanLin_expectedMatrix hP_lp u u,
      hint_P (fun N ↦ ⟪u, N.toEuclideanLin u⟫) (continuous_inner_toEuclideanLin u u),
      hM₀_quad u, hM₁_quad u]
    have hp_mul : p * (2 * (d : ℝ)) = 1 := by dsimp only [p]; field_simp [hd_pos.ne']
    linear_combination u.ofLp 0 ^ 2 * hp_mul
  have hSigma_lb : ∀ u : EuclideanSpace ℝ (Fin 2),
      (2⁻¹ : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_d).toEuclideanLin u⟫ :=
    fun u ↦ by
      rw [hSigma_quad u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  have hSigma_e₀ : ⟪e₀, (Matrix.of fun i j ↦ ∫ N, N i j ∂P_d).toEuclideanLin e₀⟫ = 1 := by
    rw [hSigma_quad e₀, he₀_0, he₀_1]; norm_num
  have hl2_e₀ : ∫ M, ⟪e₀, M.toEuclideanLin e₀⟫ ^ 2 ∂P_d = 2 * (d : ℝ) := by
    rw [hint_P (fun M ↦ ⟪e₀, M.toEuclideanLin e₀⟫ ^ 2)
      ((continuous_inner_toEuclideanLin e₀ e₀).pow 2), hM₀_quad e₀, hM₁_quad e₀, he₀_0, he₀_1]
    have hp_mul : p * (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := by
      dsimp only [p]; field_simp [hd_pos.ne']
    nlinarith [hp_mul]
  let S₀ : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | ⟪e₀, M.toEuclideanLin e₀⟫ = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_eq_fun (continuous_inner_toEuclideanLin e₀ e₀).measurable measurable_const
  have hS₀_prob : 1 - p ≤ P_d.real S₀ := hprob_M₀ S₀ hS₀_meas (by simp [S₀, hM₀_quad e₀, he₀_1])
  let E₀ : Set (Fin d → Matrix (Fin 2) (Fin 2) ℝ) := Set.univ.pi fun _ : Fin d ↦ S₀
  have hE₀_meas : MeasurableSet E₀ := MeasurableSet.univ_pi fun _ ↦ hS₀_meas
  have hE₀_prob : (2⁻¹ : ℝ) ≤ (Measure.pi fun _ : Fin d ↦ P_d).real E₀ := by
    have hpi : (Measure.pi fun _ : Fin d ↦ P_d).real E₀ = (P_d.real S₀) ^ d := by
      rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]; simp [Measure.real_def]
    rw [hpi]
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - p) hS₀_prob d
    have hbern : 1 + (d : ℝ) * (-p) ≤ (1 - p) ^ d := by
      simpa only [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) d
    have hhalf : (2⁻¹ : ℝ) = 1 + (d : ℝ) * (-p) := by
      dsimp only [p]; field_simp [hd_pos.ne']; ring
    linarith
  refine ⟨P_d, hP_prob, hP_psd, hP_lp, hSigma_lb, hSigma_e₀, hl2_e₀, E₀, hE₀_meas, hE₀_prob,
    fun A hA ↦ ?_⟩
  rw [Finset.sum_eq_zero fun ℓ _ ↦ hA ℓ (Set.mem_univ ℓ), mul_zero]

end Witnesses

end ProbabilityTheory
