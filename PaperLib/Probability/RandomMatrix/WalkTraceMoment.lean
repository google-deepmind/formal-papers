module

public import PaperLib.Probability.RandomMatrix.SymmetricEntryLaw
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Closed-Walk Trace Expansion, Gaussian Comparison, and Wigner Moment Bounds

Moment-method foundations for structured symmetric random matrices $X = b \odot g$ with
independent sub-Gaussian upper-triangular entries:
1. Sub-Gaussian symmetrization, $\ell^2$ operator-norm $L^m$-integrability, and trace-power
   integrability.
2. Closed-walk expansion of $\mathrm{tr}((b \odot (g - g'))^{2p})$ and entrywise even-moment
   comparison against standard Gaussian entries $G_{ij} \sim \mathcal{N}(0, 1)$.
3. Canonical walk-shape factorization and spanning-tree peeling comparing the expected
   $2p$-th trace moment of a structured Gaussian matrix $b \odot G$ to a standard $M \times M$
   Gaussian Wigner matrix.
4. Layer-cake integration of the operator-norm tail bound for standard Gaussian Wigner matrices,
   yielding explicit $2p$-th operator-norm and trace moment bounds.

## Main declarations

* `ProbabilityTheory.hasSubgaussianMGF_sub_prod`: symmetrized difference of independent copies
  of a $c$-sub-Gaussian random variable is $(2 c)$-sub-Gaussian.
* `ProbabilityTheory.integrable_l2_opNorm_pow_of_subgaussian`: every integer power of the
  $\ell^2$ operator norm of a random matrix with sub-Gaussian entries is integrable.
* `ProbabilityTheory.integrable_trace_pow_of_subgaussian`: every integer power of a random
  matrix with sub-Gaussian entries has integrable trace.
* `ProbabilityTheory.symmetrization_integral_l2_opNorm`: Jensen symmetrization inequality
  $\mathbb{E}\|X\| \le \mathbb{E}\|X - X'\|$ for centered random matrices.
* `ProbabilityTheory.integral_trace_pow_symm_sub_le_gaussian`: closed-walk Gaussian comparison
  for $\mathbb{E}\,\mathrm{tr}((b \odot (g - g'))^{2p})$.
* `ProbabilityTheory.integral_trace_pow_structured_gaussian_le_wigner`: spanning-tree peeling
  bound reducing structured Gaussian trace moments to an $M \times M$ Wigner matrix.
* `ProbabilityTheory.integral_l2_opNorm_pow_wigner_le`: $2p$-th operator-norm moment bound for
  an $M \times M$ standard Gaussian Wigner matrix via layer-cake integration.
* `ProbabilityTheory.integral_trace_pow_wigner_le`: $2p$-th trace moment bound for an
  $M \times M$ standard Gaussian Wigner matrix.

## References

* Wei-Kuo Chen, Arnab Sen, Qiang Wu, *Joint parameter estimations for spin glasses*,
  arXiv:2406.10760 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator ProbabilityTheory Nat

namespace ProbabilityTheory

/-! ### 1. Operator-norm, moment-comparison, and symmetrization lemmas -/

section Helpers

private lemma l2_opNorm_le_sum_abs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, |A i j|) ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow (i : Fin n) :
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x) i‖ ^ 2 ≤
          (∑ j : Fin n, |A i j|) ^ 2 * ‖x‖ ^ 2 := by
      have habs : |∑ j : Fin n, A i j * x j| ≤ (∑ j : Fin n, |A i j|) * ‖x‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)).trans_eq
            (Finset.sum_mul _ _ _).symm
      have happ : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x) i =
          ∑ j : Fin n, A i j * x j := by
        simp [Matrix.mulVec, dotProduct]
      rw [happ, Real.norm_eq_abs]
      simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x) i‖ ^ 2
        ≤ (∑ i : Fin n, (∑ j : Fin n, |A i j|) ^ 2) * ‖x‖ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hrow i
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, |A i j|) ^ 2 * ‖x‖ ^ 2 := by
          gcongr; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1

private lemma doubleFactorial_mul_two_pow_mul_factorial (k : ℕ) :
    (2 * k - 1)‼ * 2 ^ k * k ! = (2 * k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      cases k with
      | zero => decide
      | succ m =>
        rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_two]
        ring
    rw [h2, pow_succ, Nat.factorial_succ]
    calc (2 * k + 1) * (2 * k - 1)‼ * (2 ^ k * 2) * ((k + 1) * k !)
        = (2 * k + 2) * (2 * k + 1) * ((2 * k - 1)‼ * 2 ^ k * k !) := by ring
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by rw [ih]
      _ = (2 * (k + 1))! := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]; ring

private lemma pow_self_le_two_pow_mul_doubleFactorial (k : ℕ) :
    k ^ k ≤ 2 ^ k * (2 * k - 1)‼ := by
  have hadd : ∀ m, k ! * k ^ m ≤ (k + m)! := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, Nat.mul_comm (k + m + 1)]
      exact (Nat.mul_le_mul_right k ih).trans (Nat.mul_le_mul_left _ (by omega))
  have h1 : k ! * k ^ k ≤ (2 * k)! := by simpa [two_mul] using hadd k
  rw [← doubleFactorial_mul_two_pow_mul_factorial k] at h1
  exact Nat.le_of_mul_le_mul_left
    (h1.trans_eq (by ring : (2 * k - 1)‼ * 2 ^ k * k ! = k ! * (2 ^ k * (2 * k - 1)‼)))
    (Nat.factorial_pos k)

private lemma integral_pow_gaussianReal_zero_one_even (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) = ((2 * k - 1)‼ : ℝ) := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k

private lemma integral_pow_gaussianReal_zero_one_odd (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
  simpa [centralMoment] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 k

private lemma prod_abs_le_sum_pow {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) :
    |∏ t : Fin m, f t| ≤ ∑ t : Fin m, |f t| ^ m := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' hne (fun t : Fin m ↦ |f t|)
  have hle (t : Fin m) : |f t| ≤ |f t₀| := by
    rw [← ht₀]; exact Finset.le_sup' (fun s : Fin m ↦ |f s|) (Finset.mem_univ t)
  calc |∏ t : Fin m, f t|
      = ∏ t : Fin m, |f t| := Finset.abs_prod _ _
    _ ≤ ∏ _t : Fin m, |f t₀| := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun t _ ↦ hle t)
    _ = |f t₀| ^ m := by simp
    _ ≤ ∑ t : Fin m, |f t| ^ m :=
        Finset.single_le_sum (f := fun t : Fin m ↦ |f t| ^ m)
          (fun t _ ↦ pow_nonneg (abs_nonneg _) m) (Finset.mem_univ t₀)

/-- Symmetrized difference of two independent copies of a $c$-sub-Gaussian random variable on the
product space $(P \otimes P)$ is $(2 c)$-sub-Gaussian. -/
theorem hasSubgaussianMGF_sub_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    HasSubgaussianMGF (fun q : Ω × Ω ↦ X q.1 - X q.2) (2 * c) (P.prod P) := by
  have hfst : MeasurePreserving Prod.fst (P.prod P) P := MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (P.prod P) P := MeasureTheory.measurePreserving_snd
  have h1 : HasSubgaussianMGF (X ∘ Prod.fst) c (P.prod P) :=
    HasSubgaussianMGF.of_map hfst.measurable.aemeasurable (by rwa [hfst.map_eq])
  have h2 : HasSubgaussianMGF (X ∘ Prod.snd) c (P.prod P) :=
    HasSubgaussianMGF.of_map hsnd.measurable.aemeasurable (by rwa [hsnd.map_eq])
  have hind : IndepFun (X ∘ Prod.fst) (X ∘ Prod.snd) (P.prod P) := by
    have hprod : IndepFun (Prod.fst : Ω × Ω → Ω) Prod.snd (P.prod P) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t by ext ⟨a, b⟩; simp,
        Measure.prod_prod, hfst.measure_preimage hs.nullMeasurableSet,
        hsnd.measure_preimage ht.nullMeasurableSet]
    exact (hprod.comp hX.aemeasurable.measurable_mk hX.aemeasurable.measurable_mk).congr
      (hfst.quasiMeasurePreserving.ae_eq_comp hX.aemeasurable.ae_eq_mk.symm)
      (hsnd.quasiMeasurePreserving.ae_eq_comp hX.aemeasurable.ae_eq_mk.symm)
  simpa [two_mul] using h1.sub_of_indepFun h2 hind

private lemma integral_sub_pow_comparison_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {κ : ℝ≥0}
    (hX : HasSubgaussianMGF X (κ ^ 2) P) (m : ℕ) :
    0 ≤ ∫ q : Ω × Ω, (X q.1 - X q.2) ^ m ∂(P.prod P) ∧
      ∫ q : Ω × Ω, (X q.1 - X q.2) ^ m ∂(P.prod P) ≤
        (4 * Real.sqrt 2 * (κ : ℝ)) ^ m * ∫ x : ℝ, x ^ m ∂(gaussianReal 0 1) := by
  let h : Ω × Ω → ℝ := fun q ↦ X q.1 - X q.2
  have hh_subG : HasSubgaussianMGF h (2 * κ ^ 2) (P.prod P) := hasSubgaussianMGF_sub_prod hX
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine ⟨integral_nonneg fun q ↦ Even.pow_nonneg (even_two_mul k) (h q), ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hbound := (HasSubgaussianMGF.isSubgaussianMomentBounded hh_subG).integral_abs_rpow_le
        (p := (2 * k : ℕ))
        (by exact_mod_cast (by omega : 1 ≤ 2 * k))
      have hrew : (fun q : Ω × Ω ↦ |h q| ^ ((2 * k : ℕ) : ℝ)) = fun q ↦ h q ^ (2 * k) := by
        ext q; rw [Real.rpow_natCast, (even_two_mul k).pow_abs]
      rw [hrew, Real.rpow_natCast] at hbound
      rw [integral_pow_gaussianReal_zero_one_even k]
      have hdf : ((k : ℕ) : ℝ) ^ k ≤ 2 ^ k * ((2 * k - 1)‼ : ℝ) := by
        exact_mod_cast pow_self_le_two_pow_mul_doubleFactorial k
      have hsq : (2 * Real.sqrt ((2 * κ ^ 2 : ℝ≥0) : ℝ) * Real.sqrt ((2 * k : ℕ) : ℝ)) ^ 2 =
          16 * (κ : ℝ) ^ 2 * (k : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hαsq : (4 * Real.sqrt 2 * (κ : ℝ)) ^ 2 = 32 * (κ : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      calc ∫ q : Ω × Ω, h q ^ (2 * k) ∂(P.prod P)
          ≤ ((2 * Real.sqrt ((2 * κ ^ 2 : ℝ≥0) : ℝ) *
              Real.sqrt ((2 * k : ℕ) : ℝ)) ^ 2) ^ k := by rwa [← pow_mul]
        _ = (16 * (κ : ℝ) ^ 2) ^ k * (k : ℝ) ^ k := by rw [hsq, mul_pow]
        _ ≤ (16 * (κ : ℝ) ^ 2) ^ k * (2 ^ k * ((2 * k - 1)‼ : ℝ)) :=
            mul_le_mul_of_nonneg_left hdf (by positivity)
        _ = (32 * (κ : ℝ) ^ 2) ^ k * ((2 * k - 1)‼ : ℝ) := by
            rw [← mul_assoc, ← mul_pow]; ring_nf
        _ = (4 * Real.sqrt 2 * (κ : ℝ)) ^ (2 * k) * ((2 * k - 1)‼ : ℝ) := by
            rw [pow_mul, hαsq]
  · have hswap : MeasurePreserving Prod.swap (P.prod P) (P.prod P) := Measure.measurePreserving_swap
    have hint : Integrable (fun q : Ω × Ω ↦ h q ^ (2 * k + 1)) (P.prod P) :=
      ((hh_subG.memLp (2 * k + 1 : ℕ)).integrable_norm_pow (by omega : 2 * k + 1 ≠ 0)).mono'
        (hh_subG.aestronglyMeasurable.pow (2 * k + 1))
        (ae_of_all _ fun q ↦ by simp [Real.norm_eq_abs])
    have hzero : ∫ q : Ω × Ω, h q ^ (2 * k + 1) ∂(P.prod P) = 0 := by
      have h1 : ∫ q : Ω × Ω, h q ^ (2 * k + 1) ∂(P.prod P) =
          ∫ q : Ω × Ω, h (Prod.swap q) ^ (2 * k + 1) ∂(P.prod P) := by
        nth_rw 1 [← hswap.map_eq]
        exact integral_map hswap.measurable.aemeasurable
          (hswap.map_eq.symm ▸ hint.aestronglyMeasurable)
      have h2 : (fun q : Ω × Ω ↦ h (Prod.swap q) ^ (2 * k + 1)) =
          fun q ↦ -(h q ^ (2 * k + 1)) := by
        ext q; rw [show h (Prod.swap q) = -h q by simp [h], Odd.neg_pow ⟨k, rfl⟩]
      rw [h2, integral_neg] at h1; linarith
    rw [hzero, integral_pow_gaussianReal_zero_one_odd k, mul_zero]; exact ⟨le_rfl, le_rfl⟩

private lemma map_pi_prod_pi_transpose {ι : Type*} [Fintype ι]
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i : ι ↦ (p.1 i, p.2 i)) =
      Measure.pi (fun i ↦ (μ i).prod (ν i)) := by
  let Φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ × ℝ) := fun p i ↦ (p.1 i, p.2 i)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hΦ_meas (MeasurableSet.univ_pi hs))]
  have hsec (x : ι → ℝ) :
      Measure.pi ν (Prod.mk x ⁻¹' (Φ ⁻¹' Set.univ.pi s)) =
        ∏ i : ι, ν i (Prod.mk (x i) ⁻¹' s i) := by
    rw [show Prod.mk x ⁻¹' (Φ ⁻¹' Set.univ.pi s) = Set.univ.pi (fun i ↦ Prod.mk (x i) ⁻¹' s i)
      by ext y; simp [Φ], Measure.pi_pi]
  simp_rw [hsec]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ (fun i ↦ measurable_measure_prodMk_left (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hs i)).symm

/-- Every integer power of the $\ell^2$ operator norm of a real random matrix with measurable
sub-Gaussian entries is integrable. -/
theorem integrable_l2_opNorm_pow_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA_meas : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hA_subG : ∀ i j, ∃ c : ℝ≥0, HasSubgaussianMGF (fun ω ↦ A ω i j) c P) (m : ℕ) :
    Integrable (fun ω ↦ ‖A ω‖ ^ m) P := by
  have hA_m : Measurable A := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hA_meas i j
  have hnorm_m : Measurable (fun ω ↦ ‖A ω‖ ^ m) := ((continuous_norm.pow m).measurable).comp hA_m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hmem_sum : MemLp (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, |A ω i j|) (m : ℝ≥0∞) P :=
      memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ by
        obtain ⟨c, hc⟩ := hA_subG i j; exact (hc.memLp m).norm
    have hint_dom : Integrable (fun ω ↦ (∑ i : Fin n, ∑ j : Fin n, |A ω i j|) ^ m) P :=
      (hmem_sum.integrable_norm_pow hm).congr
        (ae_of_all P fun ω ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)])
    refine hint_dom.mono' hnorm_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
    exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_sum_abs (A ω)) m

/-- **Jensen symmetrization for the expected operator norm.** If $X$ is a real random matrix with
measurable centered entries and integrable $\ell^2$ operator norm, then $(X_1, X_2) \mapsto
\|X_1 - X_2\|$ is $(P \otimes P)$-integrable and $\mathbb{E}\|X\| \le \mathbb{E}\|X_1 - X_2\|$. -/
theorem symmetrization_integral_l2_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_meas : ∀ i j, Measurable (fun ω ↦ X ω i j))
    (hX_norm_int : Integrable (fun ω ↦ ‖X ω‖) P)
    (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = 0) :
    Integrable (fun q : Ω × Ω ↦ ‖X q.1 - X q.2‖) (P.prod P) ∧
      ∫ ω, ‖X ω‖ ∂P ≤ ∫ q : Ω × Ω, ‖X q.1 - X q.2‖ ∂(P.prod P) := by
  have hX_m : Measurable X := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hX_meas i j
  have hX_int : Integrable X P := (integrable_norm_iff hX_m.aestronglyMeasurable).mp hX_norm_int
  have hX_int_zero : ∫ ω, X ω ∂P = 0 := by
    ext i j
    let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact (ev.integral_comp_comm hX_int).symm.trans (hX_mean i j)
  have hprod_int : Integrable (fun q : Ω × Ω ↦ ‖X q.1 - X q.2‖) (P.prod P) := by
    have h1 : Integrable (fun q : Ω × Ω ↦ ‖X q.1‖) (P.prod P) :=
      memLp_one_iff_integrable.mp <|
        (memLp_one_iff_integrable.mpr hX_norm_int).comp_measurePreserving
          (MeasureTheory.measurePreserving_fst (ν := P))
    have h2 : Integrable (fun q : Ω × Ω ↦ ‖X q.2‖) (P.prod P) :=
      memLp_one_iff_integrable.mp <|
        (memLp_one_iff_integrable.mpr hX_norm_int).comp_measurePreserving
          (MeasureTheory.measurePreserving_snd (μ := P))
    have hm : Measurable (fun q : Ω × Ω ↦ ‖X q.1 - X q.2‖) :=
      continuous_norm.measurable.comp ((hX_m.comp measurable_fst).sub (hX_m.comp measurable_snd))
    exact (h1.add h2).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
  refine ⟨hprod_int, ?_⟩
  have hpt (ω₁ : Ω) : ‖X ω₁‖ ≤ ∫ ω₂, ‖X ω₁ - X ω₂‖ ∂P := by
    have hrep : X ω₁ = ∫ ω₂, (X ω₁ - X ω₂) ∂P := by
      rw [integral_sub (integrable_const _) hX_int, integral_const, probReal_univ, one_smul,
        hX_int_zero, sub_zero]
    calc ‖X ω₁‖ = ‖∫ ω₂, (X ω₁ - X ω₂) ∂P‖ := by rw [← hrep]
      _ ≤ ∫ ω₂, ‖X ω₁ - X ω₂‖ ∂P := norm_integral_le_integral_norm _
  calc ∫ ω₁, ‖X ω₁‖ ∂P
      ≤ ∫ ω₁, (∫ ω₂, ‖X ω₁ - X ω₂‖ ∂P) ∂P :=
        integral_mono hX_norm_int hprod_int.integral_prod_left hpt
    _ = ∫ q : Ω × Ω, ‖X q.1 - X q.2‖ ∂(P.prod P) := (integral_prod _ hprod_int).symm

end Helpers

/-! ### 2. Closed-walk trace expansion and even-moment Gaussian comparison -/

section WalkExpansion

private abbrev UIdx (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

private noncomputable def stdGaussPi (n : ℕ) : Measure (UIdx n → ℝ) :=
  Measure.pi fun _ : UIdx n ↦ gaussianReal 0 1

private lemma isProbabilityMeasure_stdGaussPi (n : ℕ) : IsProbabilityMeasure (stdGaussPi n) := by
  unfold stdGaussPi; infer_instance

private lemma hasSubgaussianMGF_symmMatrixOfUpperTri_gaussian {N : ℕ} (i j : Fin N) :
    HasSubgaussianMGF (fun z : UIdx N → ℝ ↦ symmMatrixOfUpperTri z i j) 1 (stdGaussPi N) := by
  let _ : IsProbabilityMeasure (stdGaussPi N) := isProbabilityMeasure_stdGaussPi N
  have hlaw := (hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := N) (gaussianReal 0 1)).hasLaw i j
  have hG : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
      fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  exact HasSubgaussianMGF.of_map hlaw.aemeasurable (hlaw.map_eq ▸ hG)

private def nextStep (m : ℕ) (t : Fin m) : Fin m :=
  if h : t.val + 1 < m then ⟨t.val + 1, h⟩ else ⟨0, by omega⟩

private def edgeOf {n : ℕ} (u v : Fin n) : UIdx n :=
  if h : u ≤ v then ⟨(u, v), h⟩ else ⟨(v, u), le_of_not_ge h⟩

private lemma edgeOf_symm {n : ℕ} (u v : Fin n) : edgeOf u v = edgeOf v u := by
  unfold edgeOf
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [hlt.le, not_le.mpr hlt]
  · simp
  · simp [hgt.le, not_le.mpr hgt]

private lemma matrix_apply_edgeOf {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u v : Fin n) : A (edgeOf u v).val.1 (edgeOf u v).val.2 = A u v := by
  unfold edgeOf; split_ifs with h
  · rfl
  · exact hA.apply u v

private def walkEdgeMult {m n : ℕ} (w : Fin m → Fin n) (e : UIdx n) : ℕ :=
  (Finset.univ.filter (fun t : Fin m ↦ edgeOf (w t) (w (nextStep m t)) = e)).card

private lemma sum_walkEdgeMult {m n : ℕ} (w : Fin m → Fin n) :
    ∑ e : UIdx n, walkEdgeMult w e = m := by
  simpa [walkEdgeMult] using Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (UIdx n)))
    (g := fun t : Fin m ↦ edgeOf (w t) (w (nextStep m t)))

private lemma matrix_pow_apply_eq_sum_paths {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (m : ℕ) (i j : Fin n),
      (A ^ m) i j =
        ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin n)).filter
            (fun w ↦ w 0 = i ∧ w (Fin.last m) = j),
          ∏ t : Fin m, A (w t.castSucc) (w t.succ)
  | 0, i, j => by
    by_cases hij : i = j
    · subst hij
      have hcard : ((Finset.univ : Finset (Fin 1 → Fin n)).filter
          (fun w ↦ w 0 = i ∧ w (Fin.last 0) = i)) = {fun _ ↦ i} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.last_zero, and_self]
        exact ⟨fun hw ↦ funext fun k ↦ by rw [Fin.eq_zero k, hw], fun hw ↦ by rw [hw]⟩
      rw [hcard]; simp
    · have hempty : ((Finset.univ : Finset (Fin 1 → Fin n)).filter
          (fun w ↦ w 0 = i ∧ w (Fin.last 0) = j)) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.last_zero,
          Finset.notMem_empty, iff_false, not_and]
        intro h0 h1; exact hij (h0.symm.trans h1)
      rw [hempty]; simp [Matrix.one_apply_ne hij]
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_paths A m i, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (x : Σ _ : Fin n, (Fin (m + 1) → Fin n)) _ ↦ Fin.snoc (α := fun _ ↦ Fin n) x.2 j)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun w hw ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
      exact ⟨by simpa [Fin.snoc] using hx.1, by simp [Fin.snoc]⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx₁ hx₂
      have hinit : x₁.2 = x₂.2 := funext fun k ↦ by
        have hk := congrFun h k.castSucc; simpa [Fin.snoc_castSucc] using hk
      exact Sigma.ext (by rw [← hx₁.2, ← hx₂.2, hinit]) (heq_of_eq hinit)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨⟨w (Fin.last m).castSucc, Fin.init w⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨by simpa [Fin.init] using hw.1, by simp [Fin.init]⟩
      · ext k; refine Fin.lastCases (by simp [Fin.snoc_last, hw.2])
          (fun r ↦ by simp [Fin.snoc_castSucc, Fin.init]) k
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Fin.snoc_castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last,
          hx.2]

private lemma trace_pow_eq_sum_walks {n m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A ^ m).trace = ∑ w : Fin m → Fin n, ∏ t : Fin m, A (w t) (w (nextStep m t)) := by
  simp only [Matrix.trace, Matrix.diag_apply, matrix_pow_apply_eq_sum_paths A m]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (x : Σ _ : Fin n, (Fin (m + 1) → Fin n)) _ ↦ Fin.init x.2)
    (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun w _ ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx₁ hx₂
    have h0 : x₁.1 = x₂.1 := by
      have h0' := congrFun h ⟨0, by omega⟩; simpa [Fin.init, hx₁.1, hx₂.1] using h0'
    exact Sigma.ext h0 (heq_of_eq (funext fun k ↦
      Fin.lastCases (by rw [hx₁.2, hx₂.2, h0]) (fun r ↦ congrFun h r) k))
  · refine ⟨⟨w ⟨0, by omega⟩, Fin.snoc (α := fun _ ↦ Fin n) w (w ⟨0, by omega⟩)⟩, ?_,
      funext fun k ↦ by simp [Fin.init, Fin.snoc_castSucc]⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    have h0eq : (0 : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).castSucc := rfl
    exact ⟨by rw [h0eq, Fin.snoc_castSucc], by simp [Fin.snoc_last]⟩
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 1; unfold nextStep; split_ifs with hlt
    · change x.2 t.succ = x.2 (Fin.castSucc ⟨t.val + 1, hlt⟩); congr 1
    · rw [show t.succ = Fin.last m from Fin.ext (by simp; omega), hx.2, ← hx.1]; rfl

private lemma walk_prod_eq_prod_edgeMult {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (w : Fin m → Fin n) :
    ∏ t : Fin m, A (w t) (w (nextStep m t)) =
      ∏ e : UIdx n, (A e.val.1 e.val.2) ^ (walkEdgeMult w e) := by
  rw [← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (UIdx n)))
    (g := fun t : Fin m ↦ edgeOf (w t) (w (nextStep m t)))
    (f := fun t : Fin m ↦ A (w t) (w (nextStep m t))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  calc ∏ t ∈ Finset.univ.filter (fun t : Fin m ↦ edgeOf (w t) (w (nextStep m t)) = e),
          A (w t) (w (nextStep m t))
      = ∏ _t ∈ Finset.univ.filter (fun t : Fin m ↦ edgeOf (w t) (w (nextStep m t)) = e),
          A e.val.1 e.val.2 :=
        Finset.prod_congr rfl fun t ht ↦ by
          rw [← matrix_apply_edgeOf hA, (Finset.mem_filter.mp ht).2]
    _ = (A e.val.1 e.val.2) ^ (walkEdgeMult w e) := by rw [Finset.prod_const]; rfl

private lemma integrable_walk_prod_subG {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 1 ≤ m)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA_meas : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hA_subG : ∀ i j, ∃ c : ℝ≥0, HasSubgaussianMGF (fun ω ↦ A ω i j) c P)
    (w : Fin m → Fin n) :
    Integrable (fun ω ↦ ∏ t : Fin m, A ω (w t) (w (nextStep m t))) P := by
  have hmeas : Measurable (fun ω ↦ ∏ t : Fin m, A ω (w t) (w (nextStep m t))) :=
    Finset.measurable_prod Finset.univ fun t _ ↦ hA_meas (w t) (w (nextStep m t))
  have hdom : Integrable (fun ω ↦ ∑ t : Fin m, |A ω (w t) (w (nextStep m t))| ^ m) P :=
    integrable_finsetSum Finset.univ fun t _ ↦ by
      obtain ⟨c, hc⟩ := hA_subG (w t) (w (nextStep m t))
      exact ((hc.memLp m).integrable_norm_pow (by omega : m ≠ 0)).congr
        (ae_of_all P fun ω ↦ by simp [Real.norm_eq_abs])
  exact hdom.mono' hmeas.aestronglyMeasurable
    (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact prod_abs_le_sum_pow hm _)

/-- Every integer power of a real random matrix with measurable sub-Gaussian entries has
integrable trace. -/
theorem integrable_trace_pow_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA_meas : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hA_subG : ∀ i j, ∃ c : ℝ≥0, HasSubgaussianMGF (fun ω ↦ A ω i j) c P) (m : ℕ) :
    Integrable (fun ω ↦ ((A ω) ^ m).trace) P := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Matrix.trace]
  · simp_rw [trace_pow_eq_sum_walks (Nat.one_le_iff_ne_zero.mpr hm)]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      integrable_walk_prod_subG (Nat.one_le_iff_ne_zero.mpr hm) hA_meas hA_subG w

private lemma integral_prod_sub_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (k : ι → ℕ) :
    ∫ q : Ω × Ω, (∏ i : ι, (X i q.1 - X i q.2) ^ (k i)) ∂(P.prod P) =
      ∏ i : ι, ∫ q : Ω × Ω, (X i q.1 - X i q.2) ^ (k i) ∂(P.prod P) := by
  let μ : ι → Measure ℝ := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hmeas i).aemeasurable).mpr inferInstance
  let gVec : Ω → (ι → ℝ) := fun ω i ↦ X i ω
  have hgVec_m : Measurable gVec := Measurable.of_eval hmeas
  have hmap_g : P.map gVec = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)).mp hindep
  let Φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ × ℝ) := fun p i ↦ (p.1 i, p.2 i)
  have hΦ_m : Measurable Φ := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  let Ψ : Ω × Ω → (ι → ℝ × ℝ) := fun q i ↦ (X i q.1, X i q.2)
  have hΨ_m : Measurable Ψ := Measurable.of_eval fun i ↦
    ((hmeas i).comp measurable_fst).prodMk ((hmeas i).comp measurable_snd)
  have hmap_Ψ : (P.prod P).map Ψ = Measure.pi (fun i ↦ (μ i).prod (μ i)) := by
    rw [show Ψ = Φ ∘ Prod.map gVec gVec from rfl,
      ← Measure.map_map hΦ_m (hgVec_m.prodMap hgVec_m),
      ← Measure.map_prod_map P P hgVec_m hgVec_m, hmap_g, map_pi_prod_pi_transpose]
  have hf_m : Measurable (fun z : ι → ℝ × ℝ ↦ ∏ i : ι, ((z i).1 - (z i).2) ^ (k i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ((measurable_fst.comp (measurable_pi_apply i)).sub
        (measurable_snd.comp (measurable_pi_apply i))).pow_const (k i)
  calc ∫ q : Ω × Ω, (∏ i : ι, (X i q.1 - X i q.2) ^ (k i)) ∂(P.prod P)
      = ∫ z : ι → ℝ × ℝ, (∏ i : ι, ((z i).1 - (z i).2) ^ (k i)) ∂((P.prod P).map Ψ) := by
        rw [integral_map hΨ_m.aemeasurable hf_m.aestronglyMeasurable]
    _ = ∏ i : ι, ∫ a : ℝ × ℝ, (a.1 - a.2) ^ (k i) ∂((μ i).prod (μ i)) := by
        rw [hmap_Ψ]; exact integral_fintype_prod_eq_prod (fun i (a : ℝ × ℝ) ↦ (a.1 - a.2) ^ (k i))
    _ = ∏ i : ι, ∫ q : Ω × Ω, (X i q.1 - X i q.2) ^ (k i) ∂(P.prod P) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hsub_m : Measurable (fun a : ℝ × ℝ ↦ (a.1 - a.2) ^ (k i)) :=
            (measurable_fst.sub measurable_snd).pow_const (k i)
          rw [Measure.map_prod_map P P (hmeas i) (hmeas i),
            integral_map ((hmeas i).prodMap (hmeas i)).aemeasurable hsub_m.aestronglyMeasurable]
          rfl

private lemma integral_trace_pow_gaussian_eq_sum {N p : ℕ} (hp : 1 ≤ p)
    {b : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsSymm) :
    ∫ z : UIdx N → ℝ, ((Matrix.hadamard b (symmMatrixOfUpperTri z)) ^ (2 * p)).trace
        ∂(stdGaussPi N) =
      ∑ w : Fin (2 * p) → Fin N,
        (∏ e : UIdx N, (b e.val.1 e.val.2) ^ (walkEdgeMult w e)) *
          ∏ e : UIdx N, ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1) := by
  let _ : IsProbabilityMeasure (stdGaussPi N) := isProbabilityMeasure_stdGaussPi N
  let W : (UIdx N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun z ↦ Matrix.hadamard b (symmMatrixOfUpperTri z)
  have hW_symm (z : UIdx N → ℝ) : (W z).IsSymm := by
    ext i j; simp [W, Matrix.hadamard_apply, hb.apply i j,
      (isSymm_symmMatrixOfUpperTri z).apply i j]
  have hlaw_all := hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := N) (gaussianReal 0 1)
  have hW_meas (i j : Fin N) : Measurable (fun z : UIdx N → ℝ ↦ W z i j) :=
    measurable_const.mul (hlaw_all.measurable_entry i j)
  have hW_subG (i j : Fin N) : ∃ c : ℝ≥0, HasSubgaussianMGF (fun z ↦ W z i j) c (stdGaussPi N) :=
    ⟨_, (hasSubgaussianMGF_symmMatrixOfUpperTri_gaussian i j).const_mul (b i j)⟩
  simp_rw [trace_pow_eq_sum_walks (by omega : 1 ≤ 2 * p)]
  rw [integral_finsetSum Finset.univ fun w _ ↦
    integrable_walk_prod_subG (by omega) hW_meas hW_subG w]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hterm (z : UIdx N → ℝ) :
      ∏ t : Fin (2 * p), W z (w t) (w (nextStep (2 * p) t)) =
        (∏ e : UIdx N, (b e.val.1 e.val.2) ^ (walkEdgeMult w e)) *
          ∏ e : UIdx N, (z e) ^ (walkEdgeMult w e) := by
    rw [walk_prod_eq_prod_edgeMult (hW_symm z) w, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ by
      rw [← mul_pow, show W z e.val.1 e.val.2 = b e.val.1 e.val.2 * z e by
        simp [W, Matrix.hadamard_apply, symmMatrixOfUpperTri_apply_of_le z e.property]]
  simp_rw [hterm]
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun (e : UIdx N) (x : ℝ) ↦ x ^ (walkEdgeMult w e))

/-- **Closed-walk even-moment Gaussian comparison.** For a symmetric deterministic matrix $b$
and a symmetric random matrix $g$ whose upper-triangular entries are independent and
$\kappa^2$-sub-Gaussian, the expected $2p$-th trace moment of the symmetrized matrix
$b \odot (g - g')$ is bounded by $(4\sqrt{2}\,\kappa)^{2p}$ times the corresponding trace moment
for i.i.d. standard Gaussian entries. -/
theorem integral_trace_pow_symm_sub_le_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N p : ℕ} (hp : 1 ≤ p)
    {b : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsSymm)
    {g : Ω → Matrix (Fin N) (Fin N) ℝ} {κ : ℝ≥0}
    (hg_symm : ∀ ω, (g ω).IsSymm)
    (hg_meas : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (hg_indep : iIndepFun (fun (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) ω ↦
      g ω e.val.1 e.val.2) P)
    (hg_subG : ∀ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
      HasSubgaussianMGF (fun ω ↦ g ω e.val.1 e.val.2) (κ ^ 2) P) :
    ∫ q : Ω × Ω, ((Matrix.hadamard b (g q.1 - g q.2)) ^ (2 * p)).trace ∂(P.prod P) ≤
      (4 * Real.sqrt 2 * (κ : ℝ)) ^ (2 * p) *
        ∫ z : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ,
          ((Matrix.hadamard b (symmMatrixOfUpperTri z)) ^ (2 * p)).trace
          ∂(Measure.pi fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ gaussianReal 0 1) := by
  let Y : Ω × Ω → Matrix (Fin N) (Fin N) ℝ := fun q ↦ Matrix.hadamard b (g q.1 - g q.2)
  have hY_symm (q : Ω × Ω) : (Y q).IsSymm := by
    ext i j; simp [Y, Matrix.hadamard_apply, hb.apply i j,
      (hg_symm q.1).apply i j, (hg_symm q.2).apply i j]
  have hY_meas (i j : Fin N) : Measurable (fun q : Ω × Ω ↦ Y q i j) :=
    measurable_const.mul
      (((hg_meas i j).comp measurable_fst).sub ((hg_meas i j).comp measurable_snd))
  have hY_subG (i j : Fin N) :
      ∃ c : ℝ≥0, HasSubgaussianMGF (fun q : Ω × Ω ↦ Y q i j) c (P.prod P) := by
    have hg_ij : HasSubgaussianMGF (fun ω ↦ g ω i j) (κ ^ 2) P := by
      rcases le_total i j with hij | hji
      · exact hg_subG ⟨(i, j), hij⟩
      · simpa only [show (fun ω ↦ g ω i j) = fun ω ↦ g ω j i from
          funext fun ω ↦ (hg_symm ω).apply j i] using hg_subG ⟨(j, i), hji⟩
    exact ⟨_, (hasSubgaussianMGF_sub_prod hg_ij).const_mul (b i j)⟩
  simp_rw [trace_pow_eq_sum_walks (by omega : 1 ≤ 2 * p)]
  rw [integral_finsetSum Finset.univ fun w _ ↦
    integrable_walk_prod_subG (by omega) hY_meas hY_subG w]
  change _ ≤ (4 * Real.sqrt 2 * (κ : ℝ)) ^ (2 * p) *
    ∫ z : UIdx N → ℝ,
      (∑ w : Fin (2 * p) → Fin N,
        ∏ t : Fin (2 * p),
          (Matrix.hadamard b (symmMatrixOfUpperTri z)) (w t) (w (nextStep (2 * p) t)))
      ∂(stdGaussPi N)
  simp_rw [← trace_pow_eq_sum_walks (by omega : 1 ≤ 2 * p)]
  rw [integral_trace_pow_gaussian_eq_sum hp hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hterm (q : Ω × Ω) :
      ∏ t : Fin (2 * p), Y q (w t) (w (nextStep (2 * p) t)) =
        (∏ e : UIdx N, (b e.val.1 e.val.2) ^ (walkEdgeMult w e)) *
          ∏ e : UIdx N, (g q.1 e.val.1 e.val.2 - g q.2 e.val.1 e.val.2) ^ (walkEdgeMult w e) := by
    rw [walk_prod_eq_prod_edgeMult (hY_symm q) w, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ by rw [← mul_pow]; rfl
  simp_rw [hterm]
  rw [integral_const_mul,
    integral_prod_sub_of_iIndepFun (fun e ↦ hg_meas e.val.1 e.val.2) hg_indep (walkEdgeMult w)]
  by_cases heven : ∀ e : UIdx N, Even (walkEdgeMult w e)
  · have hprod_le :
        ∏ e : UIdx N, ∫ q : Ω × Ω, (g q.1 e.val.1 e.val.2 -
            g q.2 e.val.1 e.val.2) ^ (walkEdgeMult w e)
            ∂(P.prod P) ≤
          (4 * Real.sqrt 2 * (κ : ℝ)) ^ (2 * p) *
            ∏ e : UIdx N, ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1) := by
      calc _ ≤ ∏ e : UIdx N, ((4 * Real.sqrt 2 * (κ : ℝ)) ^ (walkEdgeMult w e) *
              ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1)) :=
            Finset.prod_le_prod₀
              (fun e _ ↦ (integral_sub_pow_comparison_gaussian (hg_subG e) _).1)
              (fun e _ ↦ (integral_sub_pow_comparison_gaussian (hg_subG e) _).2)
        _ = (4 * Real.sqrt 2 * (κ : ℝ)) ^ (2 * p) *
              ∏ e : UIdx N, ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_walkEdgeMult]
    have hmul := mul_le_mul_of_nonneg_left hprod_le
      (Finset.prod_nonneg (s := (Finset.univ : Finset (UIdx N)))
        fun e _ ↦ Even.pow_nonneg (heven e) (b e.val.1 e.val.2))
    linarith
  · push Not at heven
    obtain ⟨e₀, he₀⟩ := heven
    obtain ⟨k, hk⟩ := he₀
    have hgauss0 : ∫ x : ℝ, x ^ (walkEdgeMult w e₀) ∂(gaussianReal 0 1) = 0 := by
      rw [hk]; exact integral_pow_gaussianReal_zero_one_odd k
    have hsub0 : ∫ q : Ω × Ω, (g q.1 e₀.val.1 e₀.val.2 -
        g q.2 e₀.val.1 e₀.val.2) ^ (walkEdgeMult w e₀)
        ∂(P.prod P) = 0 := by
      have hc := integral_sub_pow_comparison_gaussian (hg_subG e₀) (walkEdgeMult w e₀)
      rw [hgauss0, mul_zero] at hc; linarith
    rw [Finset.prod_eq_zero
        (f := fun e : UIdx N ↦
          ∫ q : Ω × Ω, (g q.1 e.val.1 e.val.2 -
              g q.2 e.val.1 e.val.2) ^ (walkEdgeMult w e) ∂(P.prod P))
        (Finset.mem_univ e₀) hsub0,
      Finset.prod_eq_zero (f := fun e ↦ ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1))
        (Finset.mem_univ e₀) hgauss0]
    simp

end WalkExpansion

/-! ### 3. Canonical walk shapes, spanning-tree peeling, and standard Wigner comparison -/

section CanonicalShapes

private def isEvenWalk {m n : ℕ} (w : Fin m → Fin n) : Prop :=
  ∀ e : UIdx n, Even (walkEdgeMult w e)

private def firstTimeTotal {m n : ℕ} (w : Fin m → Fin n) (x : Fin n) : ℕ :=
  if h : ∃ t : Fin m, w t = x then
    ((Finset.univ.filter (fun t : Fin m ↦ w t = x)).min'
      (by obtain ⟨t, ht⟩ := h; exact ⟨t, by simp [ht]⟩)).val
  else m

private lemma firstTimeTotal_lt {m n : ℕ} {w : Fin m → Fin n} {x : Fin n}
    (hx : ∃ t : Fin m, w t = x) : firstTimeTotal w x < m := by
  unfold firstTimeTotal; simp only [hx, ↓reduceDIte]; exact Fin.isLt _

private lemma apply_firstTimeTotal {m n : ℕ} {w : Fin m → Fin n} {x : Fin n}
    (hx : ∃ t : Fin m, w t = x) :
    w ⟨firstTimeTotal w x, firstTimeTotal_lt hx⟩ = x := by
  unfold firstTimeTotal; simp only [hx, ↓reduceDIte, Fin.eta]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun t : Fin m ↦ w t = x) _)).2

private lemma firstTimeTotal_le {m n : ℕ} {w : Fin m → Fin n} {t : Fin m} :
    firstTimeTotal w (w t) ≤ t.val := by
  have hx : ∃ s : Fin m, w s = w t := ⟨t, rfl⟩
  unfold firstTimeTotal; simp only [hx, ↓reduceDIte]; exact Finset.min'_le _ t (by simp)

private def IsCanonShape {m v : ℕ} (s : Fin m → Fin v) : Prop :=
  Function.Surjective s ∧ StrictMono (firstTimeTotal s)

private def mapEdge {v n : ℕ} (ι : Fin v ↪ Fin n) (e : UIdx v) : UIdx n :=
  edgeOf (ι e.val.1) (ι e.val.2)

private lemma mapEdge_injective {v n : ℕ} (ι : Fin v ↪ Fin n) :
    Function.Injective (mapEdge ι) := by
  intro e₁ e₂ h
  have hv := congrArg Subtype.val h
  unfold mapEdge edgeOf at hv
  split_ifs at hv <;> simp only [Prod.mk.injEq] at hv
  · exact Subtype.ext (Prod.ext (ι.injective hv.1) (ι.injective hv.2))
  · have h1 := ι.injective hv.1; have h2 := ι.injective hv.2
    have := e₁.property; have := e₂.property; exact Subtype.ext (Prod.ext (by omega) (by omega))
  · have h1 := ι.injective hv.1; have h2 := ι.injective hv.2
    have := e₁.property; have := e₂.property; exact Subtype.ext (Prod.ext (by omega) (by omega))
  · exact Subtype.ext (Prod.ext (ι.injective hv.2) (ι.injective hv.1))

private lemma mapEdge_edgeOf {v n : ℕ} (ι : Fin v ↪ Fin n) (a b : Fin v) :
    mapEdge ι (edgeOf a b) = edgeOf (ι a) (ι b) := by
  unfold mapEdge
  by_cases h : a ≤ b
  · rw [show edgeOf a b = ⟨(a, b), h⟩ by simp [edgeOf, h]]
  · rw [show edgeOf a b = ⟨(b, a), le_of_not_ge h⟩ by simp [edgeOf, h]]
    exact edgeOf_symm (ι b) (ι a)

private lemma walkEdgeMult_comp_emb_mapEdge {m v n : ℕ} (ι : Fin v ↪ Fin n)
    (s : Fin m → Fin v) (e : UIdx v) :
    walkEdgeMult (ι ∘ s) (mapEdge ι e) = walkEdgeMult s e := by
  unfold walkEdgeMult; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    ← mapEdge_edgeOf ι]
  exact (mapEdge_injective ι).eq_iff

private lemma walkEdgeMult_comp_emb_eq_zero_of_not_mem {m v n : ℕ} (ι : Fin v ↪ Fin n)
    (s : Fin m → Fin v) {e : UIdx n} (he : e ∉ Finset.univ.image (mapEdge ι)) :
    walkEdgeMult (ι ∘ s) e = 0 := by
  rw [walkEdgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ hEq
  exact he (Finset.mem_image.mpr ⟨edgeOf (s t) (s (nextStep m t)), Finset.mem_univ _,
    by simpa [Function.comp_apply, mapEdge_edgeOf] using hEq⟩)

private lemma isEvenWalk_comp_emb_iff {m v n : ℕ} (ι : Fin v ↪ Fin n) (s : Fin m → Fin v) :
    isEvenWalk (ι ∘ s) ↔ isEvenWalk s :=
  ⟨fun h e ↦ by rw [← walkEdgeMult_comp_emb_mapEdge ι s e]; exact h (mapEdge ι e),
   fun h e ↦ by
     by_cases he : e ∈ Finset.univ.image (mapEdge ι)
     · obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
       rw [walkEdgeMult_comp_emb_mapEdge]; exact h e'
     · rw [walkEdgeMult_comp_emb_eq_zero_of_not_mem ι s he]; exact Even.zero⟩

private lemma prod_b_pow_comp_emb {m v n : ℕ} {b : Matrix (Fin n) (Fin n) ℝ} (hb : b.IsSymm)
    (ι : Fin v ↪ Fin n) (s : Fin m → Fin v) :
    ∏ e : UIdx n, (b e.val.1 e.val.2) ^ (walkEdgeMult (ι ∘ s) e) =
      ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) := by
  rw [(Finset.prod_subset (Finset.subset_univ (Finset.univ.image (mapEdge ι))) fun e _ he ↦ by
    rw [walkEdgeMult_comp_emb_eq_zero_of_not_mem ι s he, pow_zero]).symm,
    Finset.prod_image (fun _ _ _ _ h ↦ mapEdge_injective ι h)]
  exact Finset.prod_congr rfl fun e _ ↦ by
    rw [walkEdgeMult_comp_emb_mapEdge, mapEdge, matrix_apply_edgeOf hb]

private lemma prod_gauss_pow_comp_emb {m v n : ℕ} (ι : Fin v ↪ Fin n) (s : Fin m → Fin v) :
    ∏ e : UIdx n, ∫ x : ℝ, x ^ (walkEdgeMult (ι ∘ s) e) ∂(gaussianReal 0 1) =
      ∏ e : UIdx v, ∫ x : ℝ, x ^ (walkEdgeMult s e) ∂(gaussianReal 0 1) := by
  rw [(Finset.prod_subset (Finset.subset_univ (Finset.univ.image (mapEdge ι))) fun e _ he ↦ by
    rw [walkEdgeMult_comp_emb_eq_zero_of_not_mem ι s he]; simp).symm,
    Finset.prod_image (fun _ _ _ _ h ↦ mapEdge_injective ι h)]
  exact Finset.prod_congr rfl fun e _ ↦ by rw [walkEdgeMult_comp_emb_mapEdge]

private lemma firstTimeTotal_comp_emb {m v n : ℕ} (ι : Fin v ↪ Fin n) (s : Fin m → Fin v)
    (k : Fin v) : firstTimeTotal (ι ∘ s) (ι k) = firstTimeTotal s k := by
  unfold firstTimeTotal
  have hiff : (∃ t : Fin m, (ι ∘ s) t = ι k) ↔ (∃ t : Fin m, s t = k) := by
    simp [Function.comp_apply, ι.injective.eq_iff]
  by_cases h : ∃ t : Fin m, s t = k
  · simp only [hiff.mpr h, h, ↓reduceDIte]
    congr 2; ext t; simp [Function.comp_apply, ι.injective.eq_iff]
  · simp only [show ¬∃ t : Fin m, (ι ∘ s) t = ι k from fun h' ↦ h (hiff.mp h'), h, ↓reduceDIte]

private lemma strictMono_fin_unique {v : ℕ} {f g : Fin v → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  have hle (a b : Fin v → ℕ) (ha : StrictMono a) (hb : StrictMono b)
      (hsub : ∀ k, b k ∈ Finset.image a Finset.univ) : ∀ k : Fin v, a k ≤ b k := by
    have haux : ∀ n (hn : n < v), a ⟨n, hn⟩ ≤ b ⟨n, hn⟩ := fun n ↦
      Nat.strongRecOn n fun n ih hn ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub ⟨n, hn⟩)
        by_contra hlt; push Not at hlt
        have hjk : j < ⟨n, hn⟩ := ha.lt_iff_lt.mp (hj.symm ▸ hlt)
        have h1 : a j ≤ b j := ih j.val hjk j.isLt
        have h2 : b j < b ⟨n, hn⟩ := hb hjk
        omega
    exact fun k ↦ haux k.val k.isLt
  ext k
  exact le_antisymm
    (hle f g hf hg (fun j ↦ by
      rw [hrange]; exact Finset.mem_image_of_mem g (Finset.mem_univ j)) k)
    (hle g f hg hf (fun j ↦ by
      rw [← hrange]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)) k)

private lemma exists_unique_canon_factorization {m n : ℕ} (w : Fin m → Fin n) :
    ∃ (v : ℕ) (s : Fin m → Fin v) (ι : Fin v ↪ Fin n),
      v = (Finset.image w Finset.univ).card ∧ IsCanonShape s ∧ ι ∘ s = w := by
  classical
  set S := Finset.image w Finset.univ
  set T := S.image (firstTimeTotal w)
  have hft_inj : Set.InjOn (firstTimeTotal w) (S : Set (Fin n)) := by
    intro x hx y hy hxy
    have hwx : w ⟨firstTimeTotal w x, firstTimeTotal_lt (by simpa [S] using hx)⟩ = x :=
      apply_firstTimeTotal (by simpa [S] using hx)
    have hwy : w ⟨firstTimeTotal w y, firstTimeTotal_lt (by simpa [S] using hy)⟩ = y :=
      apply_firstTimeTotal (by simpa [S] using hy)
    rw [← hwx, ← hwy]
    congr 1; exact Fin.ext hxy
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hft_inj
  let τ : Fin S.card ↪o ℕ := T.orderEmbOfFin hT_card
  have hτ_lt (k : Fin S.card) : τ k < m := by
    obtain ⟨x, hxS, hxEq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT_card k)
    rw [← hxEq]; exact firstTimeTotal_lt (by simpa [S] using hxS)
  have hτ_ft (k : Fin S.card) : firstTimeTotal w (w ⟨τ k, hτ_lt k⟩) = τ k := by
    obtain ⟨x, hxS, hxEq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT_card k)
    have hwx : w ⟨τ k, hτ_lt k⟩ = x := by
      convert apply_firstTimeTotal (by simpa [S] using hxS) using 2; exact Fin.ext hxEq.symm
    rw [hwx, hxEq]
  let ι : Fin S.card ↪ Fin n :=
    ⟨fun k ↦ w ⟨τ k, hτ_lt k⟩, fun k₁ k₂ h ↦ by
      dsimp only at h
      exact τ.injective (by rw [← hτ_ft k₁, ← hτ_ft k₂, h])⟩
  have hι_apply (k : Fin S.card) : ι k = w ⟨τ k, hτ_lt k⟩ := rfl
  have hrange (t : Fin m) : ∃ k : Fin S.card, ι k = w t := by
    have hmem : firstTimeTotal w (w t) ∈ Set.range τ := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem w (Finset.mem_univ t))
    obtain ⟨k, hk⟩ := hmem
    refine ⟨k, ?_⟩
    rw [hι_apply k, ← apply_firstTimeTotal (w := w) (x := w t) ⟨t, rfl⟩]
    exact congrArg w (Fin.ext hk)
  let s : Fin m → Fin S.card := fun t ↦ (hrange t).choose
  have hcomp : ι ∘ s = w := funext fun t ↦ (hrange t).choose_spec
  have hsurj : Function.Surjective s := fun k ↦
    ⟨⟨τ k, hτ_lt k⟩,
      ι.injective ((congrFun hcomp ⟨τ k, hτ_lt k⟩).trans (hι_apply k).symm)⟩
  have hstrict : StrictMono (firstTimeTotal s) := fun k₁ k₂ hlt ↦ by
    rw [← firstTimeTotal_comp_emb ι s k₁, ← firstTimeTotal_comp_emb ι s k₂, hcomp,
      hι_apply k₁, hι_apply k₂, hτ_ft k₁, hτ_ft k₂]
    exact τ.strictMono hlt
  exact ⟨S.card, s, ι, rfl, ⟨hsurj, hstrict⟩, hcomp⟩

private lemma canon_factorization_unique {m n v : ℕ}
    {s₁ s₂ : Fin m → Fin v} {ι₁ ι₂ : Fin v ↪ Fin n}
    (hs₁ : IsCanonShape s₁) (hs₂ : IsCanonShape s₂)
    (heq : ι₁ ∘ s₁ = ι₂ ∘ s₂) : s₁ = s₂ ∧ ι₁ = ι₂ := by
  have himg (s : Fin m → Fin v) (ι : Fin v ↪ Fin n) (hsurj : Function.Surjective s) :
      Finset.image (firstTimeTotal s) Finset.univ =
        Finset.image (firstTimeTotal (ι ∘ s)) (Finset.image (ι ∘ s) Finset.univ) := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ by
        obtain ⟨t, rfl⟩ := hsurj k
        exact ⟨_, ⟨t, rfl⟩, hk ▸ firstTimeTotal_comp_emb ι s (s t)⟩,
      fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨s t, h ▸ (firstTimeTotal_comp_emb ι s (s t)).symm⟩⟩
  have hft_eq : firstTimeTotal s₁ = firstTimeTotal s₂ :=
    strictMono_fin_unique hs₁.2 hs₂.2 (by rw [himg s₁ ι₁ hs₁.1, himg s₂ ι₂ hs₂.1, heq])
  have hι : ι₁ = ι₂ := Function.Embedding.ext fun k ↦ by
    have ht : (⟨firstTimeTotal s₁ k, firstTimeTotal_lt (hs₁.1 k)⟩ : Fin m) =
        ⟨firstTimeTotal s₂ k, firstTimeTotal_lt (hs₂.1 k)⟩ := Fin.ext (congrFun hft_eq k)
    calc ι₁ k = (ι₁ ∘ s₁) ⟨firstTimeTotal s₁ k, firstTimeTotal_lt (hs₁.1 k)⟩ := by
            simp [Function.comp_apply, apply_firstTimeTotal (hs₁.1 k)]
      _ = (ι₂ ∘ s₂) ⟨firstTimeTotal s₂ k, firstTimeTotal_lt (hs₂.1 k)⟩ := by rw [heq, ht]
      _ = ι₂ k := by simp [Function.comp_apply, apply_firstTimeTotal (hs₂.1 k)]
  subst hι
  exact ⟨funext fun t ↦ ι₁.injective (congrFun heq t), rfl⟩

private lemma firstTimeTotal_zero_of_canon {m v : ℕ} (hm : 1 ≤ m) {s : Fin m → Fin v}
    (hs : IsCanonShape s) (hv : 1 ≤ v) : firstTimeTotal s ⟨0, hv⟩ = 0 := by
  have hle0 : firstTimeTotal s (s ⟨0, by omega⟩) ≤ 0 := firstTimeTotal_le (w := s)
  rcases eq_or_lt_of_le (Nat.zero_le (s ⟨0, by omega⟩).val) with h0 | hpos
  · rw [show (⟨0, hv⟩ : Fin v) = s ⟨0, by omega⟩ from Fin.ext h0]; omega
  · have hlt : (⟨0, hv⟩ : Fin v) < s ⟨0, by omega⟩ := hpos
    have := hs.2 hlt; omega

private def canonParent {m v : ℕ} {s : Fin m → Fin v} (hs : IsCanonShape s)
    (k : Fin v) (_hk : 0 < k.val) : Fin v :=
  s ⟨firstTimeTotal s k - 1, by have := firstTimeTotal_lt (hs.1 k); omega⟩

private lemma canonParent_lt {m v : ℕ} {s : Fin m → Fin v} (hs : IsCanonShape s)
    (k : Fin v) (hk : 0 < k.val) : (canonParent hs k hk).val < k.val := by
  have hlt0 : (⟨0, by omega⟩ : Fin v) < k := hk
  have hpos : 0 < firstTimeTotal s k := by have := hs.2 hlt0; omega
  have hle := firstTimeTotal_le (w := s)
    (t := ⟨firstTimeTotal s k - 1, by have := firstTimeTotal_lt (hs.1 k); omega⟩)
  dsimp only at hle
  exact hs.2.lt_iff_lt.mp (by dsimp only [canonParent]; omega)

private def canonTreeEdge {m v : ℕ} {s : Fin m → Fin v} (hs : IsCanonShape s) (k : Fin v) :
    UIdx v :=
  if hk : 0 < k.val then ⟨(canonParent hs k hk, k), (canonParent_lt hs k hk).le⟩
  else ⟨(k, k), le_rfl⟩

private lemma canonTreeEdge_injOn {m v : ℕ} {s : Fin m → Fin v} (hs : IsCanonShape s) :
    Set.InjOn (canonTreeEdge hs)
      ((Finset.univ.filter (fun k : Fin v ↦ 0 < k.val) : Finset (Fin v)) : Set (Fin v)) := by
  intro k₁ hk₁ k₂ hk₂ h
  have hp₁ : 0 < k₁.val := (Finset.mem_filter.mp hk₁).2
  have hp₂ : 0 < k₂.val := (Finset.mem_filter.mp hk₂).2
  simp only [canonTreeEdge, hp₁, hp₂, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
  exact h.2

private lemma two_le_walkEdgeMult_canonTreeEdge {m v : ℕ} {s : Fin m → Fin v}
    (hs : IsCanonShape s) (heven : isEvenWalk s) {k : Fin v} (hkp : 0 < k.val) :
    2 ≤ walkEdgeMult s (canonTreeEdge hs k) := by
  have hlt0 : (⟨0, by omega⟩ : Fin v) < k := hkp
  have hpos : 0 < firstTimeTotal s k := by have := hs.2 hlt0; omega
  have hlt := firstTimeTotal_lt (hs.1 k)
  let t₀ : Fin m := ⟨firstTimeTotal s k - 1, by omega⟩
  have hnext : nextStep m t₀ = ⟨firstTimeTotal s k, hlt⟩ := by
    unfold nextStep; simp only [show t₀.val + 1 < m by dsimp [t₀]; omega, ↓reduceDIte]
    exact Fin.ext (by dsimp [t₀]; omega)
  have hge1 : 1 ≤ walkEdgeMult s (canonTreeEdge hs k) := Finset.one_le_card.mpr ⟨t₀, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonTreeEdge, hkp, ↓reduceDIte,
      hnext, apply_firstTimeTotal (hs.1 k)]
    have hle : canonParent hs k hkp ≤ k := (canonParent_lt hs k hkp).le
    change edgeOf (canonParent hs k hkp) k = ⟨(canonParent hs k hkp, k), hle⟩
    simp [edgeOf, hle]⟩
  obtain ⟨r, hr⟩ := heven (canonTreeEdge hs k); omega

private lemma card_filter_pos_fin {v : ℕ} (hv : 1 ≤ v) :
    (Finset.univ.filter (fun k : Fin v ↦ 0 < k.val)).card = v - 1 := by
  have hcompl : Finset.univ.filter (fun k : Fin v ↦ 0 < k.val) =
      Finset.univ.erase (⟨0, hv⟩ : Fin v) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    exact ⟨fun h h0 ↦ by subst h0; simp at h, fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0)⟩
  rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma canon_even_shape_bounds {p v : ℕ} (hp : 1 ≤ p)
    {s : Fin (2 * p) → Fin v} (hs : IsCanonShape s) (heven : isEvenWalk s) :
    1 ≤ v ∧ v ≤ p + 1 := by
  have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 (s ⟨0, by omega⟩)
  refine ⟨hv1, ?_⟩
  let Kpos : Finset (Fin v) := Finset.univ.filter (fun k : Fin v ↦ 0 < k.val)
  have hsum_le : 2 * Kpos.card ≤ 2 * p :=
    calc 2 * Kpos.card = ∑ _k ∈ Kpos, 2 := by simp [mul_comm]
      _ ≤ ∑ k ∈ Kpos, walkEdgeMult s (canonTreeEdge hs k) :=
          Finset.sum_le_sum fun k hk ↦
            two_le_walkEdgeMult_canonTreeEdge hs heven (Finset.mem_filter.mp hk).2
      _ = ∑ e ∈ Kpos.image (canonTreeEdge hs), walkEdgeMult s e :=
          (Finset.sum_image (canonTreeEdge_injOn hs)).symm
      _ ≤ ∑ e : UIdx v, walkEdgeMult s e :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * p := sum_walkEdgeMult s
  have hKcard : Kpos.card = v - 1 := card_filter_pos_fin hv1
  omega

private noncomputable def canonEvenShapes (p v : ℕ) : Finset (Fin (2 * p) → Fin v) := by
  classical
  exact Finset.univ.filter (fun s : Fin (2 * p) → Fin v ↦ IsCanonShape s ∧ isEvenWalk s)

private lemma mem_canonEvenShapes {p v : ℕ} {s : Fin (2 * p) → Fin v} :
    s ∈ canonEvenShapes p v ↔ IsCanonShape s ∧ isEvenWalk s := by
  classical
  simp [canonEvenShapes]

private lemma integral_trace_pow_gaussian_eq_sum_shapes {N p : ℕ} (hp : 1 ≤ p)
    {b : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsSymm) :
    ∫ z : UIdx N → ℝ, ((Matrix.hadamard b (symmMatrixOfUpperTri z)) ^ (2 * p)).trace
        ∂(stdGaussPi N) =
      ∑ v ∈ Finset.Icc 1 (p + 1),
        ∑ s ∈ canonEvenShapes p v,
          (∏ e : UIdx v, ∫ x : ℝ, x ^ (walkEdgeMult s e) ∂(gaussianReal 0 1)) *
            ∑ ι : Fin v ↪ Fin N,
              ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) := by
  classical
  rw [integral_trace_pow_gaussian_eq_sum hp hb]
  have hfilter :
      ∑ w : Fin (2 * p) → Fin N,
          (∏ e : UIdx N, (b e.val.1 e.val.2) ^ (walkEdgeMult w e)) *
            ∏ e : UIdx N, ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1) =
        ∑ w ∈ (Finset.univ : Finset (Fin (2 * p) → Fin N)).filter isEvenWalk,
          (∏ e : UIdx N, (b e.val.1 e.val.2) ^ (walkEdgeMult w e)) *
            ∏ e : UIdx N, ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEvenWalk] at hw
    push Not at hw
    obtain ⟨e₀, he₀⟩ := hw
    obtain ⟨k, hk⟩ := he₀
    rw [Finset.prod_eq_zero
      (f := fun e ↦ ∫ x : ℝ, x ^ (walkEdgeMult w e) ∂(gaussianReal 0 1)) (Finset.mem_univ e₀)
      (by rw [hk]; exact integral_pow_gaussianReal_zero_one_odd k), mul_zero]
  rw [hfilter]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun (x : Σ (a : Σ v : ℕ, Fin (2 * p) → Fin v), Fin a.1 ↪ Fin N) _ ↦ x.2 ∘ x.1.2)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun w hw ↦ ?_) (fun x _ ↦ ?_)
  · simp only [Finset.mem_sigma, mem_canonEvenShapes, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at hx ⊢
    exact (isEvenWalk_comp_emb_iff x.2 x.1.2).mpr hx.2.2
  · simp only [Finset.mem_sigma, mem_canonEvenShapes, Finset.mem_univ, and_true] at hx₁ hx₂
    have hv : x₁.1.1 = x₂.1.1 := by
      have himg (v : ℕ) (s : Fin (2 * p) → Fin v) (ι : Fin v ↪ Fin N)
          (hs : Function.Surjective s) : (Finset.image (ι ∘ s) Finset.univ).card = v := by
        have : Finset.image (ι ∘ s) Finset.univ = Finset.image ι Finset.univ := by
          ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨t, ht⟩ ↦ ⟨s t, ht⟩, fun ⟨k, hk⟩ ↦ by obtain ⟨t, rfl⟩ := hs k; exact ⟨t, hk⟩⟩
        rw [this, Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
      rw [← himg _ _ _ hx₁.2.1.1, ← himg _ _ _ hx₂.2.1.1, h]
    rcases x₁ with ⟨⟨v₁, s₁⟩, ι₁⟩; rcases x₂ with ⟨⟨v₂, s₂⟩, ι₂⟩
    dsimp only at hv h hx₁ hx₂; subst hv
    obtain ⟨rfl, rfl⟩ := canon_factorization_unique hx₁.2.1 hx₂.2.1 h; rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨v, s, ι, _, hs, hcomp⟩ := exists_unique_canon_factorization w
    have hs_even : isEvenWalk s := (isEvenWalk_comp_emb_iff ι s).mp (hcomp.symm ▸ hw)
    have hbounds := canon_even_shape_bounds hp hs hs_even
    refine ⟨⟨⟨v, s⟩, ι⟩, ?_, hcomp⟩
    simp only [Finset.mem_sigma, mem_canonEvenShapes, Finset.mem_univ, Finset.mem_Icc, and_true]
    exact ⟨hbounds, hs, hs_even⟩
  · rw [prod_b_pow_comp_emb hb, prod_gauss_pow_comp_emb, mul_comm]

private lemma tree_product_sum_le {N : ℕ} {b : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hrow : ∀ i : Fin N, ∑ j : Fin N, b i j ^ 2 ≤ σ ^ 2) :
    ∀ (d : ℕ) (parent : (k : Fin (d + 1)) → 0 < k.val → Fin (d + 1)),
      (∀ k hk, (parent k hk).val < k.val) →
      ∑ f : Fin (d + 1) → Fin N,
          ∏ k : Fin (d + 1), (if hk : 0 < k.val then b (f (parent k hk)) (f k) ^ 2 else 1) ≤
        (N : ℝ) * σ ^ (2 * d)
  | 0, _, _ => by simp
  | d + 1, parent, hlt => by
    let parent' : (k : Fin (d + 1)) → 0 < k.val → Fin (d + 1) :=
      fun k hk ↦ ⟨(parent k.castSucc hk).val, by have := hlt k.castSucc hk; omega⟩
    have hlast_pos : 0 < (Fin.last (d + 1)).val := by simp
    let r : Fin (d + 1) := ⟨(parent (Fin.last (d + 1)) hlast_pos).val,
      by have := hlt (Fin.last (d + 1)) hlast_pos; simp at this; omega⟩
    let eqv : (Fin (d + 2) → Fin N) ≃ (Fin (d + 1) → Fin N) × Fin N :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last (d + 1)))
        invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin N) p.1 p.2
        left_inv := fun f ↦ funext fun k ↦
          Fin.lastCases (by simp [Fin.snoc_last])
            (fun j ↦ by simp [Fin.snoc_castSucc, Fin.init]) k
        right_inv := fun ⟨g, x⟩ ↦ Prod.ext
          (funext fun k ↦ by simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last]) }
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hsplit (g : Fin (d + 1) → Fin N) (x : Fin N) :
        ∏ k : Fin (d + 2),
            (if hk : 0 < k.val then
              b (Fin.snoc (α := fun _ ↦ Fin N) g x (parent k hk))
                (Fin.snoc (α := fun _ ↦ Fin N) g x k) ^ 2 else 1) =
          (∏ k : Fin (d + 1),
            (if hk : 0 < k.val then b (g (parent' k hk)) (g k) ^ 2 else 1)) *
            b (g r) x ^ 2 := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        split_ifs with hk
        · rw [show parent k.castSucc hk = (parent' k hk).castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
        · rfl
      · simp only [hlast_pos, ↓reduceDIte,
          show parent (Fin.last (d + 1)) hlast_pos = r.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [eqv, Equiv.coe_fn_symm_mk, hsplit, ← Finset.mul_sum]
    calc _ ≤ (∑ g : Fin (d + 1) → Fin N,
              ∏ k : Fin (d + 1),
                (if hk : 0 < k.val then b (g (parent' k hk)) (g k) ^ 2 else 1)) * σ ^ 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hrow (g r))
              (Finset.prod_nonneg fun k _ ↦ by split_ifs <;> positivity)
      _ ≤ ((N : ℝ) * σ ^ (2 * d)) * σ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (tree_product_sum_le hσ hrow d parent' fun k hk ↦ hlt k.castSucc hk) (sq_nonneg σ)
      _ = (N : ℝ) * σ ^ (2 * (d + 1)) := by
          rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]; ring

private lemma sum_emb_b_pow_le_card_emb_mul {N p v M : ℕ}
    (hv1 : 1 ≤ v) (hvp : v ≤ p + 1)
    {b : Matrix (Fin N) (Fin N) ℝ} {σ σmax : ℝ}
    (hσmax_pos : 0 < σmax) (hσ_nn : 0 ≤ σ)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, b i j ^ 2 ≤ σ ^ 2)
    (hmax : ∀ i j : Fin N, |b i j| ≤ σmax)
    (hM_ge : (σ / σmax) ^ 2 + (p : ℝ) ≤ (M : ℝ)) (hM_pos : 1 ≤ M)
    {s : Fin (2 * p) → Fin v} (hs : IsCanonShape s) (heven : isEvenWalk s) :
    ∑ ι : Fin v ↪ Fin N, ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) ≤
      ((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) * (Fintype.card (Fin v ↪ Fin M) : ℝ) := by
  classical
  let Kpos : Finset (Fin v) := Finset.univ.filter (fun k : Fin v ↦ 0 < k.val)
  let T : Finset (UIdx v) := Kpos.image (canonTreeEdge hs)
  have hT_card : T.card = v - 1 := by
    rw [Finset.card_image_of_injOn (canonTreeEdge_injOn hs), card_filter_pos_fin hv1]
  have hT_mult (e : UIdx v) (he : e ∈ T) : 2 ≤ walkEdgeMult s e := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact two_le_walkEdgeMult_canonTreeEdge hs heven (Finset.mem_filter.mp hk).2
  have hexp_sum :
      (∑ e ∈ T, (walkEdgeMult s e - 2)) + ∑ e ∈ Tᶜ, walkEdgeMult s e = 2 * p - 2 * (v - 1) := by
    have hsum_all : (∑ e ∈ T, walkEdgeMult s e) + ∑ e ∈ Tᶜ, walkEdgeMult s e = 2 * p := by
      rw [Finset.sum_add_sum_compl, sum_walkEdgeMult]
    have hsum_sub : (∑ e ∈ T, (walkEdgeMult s e - 2)) + 2 * T.card = ∑ e ∈ T, walkEdgeMult s e := by
      calc (∑ e ∈ T, (walkEdgeMult s e - 2)) + 2 * T.card
          = ∑ e ∈ T, ((walkEdgeMult s e - 2) + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm T.card 2]
        _ = ∑ e ∈ T, walkEdgeMult s e :=
            Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel (hT_mult e he)
    rw [hT_card] at hsum_sub; omega
  have hpt_emb (ι : Fin v ↪ Fin N) :
      ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) ≤
        σmax ^ (2 * p - 2 * (v - 1)) *
          ∏ k : Fin v, (if hk : 0 < k.val then b (ι (canonParent hs k hk)) (ι k) ^ 2 else 1) := by
    have hT_le :
        ∏ e ∈ T, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) ≤
          (∏ e ∈ T, b (ι e.val.1) (ι e.val.2) ^ 2) * ∏ e ∈ T, σmax ^ (walkEdgeMult s e - 2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun e _ ↦ Even.pow_nonneg (heven e) _) fun e he ↦ ?_
      have hge2 := hT_mult e he
      rw [← (heven e).pow_abs]
      conv_lhs => rw [show walkEdgeMult s e = 2 + (walkEdgeMult s e - 2) by omega]
      rw [pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hmax _ _) _) (sq_nonneg _)
    have hc_le :
        ∏ e ∈ Tᶜ, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) ≤
          ∏ e ∈ Tᶜ, σmax ^ (walkEdgeMult s e) :=
      Finset.prod_le_prod₀ (fun e _ ↦ Even.pow_nonneg (heven e) _) fun e _ ↦ by
        rw [← (heven e).pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax _ _) _
    have hnot :
        ∏ k ∈ Finset.univ.filter (fun k : Fin v ↦ ¬0 < k.val),
          (if hk : 0 < k.val then b (ι (canonParent hs k hk)) (ι k) ^ 2 else 1) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    have htree_eq :
        ∏ e ∈ T, b (ι e.val.1) (ι e.val.2) ^ 2 =
          ∏ k : Fin v, (if hk : 0 < k.val then b (ι (canonParent hs k hk)) (ι k) ^ 2 else 1) := by
      rw [Finset.prod_image (canonTreeEdge_injOn hs),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin v ↦ 0 < k.val),
        hnot, mul_one]
      exact Finset.prod_congr rfl fun k hk ↦ by
        simp only [canonTreeEdge, (Finset.mem_filter.mp hk).2, ↓reduceDIte]
    rw [← Finset.prod_mul_prod_compl T]
    calc (∏ e ∈ T, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e)) *
            ∏ e ∈ Tᶜ, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e)
        ≤ ((∏ e ∈ T, b (ι e.val.1) (ι e.val.2) ^ 2) *
            ∏ e ∈ T, σmax ^ (walkEdgeMult s e - 2)) *
            ∏ e ∈ Tᶜ, σmax ^ (walkEdgeMult s e) :=
          mul_le_mul hT_le hc_le (Finset.prod_nonneg fun e _ ↦ Even.pow_nonneg (heven e) _)
            (by positivity)
      _ = ((∏ e ∈ T, σmax ^ (walkEdgeMult s e - 2)) * ∏ e ∈ Tᶜ, σmax ^ (walkEdgeMult s e)) *
            ∏ e ∈ T, b (ι e.val.1) (ι e.val.2) ^ 2 := by ring
      _ = σmax ^ (2 * p - 2 * (v - 1)) *
            ∏ k : Fin v, (if hk : 0 < k.val then b (ι (canonParent hs k hk)) (ι k) ^ 2 else 1) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, hexp_sum,
            htree_eq]
  have hsum_emb_le :
      ∑ ι : Fin v ↪ Fin N, ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) ≤
        σmax ^ (2 * p - 2 * (v - 1)) * ((N : ℝ) * σ ^ (2 * (v - 1))) := by
    have h1 := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin v ↪ Fin N)))
      fun ι _ ↦ hpt_emb ι).trans_eq (Finset.mul_sum _ _ _).symm
    have h2 : ∑ ι : Fin v ↪ Fin N,
          ∏ k : Fin v, (if hk : 0 < k.val then b (ι (canonParent hs k hk)) (ι k) ^ 2 else 1) ≤
        ∑ f : Fin v → Fin N,
          ∏ k : Fin v, (if hk : 0 < k.val then b (f (canonParent hs k hk)) (f k) ^ 2 else 1) := by
      rw [← Finset.sum_image (f := fun f : Fin v → Fin N ↦
        ∏ k : Fin v, (if hk : 0 < k.val then b (f (canonParent hs k hk)) (f k) ^ 2 else 1))
        (fun _ _ _ _ h ↦ Function.Embedding.ext (congrFun h))]
      exact Finset.sum_le_univ_sum_of_nonneg fun f ↦
        Finset.prod_nonneg fun k _ ↦ by split_ifs <;> positivity
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hv1
    have htree := tree_product_sum_le hσ_nn hrow d (canonParent hs) (canonParent_lt hs)
    simp only [Nat.add_sub_cancel] at htree ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans htree) (pow_nonneg hσmax_pos.le _))
  have hcard_emb : (Fintype.card (Fin v ↪ Fin M) : ℝ) =
      (M : ℝ) * ∏ j ∈ Finset.Ico 1 v, ((M - j : ℕ) : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show Finset.range v = insert 0 (Finset.Ico 1 v) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.prod_insert (by simp), Nat.sub_zero]
  have hratio : (σ / σmax) ^ (2 * (v - 1)) ≤ ∏ j ∈ Finset.Ico 1 v, ((M - j : ℕ) : ℝ) := by
    have hIco : (Finset.Ico 1 v).card = v - 1 := Nat.card_Ico 1 v
    rw [pow_mul, ← hIco, ← Finset.prod_const (s := Finset.Ico 1 v)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
    have hjv : j < v := (Finset.mem_Ico.mp hj).2
    have hjp : (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : j ≤ p)
    have hjM : j ≤ M := by exact_mod_cast (by linarith [sq_nonneg (σ / σmax)] : (j : ℝ) ≤ M)
    rw [Nat.cast_sub hjM]; linarith
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hexp_eq : σmax ^ (2 * p - 2 * (v - 1)) * σ ^ (2 * (v - 1)) =
      σmax ^ (2 * p) * (σ / σmax) ^ (2 * (v - 1)) := by
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_pos hσmax_pos _).ne',
      mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega : 2 * (v - 1) ≤ 2 * p)]
  calc ∑ ι : Fin v ↪ Fin N, ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e)
      ≤ (N : ℝ) * (σmax ^ (2 * p) * (σ / σmax) ^ (2 * (v - 1))) :=
        hsum_emb_le.trans_eq (by rw [← hexp_eq]; ring)
    _ ≤ (N : ℝ) * (σmax ^ (2 * p) * ∏ j ∈ Finset.Ico 1 v, ((M - j : ℕ) : ℝ)) := by gcongr
    _ = ((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) * (Fintype.card (Fin v ↪ Fin M) : ℝ) := by
        rw [hcard_emb]; field_simp [hM_pos_real.ne']

/-- **Spanning-tree peeling comparison to a standard Gaussian Wigner matrix.** If $b$ is a
symmetric $N \times N$ deterministic matrix with row $\ell^2$ norms at most $\sigma$ and entry
magnitudes at most $\sigma_{\max} > 0$, and $M \ge (\sigma / \sigma_{\max})^2 + p$ with
$M, p \ge 1$, then the expected $2p$-th trace moment of the structured Gaussian matrix $b \odot G$
is bounded by $(N / M) \sigma_{\max}^{2p}$ times that of a standard $M \times M$ Gaussian Wigner
matrix. -/
theorem integral_trace_pow_structured_gaussian_le_wigner {N p M : ℕ} (hp : 1 ≤ p)
    {b : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsSymm)
    {σ σmax : ℝ} (hσmax_pos : 0 < σmax) (hσ_nn : 0 ≤ σ)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, b i j ^ 2 ≤ σ ^ 2)
    (hmax : ∀ i j : Fin N, |b i j| ≤ σmax)
    (hM_ge : (σ / σmax) ^ 2 + (p : ℝ) ≤ (M : ℝ)) (hM_pos : 1 ≤ M) :
    ∫ z : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ,
        ((Matrix.hadamard b (symmMatrixOfUpperTri z)) ^ (2 * p)).trace
        ∂(Measure.pi fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ gaussianReal 0 1) ≤
      ((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) *
        ∫ z : {ij : Fin M × Fin M // ij.1 ≤ ij.2} → ℝ,
          ((symmMatrixOfUpperTri z) ^ (2 * p)).trace
          ∂(Measure.pi fun _ : {ij : Fin M × Fin M // ij.1 ≤ ij.2} ↦ gaussianReal 0 1) := by
  classical
  change ∫ z : UIdx N → ℝ, ((Matrix.hadamard b (symmMatrixOfUpperTri z)) ^ (2 * p)).trace
      ∂(stdGaussPi N) ≤
    ((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) *
      ∫ z : UIdx M → ℝ, ((symmMatrixOfUpperTri z) ^ (2 * p)).trace ∂(stdGaussPi M)
  let oneM : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hwigner_eq :
      (fun z : UIdx M → ℝ ↦ ((symmMatrixOfUpperTri z) ^ (2 * p)).trace) =
        fun z ↦ ((Matrix.hadamard oneM (symmMatrixOfUpperTri z)) ^ (2 * p)).trace := by
    ext z; congr 2; ext i j; simp [oneM, Matrix.hadamard_apply]
  rw [integral_trace_pow_gaussian_eq_sum_shapes hp hb, hwigner_eq,
    integral_trace_pow_gaussian_eq_sum_shapes hp (by ext i j; rfl : oneM.IsSymm), Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs_mem := mem_canonEvenShapes.mp hs
  have hs_even : isEvenWalk s := hs_mem.2
  have hgw_nn : 0 ≤ ∏ e : UIdx v, ∫ x : ℝ, x ^ (walkEdgeMult s e) ∂(gaussianReal 0 1) :=
    Finset.prod_nonneg fun e _ ↦ integral_nonneg fun x ↦ Even.pow_nonneg (hs_even e) x
  have hones : ∑ ι : Fin v ↪ Fin M,
      ∏ e : UIdx v, (oneM (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e) =
      (Fintype.card (Fin v ↪ Fin M) : ℝ) := by simp [oneM]
  rw [hones]
  calc (∏ e : UIdx v, ∫ x : ℝ, x ^ (walkEdgeMult s e) ∂(gaussianReal 0 1)) *
          ∑ ι : Fin v ↪ Fin N, ∏ e : UIdx v, (b (ι e.val.1) (ι e.val.2)) ^ (walkEdgeMult s e)
      ≤ (∏ e : UIdx v, ∫ x : ℝ, x ^ (walkEdgeMult s e) ∂(gaussianReal 0 1)) *
          (((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) * (Fintype.card (Fin v ↪ Fin M) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_emb_b_pow_le_card_emb_mul (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2
            hσmax_pos hσ_nn hrow hmax hM_ge hM_pos hs_mem.1 hs_even) hgw_nn
    _ = ((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) *
          ((∏ e : UIdx v, ∫ x : ℝ, x ^ (walkEdgeMult s e) ∂(gaussianReal 0 1)) *
            (Fintype.card (Fin v ↪ Fin M) : ℝ)) := by ring

end CanonicalShapes

/-! ### 4. Standard Gaussian Wigner `2p`-th moment via layer cake -/

section WignerMoments

private lemma pow_add_pow_le_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ {k : ℕ}, 1 ≤ k → u ^ k + v ^ k ≤ (u + v) ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_pow_le_add_pow hu hv (k := k + 1) (by omega)
    calc u ^ (k + 2) + v ^ (k + 2)
        = u ^ (k + 1) * u + v ^ (k + 1) * v := by ring
      _ ≤ u ^ (k + 1) * (u + v) + v ^ (k + 1) * (u + v) := by
          gcongr <;> linarith
      _ = (u ^ (k + 1) + v ^ (k + 1)) * (u + v) := by ring
      _ ≤ (u + v) ^ (k + 1) * (u + v) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (u + v) ^ (k + 2) := by ring

/-- **Standard Gaussian Wigner $2p$-th operator-norm moment bound.** For integers $M, p \ge 1$,
the $2p$-th power of the $\ell^2$ operator norm of a standard $M \times M$ symmetric Gaussian
Wigner matrix is integrable and satisfies
$\mathbb{E}\|G\|^{2p} \le \bigl(128(\sqrt{M} + \sqrt{p})\bigr)^{2p}$. -/
theorem integral_l2_opNorm_pow_wigner_le {M p : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) :
    Integrable (fun z : {ij : Fin M × Fin M // ij.1 ≤ ij.2} → ℝ ↦
        ‖symmMatrixOfUpperTri z‖ ^ (2 * p))
        (Measure.pi fun _ : {ij : Fin M × Fin M // ij.1 ≤ ij.2} ↦ gaussianReal 0 1) ∧
      ∫ z : {ij : Fin M × Fin M // ij.1 ≤ ij.2} → ℝ,
          ‖symmMatrixOfUpperTri z‖ ^ (2 * p)
          ∂(Measure.pi fun _ : {ij : Fin M × Fin M // ij.1 ≤ ij.2} ↦ gaussianReal 0 1) ≤
        (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) := by
  change Integrable (fun z : UIdx M → ℝ ↦ ‖symmMatrixOfUpperTri z‖ ^ (2 * p)) (stdGaussPi M) ∧
    ∫ z : UIdx M → ℝ, ‖symmMatrixOfUpperTri z‖ ^ (2 * p) ∂(stdGaussPi M) ≤
      (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p)
  let _ : IsProbabilityMeasure (stdGaussPi M) := isProbabilityMeasure_stdGaussPi M
  let G : (UIdx M → ℝ) → Matrix (Fin M) (Fin M) ℝ := symmMatrixOfUpperTri
  have hlaw := hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := M) (gaussianReal 0 1)
  have hsubG (i j : Fin M) : ∃ c : ℝ≥0, HasSubgaussianMGF (fun z ↦ G z i j) c (stdGaussPi M) :=
    ⟨1, hasSubgaussianMGF_symmMatrixOfUpperTri_gaussian i j⟩
  have hint : Integrable (fun z ↦ ‖G z‖ ^ (2 * p)) (stdGaussPi M) :=
    integrable_l2_opNorm_pow_of_subgaussian hlaw.measurable_entry hsubG (2 * p)
  refine ⟨hint, ?_⟩
  set a : ℝ := 128 * Real.sqrt (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < a := by dsimp [a]; positivity
  set q : ℝ := ((2 * p : ℕ) : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have htail (t : ℝ) (ht : a ≤ t) :
      stdGaussPi M {z | t < ‖G z‖} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / 4096 : ℝ) * t ^ 2)) := by
    set u : ℝ := t / (2 * Real.sqrt (M : ℝ))
    have hu64 : 64 ≤ u := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (M : ℝ))]; linarith
    have hbound := hlaw.measureReal_l2_opNorm_gt_le isSubgaussianUnitVar_gaussianReal_zero_one hu64
    have hu_eq : u * 2 * Real.sqrt (M : ℝ) = t := by
      dsimp [u]; field_simp [(Real.sqrt_pos.mpr hM_pos).ne']
    have hexp_eq : -(1 / 1024 : ℝ) * u ^ 2 * (M : ℝ) = -(1 / 4096 : ℝ) * t ^ 2 := by
      dsimp [u]; rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]; field_simp [hM_pos.ne']; ring
    rw [hu_eq, hexp_eq] at hbound
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussPi M) _)]
    exact ENNReal.ofReal_le_ofReal hbound
  have hnorm_meas : Measurable (fun z : UIdx M → ℝ ↦ ‖G z‖) :=
    continuous_norm.measurable.comp hlaw.measurable
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul (stdGaussPi M)
    (ae_of_all _ fun z ↦ norm_nonneg (G z)) hnorm_meas.aemeasurable hq_pos
  have hpt (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      stdGaussPi M {z | t < ‖G z‖} * ENNReal.ofReal (t ^ (q - 1)) ≤
        (Ioc 0 a).indicator (fun s ↦ ENNReal.ofReal (s ^ (q - 1))) t +
          ENNReal.ofReal (2 * (t ^ (q - 1) * Real.exp (-(1 / 4096 : ℝ) * t ^ (2 : ℝ)))) := by
    have ht0 : 0 < t := ht
    by_cases hta : t ≤ a
    · rw [Set.indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht0, hta⟩)]
      have hle1 : stdGaussPi M {z | t < ‖G z‖} ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      calc stdGaussPi M {z | t < ‖G z‖} * ENNReal.ofReal (t ^ (q - 1))
          ≤ 1 * ENNReal.ofReal (t ^ (q - 1)) := mul_le_mul_left hle1 _
        _ = ENNReal.ofReal (t ^ (q - 1)) := one_mul _
        _ ≤ _ := le_self_add
    · push Not at hta
      refine le_add_of_nonneg_of_le (zero_le (a := _)) ?_
      calc stdGaussPi M {z | t < ‖G z‖} * ENNReal.ofReal (t ^ (q - 1))
          ≤ ENNReal.ofReal (2 * Real.exp (-(1 / 4096 : ℝ) * t ^ 2)) *
              ENNReal.ofReal (t ^ (q - 1)) := mul_le_mul_left (htail t hta.le) _
        _ = ENNReal.ofReal (2 * (t ^ (q - 1) * Real.exp (-(1 / 4096 : ℝ) * t ^ (2 : ℝ)))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [Real.rpow_two]; ring
  have hI1 : ∫⁻ t in Ioi (0 : ℝ), (Ioc 0 a).indicator (fun s ↦ ENNReal.ofReal (s ^ (q - 1))) t =
      ENNReal.ofReal (a ^ (2 * p) / q) := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    have hpow_eq (s : ℝ) : s ^ (q - 1) = s ^ (2 * p - 1) := by
      rw [← Real.rpow_natCast s (2 * p - 1)]; congr 1
      dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_one]
    simp_rw [hpow_eq]
    have hint_Ioc : IntegrableOn (fun s : ℝ ↦ s ^ (2 * p - 1)) (Ioc 0 a) volume :=
      (continuous_pow (2 * p - 1)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ pow_nonneg hs.1.le _)),
      ← intervalIntegral.integral_of_le ha_pos.le, integral_pow]
    congr 1
    rw [show 2 * p - 1 + 1 = 2 * p by omega, zero_pow (by omega : 2 * p ≠ 0), sub_zero]
    congr 1; dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; ring
  have hI2 : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * (t ^ (q - 1) * Real.exp (-(1 / 4096 : ℝ) * t ^ (2 : ℝ)))) =
      ENNReal.ofReal (2 * ((1 / 4096 : ℝ) ^ (-(q) / 2) * (1 / 2) * Real.Gamma (q / 2))) := by
    have hq1 : -1 < q - 1 := by linarith
    have hint_g :
        IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-(1 / 4096 : ℝ) * t ^ (2 : ℝ)))
          (Ioi 0) volume :=
      integrableOn_rpow_mul_exp_neg_mul_rpow hq1 two_pos (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_g.const_mul 2)
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun t ht ↦ mul_nonneg zero_le_two
          (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)))),
      integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos hq1 (by norm_num)]
    congr 1
    rw [sub_add_cancel]
  have hlint_le : ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ (2 * p)) ∂(stdGaussPi M) ≤
      ENNReal.ofReal (a ^ (2 * p) + 2 * (4096 : ℝ) ^ p * (p ! : ℝ)) := by
    have hpow_rpow : (fun z : UIdx M → ℝ ↦ ENNReal.ofReal (‖G z‖ ^ (2 * p))) =
        fun z ↦ ENNReal.ofReal (‖G z‖ ^ q) := by ext z; rw [Real.rpow_natCast]
    rw [hpow_rpow, hlc]
    have hmeas1 : Measurable
        (fun t : ℝ ↦ (Ioc 0 a).indicator (fun s ↦ ENNReal.ofReal (s ^ (q - 1))) t) :=
      (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioc
    have h1 := (setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt).trans_eq
      (lintegral_add_left hmeas1 _)
    rw [hI1, hI2, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq_pos.le]
    congr 1
    have hq_half : q / 2 = (p : ℝ) := by dsimp [q]; push_cast; ring
    have hgamma : Real.Gamma (p : ℝ) = ((p - 1)! : ℝ) := by
      rw [show (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hp]; push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have h4096 : (1 / 4096 : ℝ) ^ (-q / 2) = (4096 : ℝ) ^ p := by
      rw [show -q / 2 = -((p : ℕ) : ℝ) by dsimp [q]; push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
    have hfac : (p : ℝ) * ((p - 1)! : ℝ) = (p ! : ℝ) := by
      have : p * (p - 1)! = p ! := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
        simp [Nat.factorial_succ]
      exact_mod_cast this
    rw [mul_add, mul_div_cancel₀ _ hq_pos.ne', hq_half, h4096, hgamma]
    congr 1
    have hq_val : q = 2 * (p : ℝ) := by dsimp [q]; push_cast; ring
    rw [hq_val, ← hfac]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ pow_nonneg (norm_nonneg _) _)] at hlint_le
  have hbochner := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hterm2 : 2 * (4096 : ℝ) ^ p * (p ! : ℝ) ≤ (128 * Real.sqrt (p : ℝ)) ^ (2 * p) := by
    have hfac : (p ! : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
    have h2 : (2 : ℝ) ≤ 4 ^ p := by
      calc (2 : ℝ) ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ p := pow_le_pow_right₀ (by norm_num) hp
    have hrhs : (128 * Real.sqrt (p : ℝ)) ^ (2 * p) = 4 ^ p * (4096 : ℝ) ^ p * (p : ℝ) ^ p := by
      rw [pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), mul_pow,
        show (128 : ℝ) ^ 2 = 4 * 4096 by norm_num, mul_pow]
    rw [hrhs]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hfac (by positivity)
      (by positivity)
  calc ∫ z, ‖G z‖ ^ (2 * p) ∂(stdGaussPi M)
      ≤ (128 * Real.sqrt (M : ℝ)) ^ (2 * p) + (128 * Real.sqrt (p : ℝ)) ^ (2 * p) :=
        hbochner.trans (add_le_add le_rfl hterm2)
    _ ≤ (128 * Real.sqrt (M : ℝ) + 128 * Real.sqrt (p : ℝ)) ^ (2 * p) :=
        pow_add_pow_le_add_pow (by positivity) (by positivity) (by omega)
    _ = (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) := by ring

/-- **Standard Gaussian Wigner $2p$-th trace moment bound.** For integers $M, p \ge 1$, the
expected $2p$-th trace moment of a standard $M \times M$ symmetric Gaussian Wigner matrix
satisfies $\mathbb{E}\,\mathrm{tr}(G^{2p}) \le M \bigl(128(\sqrt{M} + \sqrt{p})\bigr)^{2p}$. -/
theorem integral_trace_pow_wigner_le {M p : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) :
    ∫ z : {ij : Fin M × Fin M // ij.1 ≤ ij.2} → ℝ,
        ((symmMatrixOfUpperTri z) ^ (2 * p)).trace
        ∂(Measure.pi fun _ : {ij : Fin M × Fin M // ij.1 ≤ ij.2} ↦ gaussianReal 0 1) ≤
      (M : ℝ) * (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) := by
  change ∫ z : UIdx M → ℝ, ((symmMatrixOfUpperTri z) ^ (2 * p)).trace ∂(stdGaussPi M) ≤
    (M : ℝ) * (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p)
  let _ : IsProbabilityMeasure (stdGaussPi M) := isProbabilityMeasure_stdGaussPi M
  let G : (UIdx M → ℝ) → Matrix (Fin M) (Fin M) ℝ := symmMatrixOfUpperTri
  have ⟨hint_norm, hnorm_le⟩ := integral_l2_opNorm_pow_wigner_le hM hp
  have hlaw := hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := M) (gaussianReal 0 1)
  have hsubG (i j : Fin M) : ∃ c : ℝ≥0, HasSubgaussianMGF (fun z ↦ G z i j) c (stdGaussPi M) :=
    ⟨1, hasSubgaussianMGF_symmMatrixOfUpperTri_gaussian i j⟩
  have hint_tr : Integrable (fun z ↦ ((G z) ^ (2 * p)).trace) (stdGaussPi M) :=
    integrable_trace_pow_of_subgaussian hlaw.measurable_entry hsubG (2 * p)
  have hpt (z : UIdx M → ℝ) : ((G z) ^ (2 * p)).trace ≤ (M : ℝ) * ‖G z‖ ^ (2 * p) := by
    have h1 := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs, Fintype.card_fin] using
        Matrix.norm_trace_le_card_mul_l2_opNorm ((G z) ^ (2 * p)))
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_pow_le' (G z) (by omega)) (Nat.cast_nonneg M))
  calc ∫ z, ((G z) ^ (2 * p)).trace ∂(stdGaussPi M)
      ≤ ∫ z, (M : ℝ) * ‖G z‖ ^ (2 * p) ∂(stdGaussPi M) :=
        integral_mono hint_tr (hint_norm.const_mul _) hpt
    _ = (M : ℝ) * ∫ z, ‖G z‖ ^ (2 * p) ∂(stdGaussPi M) := integral_const_mul _ _
    _ ≤ (M : ℝ) * (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg M)

end WignerMoments

end ProbabilityTheory
