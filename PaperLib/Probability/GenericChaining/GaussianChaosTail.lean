module

public import PaperLib.Probability.GenericChaining.GaussianChaos

import PaperLib.Analysis.BanachLocalTheory.GaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Suprema of Gaussian Chaos Processes: `L^p` Bootstrap and Exponential Tail Bounds

This module completes the Krahmer–Mendelson–Rauhut (2014) inequality for suprema of real and
proper complex Gaussian chaos processes `sup_{A ∈ 𝒜} |‖A ξ‖₂² - ‖A‖_F²|`, building on
`PaperLib.Probability.GenericChaining.GaussianChaos`.

## Main declarations

- `ProbabilityTheory.finset_real_gaussianChaos_lp_le`: finite-set real `L^p` (`p ≥ 1`) bootstrap.
- `ProbabilityTheory.ennrealGamma_two_matrixOpDist_ne_top`,
  `ProbabilityTheory.gammaFunctional_two_matrixOpDist_image_le`: finiteness of `γ_2(𝒜, d_op)` on
  bounded sets and Lipschitz pushforward bridge to `MajorizingMeasure`.
- `ProbabilityTheory.measurable_matrixChaosSup`: Borel measurability of `matrixChaosSup 𝒜`.
- `ProbabilityTheory.gaussianChaos_real_tail_le`,
  `ProbabilityTheory.exists_gaussianChaos_real_tail_le`: real KMR exponential tail bound.
- `ProbabilityTheory.l2_opNorm_realify`, `ProbabilityTheory.l2_opNorm_realifyScaled`: exact
  `ℓ²`-operator norm identities for realification and its `1 / √2` rescaling.
- `ProbabilityTheory.gaussianChaos_complex_tail_le`,
  `ProbabilityTheory.exists_gaussianChaos_complex_tail_le`: complex KMR exponential tail bound.
- `ProbabilityTheory.exists_gaussianChaos_complex_witness`: `Fin 2` non-vacuity witness.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Set Real `L^p` Generic Chaining Bootstrap -/

section RealChaosLp

private lemma continuous_toLp_mulVec_real {m k : Type*} [Fintype k] (A : Matrix m k ℝ) :
    Continuous (fun ξ : k → ℝ ↦ WithLp.toLp 2 (A.mulVec ξ)) :=
  (EuclideanSpace.equiv m ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
    change Continuous (fun ξ : k → ℝ ↦ ∑ j : k, A i j * ξ j); fun_prop

variable {m k : Type*} [Fintype m] [Fintype k]

private lemma sup'_nonneg {ι : Type*} {F : Finset ι} (hF : F.Nonempty) {f : ι → ℝ}
    (hf : ∀ a ∈ F, 0 ≤ f a) : 0 ≤ F.sup' hF f :=
  (hf _ hF.choose_spec).trans (Finset.le_sup' f hF.choose_spec)

private lemma rpow_le_of_rpow_inv_le {x y p : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (h : x ^ (1 / p) ≤ y) : x ≤ y ^ p := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hp.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun x ↦ by simp [Finset.sum_insert hat]

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simpa only [Finset.sup'_cons ht] using (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_finset_sup'_rpow {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Finset ι} (hF : F.Nonempty) {f : ι → Ω → ℝ} {p : ℝ}
    (hnn : ∀ A ∈ F, ∀ ω, 0 ≤ f A ω)
    (hmeas : AEStronglyMeasurable (fun ω ↦ F.sup' hF (f · ω)) μ)
    (hint : ∀ A ∈ F, Integrable (fun ω ↦ f A ω ^ p) μ) :
    Integrable (fun ω ↦ (F.sup' hF fun A ↦ f A ω) ^ p) μ := by
  refine (integrable_finsetSum F hint).mono'
    (hmeas.aemeasurable.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sup'_nonneg hF fun A hA ↦ hnn A hA ω) p)]
  obtain ⟨A, hAF, hAeq⟩ := Finset.exists_mem_eq_sup' hF (fun A ↦ f A ω)
  rw [hAeq]
  exact Finset.single_le_sum (f := fun B ↦ f B ω ^ p)
    (fun B hB ↦ Real.rpow_nonneg (hnn B hB ω) p) hAF

/-- Chaining step-length sum bound along closest-point projections `proj`. -/
private lemma finset_chain_step_sum_le [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} {T : ℕ → Finset (Matrix m k ℝ)}
    {G : ℝ} (hG_nn : 0 ≤ G)
    (hG : ∀ A ∈ F, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ B ∈ T n, ENNReal.ofReal ‖A - B‖) ≤ ENNReal.ofReal G)
    (n₀ N : ℕ) (proj : ℕ → Matrix m k ℝ → Matrix m k ℝ)
    (hproj_mem : ∀ n, ∀ A ∈ F, proj n A ∈ T n)
    (hproj_min : ∀ n, ∀ A ∈ F, ∀ B ∈ T n, ‖A - proj n A‖ ≤ ‖A - B‖)
    {A : Matrix m k ℝ} (hAF : A ∈ F) :
    ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖proj (n + 1) A - proj n A‖ ≤
      (1 + Real.sqrt 2) * G := by
  have hinf_eq : ∀ n : ℕ, (⨅ B ∈ T n, ENNReal.ofReal ‖A - B‖) = ENNReal.ofReal ‖A - proj n A‖ :=
    fun n ↦ le_antisymm (iInf₂_le (proj n A) (hproj_mem n A hAF))
      (le_iInf₂ fun B hB ↦ ENNReal.ofReal_le_ofReal (hproj_min n A hAF B hB))
  have hfin_sum : ∀ s : Finset ℕ, ∑ n ∈ s, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖A - proj n A‖ ≤ G := by
    intro s
    have h1 : ∑ n ∈ s, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * ‖A - proj n A‖) ≤
        ENNReal.ofReal G :=
      ((Finset.sum_congr rfl fun n _ ↦ by
        rw [ENNReal.ofReal_mul (by positivity), hinf_eq n]).trans_le
          (sum_le_tsum s)).trans (hG A hAF)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hG_nn).mp h1
  have hshift : ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖A - proj (n + 1) A‖ ≤
      Real.sqrt 2 * G := by
    have hsqrt : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) / 2) ≤
        Real.sqrt 2 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := fun n ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
      nlinarith [Real.mul_self_sqrt zero_le_two,
        show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) by positivity]
    calc ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖A - proj (n + 1) A‖
        ≤ ∑ n ∈ Finset.Ico n₀ N,
            Real.sqrt 2 * ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖A - proj (n + 1) A‖) :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [hsqrt n, norm_nonneg (A - proj (n + 1) A)]
      _ = Real.sqrt 2 * ∑ j ∈ Finset.Ico (n₀ + 1) (N + 1),
            (2 : ℝ) ^ ((j : ℝ) / 2) * ‖A - proj j A‖ := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_bij (fun n _ ↦ n + 1)
            (fun _ hn ↦ by simp only [Finset.mem_Ico] at hn ⊢; omega) (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_Ico.mpr ⟨by simp at hj; omega, by simp at hj; omega⟩,
              by simp at hj; omega⟩) (fun _ _ ↦ rfl)
      _ ≤ Real.sqrt 2 * G := mul_le_mul_of_nonneg_left (hfin_sum _) (Real.sqrt_nonneg _)
  have htri : ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖proj (n + 1) A - proj n A‖ ≤
      (∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖A - proj n A‖) +
        ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) * ‖A - proj (n + 1) A‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h := norm_sub_le_norm_sub_add_norm_sub (proj (n + 1) A) A (proj n A)
    rw [norm_sub_rev (proj (n + 1) A) A, add_comm ‖A - proj (n + 1) A‖] at h
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) by positivity]
  linarith [hfin_sum (Finset.Ico n₀ N)]

/-- Conditional sub-Gaussian tail bound for a fixed second Gaussian vector `η₂`. -/
private lemma finset_tail_chaining_cond_tail [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {p : ℝ} (hp : 1 ≤ p)
    {T : ℕ → Finset (Matrix m k ℝ)} (hT : IsAdmissibleSeq (F : Set (Matrix m k ℝ)) T)
    {G : ℝ} (hG_nn : 0 ≤ G) (n₀ N : ℕ) (hn₀ : p ≤ (2 : ℝ) ^ n₀)
    (proj : ℕ → Matrix m k ℝ → Matrix m k ℝ) (hproj_mem : ∀ n, ∀ A ∈ F, proj n A ∈ T n)
    (sel : Matrix m k ℝ → Matrix m k ℝ → Matrix m k ℝ) (hsel : ∀ B ∈ F, ∀ C ∈ F, sel B C ∈ F)
    (hsum_dist : ∀ A ∈ F, ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) *
      ‖proj (n + 1) A - proj n A‖ ≤ (1 + Real.sqrt 2) * G)
    (η₂ : k → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (Measure.pi fun _ : k ↦ gaussianReal 0 1).real
        {η₁ : k → ℝ | 12 * G * (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec η₂)‖) * u <
          F.sup' hF fun A ↦ |∑ n ∈ Finset.Ico n₀ N,
            ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec η₁),
              WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂)⟫|} ≤
      4 * Real.exp (-2 * p * u ^ 2) := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  set M₂ : ℝ := F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec η₂)‖
  have hM₂_nn : 0 ≤ M₂ := sup'_nonneg hF fun _ _ ↦ norm_nonneg _
  set bad : ℕ → Matrix m k ℝ → Matrix m k ℝ → Set (k → ℝ) := fun n B C ↦
    {η₁ : k → ℝ | 4 * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖B - C‖ * M₂ * u <
      |⟪WithLp.toLp 2 ((B - C).mulVec η₁), WithLp.toLp 2 ((sel B C).mulVec η₂)⟫|}
  have hbad_sub : {η₁ : k → ℝ | 12 * G * M₂ * u < F.sup' hF fun A ↦
      |∑ n ∈ Finset.Ico n₀ N,
        ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec η₁),
          WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂)⟫|} ⊆
      ⋃ n ∈ Finset.Ico n₀ N, ⋃ B ∈ T (n + 1), ⋃ C ∈ T n, bad n B C := by
    intro η₁ hη₁; simp only [mem_ofPred_eq] at hη₁; by_contra hnot
    simp only [bad, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    refine not_le_of_gt hη₁ (Finset.sup'_le hF _ fun A hAF ↦ ?_)
    have h1 : |∑ n ∈ Finset.Ico n₀ N,
        ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec η₁),
          WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂)⟫| ≤
        4 * M₂ * u * ∑ n ∈ Finset.Ico n₀ N,
          (2 : ℝ) ^ ((n : ℝ) / 2) * ‖proj (n + 1) A - proj n A‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn ↦ by
        linarith [hnot n hn (proj (n + 1) A) (hproj_mem (n + 1) A hAF)
          (proj n A) (hproj_mem n A hAF)]
    have hsqrt2 : (1 + Real.sqrt 2) * G ≤ 3 * G :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]) hG_nn
    exact h1.trans <| (mul_le_mul_of_nonneg_left ((hsum_dist A hAF).trans hsqrt2)
      (by positivity)).trans_eq (by ring)
  have hterm_le : ∀ n ∈ Finset.Ico n₀ N, ∀ B ∈ T (n + 1), ∀ C ∈ T n,
      μ.real (bad n B C) ≤ 2 * Real.exp (-8 * (2 : ℝ) ^ n * u ^ 2) := by
    intro n _ B hB C hC
    set v : EuclideanSpace ℝ k := WithLp.toLp 2 ((B - C)ᵀ.mulVec ((sel B C).mulVec η₂))
    have hv_le : ‖v‖ ≤ ‖B - C‖ * M₂ :=
      (norm_transpose_mulVec_le (B - C) ((sel B C).mulVec η₂)).trans
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun A ↦ ‖WithLp.toLp 2 (A.mulVec η₂)‖)
          (hsel B (Finset.mem_coe.mp (hT.subset (n + 1) hB))
            C (Finset.mem_coe.mp (hT.subset n hC)))) (norm_nonneg _))
    have hset_eq : bad n B C = {η₁ : k → ℝ |
        4 * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖B - C‖ * M₂ * u < |⟪v, WithLp.toLp 2 η₁⟫|} := by
      ext η₁; simp [bad, v, real_inner_comm, inner_mulVec_eq_dot_transpose]
    rw [hset_eq]
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · have hemp : {η₁ : k → ℝ | 4 * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖B - C‖ * M₂ * u <
          |⟪v, WithLp.toLp 2 η₁⟫|} = ∅ := by
        ext η₁; simp only [norm_eq_zero.mp hv0.symm, inner_zero_left, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_lt]; positivity
      rw [hemp, measureReal_empty]; positivity
    have hthr : 4 * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖v‖ * u ≤
        4 * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖B - C‖ * M₂ * u := by
      have := mul_le_mul_of_nonneg_left hv_le (show 0 ≤ 4 * (2 : ℝ) ^ ((n : ℝ) / 2) by positivity)
      nlinarith [show (0 : ℝ) ≤ u by linarith]
    refine (measureReal_mono fun η₁ hη₁ ↦ hthr.trans_lt hη₁).trans <|
      (measureReal_abs_inner_gt_pi_gaussianReal v (by positivity)).trans_eq ?_
    have hpow2 : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
        Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    congr 2; rw [mul_pow, mul_pow, mul_pow, hpow2]; field_simp [hv_pos.ne']; ring
  have hunion_real : μ.real {η₁ : k → ℝ | 12 * G * M₂ * u < F.sup' hF fun A ↦
      |∑ n ∈ Finset.Ico n₀ N,
        ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec η₁),
          WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂)⟫|} ≤
      ∑ n ∈ Finset.Ico n₀ N, ∑ B ∈ T (n + 1), ∑ C ∈ T n, μ.real (bad n B C) := by
    have hunion_enn := (measure_mono (μ := μ) hbad_sub).trans <|
      (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
        (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
          measure_biUnion_finset_le _ _
    have hfin : ∑ n ∈ Finset.Ico n₀ N, ∑ B ∈ T (n + 1), ∑ C ∈ T n, μ (bad n B C) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _
    simpa [measureReal_def, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _),
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)] using
      ENNReal.toReal_mono hfin hunion_enn
  have hlevel_sum : ∑ n ∈ Finset.Ico n₀ N, ∑ B ∈ T (n + 1), ∑ C ∈ T n, μ.real (bad n B C) ≤
      ∑ n ∈ Finset.Ico n₀ N, 2 * Real.exp (-5 * (2 : ℝ) ^ n * u ^ 2) :=
    Finset.sum_le_sum fun n hn ↦ by
      have hcard_prod : ((T (n + 1)).card : ℝ) * ((T n).card : ℝ) ≤ Real.exp (3 * (2 : ℝ) ^ n) := by
        have hcast : ((T (n + 1)).card : ℝ) * ((T n).card : ℝ) ≤ (2 : ℝ) ^ (3 * 2 ^ n) := by
          exact_mod_cast (Nat.mul_le_mul (hT.card_le (n + 1)) (hT.card_le n)).trans_eq
            (by rw [← pow_add, pow_succ]; congr 1; omega)
        refine hcast.trans ((pow_le_pow_left₀ zero_le_two
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) _).trans_eq ?_)
        rw [← exp_natCast_mul]; congr 1; push_cast; ring
      have h1 : ∑ B ∈ T (n + 1), ∑ C ∈ T n, μ.real (bad n B C) ≤
          ((T (n + 1)).card : ℝ) * ((T n).card : ℝ) * (2 * Real.exp (-8 * (2 : ℝ) ^ n * u ^ 2)) :=
        (Finset.sum_le_sum fun B hB ↦ Finset.sum_le_sum fun C hC ↦
          hterm_le n hn B hB C hC).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      refine h1.trans ((mul_le_mul_of_nonneg_right hcard_prod (by positivity)).trans ?_)
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hu2 : 1 ≤ u ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity])) zero_le_two
  have hgeom : ∑ n ∈ Finset.Ico n₀ N, 2 * Real.exp (-5 * (2 : ℝ) ^ n * u ^ 2) ≤
      4 * Real.exp (-2 * p * u ^ 2) := by
    have hstep : ∀ j : ℕ, 2 * Real.exp (-5 * (2 : ℝ) ^ (n₀ + j) * u ^ 2) ≤
        2 * Real.exp (-2 * p * u ^ 2) * (1 / 2 : ℝ) ^ j := fun j ↦ by
      have hexp_j : (1 / 2 : ℝ) ^ j = Real.exp (-(j : ℝ) * Real.log 2) := by
        calc (1 / 2 : ℝ) ^ j = ((Real.exp (Real.log 2))⁻¹) ^ j := by
              rw [one_div, Real.exp_log two_pos]
          _ = Real.exp (-(j : ℝ) * Real.log 2) := by
              rw [← Real.exp_neg, ← exp_natCast_mul]; congr 1; ring
      have hpow_ge : (1 + (j : ℝ)) * p ≤ (2 : ℝ) ^ (n₀ + j) := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ n₀)]
        refine (mul_le_mul_of_nonneg_left hn₀ (by positivity)).trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact_mod_cast (by have := Nat.lt_two_pow_self (n := j); omega : (1 + j : ℕ) ≤ 2 ^ j)
      have hcmp : -5 * (2 : ℝ) ^ (n₀ + j) * u ^ 2 ≤ -2 * p * u ^ 2 + -(j : ℝ) * Real.log 2 := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
        have hu2 : 1 ≤ u ^ 2 := by nlinarith
        have hjp : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * p * u ^ 2 := by
          have h1 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * p := by
            nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, Real.log_nonneg one_le_two]
          nlinarith [show (0 : ℝ) ≤ (j : ℝ) * p by positivity]
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) * p by positivity, show (0 : ℝ) ≤ u ^ 2 by positivity]
      rw [hexp_j, mul_assoc (2 : ℝ), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp) zero_le_two
    have hreindex : ∑ n ∈ Finset.Ico n₀ N, 2 * Real.exp (-5 * (2 : ℝ) ^ n * u ^ 2) =
        ∑ j ∈ Finset.range (N - n₀), 2 * Real.exp (-5 * (2 : ℝ) ^ (n₀ + j) * u ^ 2) :=
      Finset.sum_bij (fun n _ ↦ n - n₀)
        (fun _ hn ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega)
        (fun _ ha _ hb _ ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
        (fun j hj ↦ ⟨n₀ + j, Finset.mem_Ico.mpr ⟨by omega, by simp at hj; omega⟩, by omega⟩)
        (fun _ hn ↦ by simp only [Finset.mem_Ico] at hn; rw [Nat.add_sub_of_le hn.1])
    rw [hreindex]
    calc ∑ j ∈ Finset.range (N - n₀), 2 * Real.exp (-5 * (2 : ℝ) ^ (n₀ + j) * u ^ 2)
        ≤ 2 * Real.exp (-2 * p * u ^ 2) * ∑ j ∈ Finset.range (N - n₀), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hstep j
      _ ≤ 2 * Real.exp (-2 * p * u ^ 2) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hdiv : ((1 / 2 : ℝ) ^ (N - n₀) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (N - n₀) := by ring
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - n₀) by positivity]
      _ = 4 * Real.exp (-2 * p * u ^ 2) := by ring
  exact (hunion_real.trans hlevel_sum).trans hgeom

/-- Conditional tail chaining `L^p` bound for both telescoping sums `Z₁` (`sel B C = B`) and
`Z₂'` (`sel B C = C`). -/
private lemma finset_tail_chaining_lp_le [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {p : ℝ} (hp : 1 ≤ p)
    {T : ℕ → Finset (Matrix m k ℝ)} (hT : IsAdmissibleSeq (F : Set (Matrix m k ℝ)) T)
    {G : ℝ} (hG_nn : 0 ≤ G)
    (hG : ∀ A ∈ F, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ B ∈ T n, ENNReal.ofReal ‖A - B‖) ≤ ENNReal.ofReal G)
    (n₀ N : ℕ) (hn₀ : p ≤ (2 : ℝ) ^ n₀)
    (proj : ℕ → Matrix m k ℝ → Matrix m k ℝ)
    (hproj_mem : ∀ n, ∀ A ∈ F, proj n A ∈ T n)
    (hproj_min : ∀ n, ∀ A ∈ F, ∀ B ∈ T n, ‖A - proj n A‖ ≤ ‖A - B‖)
    (sel : Matrix m k ℝ → Matrix m k ℝ → Matrix m k ℝ)
    (hsel : ∀ B ∈ F, ∀ C ∈ F, sel B C ∈ F) :
    Integrable (fun q : (k → ℝ) × (k → ℝ) ↦ (F.sup' hF fun A ↦
        |∑ n ∈ Finset.Ico n₀ N,
          ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
            WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec q.2)⟫|) ^ p)
      ((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1)) ∧
    (∫ q : (k → ℝ) × (k → ℝ), (F.sup' hF fun A ↦
        |∑ n ∈ Finset.Ico n₀ N,
          ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
            WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec q.2)⟫|) ^ p
        ∂((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : k ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      36 * G * (∫ η : k → ℝ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec η)‖) ^ p
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1)) ^ (1 / p) := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  set M : (k → ℝ) → ℝ := fun η ↦ F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec η)‖
  set Z : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦ F.sup' hF fun A ↦
    |∑ n ∈ Finset.Ico n₀ N,
      ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
        WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec q.2)⟫|
  have hp0 : 0 < p := by linarith
  have hM_nn : ∀ η, 0 ≤ M η := fun _ ↦ sup'_nonneg hF fun _ _ ↦ norm_nonneg _
  have hM_int : Integrable (fun η ↦ M η ^ p) μ :=
    integrable_finset_sup'_rpow hF (fun _ _ _ ↦ norm_nonneg _)
      (continuous_finset_sup' hF fun A _ ↦
        (continuous_toLp_mulVec_real A).norm).aestronglyMeasurable
      fun A _ ↦ integrable_norm_mulVec_rpow_pi_gaussianReal A hp
  have hZ_nn : ∀ q, 0 ≤ Z q := fun _ ↦ sup'_nonneg hF fun _ _ ↦ abs_nonneg _
  have hZ_cont : Continuous Z :=
    continuous_finset_sup' hF fun A _ ↦
      (continuous_finset_sum' _ fun n _ ↦
        ((continuous_toLp_mulVec_real (proj (n + 1) A - proj n A)).comp continuous_fst).inner
          ((continuous_toLp_mulVec_real (sel (proj (n + 1) A) (proj n A))).comp
            continuous_snd)).abs
  have hsum_dist : ∀ A ∈ F, ∑ n ∈ Finset.Ico n₀ N, (2 : ℝ) ^ ((n : ℝ) / 2) *
      ‖proj (n + 1) A - proj n A‖ ≤ (1 + Real.sqrt 2) * G :=
    fun _ hAF ↦ finset_chain_step_sum_le hG_nn hG n₀ N proj hproj_mem hproj_min hAF
  have hsec : ∀ η₂ : k → ℝ, Integrable (fun η₁ ↦ Z (η₁, η₂) ^ p) μ ∧
      ∫ η₁ : k → ℝ, Z (η₁, η₂) ^ p ∂μ ≤ (36 * G * M η₂) ^ p := by
    intro η₂
    have hM₂ : 0 ≤ M η₂ := hM_nn η₂
    rcases eq_or_lt_of_le (show 0 ≤ 12 * G * M η₂ by positivity) with hK0 | hK_pos
    · have hzero : ∀ η₁ : k → ℝ, Z (η₁, η₂) = 0 := fun η₁ ↦
        le_antisymm (Finset.sup'_le hF _ fun A hAF ↦ by
          rw [Finset.sum_eq_zero fun n hn ↦ ?_, abs_zero]
          rcases mul_eq_zero.mp hK0.symm with hG0 | hM0
          · have hG0' : G = 0 := by linarith
            have hle := (Finset.single_le_sum (f := fun j : ℕ ↦
              (2 : ℝ) ^ ((j : ℝ) / 2) * ‖proj (j + 1) A - proj j A‖)
              (fun _ _ ↦ by positivity) hn).trans (by simpa [hG0'] using hsum_dist A hAF)
            have hd0 : ‖proj (n + 1) A - proj n A‖ = 0 := by
              nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) by positivity,
                norm_nonneg (proj (n + 1) A - proj n A)]
            simp [norm_eq_zero.mp hd0]
          · have hmem := hsel _ (Finset.mem_coe.mp (hT.subset (n + 1) (hproj_mem (n + 1) A hAF)))
              _ (Finset.mem_coe.mp (hT.subset n (hproj_mem n A hAF)))
            have hle : ‖WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂)‖ ≤ M η₂ :=
              Finset.le_sup' (f := fun B ↦ ‖WithLp.toLp 2 (B.mulVec η₂)‖) hmem
            have hnorm0 : ‖WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂)‖ = 0 := by
              linarith [norm_nonneg (WithLp.toLp 2 ((sel (proj (n + 1) A) (proj n A)).mulVec η₂))]
            rw [norm_eq_zero.mp hnorm0, inner_zero_right]) (hZ_nn (η₁, η₂))
      have hzp : (fun η₁ ↦ Z (η₁, η₂) ^ p) = fun _ ↦ (0 : ℝ) :=
        funext fun η₁ ↦ by rw [hzero η₁, Real.zero_rpow hp0.ne']
      rw [hzp]; exact ⟨integrable_const 0, by rw [integral_zero]; positivity⟩
    have hres := integrable_rpow_of_subgaussian_tail (μ := μ) hp hK_pos
      (by norm_num : (0 : ℝ) < 4) (fun η₁ ↦ hZ_nn (η₁, η₂))
      ((hZ_cont.comp (continuous_id.prodMk continuous_const)).aemeasurable)
      fun _ hu ↦ finset_tail_chaining_cond_tail hF hp hT hG_nn n₀ N hn₀ proj hproj_mem sel hsel
        hsum_dist η₂ hu
    refine ⟨hres.1, (rpow_le_of_rpow_inv_le
      (integral_nonneg fun η₁ ↦ Real.rpow_nonneg (hZ_nn (η₁, η₂)) p) hp0 hres.2).trans_eq ?_⟩
    congr 1; ring
  have hZ_int : Integrable (fun q ↦ Z q ^ p) (μ.prod μ) := by
    have hcont_p : Continuous (fun q ↦ Z q ^ p) := hZ_cont.rpow_const fun _ ↦ Or.inr hp0.le
    rw [integrable_prod_iff' hcont_p.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun η₂ ↦ (hsec η₂).1, ((hM_int.const_mul ((36 * G) ^ p)).mono'
      (hcont_p.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (ae_of_all _ fun η₂ ↦ ?_))⟩
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_nn _) p)]
    rw [Real.norm_of_nonneg (integral_nonneg fun η₁ ↦ Real.rpow_nonneg (hZ_nn (η₁, η₂)) p),
      ← Real.mul_rpow (by positivity : 0 ≤ 36 * G) (hM_nn η₂)]
    exact (hsec η₂).2
  refine ⟨hZ_int, ?_⟩
  have hraw : ∫ q, Z q ^ p ∂(μ.prod μ) ≤ (36 * G) ^ p * ∫ η₂, M η₂ ^ p ∂μ := by
    rw [integral_prod_symm _ hZ_int, ← integral_const_mul]
    exact integral_mono hZ_int.integral_prod_right (hM_int.const_mul _) fun η₂ ↦ by
      simpa [Real.mul_rpow (by positivity : 0 ≤ 36 * G) (hM_nn η₂)] using (hsec η₂).2
  have h1 := Real.rpow_le_rpow (integral_nonneg fun q ↦ Real.rpow_nonneg (hZ_nn q) p) hraw
    (by positivity : 0 ≤ 1 / p)
  rwa [Real.mul_rpow (by positivity) (integral_nonneg fun η ↦ Real.rpow_nonneg (hM_nn η) p),
    ← Real.rpow_mul (by positivity : 0 ≤ 36 * G), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1

/-- Control the `L^p` norm of `sup_{A ∈ F} ‖A ξ‖₂` by `d_F(F) + √((𝔼[S^p])^(1/p))`. -/
private lemma finset_sup_norm_lp_le
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ξ : k → ℝ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖) ^ p
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      matrixFrobRadius (F : Set (Matrix m k ℝ)) +
        Real.sqrt ((∫ ξ : k → ℝ,
          (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p
            ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1)) ^ (1 / p)) := by
  classical
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  set S : (k → ℝ) → ℝ := fun ξ ↦
    F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|
  set M : (k → ℝ) → ℝ := fun ξ ↦ F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖
  have hp0 : 0 < p := by linarith
  set dF := matrixFrobRadius (F : Set (Matrix m k ℝ))
  have hdF_nn : 0 ≤ dF := matrixFrobRadius_nonneg _
  have hS_nn : ∀ ξ, 0 ≤ S ξ := fun _ ↦ sup'_nonneg hF fun _ _ ↦ abs_nonneg _
  have hM_nn : ∀ ξ, 0 ≤ M ξ := fun _ ↦ sup'_nonneg hF fun _ _ ↦ norm_nonneg _
  have hS_cont : Continuous S := continuous_finset_sup' hF fun A _ ↦
    (((continuous_toLp_mulVec_real A).norm.pow 2).sub continuous_const).abs
  have hS_int : Integrable (fun ξ ↦ S ξ ^ p) μ := integrable_finset_chaos_rpow hF hp
  have hM_int : Integrable (fun ξ ↦ M ξ ^ p) μ :=
    integrable_finset_sup'_rpow hF (fun _ _ _ ↦ norm_nonneg _)
      (continuous_finset_sup' hF fun A _ ↦
        (continuous_toLp_mulVec_real A).norm).aestronglyMeasurable
      fun A _ ↦ integrable_norm_mulVec_rpow_pi_gaussianReal A hp
  have hpt : ∀ ξ, M ξ ≤ dF + Real.sqrt (S ξ) := fun ξ ↦ Finset.sup'_le hF _ fun A hAF ↦ by
    have hA_dF := matrixFrobNorm_le_matrixFrobRadius F.finite_toSet.isBounded
      (Finset.mem_coe.mpr hAF)
    have hA_S := Finset.le_sup' (f := fun B ↦
      |‖WithLp.toLp 2 (B.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm B ^ 2|) hAF
    have hsq : ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 ≤ (dF + Real.sqrt (S ξ)) ^ 2 := by
      nlinarith [(abs_le.mp hA_S).2, Real.sq_sqrt (hS_nn ξ), Real.sqrt_nonneg (S ξ),
        pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg A) hA_dF 2]
    nlinarith [norm_nonneg (WithLp.toLp 2 (A.mulVec ξ)), Real.sqrt_nonneg (S ξ)]
  have hsqrt_int : Integrable (fun ξ ↦ Real.sqrt (S ξ) ^ p) μ := by
    refine ((integrable_const (1 : ℝ)).add hS_int).mono'
      (hS_cont.sqrt.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p)]; simp only [Pi.add_apply]
    by_cases h1 : S ξ ≤ 1
    · linarith [Real.rpow_le_one (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt h1) hp0.le,
        Real.rpow_nonneg (hS_nn ξ) p]
    · push Not at h1
      linarith [Real.rpow_le_rpow (Real.sqrt_nonneg _)
        (by nlinarith [Real.sq_sqrt (hS_nn ξ), Real.sqrt_nonneg (S ξ)] : Real.sqrt (S ξ) ≤ S ξ)
        hp0.le]
  have hadd := TauCeti.lp_integral_add_le hp (fun _ ↦ hdF_nn) (fun _ ↦ Real.sqrt_nonneg _)
    aestronglyMeasurable_const hS_cont.sqrt.aestronglyMeasurable
    (integrable_const (dF ^ p)) hsqrt_int
  have hM_le_add := Real.rpow_le_rpow (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hM_nn ξ) p)
    (integral_mono hM_int hadd.1 fun ξ ↦ Real.rpow_le_rpow (hM_nn ξ) (hpt ξ) hp0.le)
    (by positivity : 0 ≤ 1 / p)
  have hconst_dF : (∫ _ : k → ℝ, dF ^ p ∂μ) ^ (1 / p) = dF := by
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hdF_nn,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hsqrt_lp : (∫ ξ, Real.sqrt (S ξ) ^ p ∂μ) ^ (1 / p) ≤
      Real.sqrt ((∫ ξ, S ξ ^ p ∂μ) ^ (1 / p)) := by
    have hsq_eq : ∀ ξ, (Real.sqrt (S ξ) ^ p) ^ 2 = S ξ ^ p := fun ξ ↦ by
      rw [← Real.rpow_natCast (Real.sqrt (S ξ) ^ p) 2, ← Real.rpow_mul (Real.sqrt_nonneg _),
        mul_comm, Real.rpow_mul (Real.sqrt_nonneg _), Nat.cast_ofNat, Real.rpow_two,
        Real.sq_sqrt (hS_nn ξ)]
    have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_Ici (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (Real.sqrt_nonneg (S ξ)) p) hsqrt_int
      (hS_int.congr (ae_of_all _ fun ξ ↦ (hsq_eq ξ).symm))
    simp_rw [hsq_eq] at hj
    have hS_int_nn : 0 ≤ ∫ ξ, S ξ ^ p ∂μ := integral_nonneg fun ξ ↦ Real.rpow_nonneg (hS_nn ξ) p
    have hj_sqrt : ∫ ξ, Real.sqrt (S ξ) ^ p ∂μ ≤ Real.sqrt (∫ ξ, S ξ ^ p ∂μ) :=
      Real.le_sqrt_of_sq_le hj
    refine (Real.rpow_le_rpow (integral_nonneg fun ξ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) p)
      hj_sqrt (by positivity : 0 ≤ 1 / p)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hS_int_nn, ← Real.rpow_mul hS_int_nn,
      mul_comm]
  linarith [hM_le_add.trans hadd.2]

/-- Base-level `L^p` bound over `T n₀` with `|T n₀| ≤ 2^(2^n₀) ≤ 4^p`. -/
private lemma finset_base_level_lp_le [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} {p : ℝ} (hp : 1 ≤ p)
    {T₀ : Finset (Matrix m k ℝ)} (hT₀_ne : T₀.Nonempty) (hT₀_sub : (T₀ : Set (Matrix m k ℝ)) ⊆ F)
    (hcard : (T₀.card : ℝ) ≤ (4 : ℝ) ^ p) :
    Integrable (fun q : (k → ℝ) × (k → ℝ) ↦
        (T₀.sup' hT₀_ne fun C ↦ |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|) ^ p)
      ((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1)) ∧
    (∫ q : (k → ℝ) × (k → ℝ),
        (T₀.sup' hT₀_ne fun C ↦ |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|) ^ p
        ∂((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : k ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      16 * Real.sqrt p * matrixOpRadius (F : Set (Matrix m k ℝ)) *
          matrixFrobRadius (F : Set (Matrix m k ℝ)) +
        64 * p * matrixOpRadius (F : Set (Matrix m k ℝ)) ^ 2 := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  set dF := matrixFrobRadius (F : Set (Matrix m k ℝ))
  set d₂ := matrixOpRadius (F : Set (Matrix m k ℝ))
  set Z₀ : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦ T₀.sup' hT₀_ne fun C ↦
    |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|
  have hp0 : 0 < p := by linarith
  have hdF_nn : 0 ≤ dF := matrixFrobRadius_nonneg _
  have hd₂_nn : 0 ≤ d₂ := matrixOpRadius_nonneg _
  have hF_bdd : Bornology.IsBounded (F : Set (Matrix m k ℝ)) := F.finite_toSet.isBounded
  have hZ₀_nn : ∀ q, 0 ≤ Z₀ q := fun _ ↦ sup'_nonneg hT₀_ne fun _ _ ↦ abs_nonneg _
  have hZ₀_int : Integrable (fun q ↦ Z₀ q ^ p) (μ.prod μ) :=
    (decoupling_finset_real_gaussianChaos_lp_le (F := T₀) hT₀_ne hp).2.1
  refine ⟨hZ₀_int, ?_⟩
  have hraw : ∫ q, Z₀ q ^ p ∂(μ.prod μ) ≤
      (T₀.card : ℝ) * (4 * Real.sqrt p * d₂ * dF + 16 * p * d₂ ^ 2) ^ p := by
    calc ∫ q, Z₀ q ^ p ∂(μ.prod μ)
        ≤ ∫ q, ∑ C ∈ T₀,
            |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p ∂(μ.prod μ) :=
          integral_mono hZ₀_int
            (integrable_finsetSum T₀ fun C _ ↦ (single_matrix_decoupled_lp_le C hp).1) fun q ↦ by
              obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_sup' hT₀_ne
                (fun C ↦ |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|)
              change Z₀ q ^ p ≤ _; rw [show Z₀ q = _ from hCeq]
              exact Finset.single_le_sum
                (f := fun C ↦ |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p)
                (fun _ _ ↦ by positivity) hC
      _ = ∑ C ∈ T₀, ∫ q,
            |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p ∂(μ.prod μ) :=
          integral_finsetSum _ fun C _ ↦ (single_matrix_decoupled_lp_le C hp).1
      _ ≤ (T₀.card : ℝ) * (4 * Real.sqrt p * d₂ * dF + 16 * p * d₂ ^ 2) ^ p := by
          refine (Finset.sum_le_sum
            (g := fun _ ↦ (4 * Real.sqrt p * d₂ * dF + 16 * p * d₂ ^ 2) ^ p)
            fun C hC ↦ rpow_le_of_rpow_inv_le (integral_nonneg fun _ ↦ by positivity) hp0 <|
              (single_matrix_decoupled_lp_le C hp).2.trans ?_).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
          have h1 := mul_le_mul (l2_opNorm_le_matrixOpRadius hF_bdd (hT₀_sub hC))
            (matrixFrobNorm_le_matrixFrobRadius hF_bdd (hT₀_sub hC))
            (Matrix.matrixFrobNorm_nonneg C) hd₂_nn
          have h2 := pow_le_pow_left₀ (norm_nonneg C)
            (l2_opNorm_le_matrixOpRadius hF_bdd (hT₀_sub hC)) 2
          nlinarith [Real.sqrt_nonneg p]
  have hcard_le : (T₀.card : ℝ) ^ (1 / p) ≤ 4 := by
    have h3 := Real.rpow_le_rpow (by positivity) hcard (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at h3
  have h1 := Real.rpow_le_rpow (integral_nonneg fun q ↦ Real.rpow_nonneg (hZ₀_nn q) p) hraw
    (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring))

/-- Construct near-optimal admissible sequence, base level `n₀` (`p ≤ 2^n₀ ≤ 2p`), closest-point
projections `proj`, and terminal level `N ≥ n₀` with `proj N A = A` on `F`. -/
private lemma exists_admissible_chaining_levels [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ (T : ℕ → Finset (Matrix m k ℝ)) (n₀ N : ℕ) (proj : ℕ → Matrix m k ℝ → Matrix m k ℝ),
      IsAdmissibleSeq (F : Set (Matrix m k ℝ)) T ∧
      (∀ A ∈ F, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ B ∈ T n, ENNReal.ofReal ‖A - B‖) ≤
          ENNReal.ofReal (gammaFunctional 2 (F : Set (Matrix m k ℝ)) matrixOpDist + ε)) ∧
      p ≤ (2 : ℝ) ^ n₀ ∧ ((T n₀).card : ℝ) ≤ (4 : ℝ) ^ p ∧ n₀ ≤ N ∧
      (∀ n, ∀ A ∈ F, proj n A ∈ T n) ∧
      (∀ n, ∀ A ∈ F, ∀ B ∈ T n, ‖A - proj n A‖ ≤ ‖A - B‖) ∧
      (∀ A ∈ F, proj N A = A) := by
  classical
  set γ₂ := gammaFunctional 2 (F : Set (Matrix m k ℝ)) matrixOpDist
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  obtain ⟨T, hT, hT_sum⟩ := exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hF)
    (ennrealGamma_finset_ne_top 2 F fun A _ ↦ matrixOpDist_self A) hε
  have hT_sum' : ∀ A ∈ F, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
      (⨅ B ∈ T n, ENNReal.ofReal ‖A - B‖) ≤ ENNReal.ofReal (γ₂ + ε) := fun A hA ↦ by
    simpa only [matrixOpDist_def] using hT_sum A (Finset.mem_coe.mpr hA)
  have h_ex : ∃ n : ℕ, p ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt p
    exact ⟨n, hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
  set n₀ := Nat.find h_ex
  have hn₀_le : (2 : ℝ) ^ n₀ ≤ 2 * p := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
    · rw [h0, pow_zero]; linarith
    · have hlt : (2 : ℝ) ^ (n₀ - 1) < p :=
        not_le.mp (Nat.find_min h_ex (Nat.sub_lt hpos zero_lt_one))
      rw [← Nat.sub_add_cancel hpos, pow_succ]; linarith
  have hcard_T₀ : ((T n₀).card : ℝ) ≤ (4 : ℝ) ^ p := by
    refine (show ((T n₀).card : ℝ) ≤ (2 : ℝ) ^ (2 ^ n₀) by exact_mod_cast hT.card_le n₀).trans ?_
    rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n₀), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hn₀_le)
  have hproj_ex : ∀ n : ℕ, ∀ A : Matrix m k ℝ, ∃ B ∈ T n, ∀ C ∈ T n, ‖A - B‖ ≤ ‖A - C‖ :=
    fun n A ↦ Finset.exists_min_image (T n) (fun C ↦ ‖A - C‖) (hT.nonempty n)
  let proj : ℕ → Matrix m k ℝ → Matrix m k ℝ := fun n A ↦ (hproj_ex n A).choose
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → δ ≤ ‖A - B‖ := by
    let pairs := (F ×ˢ F).filter (fun ab ↦ ab.1 ≠ ab.2)
    by_cases hp_ne : pairs.Nonempty
    · obtain ⟨ab, hab, hmin⟩ := Finset.exists_min_image pairs (fun q ↦ ‖q.1 - q.2‖) hp_ne
      exact ⟨‖ab.1 - ab.2‖, norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hab).2),
        fun A hA B hB hAB ↦
          hmin (A, B) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hAB⟩)⟩
    · exact ⟨1, zero_lt_one, fun A hA B hB hAB ↦ False.elim (hp_ne ⟨(A, B),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hAB⟩⟩)⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (((γ₂ + ε) / δ) ^ 2 + 1)
  refine ⟨T, n₀, max n₀ K, proj, hT, hT_sum', Nat.find_spec h_ex, hcard_T₀, le_max_left _ _,
    fun n A _ ↦ (hproj_ex n A).choose_spec.1, fun n A _ ↦ (hproj_ex n A).choose_spec.2,
    fun A hAF ↦ ?_⟩
  set N := max n₀ K
  have hterm := (le_tsum _ N).trans (hT_sum' A hAF)
  rw [le_antisymm (iInf₂_le (proj N A) (hproj_ex N A).choose_spec.1)
      (le_iInf₂ fun B hB ↦ ENNReal.ofReal_le_ofReal ((hproj_ex N A).choose_spec.2 B hB)),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hterm
  have h2N : (γ₂ + ε) / δ < (2 : ℝ) ^ ((N : ℝ) / 2) := by
    have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right n₀ K
    have hlt_pow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    have hpow_sq : ((2 : ℝ) ^ ((N : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ N := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
        Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    nlinarith [show (0 : ℝ) ≤ (γ₂ + ε) / δ by positivity,
      show (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) by positivity]
  by_contra hne
  have hge := hδ A hAF (proj N A) (Finset.mem_coe.mp (hT.subset N (hproj_ex N A).choose_spec.1))
    (Ne.symm hne)
  nlinarith [(div_lt_iff₀ hδ_pos).mp h2N, show (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) by positivity]

/-- Abstract `L^p` triangle inequality for `f ≤ g₀ + (g₁ + g₂)`. -/
private lemma lp_le_of_add3 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {f g₀ g₁ g₂ : Ω → ℝ} {B₀ B₁ B₂ : ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg₀_nn : ∀ ω, 0 ≤ g₀ ω) (hg₁_nn : ∀ ω, 0 ≤ g₁ ω)
    (hg₂_nn : ∀ ω, 0 ≤ g₂ ω) (hg₀_m : AEStronglyMeasurable g₀ ν)
    (hg₁_m : AEStronglyMeasurable g₁ ν) (hg₂_m : AEStronglyMeasurable g₂ ν)
    (hf_int : Integrable (fun ω ↦ f ω ^ p) ν) (hg₀_int : Integrable (fun ω ↦ g₀ ω ^ p) ν)
    (hg₁_int : Integrable (fun ω ↦ g₁ ω ^ p) ν) (hg₂_int : Integrable (fun ω ↦ g₂ ω ^ p) ν)
    (hsplit : ∀ ω, f ω ≤ g₀ ω + (g₁ ω + g₂ ω))
    (hB₀ : (∫ ω, g₀ ω ^ p ∂ν) ^ (1 / p) ≤ B₀) (hB₁ : (∫ ω, g₁ ω ^ p ∂ν) ^ (1 / p) ≤ B₁)
    (hB₂ : (∫ ω, g₂ ω ^ p ∂ν) ^ (1 / p) ≤ B₂) :
    (∫ ω, f ω ^ p ∂ν) ^ (1 / p) ≤ B₀ + (B₁ + B₂) := by
  have hp0 : 0 < p := by linarith
  have h12 := TauCeti.lp_integral_add_le hp hg₁_nn hg₂_nn hg₁_m hg₂_m hg₁_int hg₂_int
  have h012 := TauCeti.lp_integral_add_le hp hg₀_nn (fun ω ↦ add_nonneg (hg₁_nn ω) (hg₂_nn ω))
    hg₀_m (hg₁_m.add hg₂_m) hg₀_int h12.1
  have hf_le : (∫ ω, f ω ^ p ∂ν) ^ (1 / p) ≤ (∫ ω, (g₀ ω + (g₁ ω + g₂ ω)) ^ p ∂ν) ^ (1 / p) :=
    Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) p)
      (integral_mono hf_int h012.1 fun ω ↦ Real.rpow_le_rpow (hf_nn ω) (hsplit ω) hp0.le)
      (by positivity)
  exact hf_le.trans <| h012.2.trans <| add_le_add hB₀ (h12.2.trans (add_le_add hB₁ hB₂))

/-- Pointwise telescoping decomposition of the decoupled bilinear form along projections `proj`. -/
private lemma finset_decoupled_telescope_le
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {T₀ : Finset (Matrix m k ℝ)} (hT₀ : T₀.Nonempty)
    {n₀ N : ℕ} (hN : n₀ ≤ N) (proj : ℕ → Matrix m k ℝ → Matrix m k ℝ)
    (hproj_mem : ∀ A ∈ F, proj n₀ A ∈ T₀) (hprojN : ∀ A ∈ F, proj N A = A)
    (q : (k → ℝ) × (k → ℝ)) :
    (F.sup' hF fun A ↦ |⟪WithLp.toLp 2 (A.mulVec q.1), WithLp.toLp 2 (A.mulVec q.2)⟫|) ≤
      (T₀.sup' hT₀ fun C ↦ |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|) +
      ((F.sup' hF fun A ↦ |∑ n ∈ Finset.Ico n₀ N,
          ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
            WithLp.toLp 2 ((proj (n + 1) A).mulVec q.2)⟫|) +
        (F.sup' hF fun A ↦ |∑ n ∈ Finset.Ico n₀ N,
          ⟪WithLp.toLp 2 ((proj n A).mulVec q.1),
            WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.2)⟫|)) := by
  refine Finset.sup'_le hF _ fun A hAF ↦ ?_
  set a₀ := ⟪WithLp.toLp 2 ((proj n₀ A).mulVec q.1), WithLp.toLp 2 ((proj n₀ A).mulVec q.2)⟫
  set a₁ := ∑ n ∈ Finset.Ico n₀ N,
    ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
      WithLp.toLp 2 ((proj (n + 1) A).mulVec q.2)⟫
  set a₂ := ∑ n ∈ Finset.Ico n₀ N,
    ⟪WithLp.toLp 2 ((proj n A).mulVec q.1),
      WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.2)⟫
  have htel : ⟪WithLp.toLp 2 (A.mulVec q.1), WithLp.toLp 2 (A.mulVec q.2)⟫ = a₀ + a₁ + a₂ := by
    have hsum := Finset.sum_Ico_sub (f := fun n ↦
      ⟪WithLp.toLp 2 ((proj n A).mulVec q.1), WithLp.toLp 2 ((proj n A).mulVec q.2)⟫) hN
    rw [hprojN A hAF] at hsum
    have hsum2 : ∑ n ∈ Finset.Ico n₀ N,
        (⟪WithLp.toLp 2 ((proj (n + 1) A).mulVec q.1),
            WithLp.toLp 2 ((proj (n + 1) A).mulVec q.2)⟫ -
          ⟪WithLp.toLp 2 ((proj n A).mulVec q.1),
            WithLp.toLp 2 ((proj n A).mulVec q.2)⟫) = a₁ + a₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsub : ∀ v : k → ℝ, WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec v) =
          WithLp.toLp 2 ((proj (n + 1) A).mulVec v) - WithLp.toLp 2 ((proj n A).mulVec v) :=
        fun v ↦ by ext i; simp [Matrix.sub_mulVec]
      rw [hsub q.1, hsub q.2, inner_sub_left, inner_sub_right]; ring
    linarith
  rw [htel]
  have h0 := Finset.le_sup' (f := fun C ↦
    |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|) (hproj_mem A hAF)
  have h1 := Finset.le_sup' (f := fun B ↦ |∑ n ∈ Finset.Ico n₀ N,
    ⟪WithLp.toLp 2 ((proj (n + 1) B - proj n B).mulVec q.1),
      WithLp.toLp 2 ((proj (n + 1) B).mulVec q.2)⟫|) hAF
  have h2 := Finset.le_sup' (f := fun B ↦ |∑ n ∈ Finset.Ico n₀ N,
    ⟪WithLp.toLp 2 ((proj n B).mulVec q.1),
      WithLp.toLp 2 ((proj (n + 1) B - proj n B).mulVec q.2)⟫|) hAF
  linarith [abs_add_le (a₀ + a₁) a₂, abs_add_le a₀ a₁]

/-- Fixed-`ε` generic chaining step before letting `ε ↓ 0` and bootstrapping `Sp`. -/
private lemma finset_real_gaussianChaos_lp_step [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    let μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
    let γ₂ := gammaFunctional 2 (F : Set (Matrix m k ℝ)) matrixOpDist
    let dF := matrixFrobRadius (F : Set (Matrix m k ℝ))
    let d₂ := matrixOpRadius (F : Set (Matrix m k ℝ))
    (∫ ξ : k → ℝ,
      (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p ∂μ) ^
        (1 / p) ≤
      144 * (γ₂ + ε) * (∫ ξ : k → ℝ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖) ^ p ∂μ) ^
        (1 / p) + 32 * Real.sqrt p * d₂ * dF + 128 * p * d₂ ^ 2 := by
  intro μ γ₂ dF d₂
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  obtain ⟨T, n₀, N, proj, hT, hT_sum', hn₀_ge, hcard_T₀, hN_ge, hproj_mem, hproj_min, hprojN⟩ :=
    exists_admissible_chaining_levels hF hp hε
  let Z₀ : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦ (T n₀).sup' (hT.nonempty n₀) fun C ↦
    |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫|
  let Z₁ : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦ F.sup' hF fun A ↦
    |∑ n ∈ Finset.Ico n₀ N,
      ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
        WithLp.toLp 2 ((proj (n + 1) A).mulVec q.2)⟫|
  let Z₂ : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦ F.sup' hF fun A ↦
    |∑ n ∈ Finset.Ico n₀ N,
      ⟪WithLp.toLp 2 ((proj n A).mulVec q.1),
        WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.2)⟫|
  let Z₂' : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦ F.sup' hF fun A ↦
    |∑ n ∈ Finset.Ico n₀ N,
      ⟪WithLp.toLp 2 ((proj (n + 1) A - proj n A).mulVec q.1),
        WithLp.toLp 2 ((proj n A).mulVec q.2)⟫|
  have hZ₀_cont : Continuous Z₀ := continuous_finset_sup' (hT.nonempty n₀) fun C _ ↦
    (((continuous_toLp_mulVec_real C).comp continuous_fst).inner
      ((continuous_toLp_mulVec_real C).comp continuous_snd)).abs
  have hZ₁_cont : Continuous Z₁ := continuous_finset_sup' hF fun A _ ↦
    (continuous_finset_sum' _ fun n _ ↦
      ((continuous_toLp_mulVec_real (proj (n + 1) A - proj n A)).comp continuous_fst).inner
        ((continuous_toLp_mulVec_real (proj (n + 1) A)).comp continuous_snd)).abs
  have hZ₂_cont : Continuous Z₂ := continuous_finset_sup' hF fun A _ ↦
    (continuous_finset_sum' _ fun n _ ↦
      ((continuous_toLp_mulVec_real (proj n A)).comp continuous_fst).inner
        ((continuous_toLp_mulVec_real (proj (n + 1) A - proj n A)).comp continuous_snd)).abs
  have hZ₀_bound : Integrable (fun q ↦ Z₀ q ^ p) (μ.prod μ) ∧
      (∫ q, Z₀ q ^ p ∂(μ.prod μ)) ^ (1 / p) ≤ 16 * Real.sqrt p * d₂ * dF + 64 * p * d₂ ^ 2 :=
    finset_base_level_lp_le hp (hT.nonempty n₀) (hT.subset n₀) hcard_T₀
  have hZ₁_bound : Integrable (fun q ↦ Z₁ q ^ p) (μ.prod μ) ∧
      (∫ q, Z₁ q ^ p ∂(μ.prod μ)) ^ (1 / p) ≤ 36 * (γ₂ + ε) *
        (∫ ξ : k → ℝ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖) ^ p ∂μ) ^ (1 / p) :=
    finset_tail_chaining_lp_le hF hp hT (by positivity) hT_sum'
      n₀ N hn₀_ge proj hproj_mem hproj_min (fun B _ ↦ B) (fun _ hB _ _ ↦ hB)
  have hZ₂'_bound : Integrable (fun q ↦ Z₂' q ^ p) (μ.prod μ) ∧
      (∫ q, Z₂' q ^ p ∂(μ.prod μ)) ^ (1 / p) ≤ 36 * (γ₂ + ε) *
        (∫ ξ : k → ℝ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖) ^ p ∂μ) ^ (1 / p) :=
    finset_tail_chaining_lp_le hF hp hT (by positivity) hT_sum'
      n₀ N hn₀_ge proj hproj_mem hproj_min (fun _ C ↦ C) (fun _ _ _ hC ↦ hC)
  have hZ₂_eq_swap : ∀ q : (k → ℝ) × (k → ℝ), Z₂ q = Z₂' q.swap := fun q ↦
    Finset.sup'_congr hF rfl fun _ _ ↦
      congrArg abs (Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
  have hswap_mp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hZ₂_int : Integrable (fun q ↦ Z₂ q ^ p) (μ.prod μ) :=
    ((hswap_mp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
      hZ₂'_bound.1).congr (ae_of_all _ fun q ↦ by simp only [Function.comp_def, hZ₂_eq_swap])
  have hZ₂_lp : (∫ q, Z₂ q ^ p ∂(μ.prod μ)) ^ (1 / p) ≤ 36 * (γ₂ + ε) *
      (∫ ξ : k → ℝ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖) ^ p ∂μ) ^ (1 / p) := by
    rw [show ∫ q, Z₂ q ^ p ∂(μ.prod μ) = ∫ q, Z₂' q ^ p ∂(μ.prod μ) by
      simpa only [Function.comp_def, ← hZ₂_eq_swap] using
        hswap_mp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (fun q ↦ Z₂' q ^ p)]
    exact hZ₂'_bound.2
  have hdec := decoupling_finset_real_gaussianChaos_lp_le hF hp
  have hlp := lp_le_of_add3 hp
    (fun _ ↦ sup'_nonneg hF fun _ _ ↦ abs_nonneg _)
    (fun _ ↦ sup'_nonneg (hT.nonempty n₀) fun _ _ ↦ abs_nonneg _)
    (fun _ ↦ sup'_nonneg hF fun _ _ ↦ abs_nonneg _)
    (fun _ ↦ sup'_nonneg hF fun _ _ ↦ abs_nonneg _)
    hZ₀_cont.aestronglyMeasurable hZ₁_cont.aestronglyMeasurable hZ₂_cont.aestronglyMeasurable
    hdec.2.1 hZ₀_bound.1 hZ₁_bound.1 hZ₂_int
    (fun q ↦ finset_decoupled_telescope_le hF (hT.nonempty n₀) hN_ge proj (hproj_mem n₀) hprojN q)
    hZ₀_bound.2 hZ₁_bound.2 hZ₂_lp
  exact hdec.2.2.trans <| (mul_le_mul_of_nonneg_left hlp zero_le_two).trans_eq (by ring)

/-- **Finite-set real `L^p` Gaussian chaos bootstrap (Krahmer–Mendelson–Rauhut 2014)**:
for any finite nonempty set `F` of real `m × k` matrices and any `p ≥ 1`,
`(𝔼[sup_{A ∈ F} |‖A ξ‖₂² - ‖A‖_F²|^p])^(1/p) ≤ 21000 E + 64 √p V + 256 p U`,
where `E = γ₂(γ₂ + d_F) + d_F d₂`, `V = d₂(γ₂ + d_F)`, and `U = d₂²`. -/
theorem finset_real_gaussianChaos_lp_le [DecidableEq k]
    {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty) {p : ℝ} (hp : 1 ≤ p) :
    let μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
    let γ₂ := gammaFunctional 2 (F : Set (Matrix m k ℝ)) matrixOpDist
    let dF := matrixFrobRadius (F : Set (Matrix m k ℝ))
    let d₂ := matrixOpRadius (F : Set (Matrix m k ℝ))
    let E := γ₂ * (γ₂ + dF) + dF * d₂
    let V := d₂ * (γ₂ + dF)
    let U := d₂ ^ 2
    (∫ ξ : k → ℝ,
      (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p ∂μ) ^
        (1 / p) ≤
      21000 * E + 64 * Real.sqrt p * V + 256 * p * U := by
  intro μ γ₂ dF d₂ E V U
  set Sp : ℝ := (∫ ξ, (F.sup' hF fun A ↦
    |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p ∂μ) ^ (1 / p)
  set Mp : ℝ := (∫ ξ, (F.sup' hF fun A ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖) ^ p ∂μ) ^ (1 / p)
  have hSp_nn : 0 ≤ Sp := Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (sup'_nonneg hF fun _ _ ↦ abs_nonneg _) p) _
  have hMp_nn : 0 ≤ Mp := Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (sup'_nonneg hF fun _ _ ↦ norm_nonneg _) p) _
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  have hdF_nn : 0 ≤ dF := matrixFrobRadius_nonneg _
  have hd₂_nn : 0 ≤ d₂ := matrixOpRadius_nonneg _
  have hMp_le : Mp ≤ dF + Real.sqrt Sp := finset_sup_norm_lp_le hF hp
  have hS_boot : Sp ≤ 144 * γ₂ * Mp + 32 * Real.sqrt p * d₂ * dF + 128 * p * d₂ ^ 2 := by
    by_contra hgt; push Not at hgt
    set δ := Sp - (144 * γ₂ * Mp + 32 * Real.sqrt p * d₂ * dF + 128 * p * d₂ ^ 2)
    have hδ : 0 < δ := by linarith
    have hb := finset_real_gaussianChaos_lp_step hF hp (show 0 < δ / (288 * (Mp + 1)) by positivity)
    dsimp only at hb
    have hsmall : 144 * (δ / (288 * (Mp + 1))) * Mp < δ := by
      rw [show 144 * (δ / (288 * (Mp + 1))) * Mp = δ * (Mp / (2 * (Mp + 1))) by field_simp; ring]
      nlinarith [(div_lt_one (by linarith : 0 < 2 * (Mp + 1))).mpr
        (by linarith : Mp < 2 * (Mp + 1))]
    linarith
  have hamgm : 144 * γ₂ * Real.sqrt Sp ≤ Sp / 2 + 10368 * γ₂ ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt Sp - 144 * γ₂), Real.sq_sqrt hSp_nn]
  have hhalf : Sp / 2 ≤ 144 * γ₂ * dF + 10368 * γ₂ ^ 2 +
      32 * Real.sqrt p * d₂ * dF + 128 * p * d₂ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hMp_le (show 0 ≤ 144 * γ₂ by positivity)]
  have hE_eq : E = γ₂ ^ 2 + γ₂ * dF + dF * d₂ := by dsimp only [E]; ring
  have hV_eq : V = d₂ * γ₂ + d₂ * dF := by dsimp only [V]; ring
  nlinarith [show 0 ≤ γ₂ ^ 2 by positivity, show 0 ≤ γ₂ * dF by positivity,
    show 0 ≤ dF * d₂ by positivity, show 0 ≤ Real.sqrt p * (d₂ * γ₂) by positivity]

end RealChaosLp

/-! ### 2. Bounded-Set Finiteness, Measurability, and Real Exponential Tail Bounds -/

section RealChaosTail

private lemma exists_dense_seq_in_matrix_set {𝕜 m k : Type*} [RCLike 𝕜] [Finite m] [Finite k]
    {𝒜 : Set (Matrix m k 𝕜)} (h𝒜 : 𝒜.Nonempty) :
    ∃ f : ℕ → Matrix m k 𝕜, (∀ n, f n ∈ 𝒜) ∧ 𝒜 ⊆ closure (Set.range f) := by
  classical
  have := Fintype.ofFinite m; have := Fintype.ofFinite k
  have : ProperSpace (Matrix m k 𝕜) := FiniteDimensional.proper 𝕜 (Matrix m k 𝕜)
  have : Nonempty ↥𝒜 := ⟨⟨h𝒜.choose, h𝒜.choose_spec⟩⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥𝒜)
  obtain ⟨g, hg⟩ := hD_count.exists_eq_range hD_dense.nonempty
  refine ⟨fun n ↦ (g n : Matrix m k 𝕜), fun n ↦
      (g n).property, fun A hA ↦ Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨A, hA⟩) ε hε
  rw [hg] at hyD; obtain ⟨n, rfl⟩ := hyD; exact ⟨(g n : Matrix m k 𝕜), ⟨n, rfl⟩, hy_dist⟩

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]

/-- On any bounded set of matrices `𝒜 ⊆ Matrix m k 𝕜`, the extended generic chaining functional
`ennrealGamma 2 𝒜 matrixOpDist` is finite. -/
theorem ennrealGamma_two_matrixOpDist_ne_top [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) :
    ennrealGamma 2 𝒜 (fun A B ↦ ENNReal.ofReal (matrixOpDist A B)) ≠ ⊤ := by
  let hns : NormedSpace ℝ (Matrix m k 𝕜) :=
    { norm_smul_le := fun r A ↦ by
        have hsm : r • A = ((r : 𝕜)) • A := by
          ext i j; simp [Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
        rw [hsm, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs] }
  have hfd : @FiniteDimensional ℝ (Matrix m k 𝕜) _ _ hns.toModule :=
    FiniteDimensional.trans ℝ 𝕜 (Matrix m k 𝕜)
  obtain ⟨r, hsub⟩ := hbdd.subset_closedBall (0 : Matrix m k 𝕜)
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  have hr : 0 ≤ r :=
    (norm_nonneg A₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hA₀)
  have hle1 : ennrealGamma 2 𝒜 (fun A B ↦ ENNReal.ofReal (matrixOpDist A B)) ≤
      ennrealGamma 1 𝒜 (fun A B ↦ ENNReal.ofReal ‖A - B‖) := by
    rw [ennrealGamma_of_nonempty ⟨A₀, hA₀⟩, ennrealGamma_of_nonempty ⟨A₀, hA₀⟩]
    refine iInf₂_mono fun S _ ↦ iSup₂_mono fun A _ ↦ tsum_le_tsum fun n ↦ ?_
    simp only [matrixOpDist_def]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))) _
  exact ne_top_of_le_ne_top
    (@ennrealGamma_one_ne_top_of_subset_closedBall (Matrix m k 𝕜) _ hns hfd r hr 𝒜 hsub) hle1

/-- Lipschitz pushforward bridge for `γ₂(·, d_op)`: if `f : α → Matrix m k 𝕜` satisfies
`‖f x - f y‖ ≤ L * d x y` on `T` with `0 ≤ L` and finite `ennrealGamma 2 T d`, then
`gammaFunctional 2 (f '' T) matrixOpDist ≤ L * gammaFunctional 2 T d`.
Combines directly with `gammaFunctional_two_le_integral_sSup_weighted` in
`PaperLib.Probability.GenericChaining.MajorizingMeasure`. -/
theorem gammaFunctional_two_matrixOpDist_image_le {α : Type*} [DecidableEq k]
    {T : Set α} {d : α → α → ℝ} {f : α → Matrix m k 𝕜} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ L * d x y)
    (hfin : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤) :
    gammaFunctional 2 (f '' T) matrixOpDist ≤ L * gammaFunctional 2 T d :=
  gammaFunctional_image_le hL (fun x hx y hy ↦ by simpa [matrixOpDist_def] using hf x hx y hy) hfin

private lemma continuous_chaos_at_matrix (ξ : k → 𝕜) :
    Continuous (fun A : Matrix m k 𝕜 ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) :=
  ((((EuclideanSpace.equiv m 𝕜).symm.continuous.comp <| continuous_pi fun i ↦ by
      change Continuous (fun A : Matrix m k 𝕜 ↦ ∑ j : k, A i j * ξ j); fun_prop).norm.pow 2).sub
    (Matrix.continuous_matrixFrobNorm.pow 2)).abs

private lemma continuous_chaos_at_vec (A : Matrix m k 𝕜) :
    Continuous (fun ξ : k → 𝕜 ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) :=
  ((((EuclideanSpace.equiv m 𝕜).symm.continuous.comp <| continuous_pi fun i ↦ by
      change Continuous (fun ξ : k → 𝕜 ↦ ∑ j : k, A i j * ξ j); fun_prop).norm.pow 2).sub
    continuous_const).abs

private lemma tendsto_finset_chaos_sup [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) {f : ℕ → Matrix m k 𝕜}
    (hf_mem : ∀ n, f n ∈ 𝒜) (hf_dense : 𝒜 ⊆ closure (Set.range f)) (ξ : k → 𝕜) :
    let F : ℕ → Finset (Matrix m k 𝕜) := fun N ↦ by
      classical exact (Finset.range (N + 1)).image f
    let hFne : ∀ N, (F N).Nonempty := fun N ↦ by
      classical exact ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
    Tendsto (fun N ↦ (F N).sup' (hFne N) fun A ↦
        |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|)
      atTop (𝓝 (matrixChaosSup 𝒜 ξ)) := by
  classical
  intro F hFne
  set φ : Matrix m k 𝕜 → ℝ :=
    fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|
  have hS_le : ∀ N, (F N).sup' (hFne N) φ ≤ matrixChaosSup 𝒜 ξ := fun N ↦
    Finset.sup'_le (hFne N) _ fun A hA ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hA
      exact abs_norm_sq_sub_frob_le_matrixChaosSup hbdd (hf_mem n) ξ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_gt⟩ := (lt_csSup_iff (bddAbove_chaos_image hbdd ξ)
    ⟨φ (f 0), f 0, hf_mem 0, rfl⟩).mp
    (show matrixChaosSup 𝒜 ξ - ε < sSup (φ '' 𝒜) by rw [← matrixChaosSup_def]; linarith)
  obtain ⟨_, ⟨hgt, ⟨n, rfl⟩⟩⟩ := mem_closure_iff.mp (hf_dense hA) _
    (isOpen_Ioi.preimage (continuous_chaos_at_matrix ξ)) hA_gt
  refine ⟨n, fun N hN ↦ ?_⟩
  have hge := lt_of_lt_of_le hgt (Finset.le_sup' (s := F N) (f := φ)
    (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hS_le N))]; linarith

/-- For any bounded set of matrices `𝒜 ⊆ Matrix m k 𝕜`, the chaos supremum
`ξ ↦ matrixChaosSup 𝒜 ξ` is Borel measurable. -/
theorem measurable_matrixChaosSup [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) :
    Measurable (matrixChaosSup 𝒜) := by
  classical
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · rw [show matrixChaosSup (∅ : Set (Matrix m k 𝕜)) = fun _ ↦ 0 from funext matrixChaosSup_empty]
    exact measurable_const
  obtain ⟨f, hf_mem, hf_dense⟩ := exists_dense_seq_in_matrix_set h𝒜
  let F : ℕ → Finset (Matrix m k 𝕜) := fun N ↦ (Finset.range (N + 1)).image f
  have hFne : ∀ N, (F N).Nonempty := fun N ↦
    ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
  exact measurable_of_tendsto_metrizable (f := fun N ξ ↦ (F N).sup' (hFne N) fun A ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|)
    (fun N ↦ (continuous_finset_sup' (hFne N) fun A _ ↦ continuous_chaos_at_vec A).measurable)
    (tendsto_pi_nhds.mpr fun ξ ↦ tendsto_finset_chaos_sup hbdd hf_mem hf_dense ξ)

private lemma matrixChaosSup_eq_zero_of_opRadius_eq_zero [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) (hd₂0 : matrixOpRadius 𝒜 = 0) (ξ : k → 𝕜) :
    matrixChaosSup 𝒜 ξ = 0 := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · exact matrixChaosSup_empty ξ
  refine le_antisymm ((matrixChaosSup_le_iff h𝒜 hbdd ξ).mpr fun A hA ↦ ?_)
    (matrixChaosSup_nonneg 𝒜 ξ)
  have hA0 : A = 0 := norm_eq_zero.mp <|
    le_antisymm ((l2_opNorm_le_matrixOpRadius hbdd hA).trans hd₂0.le) (norm_nonneg A)
  subst hA0; simp

private lemma matrixOpRadius_le_matrixFrobRadius [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (h𝒜 : 𝒜.Nonempty) (hbdd : Bornology.IsBounded 𝒜) :
    matrixOpRadius 𝒜 ≤ matrixFrobRadius 𝒜 :=
  (matrixOpRadius_le_iff h𝒜 hbdd).mpr fun A hA ↦
    (Matrix.l2_opNorm_le_matrixFrobNorm A).trans (matrixFrobNorm_le_matrixFrobRadius hbdd hA)

private lemma nonempty_of_matrixOpRadius_pos [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (h : 0 < matrixOpRadius 𝒜) : 𝒜.Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty.mp hne, matrixOpRadius_empty] at h; linarith

/-- Convert an `L^p` moment bound `(𝔼[Z^p])^(1/p) ≤ A + B √p + C p` (for all `p ≥ 1`) into an
exponential tail inequality via Markov's inequality at the optimal exponent `p₀`. -/
private lemma measureReal_ge_of_lp_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {A B C t : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (ht : 0 < t)
    (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_lp : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ Z ω ^ p) μ ∧
      (∫ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤ A + B * Real.sqrt p + C * p) :
    μ.real {ω | Real.exp 1 * A + t ≤ Z ω} ≤
      2 * Real.exp (-(1 / 2 : ℝ) *
        min (t ^ 2 / (4 * Real.exp 1 ^ 2 * B ^ 2)) (t / (2 * Real.exp 1 * C))) := by
  set e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  set p₀ : ℝ := min (t ^ 2 / (4 * e ^ 2 * B ^ 2)) (t / (2 * e * C))
  by_cases hp1 : 1 ≤ p₀
  · have hp0 : 0 < p₀ := by linarith
    have hlp := hZ_lp p₀ hp1
    have hB_le : B * Real.sqrt p₀ ≤ t / (2 * e) := by
      have hsq : Real.sqrt p₀ ≤ t / (2 * e * B) := (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq <|
        by rw [show t ^ 2 / (4 * e ^ 2 * B ^ 2) = (t / (2 * e * B)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (by field_simp [hB.ne'])
    have hC_le : C * p₀ ≤ t / (2 * e) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
    have hmom_le : (∫ ω, Z ω ^ p₀ ∂μ) ^ (1 / p₀) ≤ (e * A + t) / e := by
      have hrew : (e * A + t) / e = A + t / (2 * e) + t / (2 * e) := by
        field_simp [he_pos.ne']; ring
      linarith [hlp.2]
    have hthr_pos : 0 < e * A + t := by positivity
    have hpow_le := rpow_le_of_rpow_inv_le
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p₀) hp0 hmom_le
    have hsub : {ω | e * A + t ≤ Z ω} ⊆ {ω | (e * A + t) ^ p₀ ≤ Z ω ^ p₀} :=
      fun _ hω ↦ Real.rpow_le_rpow hthr_pos.le hω hp0.le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p₀) hlp.1 ((e * A + t) ^ p₀)
    have hdiv : μ.real {ω | e * A + t ≤ Z ω} ≤ Real.exp (-p₀) := by
      have h1 := ((mul_le_mul_of_nonneg_left (measureReal_mono hsub)
        (by positivity)).trans hmarkov).trans hpow_le
      rw [Real.div_rpow hthr_pos.le he_pos.le, div_eq_mul_inv,
        show e ^ p₀ = Real.exp p₀ by simp [e, Real.rpow_def_of_pos he_pos], ← Real.exp_neg] at h1
      exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hthr_pos p₀)
    linarith [Real.exp_le_exp.mpr (by linarith : -p₀ ≤ -(1 / 2 : ℝ) * p₀),
      Real.exp_pos (-(1 / 2 : ℝ) * p₀)]
  · push Not at hp1
    have he4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ),
        lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)]
    have h2 : (1 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; exact he4
    have hge1 : (1 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * p₀) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) * p₀)]
    exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans hge1

/-- **Krahmer–Mendelson–Rauhut (2014) exponential tail bound for real Gaussian chaos**:
for any bounded set `𝒜 ⊆ Matrix m k ℝ` and any `t > 0`,
`ℙ(sup_{A ∈ 𝒜} |‖A ξ‖₂² - ‖A‖_F²| ≥ 252000 E + t) ≤ 2 exp(-(1/5000000) min(t²/V², t/U))`,
where `γ₂ = gammaFunctional 2 𝒜 matrixOpDist`, `d_F = matrixFrobRadius 𝒜`,
`d₂ = matrixOpRadius 𝒜`, `E = γ₂(γ₂ + d_F) + d_F d₂`, `V = d₂(γ₂ + d_F)`, and `U = d₂²`.
Note: if `d₂ = 0` (i.e. `𝒜 ⊆ {0}`), then `matrixChaosSup 𝒜 ξ = 0 < 252000 E + t` identically,
so the left-hand side vanishes and the bound holds vacuously without division-by-zero issues;
whenever `𝒜` contains a nonzero matrix, both `V > 0` and `U > 0`. -/
theorem gaussianChaos_real_tail_le [DecidableEq k] {𝒜 : Set (Matrix m k ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) {t : ℝ} (ht : 0 < t) :
    let μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
    let γ₂ := gammaFunctional 2 𝒜 matrixOpDist
    let dF := matrixFrobRadius 𝒜
    let d₂ := matrixOpRadius 𝒜
    let E := γ₂ * (γ₂ + dF) + dF * d₂
    let V := d₂ * (γ₂ + dF)
    let U := d₂ ^ 2
    μ.real {ξ : k → ℝ | 252000 * E + t ≤ matrixChaosSup 𝒜 ξ} ≤
      2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U)) := by
  classical
  intro μ γ₂ dF d₂ E V U
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  have hdF_nn : 0 ≤ dF := matrixFrobRadius_nonneg _
  have hd₂_nn : 0 ≤ d₂ := matrixOpRadius_nonneg _
  have hE_nn : 0 ≤ E := by positivity
  rcases eq_or_lt_of_le hd₂_nn with hd₂0 | hd₂_pos
  · have hemp : {ξ : k → ℝ | 252000 * E + t ≤ matrixChaosSup 𝒜 ξ} = ∅ := by
      ext ξ
      simp only [matrixChaosSup_eq_zero_of_opRadius_eq_zero hbdd hd₂0.symm, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_le]; linarith
    rw [hemp, measureReal_empty]; positivity
  have h𝒜 : 𝒜.Nonempty := nonempty_of_matrixOpRadius_pos hd₂_pos
  have hd₂_le_dF : d₂ ≤ dF := matrixOpRadius_le_matrixFrobRadius h𝒜 hbdd
  have hV_pos : 0 < V := mul_pos hd₂_pos (by linarith)
  have hU_pos : 0 < U := sq_pos_of_pos hd₂_pos
  obtain ⟨f, hf_mem, hf_dense⟩ := exists_dense_seq_in_matrix_set h𝒜
  let F : ℕ → Finset (Matrix m k ℝ) := fun N ↦ (Finset.range (N + 1)).image f
  have hFne : ∀ N, (F N).Nonempty := fun N ↦
    ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
  have hFsub : ∀ N, (F N : Set (Matrix m k ℝ)) ⊆ 𝒜 := fun N A hA ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA); exact hf_mem n
  set S : ℕ → (k → ℝ) → ℝ := fun N ξ ↦
    (F N).sup' (hFne N) fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|
  have hS_mono : ∀ ξ, Monotone (fun N ↦ S N ξ) := fun ξ ↦ monotone_nat_of_le_succ fun N ↦
    Finset.sup'_le (hFne N) _ fun A hA ↦
      Finset.le_sup'
        (f := fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) <|
        Finset.image_subset_image (Finset.range_mono (Nat.le_succ _)) hA
  set R : ℝ := 2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U))
  have hfin_γ := ennrealGamma_two_matrixOpDist_ne_top hbdd
  have hN_bound : ∀ N : ℕ, μ.real {ξ | 252000 * E + t / 2 < S N ξ} ≤ R := by
    intro N
    set FN : Set (Matrix m k ℝ) := (F N : Set (Matrix m k ℝ))
    have hγN := gammaFunctional_mono_finset_subset (p := 2) (d := matrixOpDist) (hFsub N)
      (fun x _ y _ ↦ matrixOpDist_nonneg x y) (fun x _ y _ ↦ matrixOpDist_comm x y)
      (fun x _ y _ z _ ↦ matrixOpDist_triangle x y z) hfin_γ
    have hdFN : matrixFrobRadius FN ≤ dF :=
      (matrixFrobRadius_le_iff (Finset.coe_nonempty.mpr (hFne N)) (F N).finite_toSet.isBounded).mpr
        fun A hA ↦ matrixFrobNorm_le_matrixFrobRadius hbdd (hFsub N hA)
    have hd₂N : matrixOpRadius FN ≤ d₂ :=
      (matrixOpRadius_le_iff (Finset.coe_nonempty.mpr (hFne N)) (F N).finite_toSet.isBounded).mpr
        fun A hA ↦ l2_opNorm_le_matrixOpRadius hbdd (hFsub N hA)
    have hγN_nn := gammaFunctional_nonneg 2 FN matrixOpDist
    have hdFN_nn := matrixFrobRadius_nonneg FN
    have hd₂N_nn := matrixOpRadius_nonneg FN
    have hEN : gammaFunctional 2 FN matrixOpDist * (gammaFunctional 2 FN matrixOpDist +
        matrixFrobRadius FN) + matrixFrobRadius FN * matrixOpRadius FN ≤ 4 * E := by
      have h1 := mul_le_mul hγN (add_le_add hγN hdFN) (add_nonneg hγN_nn hdFN_nn) (by positivity)
      have h2 := mul_le_mul hdFN hd₂N hd₂N_nn hdF_nn
      dsimp only [E]; nlinarith [mul_nonneg hγ₂_nn hdF_nn, mul_nonneg hdF_nn hd₂_nn, sq_nonneg γ₂]
    have hVN : matrixOpRadius FN * (gammaFunctional 2 FN matrixOpDist + matrixFrobRadius FN) ≤
        2 * V := by
      have h1 := mul_le_mul hd₂N (add_le_add hγN hdFN) (add_nonneg hγN_nn hdFN_nn) hd₂_nn
      dsimp only [V]; nlinarith [mul_nonneg hd₂_nn hdF_nn]
    have hUN : matrixOpRadius FN ^ 2 ≤ U := pow_le_pow_left₀ hd₂N_nn hd₂N 2
    have htail := measureReal_ge_of_lp_bound (μ := μ) (Z := S N) (A := 84000 * E)
      (B := 128 * V) (C := 256 * U) (t := t / 2)
      (by positivity) (by positivity) (by positivity) (half_pos ht)
      (fun _ ↦ sup'_nonneg (hFne N) fun _ _ ↦ abs_nonneg _) fun p hp ↦
        ⟨integrable_finset_chaos_rpow (hFne N) hp, by
          have hbase := finset_real_gaussianChaos_lp_le (hFne N) hp
          dsimp only at hbase; nlinarith [Real.sqrt_nonneg p, show (0 : ℝ) ≤ p by linarith]⟩
    have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    refine (measureReal_mono fun ξ hξ ↦ by
      simp only [mem_ofPred_eq] at hξ ⊢; nlinarith).trans (htail.trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have he_sq : Real.exp 1 ^ 2 ≤ 9 := by nlinarith [Real.exp_pos 1]
    have hcmp1 : (1 / 5000000 : ℝ) * (t ^ 2 / V ^ 2) ≤
        (1 / 2 : ℝ) * ((t / 2) ^ 2 / (4 * Real.exp 1 ^ 2 * (128 * V) ^ 2)) := by
      have h1 : (t ^ 2 / V ^ 2) / 5000000 ≤ (t ^ 2 / V ^ 2) / (524288 * Real.exp 1 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h2 : (t ^ 2 / V ^ 2) / (524288 * Real.exp 1 ^ 2) =
          (1 / 2 : ℝ) * ((t / 2) ^ 2 / (4 * Real.exp 1 ^ 2 * (128 * V) ^ 2)) := by
        field_simp [hV_pos.ne', (Real.exp_pos 1).ne']; ring
      linarith
    have hcmp2 : (1 / 5000000 : ℝ) * (t / U) ≤
        (1 / 2 : ℝ) * ((t / 2) / (2 * Real.exp 1 * (256 * U))) := by
      have h1 : (t / U) / 5000000 ≤ (t / U) / (2048 * Real.exp 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h2 : (t / U) / (2048 * Real.exp 1) =
          (1 / 2 : ℝ) * ((t / 2) / (2 * Real.exp 1 * (256 * U))) := by
        field_simp [hU_pos.ne', (Real.exp_pos 1).ne']; ring
      linarith
    have hmin : (1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U) ≤
        (1 / 2 : ℝ) * min ((t / 2) ^ 2 / (4 * Real.exp 1 ^ 2 * (128 * V) ^ 2))
          ((t / 2) / (2 * Real.exp 1 * (256 * U))) := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
      exact le_min ((min_le_left _ _).trans hcmp1) ((min_le_right _ _).trans hcmp2)
    linarith
  have hsub_union : {ξ : k → ℝ | 252000 * E + t ≤ matrixChaosSup 𝒜 ξ} ⊆
      ⋃ N : ℕ, {ξ : k → ℝ | 252000 * E + t / 2 < S N ξ} := fun ξ hξ ↦ by
    obtain ⟨N, hN⟩ := ((tendsto_finset_chaos_sup hbdd hf_mem hf_dense ξ).eventually
      (Ioi_mem_nhds (show 252000 * E + t / 2 < matrixChaosSup 𝒜 ξ by
        simp only [mem_ofPred_eq] at hξ; linarith))).exists
    exact mem_iUnion.mpr ⟨N, hN⟩
  have henn : μ (⋃ N : ℕ, {ξ : k → ℝ | 252000 * E + t / 2 < S N ξ}) ≤ ENNReal.ofReal R := by
    rw [Monotone.measure_iUnion (fun _ _ hij ξ hξ ↦ lt_of_lt_of_le hξ (hS_mono ξ hij))]
    exact iSup_le fun N ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (hN_bound N)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub_union).trans henn)

/-- Universal-constant existential form of the Krahmer–Mendelson–Rauhut (2014) exponential tail
bound for real Gaussian chaos processes. -/
theorem exists_gaussianChaos_real_tail_le :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
        (𝒜 : Set (Matrix m k ℝ)), Bornology.IsBounded 𝒜 →
        ∀ {t : ℝ}, 0 < t →
          let γ₂ := gammaFunctional 2 𝒜 matrixOpDist; let dF := matrixFrobRadius 𝒜
          let d₂ := matrixOpRadius 𝒜
          let E := γ₂ * (γ₂ + dF) + dF * d₂; let V := d₂ * (γ₂ + dF); let U := d₂ ^ 2
          (Measure.pi fun _ : k ↦ gaussianReal 0 1).real
              {ξ : k → ℝ | c₁ * E + t ≤ matrixChaosSup 𝒜 ξ} ≤
            2 * Real.exp (-c₂ * min (t ^ 2 / V ^ 2) (t / U)) :=
  ⟨252000, by norm_num, 1 / 5000000, by norm_num,
    fun _ hbdd _ ht ↦ gaussianChaos_real_tail_le hbdd ht⟩

end RealChaosTail

/-! ### 3. Complex Gaussian Chaos via Scaled Realification -/

section ComplexChaosTail

variable {m k : Type*} [Fintype m] [Fintype k]

private lemma norm_complexToRealEuclidean_eq (z : k → ℂ) :
    ‖TauCeti.complexToRealEuclidean k z‖ = ‖WithLp.toLp 2 z‖ := by
  have hsq : ‖TauCeti.complexToRealEuclidean k z‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
      Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  nlinarith [norm_nonneg (TauCeti.complexToRealEuclidean k z), norm_nonneg (WithLp.toLp 2 z)]

/-- Matrix realification `A ↦ A.realify` preserves the `ℓ²`-operator norm: `‖A.realify‖ = ‖A‖`. -/
theorem l2_opNorm_realify [DecidableEq k] (A : Matrix m k ℂ) : ‖A.realify‖ = ‖A‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    let z : k → ℂ := (TauCeti.complexToRealEuclidean k).symm x
    have hzx : TauCeti.complexToRealEuclidean k z = x :=
      (TauCeti.complexToRealEuclidean k).apply_symm_apply x
    have hact : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m ⊕ m) (n := k ⊕ k)).trans
        LinearMap.toContinuousLinearMap A.realify) x =
        TauCeti.complexToRealEuclidean m (A *ᵥ z) := by
      change A.realify.toEuclideanLin x = _; rw [← hzx, TauCeti.complexToRealEuclidean_mulVec]
    rw [hact, norm_complexToRealEuclidean_eq]
    have hle := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := k)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm (WithLp.toLp 2 z)
    rw [← Matrix.l2_opNorm_def] at hle
    exact hle.trans_eq (by rw [← norm_complexToRealEuclidean_eq, hzx])
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.realify) fun v ↦ ?_
    change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ _
    rw [← norm_complexToRealEuclidean_eq, TauCeti.complexToRealEuclidean_mulVec]
    have hle := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m ⊕ m) (n := k ⊕ k)).trans
      LinearMap.toContinuousLinearMap A.realify).le_opNorm
        (TauCeti.complexToRealEuclidean k v.ofLp)
    rw [← Matrix.l2_opNorm_def] at hle
    exact hle.trans_eq (by rw [norm_complexToRealEuclidean_eq])

/-- Scaled realification `(1 / √2) • A.realify` scales the `ℓ²`-operator norm by `1 / √2`. -/
theorem l2_opNorm_realifyScaled [DecidableEq k] (A : Matrix m k ℂ) :
    ‖(1 / Real.sqrt 2 : ℝ) • A.realify‖ = (1 / Real.sqrt 2) * ‖A‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
    l2_opNorm_realify]

/-- **Krahmer–Mendelson–Rauhut (2014) exponential tail bound for proper complex Gaussian chaos**:
for any bounded set `𝒜 ⊆ Matrix m k ℂ` and `t > 0`, under `ξ ~ ℂN(0, I_k)`,
`ℙ(sup_{A ∈ 𝒜} |‖A ξ‖₂² - ‖A‖_F²| ≥ 252000 E + t) ≤ 2 exp(-(1/5000000) min(t²/V², t/U))`,
where `γ₂ = gammaFunctional 2 𝒜 matrixOpDist`, `d_F = matrixFrobRadius 𝒜`,
`d₂ = matrixOpRadius 𝒜`, `E = γ₂(γ₂ + d_F) + d_F d₂`, `V = d₂(γ₂ + d_F)`, and `U = d₂²`.
When `d₂ = 0` (`𝒜 ⊆ {0}`), `matrixChaosSup 𝒜 ξ = 0` so the left-hand side is `0`; whenever `𝒜`
contains a nonzero matrix, both `V > 0` and `U > 0`. -/
theorem gaussianChaos_complex_tail_le [DecidableEq k] {𝒜 : Set (Matrix m k ℂ)}
    (hbdd : Bornology.IsBounded 𝒜) {t : ℝ} (ht : 0 < t) :
    let μ : Measure (k → ℂ) :=
      TauCeti.Probability.properComplexGaussianMeasure (0 : k → ℂ) (1 : Matrix k k ℂ)
    let γ₂ := gammaFunctional 2 𝒜 matrixOpDist
    let dF := matrixFrobRadius 𝒜
    let d₂ := matrixOpRadius 𝒜
    let E := γ₂ * (γ₂ + dF) + dF * d₂
    let V := d₂ * (γ₂ + dF)
    let U := d₂ ^ 2
    μ.real {ξ : k → ℂ | 252000 * E + t ≤ matrixChaosSup 𝒜 ξ} ≤
      2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U)) := by
  intro μ γ₂ dF d₂ E V U
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  have hdF_nn : 0 ≤ dF := matrixFrobRadius_nonneg _
  have hd₂_nn : 0 ≤ d₂ := matrixOpRadius_nonneg _
  have hE_nn : 0 ≤ E := by positivity
  rcases eq_or_lt_of_le hd₂_nn with hd₂0 | hd₂_pos
  · have hemp : {ξ : k → ℂ | 252000 * E + t ≤ matrixChaosSup 𝒜 ξ} = ∅ := by
      ext ξ; simp only [matrixChaosSup_eq_zero_of_opRadius_eq_zero hbdd hd₂0.symm, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_le]; linarith
    rw [hemp, measureReal_empty]; positivity
  have h𝒜 : 𝒜.Nonempty := nonempty_of_matrixOpRadius_pos hd₂_pos
  let rs : Matrix m k ℂ → Matrix (m ⊕ m) (k ⊕ k) ℝ := fun A ↦ (1 / Real.sqrt 2 : ℝ) • A.realify
  let 𝒜' : Set (Matrix (m ⊕ m) (k ⊕ k) ℝ) := rs '' 𝒜
  have hbdd' : Bornology.IsBounded 𝒜' := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (m ⊕ m) (k ⊕ k) ℝ)]
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : Matrix m k ℂ)
    refine ⟨(1 / Real.sqrt 2) * r, fun _ ⟨A, hA, hArfl⟩ ↦ ?_⟩
    rw [← hArfl, Metric.mem_closedBall, dist_zero_right, l2_opNorm_realifyScaled]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hr hA) (by positivity)
  have hdF_eq : matrixFrobRadius 𝒜' = dF := by
    dsimp only [dF]; rw [matrixFrobRadius_def, matrixFrobRadius_def]
    congr 1; ext x; simp only [𝒜', rs, mem_image, exists_exists_and_eq_and]
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ by rw [matrixFrobNorm_realifyScaled]
  have hd₂_eq : matrixOpRadius 𝒜' = (1 / Real.sqrt 2) * d₂ := by
    apply le_antisymm
    · rw [matrixOpRadius_le_iff (h𝒜.image rs) hbdd']
      rintro _ ⟨A, hA, rfl⟩; rw [l2_opNorm_realifyScaled]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_le_matrixOpRadius hbdd hA) (by positivity)
    · rw [← le_div_iff₀' (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), matrixOpRadius_le_iff h𝒜 hbdd]
      intro A hA; rw [le_div_iff₀' (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
        ← l2_opNorm_realifyScaled]
      exact l2_opNorm_le_matrixOpRadius hbdd' ⟨A, hA, rfl⟩
  have hγ₂_eq : gammaFunctional 2 𝒜' matrixOpDist = (1 / Real.sqrt 2) * γ₂ := by
    have hdist : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
        matrixOpDist (rs A) (rs B) = (1 / Real.sqrt 2) * matrixOpDist A B := fun A _ B _ ↦ by
      have hsub : rs A - rs B = (1 / Real.sqrt 2 : ℝ) • (A - B).realify := by
        dsimp only [rs]
        rw [← smul_sub, sub_eq_add_neg, sub_eq_add_neg, Matrix.realify_add, Matrix.realify_neg]
      rw [matrixOpDist_def, matrixOpDist_def, hsub, l2_opNorm_realifyScaled]
    rw [gammaFunctional_image_of_dist_eq hdist,
      gammaFunctional_const_mul (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
  have hinv_le : (1 / Real.sqrt 2 : ℝ) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr (Real.one_le_sqrt.mpr one_le_two)
  set γ₂' := gammaFunctional 2 𝒜' matrixOpDist
  set dF' := matrixFrobRadius 𝒜'
  set d₂' := matrixOpRadius 𝒜'
  set E' := γ₂' * (γ₂' + dF') + dF' * d₂'
  set V' := d₂' * (γ₂' + dF')
  set U' := d₂' ^ 2
  have hγ₂'_nn : 0 ≤ γ₂' := gammaFunctional_nonneg _ _ _
  have hγ₂'_le : γ₂' ≤ γ₂ := by rw [show γ₂' = (1 / Real.sqrt 2) * γ₂ from hγ₂_eq]; nlinarith
  have hd₂'_le : d₂' ≤ d₂ := by rw [show d₂' = (1 / Real.sqrt 2) * d₂ from hd₂_eq]; nlinarith
  have hE'_le : E' ≤ E := by
    dsimp only [E', E]; rw [show dF' = dF from hdF_eq]
    have := mul_le_mul hγ₂'_le (add_le_add hγ₂'_le le_rfl) (add_nonneg hγ₂'_nn hdF_nn) hγ₂_nn
    linarith [mul_le_mul_of_nonneg_left hd₂'_le hdF_nn]
  have hd₂'_pos : 0 < d₂' := by rw [show d₂' = (1 / Real.sqrt 2) * d₂ from hd₂_eq]; positivity
  have hV'_pos : 0 < V' := by
    dsimp only [V']; rw [show dF' = dF from hdF_eq]
    exact mul_pos hd₂'_pos (by linarith [matrixOpRadius_le_matrixFrobRadius h𝒜 hbdd])
  have hV'_le : V' ≤ V := by
    dsimp only [V', V]; rw [show dF' = dF from hdF_eq]
    exact mul_le_mul hd₂'_le (add_le_add hγ₂'_le le_rfl) (add_nonneg hγ₂'_nn hdF_nn) hd₂_nn
  let φ : (k → ℂ) → (k ⊕ k → ℝ) := fun ξ ↦ Real.sqrt 2 • TauCeti.complexToRealPi k ξ
  have hchaos_eq : ∀ ξ : k → ℂ, matrixChaosSup 𝒜 ξ = matrixChaosSup 𝒜' (φ ξ) := fun ξ ↦ by
    rw [matrixChaosSup_def, matrixChaosSup_def]
    congr 1; ext y; simp only [𝒜', rs, φ, mem_image, exists_exists_and_eq_and]
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ by
      rw [norm_sq_mulVec_realifyScaled, matrixFrobNorm_realifyScaled]
  have hpush : μ.real (φ ⁻¹' {x : k ⊕ k → ℝ | 252000 * E' + t ≤ matrixChaosSup 𝒜' x}) =
      (Measure.pi fun _ : k ⊕ k ↦ gaussianReal 0 1).real
        {x : k ⊕ k → ℝ | 252000 * E' + t ≤ matrixChaosSup 𝒜' x} := by
    rw [measureReal_def, measureReal_def,
      ← map_sqrt_two_complexToRealPi_properComplexGaussianMeasure,
      Measure.map_apply (by fun_prop : Continuous φ).measurable
        (measurableSet_le measurable_const (measurable_matrixChaosSup hbdd'))]
  refine (measureReal_mono fun ξ hξ ↦ by
    simp only [mem_preimage, mem_ofPred_eq, ← hchaos_eq] at hξ ⊢; linarith).trans
    ((hpush.trans_le (gaussianChaos_real_tail_le hbdd' ht)).trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hmin_le : min (t ^ 2 / V ^ 2) (t / U) ≤ min (t ^ 2 / V' ^ 2) (t / U') :=
    le_min ((min_le_left _ _).trans <| div_le_div_of_nonneg_left (sq_nonneg t)
      (sq_pos_of_pos hV'_pos) (pow_le_pow_left₀ hV'_pos.le hV'_le 2))
      ((min_le_right _ _).trans <| div_le_div_of_nonneg_left ht.le (sq_pos_of_pos hd₂'_pos)
        (pow_le_pow_left₀ hd₂'_pos.le hd₂'_le 2))
  linarith

/-- Universal-constant existential form of the Krahmer–Mendelson–Rauhut (2014) exponential tail
bound for proper complex Gaussian chaos processes. -/
theorem exists_gaussianChaos_complex_tail_le :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
        (𝒜 : Set (Matrix m k ℂ)), Bornology.IsBounded 𝒜 →
        ∀ {t : ℝ}, 0 < t →
          let γ₂ := gammaFunctional 2 𝒜 matrixOpDist; let dF := matrixFrobRadius 𝒜
          let d₂ := matrixOpRadius 𝒜
          let E := γ₂ * (γ₂ + dF) + dF * d₂; let V := d₂ * (γ₂ + dF); let U := d₂ ^ 2
          (TauCeti.Probability.properComplexGaussianMeasure (0 : k → ℂ) (1 : Matrix k k ℂ)).real
              {ξ : k → ℂ | c₁ * E + t ≤ matrixChaosSup 𝒜 ξ} ≤
            2 * Real.exp (-c₂ * min (t ^ 2 / V ^ 2) (t / U)) :=
  ⟨252000, by norm_num, 1 / 5000000, by norm_num,
    fun _ hbdd _ ht ↦ gaussianChaos_complex_tail_le hbdd ht⟩

end ComplexChaosTail

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℂ`: the two-point bounded set
`𝒜 = {0, 1}` has strictly positive `γ₂(𝒜, d_op) = 1`, `d_F(𝒜) = √2`, and `d₂(𝒜) = 1`, and
satisfies the complex Krahmer–Mendelson–Rauhut Gaussian chaos tail bound at `t = 1`. -/
theorem exists_gaussianChaos_complex_witness :
    ∃ 𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ), Bornology.IsBounded 𝒜 ∧
      0 < gammaFunctional 2 𝒜 matrixOpDist ∧ 0 < matrixFrobRadius 𝒜 ∧ 0 < matrixOpRadius 𝒜 ∧
      let γ₂ := gammaFunctional 2 𝒜 matrixOpDist; let dF := matrixFrobRadius 𝒜
      let d₂ := matrixOpRadius 𝒜
      let E := γ₂ * (γ₂ + dF) + dF * d₂; let V := d₂ * (γ₂ + dF); let U := d₂ ^ 2
      (TauCeti.Probability.properComplexGaussianMeasure
          (0 : Fin 2 → ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)).real
          {ξ : Fin 2 → ℂ | 252000 * E + 1 ≤ matrixChaosSup 𝒜 ξ} ≤
        2 * Real.exp (-(1 / 5000000 : ℝ) * min (1 ^ 2 / V ^ 2) (1 / U)) := by
  let 𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {0, (1 : Matrix (Fin 2) (Fin 2) ℂ)}
  have hbdd : Bornology.IsBounded 𝒜 := (Set.toFinite 𝒜).isBounded
  have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    apply le_antisymm Matrix.l2_opNorm_one_le
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    have hle := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)).trans
      LinearMap.toContinuousLinearMap (1 : Matrix (Fin 2) (Fin 2) ℂ)).le_opNorm e₀
    rw [← Matrix.l2_opNorm_def, show ‖e₀‖ = 1 by simp [e₀], mul_one,
      show ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)).trans
        LinearMap.toContinuousLinearMap (1 : Matrix (Fin 2) (Fin 2) ℂ)) e₀ = e₀ by
          ext i; simp [e₀], show ‖e₀‖ = 1 by simp [e₀]] at hle
    exact hle
  have hγ₂ : gammaFunctional 2 𝒜 matrixOpDist = 1 := by
    let g : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have h𝒜_eq : 𝒜 = g '' ({(0 : ℝ), 1} : Set ℝ) := by ext A; simp [𝒜, g]
    have hdist : ∀ x ∈ ({(0 : ℝ), 1} : Set ℝ), ∀ y ∈ ({(0 : ℝ), 1} : Set ℝ),
        matrixOpDist (g x) (g y) = dist x y := fun x _ y _ ↦ by
      rw [matrixOpDist_def, Real.dist_eq]
      change ‖(x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (y : ℂ) • 1‖ = |x - y|
      rw [← sub_smul, norm_smul, h1_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    rw [h𝒜_eq, gammaFunctional_image_of_dist_eq hdist, gammaFunctional_pair_real_dist]
  have hd₂_pos : 0 < matrixOpRadius 𝒜 := by
    linarith [l2_opNorm_le_matrixOpRadius hbdd (by simp [𝒜] : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ 𝒜)]
  have hdF_pos : 0 < matrixFrobRadius 𝒜 :=
    hd₂_pos.trans_le (matrixOpRadius_le_matrixFrobRadius ⟨0, by simp [𝒜]⟩ hbdd)
  exact ⟨𝒜, hbdd, by linarith, hdF_pos, hd₂_pos, gaussianChaos_complex_tail_le hbdd zero_lt_one⟩

end NonVacuity

end ProbabilityTheory
