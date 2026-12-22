module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraUpperBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Guerra's RSB Interpolation Bound via Gaussian Integration by Parts

Completes Guerra's 2003 RSB upper bound for the SK quenched free energy using the chain rule
`hasDerivAt_nestedParisi_comp` and Gaussian IBP identity `zDerivTerm_eq` from
`GuerraUpperBound` and `NestedDeriv`, first for `0 < m i ≤ 1` via `antitoneOn_of_deriv_nonpos`
and then for `0 ≤ m i ≤ 1` via `tendsto_guerraCascade_m`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section GuerraInterpolationProof

/-- The SK coupling field `h * ∑ i σ_i + β * (2N)^{-1/2} * ∑_{i,j} g_{ij} σ_i σ_j`. -/
noncomputable def skField (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  h * ∑ i : Fin N, isingSpin (σ i) +
    β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
      ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2))

lemma skField_def (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) :
    skField N β h g σ = h * ∑ i : Fin N, isingSpin (σ i) +
      β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
        ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)) := rfl

private noncomputable def guerraA (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (t : ℝ) (p : Fin k) :
    ℝ :=
  β * Real.sqrt (1 - t) * Real.sqrt (q p.succ - q p.castSucc)

private noncomputable def guerraA' (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (t : ℝ) (p : Fin k) :
    ℝ :=
  -(β * (2 * Real.sqrt (1 - t))⁻¹ * Real.sqrt (q p.succ - q p.castSucc))

private noncomputable def guerraF (N : ℕ) (β h t : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  h * ∑ i : Fin N, isingSpin (σ i) +
    Real.sqrt t * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
      ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))

private noncomputable def guerraF' (N : ℕ) (β t : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (2 * Real.sqrt t)⁻¹ * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
    ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))

private lemma hasDerivAt_guerraA (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (p : Fin k)
    {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ guerraA β q s p) (guerraA' β q t p) t := by
  have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by simp)
  have hsq : HasDerivAt (fun s ↦ Real.sqrt (1 - s)) ((2 * Real.sqrt (1 - t))⁻¹ * (-1)) t :=
    ((Real.hasDerivAt_sqrt (sub_pos.mpr ht).ne').comp t h1t).congr_deriv (by ring)
  exact ((hsq.const_mul β).mul_const (Real.sqrt (q p.succ - q p.castSucc))).congr_deriv
    (by simp [guerraA'])

private lemma hasDerivAt_guerraF (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ guerraF N β h s g σ) (guerraF' N β t g σ) t :=
  (((Real.hasDerivAt_sqrt ht.ne').mul_const _).const_add _).congr_deriv
    (by simp [guerraF', one_div])

private lemma abs_guerraA_le (β : ℝ) {k : ℕ} {q : Fin (k + 1) → ℝ} (hq : Monotone q)
    (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (p : Fin k) :
    |guerraA β q t p| ≤ |β| := by
  have hq_diff0 : 0 ≤ q p.succ - q p.castSucc :=
    sub_nonneg.mpr (hq (Fin.castSucc_le_succ p))
  have hq_diff1 : q p.succ - q p.castSucc ≤ 1 := by
    have hlo : 0 ≤ q p.castSucc := hq0 ▸ hq (Fin.zero_le _)
    have hhi : q p.succ ≤ 1 := hq1 ▸ hq (Fin.le_last _)
    linarith
  have hs1 : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1, ht.2])
  have hs2 : Real.sqrt (q p.succ - q p.castSucc) ≤ 1 := Real.sqrt_le_one.mpr hq_diff1
  rw [guerraA, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hs1) hs2 (Real.sqrt_nonneg _)
    (abs_nonneg _)).trans_eq (mul_one _)

private lemma abs_guerraF_le (N : ℕ) (β h : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) :
    |guerraF N β h t g σ| ≤
      |h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p : Fin N × Fin N, |g p|) := by
  have hsqt : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
  have hmag : |∑ i : Fin N, isingSpin (σ i)| ≤ (N : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
  have hsum_g : |∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)| ≤
      ∑ p : Fin N × Fin N, |g p| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
      simp [abs_mul, abs_isingSpin])
  have h1 : |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmag (abs_nonneg _)
  have h2 : |Real.sqrt t * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
      ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))| ≤
      |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p : Fin N × Fin N, |g p|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc Real.sqrt t * (|β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
          |∑ p, g p * isingSpin (σ p.1) * isingSpin (σ p.2)|))
        ≤ 1 * (|β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|)) := by gcongr
      _ = _ := one_mul _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma integrable_nestedParisi_guerra_bound {N : ℕ} (β h : ℝ) {k : ℕ}
    {m : Fin k → ℝ} (hm : ∀ i, 0 < m i) :
    ∃ K : ℝ, 0 ≤ K ∧
      Integrable (fun g : Fin N × Fin N → ℝ ↦
        (N : ℝ) * Real.log 2 +
          (|h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|)) + K)
        (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) := by
  obtain ⟨K, hK0, _⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm (abs_nonneg β)
  refine ⟨K, hK0, ?_⟩
  have hint_coord (p : Fin N × Fin N) :
      Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|)
        (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) := by
    have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
    exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  exact ((integrable_const _).add ((integrable_const _).add
    (((integrable_finsetSum Finset.univ fun p _ ↦ hint_coord p).const_mul _).const_mul _))).add
    (integrable_const _)

private lemma continuousOn_guerraInt {N : ℕ} (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin (k + 1) → ℝ} (hq : Monotone q)
    (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) :
    ContinuousOn (fun t : ℝ ↦ ∫ g : Fin N × Fin N → ℝ,
      nestedParisi N k m (guerraA β q t) (guerraF N β h t g)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) (Set.Icc 0 1) := by
  let μ : Measure (Fin N × Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  obtain ⟨K, hK0, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm (abs_nonneg β)
  let bound : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    (N : ℝ) * Real.log 2 +
      (|h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|)) + K
  have hint_bound : Integrable bound μ := by
    have hint_coord (p : Fin N × Fin N) : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) μ :=
      (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    exact ((integrable_const _).add ((integrable_const _).add
      (((integrable_finsetSum Finset.univ fun p _ ↦ hint_coord p).const_mul _).const_mul _))).add
      (integrable_const _)
  have hcont_t (g : Fin N × Fin N → ℝ) :
      Continuous (fun t : ℝ ↦ nestedParisi N k m (guerraA β q t) (guerraF N β h t g)) :=
    (continuous_nestedParisi hm).comp ((continuous_pi fun p ↦
      (continuous_const.mul ((continuous_const.sub continuous_id).sqrt)).mul_const _).prodMk
      (continuous_pi fun σ ↦ continuous_const.add ((continuous_id.sqrt).mul_const _)))
  have hcont_g (t : ℝ) :
      Continuous (fun g : Fin N × Fin N → ℝ ↦
        nestedParisi N k m (guerraA β q t) (guerraF N β h t g)) :=
    (continuous_nestedParisi hm).comp (continuous_const.prodMk (by
      change Continuous fun (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) ↦
        h * ∑ i : Fin N, isingSpin (σ i) +
          Real.sqrt t * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
            ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))
      fun_prop))
  refine continuousOn_of_dominated (μ := μ)
    (F := fun t g ↦ nestedParisi N k m (guerraA β q t) (guerraF N β h t g))
    (bound := bound) (fun t _ ↦ (hcont_g t).aestronglyMeasurable)
    (fun t ht ↦ ae_of_all _ fun g ↦ ?_) hint_bound
    (ae_of_all _ fun g ↦ (hcont_t g).continuousOn)
  have ha_bnd : ‖guerraA β q t‖ ≤ |β| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg β)).mpr fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_guerraA_le β hq hq0 hq1 ht p
  have hdiff := hK (guerraA β q t) (guerraF N β h t g) ha_bnd
  have hlse : |Finset.univ.logSumExp (guerraF N β h t g)| ≤
      (N : ℝ) * Real.log 2 +
        (|h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|)) := by
    have h0 := abs_logSumExp_sub_le Finset.univ_nonempty (f := guerraF N β h t g) (g := 0)
      (C := |h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|))
      fun σ _ ↦ by simpa [sub_zero] using abs_guerraF_le N β h ht g σ
    have hzero : Finset.univ.logSumExp (0 : (Fin N → Bool) → ℝ) = (N : ℝ) * Real.log 2 := by
      simp [Finset.logSumExp_def]
    rw [hzero] at h0
    have hnn : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith [abs_sub_abs_le_abs_sub (Finset.univ.logSumExp (guerraF N β h t g))
      ((N : ℝ) * Real.log 2), abs_of_nonneg hnn]
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (nestedParisi N k m (guerraA β q t) (guerraF N β h t g))
    (Finset.univ.logSumExp (guerraF N β h t g))]

private lemma hasDerivAt_guerraInt {N : ℕ} (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin (k + 1) → ℝ} (hq : Monotone q)
    (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ g : Fin N × Fin N → ℝ,
      nestedParisi N k m (guerraA β q s) (guerraF N β h s g)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1))
      (∫ g : Fin N × Fin N → ℝ,
        (nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g) +
          ∑ p : Fin k, guerraA' β q t p *
            zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) t := by
  let μ : Measure (Fin N × Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let η : ℝ := (min t (1 - t)) / 2
  have hη : 0 < η := by
    have : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    dsimp only [η]; linarith
  have hball_Ioo : ∀ s ∈ Metric.ball t η, s ∈ Set.Ioo (0 : ℝ) 1 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h1 : |s - t| < min t (1 - t) / 2 := hs
    have hmin1 : min t (1 - t) ≤ t := min_le_left _ _
    have hmin2 : min t (1 - t) ≤ 1 - t := min_le_right _ _
    constructor <;> linarith [abs_lt.mp h1]
  have hs_lo : ∀ s ∈ Metric.ball t η, t / 2 ≤ s ∧ (1 - t) / 2 ≤ 1 - s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h1 : |s - t| < min t (1 - t) / 2 := hs
    have hmin1 : min t (1 - t) ≤ t := min_le_left _ _
    have hmin2 : min t (1 - t) ≤ 1 - t := min_le_right _ _
    constructor <;> linarith [abs_lt.mp h1]
  set Ca' : ℝ := |β| * (2 * Real.sqrt ((1 - t) / 2))⁻¹
  have hCa'0 : 0 ≤ Ca' := by positivity
  have ha'_bnd : ∀ s ∈ Metric.ball t η, ∀ p : Fin k, |guerraA' β q s p| ≤ Ca' := fun s hs p ↦ by
    have h1s : (1 - t) / 2 ≤ 1 - s := (hs_lo s hs).2
    have hsq1 : Real.sqrt ((1 - t) / 2) ≤ Real.sqrt (1 - s) := Real.sqrt_le_sqrt h1s
    have hsq2 : Real.sqrt (q p.succ - q p.castSucc) ≤ 1 := by
      have hhi : q p.succ ≤ 1 := hq1 ▸ hq (Fin.le_last _)
      have hlo : 0 ≤ q p.castSucc := hq0 ▸ hq (Fin.zero_le _)
      exact Real.sqrt_le_one.mpr (by linarith)
    have hinv : (2 * Real.sqrt (1 - s))⁻¹ ≤ (2 * Real.sqrt ((1 - t) / 2))⁻¹ :=
      inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.2]))) (by gcongr)
    rw [guerraA', abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |β| * (2 * Real.sqrt (1 - s))⁻¹ * Real.sqrt (q p.succ - q p.castSucc)
        ≤ |β| * (2 * Real.sqrt ((1 - t) / 2))⁻¹ * 1 := by gcongr
      _ = Ca' := mul_one _
  set C_g : ℝ := (2 * Real.sqrt (t / 2))⁻¹ * |β| * (Real.sqrt (2 * (N : ℝ)))⁻¹
  have hC_g0 : 0 ≤ C_g := by positivity
  have hF'_bnd (g : Fin N × Fin N → ℝ) :
      ∀ s ∈ Metric.ball t η, ∀ σ : Fin N → Bool,
        |guerraF' N β s g σ| ≤ C_g * ∑ p : Fin N × Fin N, |g p| := fun s hs σ ↦ by
    have hts : t / 2 ≤ s := (hs_lo s hs).1
    have hinv : (2 * Real.sqrt s)⁻¹ ≤ (2 * Real.sqrt (t / 2))⁻¹ :=
      inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.1])))
        (by gcongr)
    have hsum_g : |∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)| ≤
        ∑ p : Fin N × Fin N, |g p| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
        simp [abs_mul, abs_isingSpin])
    rw [guerraF', abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (2 * Real.sqrt s)⁻¹ * (|β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
          |∑ p, g p * isingSpin (σ p.1) * isingSpin (σ p.2)|))
        ≤ (2 * Real.sqrt (t / 2))⁻¹ * (|β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|)) := by
          gcongr
      _ = C_g * ∑ p, |g p| := by ring
  let Φ' : ℝ → (Fin N × Fin N → ℝ) → ℝ := fun s g ↦
    nestedExpect N k m (guerraA β q s) (guerraF N β h s g) (guerraF' N β s g) +
      ∑ p : Fin k, guerraA' β q s p *
        zDerivTerm N k m (guerraA β q s) (guerraF N β h s g) p
  set C_z : ℝ := ∑ _p : Fin k, Ca' * (|β| * (N : ℝ) * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|))
  let bound : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ C_g * (∑ p : Fin N × Fin N, |g p|) + C_z
  have hint_g (p : Fin N × Fin N) : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) μ := by
    have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
    exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hint_bound : Integrable bound μ :=
    ((integrable_finsetSum Finset.univ fun p _ ↦ hint_g p).const_mul C_g).add (integrable_const C_z)
  have hcont_g (s : ℝ) :
      Continuous (fun g : Fin N × Fin N → ℝ ↦
        nestedParisi N k m (guerraA β q s) (guerraF N β h s g)) :=
    (continuous_nestedParisi hm).comp (continuous_const.prodMk (by
      change Continuous fun (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) ↦
        h * ∑ i : Fin N, isingSpin (σ i) +
          Real.sqrt s * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
            ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))
      fun_prop))
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun g ↦ nestedParisi N k m (guerraA β q s) (guerraF N β h s g)) μ :=
    Eventually.of_forall fun s ↦ (hcont_g s).aestronglyMeasurable
  have hF_int : Integrable (fun g ↦ nestedParisi N k m (guerraA β q t) (guerraF N β h t g)) μ := by
    obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm (abs_nonneg β)
    have hdom : Integrable (fun g : Fin N × Fin N → ℝ ↦
        (N : ℝ) * Real.log 2 +
          (|h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|)) + K) μ :=
      ((integrable_const _).add ((integrable_const _).add
        (((integrable_finsetSum Finset.univ fun p _ ↦ hint_g p).const_mul _).const_mul _))).add
        (integrable_const _)
    refine hdom.mono' (hcont_g t).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    have ha_bnd : ‖guerraA β q t‖ ≤ |β| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg β)).mpr fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_guerraA_le β hq hq0 hq1 ⟨ht.1.le, ht.2.le⟩ p
    have hdiff := hK (guerraA β q t) (guerraF N β h t g) ha_bnd
    have hlse := abs_logSumExp_sub_le Finset.univ_nonempty (f := guerraF N β h t g) (g := 0)
      (C := |h| * (N : ℝ) + |β| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p, |g p|))
      fun σ _ ↦ by simpa [sub_zero] using abs_guerraF_le N β h ⟨ht.1.le, ht.2.le⟩ g σ
    have hzero : Finset.univ.logSumExp (0 : (Fin N → Bool) → ℝ) = (N : ℝ) * Real.log 2 := by
      simp [Finset.logSumExp_def]
    rw [hzero] at hlse
    have hnn : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (nestedParisi N k m (guerraA β q t) (guerraF N β h t g))
      (Finset.univ.logSumExp (guerraF N β h t g)),
      abs_sub_abs_le_abs_sub (Finset.univ.logSumExp (guerraF N β h t g)) ((N : ℝ) * Real.log 2),
      abs_of_nonneg hnn]
  have hΦ'_meas : AEStronglyMeasurable (Φ' t) μ := by
    have hF'lin : ∀ g : Fin N × Fin N → ℝ,
        nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g) =
          ∑ p : Fin N × Fin N, g p * ((2 * Real.sqrt t)⁻¹ * (β * (Real.sqrt (2 * (N : ℝ)))⁻¹)) *
            nestedExpect N k m (guerraA β q t) (guerraF N β h t g)
              (fun σ ↦ isingSpin (σ p.1) * isingSpin (σ p.2)) := fun g ↦ by
      have heq : guerraF' N β t g = fun σ ↦
          ∑ p : Fin N × Fin N, (g p * ((2 * Real.sqrt t)⁻¹ * (β * (Real.sqrt (2 * (N : ℝ)))⁻¹))) *
            (isingSpin (σ p.1) * isingSpin (σ p.2)) := by
        ext σ; simp only [guerraF', Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [heq, nestedExpect_finsetSum hm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [nestedExpect_smul hm]
    have hF_g_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦ guerraF N β h t g) := by
      change Continuous fun (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) ↦
        h * ∑ i : Fin N, isingSpin (σ i) +
          Real.sqrt t * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
            ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))
      fun_prop
    have hc1 : Continuous (fun g : Fin N × Fin N → ℝ ↦
        nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g)) := by
      simp_rw [hF'lin]
      refine continuous_finsetSum Finset.univ fun p _ ↦
        (((continuous_apply p).mul continuous_const).mul
          ((continuous_nestedExpect hm _).comp (continuous_const.prodMk hF_g_cont)))
    have hc2 : Continuous (fun g : Fin N × Fin N → ℝ ↦ ∑ p : Fin k, guerraA' β q t p *
        zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p) :=
      continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_zDerivTerm hm p).comp (continuous_const.prodMk hF_g_cont))
    exact (hc1.add hc2).aestronglyMeasurable
  have h_diff : ∀ᵐ g ∂μ, ∀ s ∈ Metric.ball t η,
      HasDerivAt (fun u ↦ nestedParisi N k m (guerraA β q u) (guerraF N β h u g)) (Φ' s g) s :=
    ae_of_all _ fun g ↦ hasDerivAt_nestedParisi_comp hm hη
      (fun p s hs ↦ hasDerivAt_guerraA β q p (hball_Ioo s hs).2)
      (fun σ s hs ↦ hasDerivAt_guerraF N β h g σ (hball_Ioo s hs).1)
      ⟨Ca', ha'_bnd⟩ ⟨C_g * ∑ p, |g p|, hF'_bnd g⟩
  have h_bound : ∀ᵐ g ∂μ, ∀ s ∈ Metric.ball t η, ‖Φ' s g‖ ≤ bound g := ae_of_all _ fun g s hs ↦ by
    have h1 : |nestedExpect N k m (guerraA β q s) (guerraF N β h s g) (guerraF' N β s g)| ≤
        C_g * ∑ p, |g p| :=
      (abs_nestedExpect_le hm _ _ _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun σ ↦
        by rw [Real.norm_eq_abs]; exact hF'_bnd g s hs σ)
    have ha_s : ‖guerraA β q s‖ ≤ |β| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg β)).mpr fun p ↦ by
        rw [Real.norm_eq_abs]
        have hsIcc := hball_Ioo s hs
        exact abs_guerraA_le β hq hq0 hq1 ⟨hsIcc.1.le, hsIcc.2.le⟩ p
    have h2 : |∑ p : Fin k, guerraA' β q s p *
        zDerivTerm N k m (guerraA β q s) (guerraF N β h s g) p| ≤ C_z := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul]
      have hz_bnd : |zDerivTerm N k m (guerraA β q s) (guerraF N β h s g) p| ≤
          |β| * (N : ℝ) * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|) := by
        refine (abs_zDerivTerm_le hm _ _ p).trans ?_
        have h_ap : |guerraA β q s p| ≤ |β| :=
          ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (guerraA β q s) p).trans ha_s
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_ap (Nat.cast_nonneg N))
          (by positivity)
      exact mul_le_mul (ha'_bnd s hs p) hz_bnd (abs_nonneg _) hCa'0
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη))
    hF_meas hF_int hΦ'_meas h_bound hint_bound h_diff).2

private lemma guerra_ibp_coord {N : ℕ} (β h : ℝ) {k : ℕ} {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    (q : Fin (k + 1) → ℝ) {t : ℝ} (_ht : 0 ≤ t) (p : Fin N × Fin N) :
    ∫ g : Fin N × Fin N → ℝ, g p * nestedExpect N k m (guerraA β q t) (guerraF N β h t g)
        (fun σ ↦ isingSpin (σ p.1) * isingSpin (σ p.2))
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) =
      Real.sqrt t * β * (Real.sqrt (2 * (N : ℝ)))⁻¹ *
        ∫ g : Fin N × Fin N → ℝ, (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ (isingSpin (σ p.1) * isingSpin (σ p.2)) *
              (isingSpin (τ p.1) * isingSpin (τ p.2))))
          ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) := by
  let μ : Measure (Fin N × Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set v : (Fin N → Bool) → ℝ := fun σ ↦ isingSpin (σ p.1) * isingSpin (σ p.2)
  set lamF : ℝ := Real.sqrt t * β * (Real.sqrt (2 * (N : ℝ)))⁻¹
  have hv_sq (σ : Fin N → Bool) : v σ * v σ = 1 := by
    have his (b : Bool) : isingSpin b * isingSpin b = 1 := by
      cases b <;> simp [isingSpin_true, isingSpin_false]
    dsimp only [v]; rw [show (isingSpin (σ p.1) * isingSpin (σ p.2)) *
      (isingSpin (σ p.1) * isingSpin (σ p.2)) =
      (isingSpin (σ p.1) * isingSpin (σ p.1)) * (isingSpin (σ p.2) * isingSpin (σ p.2)) by ring,
      his, his, mul_one]
  have hF_upd (g : Fin N × Fin N → ℝ) (y : ℝ) :
      guerraF N β h t (Function.update g p y) =
        fun σ ↦ guerraF N β h t (Function.update g p 0) σ + (lamF * y) * v σ := by
    ext σ; simp only [guerraF, lamF, v]
    have hsum : (∑ q' : Fin N × Fin N,
        Function.update g p y q' * isingSpin (σ q'.1) * isingSpin (σ q'.2)) =
        (∑ q' : Fin N × Fin N,
          Function.update g p 0 q' * isingSpin (σ q'.1) * isingSpin (σ q'.2)) +
        y * (isingSpin (σ p.1) * isingSpin (σ p.2)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self, zero_mul, zero_add]
      have hcongr : ∑ q' ∈ Finset.univ.erase p,
          Function.update g p y q' * isingSpin (σ q'.1) * isingSpin (σ q'.2) =
          ∑ q' ∈ Finset.univ.erase p,
            Function.update g p 0 q' * isingSpin (σ q'.1) * isingSpin (σ q'.2) :=
        Finset.sum_congr rfl fun q' hq' ↦ by
          have hne := Finset.ne_of_mem_erase hq'
          simp [Function.update_of_ne hne]
      rw [hcongr]; ring
    rw [hsum]; ring
  have hslice_deriv (g : Fin N × Fin N → ℝ) (y : ℝ) :
      HasDerivAt (fun x : ℝ ↦ nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p x)) v)
        (lamF * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t (Function.update g p y))
            (fun σ τ ↦ v σ * v τ))) y := by
    have heq : (fun x : ℝ ↦ nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p x)) v) =
        fun x ↦ nestedExpect N k m (guerraA β q t)
          (fun σ ↦ guerraF N β h t (Function.update g p 0) σ + (lamF * x) * v σ) v := by
      ext x; rw [hF_upd g x]
    rw [heq]
    have hlin : HasDerivAt (fun x : ℝ ↦ lamF * x) lamF y := by
      simpa using (hasDerivAt_id y).const_mul lamF
    have hcomp := (hasDerivAt_nestedExpect_add_smul hm (guerraA β q t)
      (guerraF N β h t (Function.update g p 0)) v v (lamF * y)).comp y hlin
    refine hcomp.congr_deriv ?_
    have hv_const : nestedExpect N k m (guerraA β q t)
        (fun σ ↦ guerraF N β h t (Function.update g p 0) σ + lamF * y * v σ)
        (fun σ ↦ v σ * v σ) = 1 := by
      simp_rw [hv_sq]; exact nestedExpect_const hm _ _ 1
    rw [hv_const, ← hF_upd g y, mul_comm _ lamF]
  have hF_g_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦ guerraF N β h t g) := by
    change Continuous fun (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) ↦
      h * ∑ i : Fin N, isingSpin (σ i) +
        Real.sqrt t * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
          ∑ q' : Fin N × Fin N, g q' * isingSpin (σ q'.1) * isingSpin (σ q'.2)))
    fun_prop
  have hL_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      g p * nestedExpect N k m (guerraA β q t) (guerraF N β h t g) v) :=
    (continuous_apply p).mul
      ((continuous_nestedExpect hm v).comp (continuous_const.prodMk hF_g_cont))
  have hR_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
        nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g) (fun σ τ ↦ v σ * v τ)) :=
    continuous_const.sub (continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul ((continuous_nestedExpect2 hm _).comp
        (continuous_const.prodMk hF_g_cont)))
  have hint_gp : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) μ := by
    have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
    exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hL_int : Integrable (fun g : Fin N × Fin N → ℝ ↦
      g p * nestedExpect N k m (guerraA β q t) (guerraF N β h t g) v) μ := by
    refine hint_gp.mono' hL_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    have hv1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by
      rw [Real.norm_eq_abs]; simp [v, abs_mul, abs_isingSpin]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_nestedExpect_le hm _ _ _).trans hv1)
  have hR_bnd (g : Fin N × Fin N → ℝ) :
      |1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
        nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g) (fun σ τ ↦ v σ * v τ)| ≤
        1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c| := by
    have hv2 : ∀ σ τ, |v σ * v τ| ≤ 1 := fun σ τ ↦ by simp [v, abs_mul, abs_isingSpin]
    refine (abs_sub _ _).trans (add_le_add (by simp)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((abs_nestedExpect2_le hm _ _ _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun τ ↦ by
          rw [Real.norm_eq_abs]; exact hv2 σ τ))
  have hR_int : Integrable (fun g : Fin N × Fin N → ℝ ↦
      1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
        nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g) (fun σ τ ↦ v σ * v τ)) μ :=
    Integrable.of_bound hR_cont.aestronglyMeasurable (1 + ∑ c, |parisiDeltaM k m c|)
      (ae_of_all _ hR_bnd)
  have hslice_ibp (g : Fin N × Fin N → ℝ) :
      (∫ y : ℝ, y * nestedExpect N k m (guerraA β q t)
          (guerraF N β h t (Function.update g p y)) v ∂gaussianReal 0 1) =
        lamF * ∫ y : ℝ, (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t (Function.update g p y))
            (fun σ τ ↦ v σ * v τ)) ∂gaussianReal 0 1 := by
    have hdiff : Differentiable ℝ (fun y ↦ nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p y)) v) := fun y ↦ (hslice_deriv g y).differentiableAt
    have hder : deriv (fun y ↦ nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p y)) v) = fun y ↦
        lamF * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t (Function.update g p y))
            (fun σ τ ↦ v σ * v τ)) := funext fun y ↦ (hslice_deriv g y).deriv
    have hupd_cont : Continuous (fun y : ℝ ↦ Function.update g p y) :=
      (@continuous_update _ (fun _ : Fin N × Fin N ↦ ℝ) _ _ p).comp
        (continuous_const.prodMk continuous_id)
    have hyf_cont : Continuous (fun y : ℝ ↦ y * nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p y)) v) :=
      continuous_id.mul ((continuous_nestedExpect hm v).comp (continuous_const.prodMk
        (hF_g_cont.comp hupd_cont)))
    have hyf_int : Integrable (fun y : ℝ ↦ y * nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p y)) v) (gaussianReal 0 1) := by
      refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        hyf_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      have hv1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by
        rw [Real.norm_eq_abs]; simp [v, abs_mul, abs_isingSpin]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((abs_nestedExpect_le hm _ _ _).trans hv1)
    have hdy_cont : Continuous (fun y : ℝ ↦
        1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t (Function.update g p y))
            (fun σ τ ↦ v σ * v τ)) :=
      hR_cont.comp hupd_cont
    have hdy_int : Integrable (deriv (fun y ↦ nestedExpect N k m (guerraA β q t)
        (guerraF N β h t (Function.update g p y)) v)) (gaussianReal 0 1) := by
      rw [hder]
      exact (Integrable.of_bound hdy_cont.aestronglyMeasurable (1 + ∑ c, |parisiDeltaM k m c|)
        (ae_of_all _ fun y ↦ hR_bnd _)).const_mul lamF
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
      (fun y ↦ nestedExpect N k m (guerraA β q t) (guerraF N β h t (Function.update g p y)) v)
      hdiff hyf_int hdy_int
    rw [hibp, hder, integral_const_mul]
  calc ∫ g : Fin N × Fin N → ℝ, g p * nestedExpect N k m (guerraA β q t) (guerraF N β h t g) v ∂μ
      = ∫ g, ∫ y, Function.update g p y p * nestedExpect N k m (guerraA β q t)
          (guerraF N β h t (Function.update g p y)) v ∂gaussianReal 0 1 ∂μ :=
        (TauCeti.integral_integral_update_pi (fun _ ↦ gaussianReal 0 1) p hL_int).symm
    _ = ∫ g, lamF * ∫ y, (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t (Function.update g p y))
            (fun σ τ ↦ v σ * v τ)) ∂gaussianReal 0 1 ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        simp only [Function.update_self]; exact hslice_ibp g
    _ = lamF * ∫ g, ∫ y, (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t (Function.update g p y))
            (fun σ τ ↦ v σ * v τ)) ∂gaussianReal 0 1 ∂μ := integral_const_mul _ _
    _ = lamF * ∫ g, (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ v σ * v τ)) ∂μ := by
        rw [TauCeti.integral_integral_update_pi (fun _ ↦ gaussianReal 0 1) p hR_int]

private lemma sum_ite_lt_succ_sub_castSucc {k : ℕ} (q : Fin (k + 1) → ℝ) (c : Fin (k + 1)) :
    ∑ p : Fin k, (if (p : ℕ) < (c : ℕ) then q p.succ - q p.castSucc else 0) = q c - q 0 := by
  refine Fin.induction (by simp) (fun j ih ↦ ?_) c
  have hsplit : ∀ p : Fin k,
      (if (p : ℕ) < (j.succ : ℕ) then q p.succ - q p.castSucc else 0) =
        (if (p : ℕ) < (j.castSucc : ℕ) then q p.succ - q p.castSucc else 0) +
          (if p = j then q j.succ - q j.castSucc else 0) := fun p ↦ by
    have hj_lt : (p : ℕ) < (j : ℕ) + 1 ↔ (p : ℕ) < (j : ℕ) ∨ p = j := by
      rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    by_cases h1 : (p : ℕ) < (j : ℕ)
    · have hne : p ≠ j := fun h ↦ absurd (congrArg Fin.val h) h1.ne
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : p = j
      · subst h2; simp
      · have hnot : ¬ (p : ℕ) < (j : ℕ) + 1 := fun h ↦ by
          rcases hj_lt.mp h with hlt | heq <;> contradiction
        simp [h1, h2, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma sum_parisiDeltaM_mul_sq {k : ℕ} (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ)
    (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) :
    ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) =
      1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * q c ^ 2 := by
  cases k with
  | zero =>
    exfalso; have h01 : (0 : ℝ) = 1 := hq0.symm.trans hq1; norm_num at h01
  | succ k =>
    have hL : ∑ i : Fin (k + 1), m i * (q i.succ ^ 2 - q i.castSucc ^ 2) =
        m (Fin.last k) * q (Fin.last (k + 1)) ^ 2 - m 0 * q 0 ^ 2 -
          ∑ j : Fin k, (m j.succ - m j.castSucc) * q j.succ.castSucc ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (k + 1), m i * q i.succ ^ 2 =
          (∑ j : Fin k, m j.castSucc * q j.succ.castSucc ^ 2) +
            m (Fin.last k) * q (Fin.last (k + 1)) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        simp_rw [Fin.succ_castSucc, Fin.succ_last]
      have h2 : ∑ i : Fin (k + 1), m i * q i.castSucc ^ 2 =
          m 0 * q 0 ^ 2 + ∑ j : Fin k, m j.succ * q j.succ.castSucc ^ 2 :=
        Fin.sum_univ_succ (fun i : Fin (k + 1) ↦ m i * q i.castSucc ^ 2)
      rw [h1, h2]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hL, hq0, hq1, zero_pow two_ne_zero, mul_zero, sub_zero, one_pow, mul_one]
    have hR : ∑ c : Fin (k + 1 + 1), parisiDeltaM (k + 1) m c * q c ^ 2 =
        parisiDeltaM (k + 1) m 0 * q 0 ^ 2 +
          (∑ j : Fin k, parisiDeltaM (k + 1) m j.succ.castSucc * q j.succ.castSucc ^ 2) +
          parisiDeltaM (k + 1) m (Fin.last (k + 1)) * q (Fin.last (k + 1)) ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.succ_last]; ring
    rw [hR, hq0, hq1, zero_pow two_ne_zero, mul_zero, zero_add, one_pow, mul_one]
    have hlast_dm : parisiDeltaM (k + 1) m (Fin.last (k + 1)) = 1 - m (Fin.last k) := by
      rw [parisiDeltaM_def]
      simp only [Fin.val_last, Nat.add_sub_cancel]
      rw [mPad_ge m (by omega), mPad_lt m (by omega)]
      rfl
    have hmid_dm (j : Fin k) :
        parisiDeltaM (k + 1) m j.succ.castSucc = m j.succ - m j.castSucc := by
      rw [parisiDeltaM_def]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
      rw [mPad_lt m (by omega), mPad_lt m (by omega)]
      rfl
    have hmid_sum : ∑ j : Fin k, parisiDeltaM (k + 1) m j.succ.castSucc * q j.succ.castSucc ^ 2 =
        ∑ j : Fin k, (m j.succ - m j.castSucc) * q j.succ.castSucc ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmid_dm j]
    rw [hlast_dm, hmid_sum]
    ring

private lemma nestedExpect2_finsetSum {ι : Type*} {N r c : ℕ}
    {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    (s : Finset ι) (Φ₂ : ι → (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N r c m a F (fun σ τ ↦ ∑ i ∈ s, Φ₂ i σ τ) =
      ∑ i ∈ s, nestedExpect2 N r c m a F (Φ₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using nestedExpect2_smul_right hm a F (fun _ _ ↦ 0) 0
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [nestedExpect2_add hm, ih]

private lemma guerra_deriv_nonpos {N : ℕ} (hN : 0 < N) (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) (hm_mono : Monotone m) (hm1 : ∀ i, m i ≤ 1)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (N : ℝ)⁻¹ * (∫ g : Fin N × Fin N → ℝ,
        (nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g) +
          ∑ p : Fin k, guerraA' β q t p *
            zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) +
      (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) ≤ 0 := by
  let μ : Measure (Fin N × Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ht_pos : 0 < t := ht.1
  have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have hsqN_ne : Real.sqrt (2 * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hF_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦ guerraF N β h t g) := by
    change Continuous fun (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) ↦
      h * ∑ i : Fin N, isingSpin (σ i) +
        Real.sqrt t * (β * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
          ∑ q' : Fin N × Fin N, g q' * isingSpin (σ q'.1) * isingSpin (σ q'.2)))
    fun_prop
  have hint_gp (p : Fin N × Fin N) : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) μ := by
    have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
    exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hF'lin (g : Fin N × Fin N → ℝ) :
      nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g) =
        ∑ p : Fin N × Fin N, ((2 * Real.sqrt t)⁻¹ * (β * (Real.sqrt (2 * (N : ℝ)))⁻¹)) *
          (g p * nestedExpect N k m (guerraA β q t) (guerraF N β h t g)
            (fun σ ↦ isingSpin (σ p.1) * isingSpin (σ p.2))) := by
    have heq : guerraF' N β t g = fun σ ↦
        ∑ p : Fin N × Fin N, (((2 * Real.sqrt t)⁻¹ * (β * (Real.sqrt (2 * (N : ℝ)))⁻¹)) * g p) *
          (isingSpin (σ p.1) * isingSpin (σ p.2)) := by
      ext σ; simp only [guerraF', Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [heq, nestedExpect_finsetSum hm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [nestedExpect_smul hm]; ring
  have hint1 : Integrable (fun g : Fin N × Fin N → ℝ ↦
      nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g)) μ := by
    simp_rw [hF'lin]
    refine integrable_finsetSum Finset.univ fun p _ ↦ Integrable.const_mul ?_ _
    refine (hint_gp p).mono' (((continuous_apply p).mul ((continuous_nestedExpect hm _).comp
        (continuous_const.prodMk hF_cont))).aestronglyMeasurable) (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_nestedExpect_le hm _ _ _).trans
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_isingSpin, abs_isingSpin, mul_one]))
  have hint2 : Integrable (fun g : Fin N × Fin N → ℝ ↦
      ∑ p : Fin k, guerraA' β q t p *
        zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p) μ :=
    integrable_finsetSum Finset.univ fun p _ ↦ Integrable.const_mul
      (Integrable.of_bound ((continuous_zDerivTerm hm p).comp
        (continuous_const.prodMk hF_cont)).aestronglyMeasurable
        (|β| * (N : ℝ) * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|))
        (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_zDerivTerm_le hm _ _ p).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (abs_guerraA_le β hq hq0 hq1 ⟨ht.1.le, ht.2.le⟩ p) (Nat.cast_nonneg N))
              (by positivity)))) _
  have hint_exp2 (c : Fin (k + 1)) (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ)
      (hχ : ∀ σ τ, |χ σ τ| ≤ 4) :
      Integrable (fun g : Fin N × Fin N → ℝ ↦
        nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g) χ) μ :=
    Integrable.of_bound ((continuous_nestedExpect2 hm χ).comp
      (continuous_const.prodMk hF_cont)).aestronglyMeasurable 4 (ae_of_all _ fun g ↦
      (abs_nestedExpect2_le hm _ _ _).trans ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun σ ↦
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun τ ↦ by
          rw [Real.norm_eq_abs]; exact hχ σ τ))
  have hterm1 : ∫ g : Fin N × Fin N → ℝ,
      nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g) ∂μ =
      (β ^ 2 / 4) * (N : ℝ) * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
        ∫ g : Fin N × Fin N → ℝ, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2) ∂μ) := by
    simp_rw [hF'lin]
    rw [integral_finsetSum Finset.univ fun p _ ↦ by
      refine Integrable.const_mul ?_ _
      refine (hint_gp p).mono' (((continuous_apply p).mul ((continuous_nestedExpect hm _).comp
          (continuous_const.prodMk hF_cont))).aestronglyMeasurable) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((abs_nestedExpect_le hm _ _ _).trans
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_isingSpin, abs_isingSpin, mul_one]))]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun p _ ↦
      congrArg (((2 * Real.sqrt t)⁻¹ * (β * (Real.sqrt (2 * (N : ℝ)))⁻¹)) * ·)
        (guerra_ibp_coord β h hm q ht_pos.le p)]
    have hcoeff : ((2 * Real.sqrt t)⁻¹ * (β * (Real.sqrt (2 * (N : ℝ)))⁻¹)) *
        (Real.sqrt t * β * (Real.sqrt (2 * (N : ℝ)))⁻¹) = β ^ 2 / (4 * (N : ℝ)) := by
      field_simp [hsqt_ne, hsqN_ne]
      rw [Real.sq_sqrt (by positivity)]; ring
    rw [Finset.sum_congr rfl fun p _ ↦ by rw [← mul_assoc, hcoeff], ← Finset.mul_sum]
    have hsum_int : ∑ p : Fin N × Fin N, ∫ g : Fin N × Fin N → ℝ,
        (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ (isingSpin (σ p.1) * isingSpin (σ p.2)) *
              (isingSpin (τ p.1) * isingSpin (τ p.2)))) ∂μ =
        ∫ g : Fin N × Fin N → ℝ, ∑ p : Fin N × Fin N,
          (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
              (fun σ τ ↦ (isingSpin (σ p.1) * isingSpin (σ p.2)) *
                (isingSpin (τ p.1) * isingSpin (τ p.2)))) ∂μ :=
      (integral_finsetSum Finset.univ fun p _ ↦
        (integrable_const _).sub (integrable_finsetSum Finset.univ fun c _ ↦
          (hint_exp2 c _ fun _ _ ↦ by simp [abs_mul, abs_isingSpin]).const_mul _)).symm
    rw [hsum_int]
    have hpoint (g : Fin N × Fin N → ℝ) :
        ∑ p : Fin N × Fin N, (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ (isingSpin (σ p.1) * isingSpin (σ p.2)) *
              (isingSpin (τ p.1) * isingSpin (τ p.2)))) =
        (N : ℝ) ^ 2 * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, ← sq, Finset.sum_comm]
      have hswap (c : Fin (k + 1)) :
          ∑ p : Fin N × Fin N, parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
              (fun σ τ ↦ (isingSpin (σ p.1) * isingSpin (σ p.2)) *
                (isingSpin (τ p.1) * isingSpin (τ p.2))) =
          (N : ℝ) ^ 2 * (parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
              (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2)) := by
        rw [← Finset.mul_sum, ← nestedExpect2_finsetSum hm]
        have hov : (fun σ τ : Fin N → Bool ↦ ∑ p : Fin N × Fin N,
            (isingSpin (σ p.1) * isingSpin (σ p.2)) * (isingSpin (τ p.1) * isingSpin (τ p.2))) =
            fun σ τ ↦ (N : ℝ) ^ 2 *
              siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2 := by
          ext σ τ
          rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow,
            ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN_ne), one_mul, sq,
            Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Function.comp_apply]; ring
        rw [hov, nestedExpect2_smul_right hm]; ring
      simp_rw [hswap, ← Finset.mul_sum]; ring
    simp_rw [hpoint, integral_const_mul]
    rw [integral_sub (integrable_const _) (integrable_finsetSum Finset.univ fun c _ ↦
      (hint_exp2 c _ fun σ τ ↦ by
        have h := abs_le.mpr (siteOverlap_mem_Icc (s := Finset.univ)
          (σ := isingSpin ∘ σ) (τ := isingSpin ∘ τ)
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin]))
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin])))
        rw [abs_pow]; exact (pow_le_one₀ (abs_nonneg _) h).trans (by norm_num)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun c _ ↦
      (hint_exp2 c _ fun σ τ ↦ by
        have h := abs_le.mpr (siteOverlap_mem_Icc (s := Finset.univ)
          (σ := isingSpin ∘ σ) (τ := isingSpin ∘ τ)
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin]))
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin])))
        rw [abs_pow]; exact (pow_le_one₀ (abs_nonneg _) h).trans (by norm_num)).const_mul _]
    simp_rw [integral_const_mul]
    field_simp [hN_ne]
  have hterm2 : ∫ g : Fin N × Fin N → ℝ,
      ∑ p : Fin k, guerraA' β q t p *
        zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p ∂μ =
      -(β ^ 2 / 2) * (N : ℝ) * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * q c *
        ∫ g : Fin N × Fin N → ℝ, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ∂μ) := by
    have hpt (g : Fin N × Fin N → ℝ) :
        ∑ p : Fin k, guerraA' β q t p *
          zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p =
        -(β ^ 2 / 2) * (N : ℝ) * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * q c *
          nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ))) := by
      have haa' (p : Fin k) : guerraA' β q t p * guerraA β q t p =
          -(β ^ 2 / 2) * (q p.succ - q p.castSucc) := by
        rw [guerraA', guerraA]
        have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
        have hq_nn : 0 ≤ q p.succ - q p.castSucc := sub_nonneg.mpr (hq (Fin.castSucc_le_succ p))
        have hsq1 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
        calc -(β * (2 * Real.sqrt (1 - t))⁻¹ * Real.sqrt (q p.succ - q p.castSucc)) *
              (β * Real.sqrt (1 - t) * Real.sqrt (q p.succ - q p.castSucc))
            = -(β ^ 2 / 2) * (Real.sqrt (1 - t) * (Real.sqrt (1 - t))⁻¹) *
                (Real.sqrt (q p.succ - q p.castSucc) * Real.sqrt (q p.succ - q p.castSucc)) := by
              ring
          _ = -(β ^ 2 / 2) * 1 * (q p.succ - q p.castSucc) := by
              rw [mul_inv_cancel₀ hsq1, Real.mul_self_sqrt hq_nn]
          _ = _ := by ring
      have hz (p : Fin k) : guerraA' β q t p *
          zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p =
          -(β ^ 2 / 2) * (N : ℝ) * ((q p.succ - q p.castSucc) * (1 - ∑ c : Fin (k + 1),
            if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
              nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
                (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) else 0)) := by
        rw [zDerivTerm_eq hm, ← mul_assoc, haa' p]
        have hsum_i : (∑ i : Fin N, (1 - ∑ c : Fin (k + 1),
            if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
              nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)) =
            (N : ℝ) * (1 - ∑ c : Fin (k + 1),
              if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
                nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
                  (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_comm, mul_sub, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hpc : (p : ℕ) < (c : ℕ)
          · simp only [hpc, ↓reduceIte, ← Finset.mul_sum, ← nestedExpect2_finsetSum hm]
            have hrov : (fun σ τ : Fin N → Bool ↦ ∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) =
                fun σ τ ↦ (N : ℝ) * siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) := by
              ext σ τ; rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
                mul_inv_cancel₀ hN_ne, one_mul]; rfl
            rw [hrov, nestedExpect2_smul_right hm]; ring
          · simp [hpc]
        rw [hsum_i]; ring
      simp_rw [hz, ← Finset.mul_sum]
      congr 1
      have hsub : ∑ p : Fin k, (q p.succ - q p.castSucc) * (1 - ∑ c : Fin (k + 1),
          if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
              (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) else 0) =
          (∑ p : Fin k, (q p.succ - q p.castSucc)) - ∑ c : Fin (k + 1),
            (∑ p : Fin k, if (p : ℕ) < (c : ℕ) then q p.succ - q p.castSucc else 0) *
              (parisiDeltaM k m c *
                nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
                  (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ))) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      rw [hsub]
      have htel : ∑ p : Fin k, (q p.succ - q p.castSucc) = 1 := by
        have := sum_ite_lt_succ_sub_castSucc q (Fin.last k)
        have hall : ∀ p : Fin k, (p : ℕ) < (Fin.last k : ℕ) := fun p ↦ p.isLt
        simpa [hall, hq0, hq1] using this
      rw [htel]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hqct := sum_ite_lt_succ_sub_castSucc q c
      rw [hq0, sub_zero] at hqct
      rw [hqct]; ring
    simp_rw [hpt, integral_const_mul]
    rw [integral_sub (integrable_const _) (integrable_finsetSum Finset.univ fun c _ ↦
      (hint_exp2 c _ fun σ τ ↦
        (abs_le.mpr (siteOverlap_mem_Icc (s := Finset.univ)
          (σ := isingSpin ∘ σ) (τ := isingSpin ∘ τ)
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin]))
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin])))).trans (by norm_num)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun c _ ↦
      (hint_exp2 c _ fun σ τ ↦
        (abs_le.mpr (siteOverlap_mem_Icc (s := Finset.univ)
          (σ := isingSpin ∘ σ) (τ := isingSpin ∘ τ)
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin]))
          (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin])))).trans (by norm_num)).const_mul _]
    simp_rw [integral_const_mul]
  rw [integral_add hint1 hint2, hterm1, hterm2, sum_parisiDeltaM_mul_sq m q hq0 hq1]
  have hsum_sq_nonneg : 0 ≤ ∑ c : Fin (k + 1), parisiDeltaM k m c *
      ∫ g : Fin N × Fin N → ℝ, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
        (fun σ τ ↦ (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) - q c) ^ 2) ∂μ := by
    refine Finset.sum_nonneg fun c _ ↦
      mul_nonneg (parisiDeltaM_nonneg hm_mono (fun i ↦ ⟨(hm i).le, hm1 i⟩) c) ?_
    exact integral_nonneg fun g ↦ nestedExpect2_nonneg hm _ _ fun σ τ ↦ sq_nonneg _
  have hcombine (c : Fin (k + 1)) :
      (∫ g : Fin N × Fin N → ℝ, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
        (fun σ τ ↦ (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) - q c) ^ 2) ∂μ) =
      (∫ g : Fin N × Fin N → ℝ, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
        (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2) ∂μ) -
      2 * q c * (∫ g : Fin N × Fin N → ℝ, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
        (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ∂μ) +
      q c ^ 2 := by
    have hpt (g : Fin N × Fin N → ℝ) :
        nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) - q c) ^ 2) =
        nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2) -
        2 * q c * nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) +
        q c ^ 2 := by
      have hexp : (fun σ τ : Fin N → Bool ↦
          (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) - q c) ^ 2) =
          fun σ τ ↦ (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2 +
            (- (2 * q c)) * siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) +
            q c ^ 2 := by
        ext σ τ; ring
      rw [hexp, nestedExpect2_add hm, nestedExpect2_add hm, nestedExpect2_smul_right hm,
        nestedExpect2_const hm]
      ring
    have hint_a := hint_exp2 c (fun σ τ ↦
      siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2) fun σ τ ↦ by
      have h1 := abs_le.mpr (siteOverlap_mem_Icc (s := Finset.univ)
        (σ := isingSpin ∘ σ) (τ := isingSpin ∘ τ)
        (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin]))
        (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin])))
      rw [abs_pow]; exact (pow_le_one₀ (abs_nonneg _) h1).trans (by norm_num)
    have hint_b := (hint_exp2 c (fun σ τ ↦
      siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) fun σ τ ↦
      (abs_le.mpr (siteOverlap_mem_Icc (s := Finset.univ)
        (σ := isingSpin ∘ σ) (τ := isingSpin ∘ τ)
        (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin]))
        (fun i _ ↦ abs_le.mp (by simp [abs_isingSpin])))).trans (by norm_num)).const_mul
      (2 * q c)
    simp_rw [hpt]
    rw [integral_add (f := fun g ↦
        (nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2)) -
        2 * q c * nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)))
      (g := fun _ ↦ q c ^ 2) (hint_a.sub hint_b) (integrable_const _),
      integral_sub hint_a hint_b, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hfinal : (N : ℝ)⁻¹ * ((β ^ 2 / 4 * (N : ℝ) * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
        ∫ g, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ^ 2) ∂μ)) +
        (-(β ^ 2 / 2) * (N : ℝ) * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * q c *
          ∫ g, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ∂μ))) +
        β ^ 2 / 4 * (1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * q c ^ 2) =
      -(β ^ 2 / 4) * ∑ c : Fin (k + 1), parisiDeltaM k m c *
        ∫ g, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) - q c) ^ 2) ∂μ := by
    simp_rw [hcombine, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmul_c1 : ∀ c : Fin (k + 1), parisiDeltaM k m c * (2 * q c *
        ∫ g, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
          (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ∂μ) =
        2 * (parisiDeltaM k m c * q c *
          ∫ g, nestedExpect2 N k c m (guerraA β q t) (guerraF N β h t g)
            (fun σ τ ↦ siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ∂μ) := fun c ↦ by
      ring
    simp_rw [hmul_c1, ← Finset.mul_sum]
    field_simp [hN_ne]; ring
  rw [hfinal]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hsum_sq_nonneg

private lemma guerra_upper_bound_pos {N : ℕ} (hN : 0 < N) (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) (hm_mono : Monotone m) (hm1 : ∀ i, m i ≤ 1)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) :
    (N : ℝ)⁻¹ * ∫ g : Fin N × Fin N → ℝ, Finset.univ.logSumExp (skField N β h g)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) ≤
      Real.log 2 + guerraCascade β k m q h -
        (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) := by
  let μ : Measure (Fin N × Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let Φ : ℝ → ℝ := fun t ↦
    (N : ℝ)⁻¹ * (∫ g : Fin N × Fin N → ℝ,
      nestedParisi N k m (guerraA β q t) (guerraF N β h t g) ∂μ) -
      (1 - t) * (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2)
  have hcont : ContinuousOn Φ (Set.Icc 0 1) :=
    ((continuousOn_guerraInt β h hm hq hq0 hq1).const_mul (N : ℝ)⁻¹).sub
      ((((continuous_const.sub continuous_id).mul continuous_const).mul
        continuous_const).continuousOn)
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt Φ
        ((N : ℝ)⁻¹ * (∫ g : Fin N × Fin N → ℝ,
          (nestedExpect N k m (guerraA β q t) (guerraF N β h t g) (guerraF' N β t g) +
            ∑ p : Fin k, guerraA' β q t p *
              zDerivTerm N k m (guerraA β q t) (guerraF N β h t g) p) ∂μ) +
          (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have h1 := (hasDerivAt_guerraInt (N := N) β h hm hq hq0 hq1 ht).const_mul (N : ℝ)⁻¹
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (β ^ 2 / 4) *
        ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2))
        (-(β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2)) t := by
      have hs := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (β ^ 2 / 4)
      exact (hs.mul_const _).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn Φ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        rw [interior_Icc] at ht
        exact guerra_deriv_nonpos hN β h hm hm_mono hm1 hq hq0 hq1 ht
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ1 : Φ 1 =
      (N : ℝ)⁻¹ * ∫ g : Fin N × Fin N → ℝ, Finset.univ.logSumExp (skField N β h g) ∂μ := by
    have ha1 : guerraA β q 1 = 0 := by ext p; simp [guerraA]
    have hF1 : ∀ g, guerraF N β h 1 g = skField N β h g := fun g ↦ by ext σ; simp [guerraF, skField]
    simp only [Φ, ha1, sub_self, zero_mul, sub_zero]
    congr 2; ext g; rw [hF1 g, nestedParisi_zero_coupling hm]
  have hΦ0 : Φ 0 = Real.log 2 + guerraCascade β k m q h -
      (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) := by
    have ha0 : guerraA β q 0 = fun p ↦ β * Real.sqrt (q p.succ - q p.castSucc) := by
      ext p; simp [guerraA]
    have hF0 : ∀ g, guerraF N β h 0 g = fun σ ↦ ∑ i : Fin N, h * isingSpin (σ i) := fun g ↦ by
      ext σ; simp [guerraF, Finset.mul_sum]
    have hsep : ∀ g, nestedParisi N k m (guerraA β q 0) (guerraF N β h 0 g) =
        (N : ℝ) * Real.log 2 + ∑ _i : Fin N, guerraCascade β k m q h := fun g ↦ by
      rw [ha0, hF0 g]
      exact nestedParisi_separable β (fun i ↦ ⟨hm i, hm1 i⟩) q (fun _ ↦ h)
    simp_rw [Φ, hsep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul, sub_zero, one_mul]
    rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  rw [← hΦ1, ← hΦ0]; exact hle

/-- **Guerra's 2003 RSB upper bound** for every finite volume `N > 0`, every `(β, h)`, and every
admissible step parameter `(m, q)`. -/
theorem guerra_sk_upper_bound {N : ℕ} (hN : 0 < N) (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm_mono : Monotone m) (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) :
    (N : ℝ)⁻¹ * ∫ g : Fin N × Fin N → ℝ, Finset.univ.logSumExp (skField N β h g)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) ≤
      Real.log 2 + guerraCascade β k m q h -
        (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) := by
  let m_n : ℕ → Fin k → ℝ := fun n i ↦ max (m i) (1 / ((n : ℝ) + 2))
  have hm_n_pos (n : ℕ) (i : Fin k) : 0 < m_n n i :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hm_n_mono (n : ℕ) : Monotone (m_n n) := fun i j hij ↦
    max_le_max (hm_mono hij) le_rfl
  have hm_n_le (n : ℕ) (i : Fin k) : m_n n i ≤ 1 := by
    have hdiv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by positivity)
    exact max_le (hm i).2 hdiv
  have hle_n (n : ℕ) :
      (N : ℝ)⁻¹ * ∫ g : Fin N × Fin N → ℝ, Finset.univ.logSumExp (skField N β h g)
          ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) ≤
        Real.log 2 + guerraCascade β k (m_n n) q h -
          (β ^ 2 / 4) * ∑ i : Fin k, m_n n i * (q i.succ ^ 2 - q i.castSucc ^ 2) :=
    guerra_upper_bound_pos hN β h (hm_n_pos n) (hm_n_mono n) (hm_n_le n) hq hq0 hq1
  have hmn_lim (i : Fin k) : Tendsto (fun n : ℕ ↦ m_n n i) atTop (𝓝 (m i)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmax := (tendsto_const_nhds (x := m i)).max h0
    simpa [m_n, max_eq_left (hm i).1] using hmax
  have hcas_lim : Tendsto (fun n : ℕ ↦ guerraCascade β k (m_n n) q h) atTop
      (𝓝 (guerraCascade β k m q h)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := tendsto_guerraCascade_m β hm q ε hε
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k, |m_n n i - m i| < δ :=
      eventually_all.mpr fun i ↦
        eventually_atTop.mpr (Metric.tendsto_atTop.mp (hmn_lim i) δ hδ)
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    exact ⟨N₀, fun n hn ↦ hclose (m_n n) (fun i ↦ ⟨hm_n_pos n i, hm_n_le n i⟩) (hN₀ n hn) h⟩
  have hquad_lim :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin k, m_n n i * (q i.succ ^ 2 - q i.castSucc ^ 2))
        atTop (𝓝 (∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (hmn_lim i).mul tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ ↦ Real.log 2 + guerraCascade β k (m_n n) q h -
      (β ^ 2 / 4) * ∑ i : Fin k, m_n n i * (q i.succ ^ 2 - q i.castSucc ^ 2))
      atTop (𝓝 (Real.log 2 + guerraCascade β k m q h -
        (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2))) :=
    ((tendsto_const_nhds (x := Real.log 2)).add hcas_lim).sub
      ((tendsto_const_nhds (x := β ^ 2 / 4)).mul hquad_lim)
  exact ge_of_tendsto hlim (Eventually.of_forall hle_n)

end GuerraInterpolationProof

end ProbabilityTheory
