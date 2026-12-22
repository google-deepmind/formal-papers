module

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import Mathlib.MeasureTheory.Integral.Average

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Gehring

/-!
# Real-Valued Concentric-Ball Gehring Reverse Hölder Self-Improvement

Real-valued concentric-ball reverse Hölder self-improvement (Gehring's lemma) on $\mathbb{R}^n$,
bridging `TauCeti.exists_setLAverage_rpow_add_le` with Bochner set-average inequalities on Euclidean
balls:

* `NormalizedPLaplace.gehring_reverseHolder_ball`: quantitative higher-integrability exponent
  $\delta \in (0, s - r)$ and constant $C \ge 1$ depending only on $(n, r, s, K)$ for nonnegative
  functions satisfying a concentric-ball reverse Hölder inequality on open sets $U \subseteq
  \mathbb{R}^n$.
* `NormalizedPLaplace.gehring_reverseHolder_ball_of_memLp`: specialization under global restricted
  `MemLp` hypotheses on $U$.

## Main declarations

* `NormalizedPLaplace.gehring_reverseHolder_ball`
* `NormalizedPLaplace.gehring_reverseHolder_ball_of_memLp`

## References

* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace NormalizedPLaplace

/-! ### Section 1: Real-Valued Concentric-Ball Gehring Self-Improvement -/

section BallGehring

private lemma dist_add_le_of_ball_subset_ball {n : ℕ} (hn : 1 ≤ n)
    {y z : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball y r₁ ⊆ Metric.ball z r₂) :
    dist y z + r₁ ≤ r₂ := by
  classical
  have hyz_lt : dist y z < r₂ := Metric.mem_ball.mp (hsub (Metric.mem_ball_self hr₁))
  by_contra hlt
  push Not at hlt
  let i₀ : Fin n := ⟨0, hn⟩
  let u : EuclideanSpace ℝ (Fin n) :=
    if y = z then EuclideanSpace.single i₀ 1 else ‖y - z‖⁻¹ • (y - z)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hyz : y = z
    · simp [u, hyz]
    · have hd : 0 < ‖y - z‖ := norm_sub_pos_iff.mpr hyz
      simp [u, hyz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  let t : ℝ := (r₂ - dist y z + r₁) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < r₁ := by dsimp [t]; linarith
  have hdist_wy : dist (y + t • u) y < r₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm,
      mul_one]
    exact ht_lt
  have hw_in : dist (y + t • u) z < r₂ :=
    Metric.mem_ball.mp (hsub (Metric.mem_ball.mpr hdist_wy))
  have hw_eq : dist (y + t • u) z = dist y z + t := by
    by_cases hyz : y = z
    · subst hyz
      rw [dist_self, zero_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    · have hd : 0 < ‖y - z‖ := norm_sub_pos_iff.mpr hyz
      have hvec : y + t • u - z = (1 + t * ‖y - z‖⁻¹) • (y - z) := by
        simp only [u, hyz, ↓reduceIte, smul_smul]
        rw [add_smul, one_smul, add_comm y, add_sub_assoc, add_comm]
      have hc : 0 ≤ 1 + t * ‖y - z‖⁻¹ := by positivity
      rw [dist_eq_norm, dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg hc, add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  linarith [show r₂ < dist y z + t by dsimp [t]; linarith]

private lemma closedBall_subset_closedBall_of_ball_subset_ball {n : ℕ} (hn : 1 ≤ n)
    {y z : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball y r₁ ⊆ Metric.ball z r₂) :
    Metric.closedBall y r₁ ⊆ Metric.closedBall z r₂ := by
  have hd := dist_add_le_of_ball_subset_ball hn hr₁ hsub
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  exact (dist_triangle x y z).trans (by linarith)

private lemma rpow_le_one_add_rpow_of_le {t p q : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hpq : p ≤ q) :
    t ^ p ≤ 1 + t ^ q := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : t ^ p ≤ 1 := Real.rpow_le_one ht ht1 hp.le
    have h2 : 0 ≤ t ^ q := Real.rpow_nonneg ht q
    linarith
  · have h1 : t ^ p ≤ t ^ q := Real.rpow_le_rpow_of_exponent_le ht1.le hpq
    linarith

private lemma aestronglyMeasurable_rpow_of_nonneg_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.restrict S)) (hnn : ∀ x ∈ S, 0 ≤ φ x) {p : ℝ} (hp : 0 ≤ p) :
    AEStronglyMeasurable (fun x ↦ φ x ^ p) (μ.restrict S) := by
  have hc : Continuous fun t : ℝ ↦ max t 0 ^ p :=
    (Real.continuous_rpow_const hp).comp (continuous_id.max continuous_const)
  refine (hc.comp_aestronglyMeasurable hφ).congr ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  simp [max_eq_left (hnn x hx)]

private lemma integrableOn_rpow_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.restrict S)) (hnn : ∀ x ∈ S, 0 ≤ φ x)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : IntegrableOn (fun x ↦ φ x ^ q) S μ) :
    IntegrableOn (fun x ↦ φ x ^ p) S μ := by
  refine ((integrableOn_const (C := (1 : ℝ)) hSfin).add hq).mono'
    (aestronglyMeasurable_rpow_of_nonneg_on hS hφ hnn hp.le) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn x hx) p)]
  exact rpow_le_one_add_rpow_of_le (hnn x hx) hp hpq

private lemma setAverage_nonneg_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {φ : α → ℝ} (hnn : ∀ᵐ x ∂μ.restrict S, 0 ≤ φ x) :
    0 ≤ ⨍ x in S, φ x ∂μ := by
  rw [setAverage_eq]
  exact smul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg_of_ae hnn)

private lemma setLAverage_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {φ : α → ℝ} (hInt : IntegrableOn φ S μ)
    (hnn : ∀ x ∈ S, 0 ≤ φ x) :
    ⨍⁻ x in S, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal (⨍ x in S, φ x ∂μ) := by
  rw [setLAverage_eq, ofReal_setAverage hInt (ae_restrict_of_forall_mem hS hnn)]

private lemma rpow_add_le_add_rpow_of_one_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) :
    (a + b) ^ (1 / p) ≤ a ^ (1 / p) + b ^ (1 / p) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set u := a ^ (1 / p)
  set v := b ^ (1 / p)
  have hu : 0 ≤ u := Real.rpow_nonneg ha _
  have hv : 0 ≤ v := Real.rpow_nonneg hb _
  rcases eq_or_lt_of_le (add_nonneg hu hv) with hsum0 | hsum_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have ha0 : a = 0 := by
      rw [← Real.rpow_one a, ← one_div_mul_cancel hp0.ne', Real.rpow_mul ha]
      change u ^ p = 0
      rw [hu0, Real.zero_rpow hp0.ne']
    have hb0 : b = 0 := by
      rw [← Real.rpow_one b, ← one_div_mul_cancel hp0.ne', Real.rpow_mul hb]
      change v ^ p = 0
      rw [hv0, Real.zero_rpow hp0.ne']
    rw [ha0, hb0, hu0, hv0, add_zero, Real.zero_rpow (one_div_pos.mpr hp0).ne']
  · have ha_eq : a = u ^ p := by
      rw [← Real.rpow_mul ha, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hb_eq : b = v ^ p := by
      rw [← Real.rpow_mul hb, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1 : (u / (u + v)) ^ p ≤ u / (u + v) :=
      Real.rpow_le_self_of_le_one (div_nonneg hu hsum_pos.le)
        ((div_le_one hsum_pos).mpr (le_add_of_nonneg_right hv)) hp
    have h2 : (v / (u + v)) ^ p ≤ v / (u + v) :=
      Real.rpow_le_self_of_le_one (div_nonneg hv hsum_pos.le)
        ((div_le_one hsum_pos).mpr (le_add_of_nonneg_left hu)) hp
    have hsum_p : a + b ≤ (u + v) ^ p := by
      rw [ha_eq, hb_eq]
      have hdiv : (u ^ p + v ^ p) / (u + v) ^ p ≤ 1 := by
        rw [add_div, ← Real.div_rpow hu hsum_pos.le, ← Real.div_rpow hv hsum_pos.le]
        linarith [show u / (u + v) + v / (u + v) = 1 by rw [← add_div, div_self hsum_pos.ne']]
      exact (div_le_one (Real.rpow_pos_of_pos hsum_pos p)).mp hdiv
    calc (a + b) ^ (1 / p)
        ≤ ((u + v) ^ p) ^ (1 / p) := Real.rpow_le_rpow (add_nonneg ha hb) hsum_p (by positivity)
      _ = u + v := by rw [← Real.rpow_mul hsum_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Real-valued concentric-ball Gehring reverse Hölder self-improvement on $\mathbb{R}^n$
($n \ge 1$): if nonnegative measurable functions $F, G$ on an open set $U \subseteq \mathbb{R}^n$
satisfy the local integrability and reverse Hölder inequality
$\dashint_{B(y, \rho)} F^r \le K (\dashint_{B(y, 2\rho)} F)^r + K \dashint_{B(y, 2\rho)} G^r$
for $1 < r < s$ and $K \ge 1$ on all balls with $\overline{B(y, 2\rho)} \subseteq U$, then there
exist $\delta \in (0, s - r)$ and $C \ge 1$ depending only on $n, r, s, K$ such that $F^{r+\delta}$
is integrable on $B(z, R)$ with uniform reverse Hölder control whenever
$\overline{B(z, 2R)} \subseteq U$. -/
theorem gehring_reverseHolder_ball {n : ℕ} (hn : 1 ≤ n) {r s : ℝ} (hr : 1 < r) (hrs : r < s)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ ∈ Set.Ioo 0 (s - r), ∃ C ≥ 1,
      ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      ∀ (F G : EuclideanSpace ℝ (Fin n) → ℝ),
        AEStronglyMeasurable F (volume.restrict U) →
        AEStronglyMeasurable G (volume.restrict U) →
        (∀ x ∈ U, 0 ≤ F x) →
        (∀ x ∈ U, 0 ≤ G x) →
        (∀ (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
          0 < ρ → Metric.closedBall y (2 * ρ) ⊆ U →
            IntegrableOn (fun x ↦ F x ^ r) (Metric.ball y (2 * ρ)) volume ∧
            IntegrableOn (fun x ↦ G x ^ s) (Metric.ball y (2 * ρ)) volume ∧
            ⨍ x in Metric.ball y ρ, F x ^ r ∂volume ≤
              K * (⨍ x in Metric.ball y (2 * ρ), F x ∂volume) ^ r +
              K * ⨍ x in Metric.ball y (2 * ρ), G x ^ r ∂volume) →
        ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),
          0 < R → Metric.closedBall z (2 * R) ⊆ U →
            IntegrableOn (fun x ↦ F x ^ (r + δ)) (Metric.ball z R) volume ∧
            (⨍ x in Metric.ball z R, F x ^ (r + δ) ∂volume) ^ (1 / (r + δ)) ≤
              C * (⨍ x in Metric.ball z (2 * R), F x ^ r ∂volume) ^ (1 / r) +
              C * (⨍ x in Metric.ball z (2 * R), G x ^ (r + δ) ∂volume) ^ (1 / (r + δ)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hK_nn : 0 ≤ K := zero_le_one.trans hK
  let δ₀ : ℝ := TauCeti.gehringGain (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) r K.toNNReal
  have hδ₀ : 0 < δ₀ := TauCeti.gehringGain_pos _ hr (by linarith [K.toNNReal.coe_nonneg])
  let δ : ℝ := min δ₀ ((s - r) / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ_lt : δ < s - r := (min_le_right _ _).trans_lt (by linarith)
  have hrδ_gt_one : 1 < r + δ := by linarith
  have hrδ_pos : 0 < r + δ := zero_lt_one.trans hrδ_gt_one
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_setLAverage_rpow_add_le
      (E := EuclideanSpace ℝ (Fin n)) (μ := volume) hr K.toNNReal hδ_pos (min_le_left _ _)
  let C : ℝ := max 1 ((C₀ : ℝ) ^ (1 / (r + δ)) * K ^ (1 / r))
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, C, le_max_left _ _,
    fun U hU F G hF_meas hG_meas hF_nn hG_nn hRH z R hR hB₂U ↦ ?_⟩
  let B := Metric.ball z R
  let B₂ := Metric.ball z (2 * R)
  have hF_ae_U : 0 ≤ᵐ[volume.restrict U] F := ae_restrict_of_forall_mem hU.measurableSet hF_nn
  have hB₂_sub_U : B₂ ⊆ U := Metric.ball_subset_closedBall.trans hB₂U
  have hB_sub_U : B ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hB₂_sub_U
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (F x)
  let h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ (K.toNNReal : ℝ≥0∞) ^ (1 / r) * ENNReal.ofReal (G x)
  have hg_meas : AEMeasurable g (volume.restrict B₂) :=
    (hF_meas.mono_measure (Measure.restrict_mono hB₂_sub_U le_rfl)).aemeasurable.ennreal_ofReal
  have hh_meas : AEMeasurable h (volume.restrict B₂) :=
    ((hG_meas.mono_measure (Measure.restrict_mono hB₂_sub_U
      le_rfl)).aemeasurable.ennreal_ofReal).const_mul _
  have hK_coe : ((K.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K hK_nn]
  have hstep := hC₀ (g := g) (h := h) (x₀ := z) (R := 2 * R) hg_meas hh_meas
    fun y ρ hρ hyB ↦ ?_
  · have hhalf : 2 * R / 2 = R := mul_div_cancel_left₀ R two_ne_zero
    rw [hhalf] at hstep
    obtain ⟨hInt_Fr_B₂, hInt_Gs_B₂, -⟩ := hRH z R hR hB₂U
    have hInt_Grδ_B₂ : IntegrableOn (fun x ↦ G x ^ (r + δ)) B₂ volume :=
      integrableOn_rpow_of_le measurableSet_ball measure_ball_lt_top.ne
        (hG_meas.mono_measure (Measure.restrict_mono hB₂_sub_U le_rfl))
        (fun x hx ↦ hG_nn x (hB₂_sub_U hx)) hrδ_pos (by linarith) hInt_Gs_B₂
    have hg_r_eq : ∀ᵐ x ∂volume.restrict B₂, g x ^ r = ENNReal.ofReal (F x ^ r) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂_sub_U hF_ae_U] with x hx
      exact ENNReal.ofReal_rpow_of_nonneg hx hr_pos.le
    have hh_rδ_eq : ∀ᵐ x ∂volume.restrict B₂,
        h x ^ (r + δ) =
          ENNReal.ofReal (K ^ ((r + δ) / r)) * ENNReal.ofReal (G x ^ (r + δ)) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp only [h, hK_coe]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hrδ_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_eq_div, ENNReal.ofReal_rpow_of_nonneg hK_nn (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (hG_nn x (hB₂_sub_U hx)) hrδ_pos.le]
    let A_F : ℝ := ⨍ x in B₂, F x ^ r ∂volume
    let A_G : ℝ := ⨍ x in B₂, G x ^ (r + δ) ∂volume
    have hAF_nn : 0 ≤ A_F :=
      setAverage_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ Real.rpow_nonneg (hF_nn x (hB₂_sub_U hx)) r)
    have hAG_nn : 0 ≤ A_G :=
      setAverage_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ Real.rpow_nonneg (hG_nn x (hB₂_sub_U hx)) (r + δ))
    have hrhs_F : ⨍⁻ x in B₂, g x ^ r ∂volume = ENNReal.ofReal A_F := by
      rw [laverage_congr hg_r_eq, setLAverage_ofReal_eq measurableSet_ball hInt_Fr_B₂
        (fun x hx ↦ Real.rpow_nonneg (hF_nn x (hB₂_sub_U hx)) r)]
    have hrhs_G : ⨍⁻ x in B₂, h x ^ (r + δ) ∂volume =
        ENNReal.ofReal (K ^ ((r + δ) / r) * A_G) := by
      rw [laverage_congr hh_rδ_eq, TauCeti.laverage_const_mul ENNReal.ofReal_ne_top,
        setLAverage_ofReal_eq measurableSet_ball hInt_Grδ_B₂
          (fun x hx ↦ Real.rpow_nonneg (hG_nn x (hB₂_sub_U hx)) (r + δ)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hK_nn _)]
    let M_rhs : ℝ := (C₀ : ℝ) * (A_F ^ ((r + δ) / r) + K ^ ((r + δ) / r) * A_G)
    have hMrhs_nn : 0 ≤ M_rhs := by positivity
    have hrhs_eq : (C₀ : ℝ≥0∞) * ((⨍⁻ x in B₂, g x ^ r ∂volume) ^ ((r + δ) / r) +
        ⨍⁻ x in B₂, h x ^ (r + δ) ∂volume) = ENNReal.ofReal M_rhs := by
      rw [hrhs_F, hrhs_G, ENNReal.ofReal_rpow_of_nonneg hAF_nn (by positivity),
        ← ENNReal.ofReal_add (Real.rpow_nonneg hAF_nn _) (by positivity),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C₀)]
    rw [hrhs_eq] at hstep
    have hg_rδ_B : ∀ᵐ x ∂volume.restrict B, g x ^ (r + δ) = ENNReal.ofReal (F x ^ (r + δ)) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact ENNReal.ofReal_rpow_of_nonneg (hF_nn x (hB_sub_U hx)) hrδ_pos.le
    have hB_fin : volume B ≠ ∞ := measure_ball_lt_top.ne
    have hInt_Frδ_B : IntegrableOn (fun x ↦ F x ^ (r + δ)) B volume := by
      refine ⟨aestronglyMeasurable_rpow_of_nonneg_on measurableSet_ball
        (hF_meas.mono_measure (Measure.restrict_mono hB_sub_U le_rfl))
        (fun x hx ↦ hF_nn x (hB_sub_U hx)) hrδ_pos.le, ?_⟩
      have henorm : ∀ᵐ x ∂volume.restrict B,
          ‖F x ^ (r + δ)‖ₑ = g x ^ (r + δ) := by
        filter_upwards [ae_restrict_mem measurableSet_ball, hg_rδ_B] with x hx hgx
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hF_nn x (hB_sub_U hx)) _), hgx]
      change ∫⁻ x in B, ‖F x ^ (r + δ)‖ₑ ∂volume < ∞
      rw [lintegral_congr_ae henorm, ← measure_mul_setLAverage _ hB_fin]
      exact (mul_le_mul_right hstep (volume B)).trans_lt
        (ENNReal.mul_lt_top hB_fin.lt_top ENNReal.ofReal_lt_top)
    refine ⟨hInt_Frδ_B, ?_⟩
    rw [laverage_congr hg_rδ_B, setLAverage_ofReal_eq measurableSet_ball hInt_Frδ_B
      (fun x hx ↦ Real.rpow_nonneg (hF_nn x (hB_sub_U hx)) (r + δ))] at hstep
    have hreal_le : ⨍ x in B, F x ^ (r + δ) ∂volume ≤ M_rhs :=
      (ENNReal.ofReal_le_ofReal_iff hMrhs_nn).mp hstep
    have hlhs_nn : 0 ≤ ⨍ x in B, F x ^ (r + δ) ∂volume :=
      setAverage_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ Real.rpow_nonneg (hF_nn x (hB_sub_U hx)) (r + δ))
    have h1 := Real.rpow_le_rpow hlhs_nn hreal_le (one_div_nonneg.mpr hrδ_pos.le)
    rw [Real.mul_rpow (NNReal.coe_nonneg C₀) (by positivity)] at h1
    have h2 := rpow_add_le_add_rpow_of_one_le (Real.rpow_nonneg hAF_nn ((r + δ) / r))
      (mul_nonneg (Real.rpow_nonneg hK_nn ((r + δ) / r)) hAG_nn) hrδ_gt_one.le
    have hexp_F : (A_F ^ ((r + δ) / r)) ^ (1 / (r + δ)) = A_F ^ (1 / r) := by
      rw [← Real.rpow_mul hAF_nn, div_mul_div_cancel₀' hrδ_pos.ne']
    have hexp_G : (K ^ ((r + δ) / r) * A_G) ^ (1 / (r + δ)) =
        K ^ (1 / r) * A_G ^ (1 / (r + δ)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hK_nn _) hAG_nn, ← Real.rpow_mul hK_nn,
        div_mul_div_cancel₀' hrδ_pos.ne']
    rw [hexp_F, hexp_G] at h2
    have hK_ge1 : 1 ≤ K ^ (1 / r) := Real.one_le_rpow hK (one_div_nonneg.mpr hr_pos.le)
    have hC₀_le_C : (C₀ : ℝ) ^ (1 / (r + δ)) ≤ C := by
      calc (C₀ : ℝ) ^ (1 / (r + δ))
          ≤ (C₀ : ℝ) ^ (1 / (r + δ)) * K ^ (1 / r) :=
            le_mul_of_one_le_right (Real.rpow_nonneg (NNReal.coe_nonneg C₀) _) hK_ge1
        _ ≤ C := le_max_right _ _
    have hCK_le_C : (C₀ : ℝ) ^ (1 / (r + δ)) * K ^ (1 / r) ≤ C := le_max_right _ _
    calc (⨍ x in B, F x ^ (r + δ) ∂volume) ^ (1 / (r + δ))
        ≤ (C₀ : ℝ) ^ (1 / (r + δ)) * (A_F ^ (1 / r) + K ^ (1 / r) * A_G ^ (1 / (r + δ))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (NNReal.coe_nonneg C₀) _))
      _ = (C₀ : ℝ) ^ (1 / (r + δ)) * A_F ^ (1 / r) +
            ((C₀ : ℝ) ^ (1 / (r + δ)) * K ^ (1 / r)) * A_G ^ (1 / (r + δ)) := by ring
      _ ≤ C * A_F ^ (1 / r) + C * A_G ^ (1 / (r + δ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hC₀_le_C (Real.rpow_nonneg hAF_nn _))
            (mul_le_mul_of_nonneg_right hCK_le_C (Real.rpow_nonneg hAG_nn _))
  · have hsub_cl : Metric.closedBall y (2 * ρ) ⊆ U :=
      (closedBall_subset_closedBall_of_ball_subset_ball hn (by positivity) hyB).trans hB₂U
    obtain ⟨hInt_Fr, hInt_Gs, hAvg⟩ := hRH y ρ hρ hsub_cl
    let B' := Metric.ball y (2 * ρ)
    have hB'_sub_U : B' ⊆ U := Metric.ball_subset_closedBall.trans hsub_cl
    have hBy_sub_U : Metric.ball y ρ ⊆ U :=
      (Metric.ball_subset_ball (by linarith)).trans hB'_sub_U
    have hInt_F_B' : IntegrableOn F B' volume := by
      have h1 := integrableOn_rpow_of_le measurableSet_ball measure_ball_lt_top.ne
        (hF_meas.mono_measure (Measure.restrict_mono hB'_sub_U le_rfl))
        (fun x hx ↦ hF_nn x (hB'_sub_U hx)) one_pos hr.le hInt_Fr
      simpa only [Real.rpow_one] using h1
    have hInt_Gr_B' : IntegrableOn (fun x ↦ G x ^ r) B' volume :=
      integrableOn_rpow_of_le measurableSet_ball measure_ball_lt_top.ne
        (hG_meas.mono_measure (Measure.restrict_mono hB'_sub_U le_rfl))
        (fun x hx ↦ hG_nn x (hB'_sub_U hx)) hr_pos hrs.le hInt_Gs
    have hInt_Fr_By : IntegrableOn (fun x ↦ F x ^ r) (Metric.ball y ρ) volume :=
      hInt_Fr.mono_set (Metric.ball_subset_ball (by linarith))
    have hg_By : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ), g x ^ r = ENNReal.ofReal (F x ^ r) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact ENNReal.ofReal_rpow_of_nonneg (hF_nn x (hBy_sub_U hx)) hr_pos.le
    have hh_B' : ∀ᵐ x ∂volume.restrict B',
        h x ^ r = ENNReal.ofReal K * ENNReal.ofReal (G x ^ r) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp only [h, hK_coe]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (hG_nn x (hB'_sub_U hx)) hr_pos.le]
    have hlhs : ⨍⁻ x in Metric.ball y ρ, g x ^ r ∂volume =
        ENNReal.ofReal (⨍ x in Metric.ball y ρ, F x ^ r ∂volume) := by
      rw [laverage_congr hg_By, setLAverage_ofReal_eq measurableSet_ball hInt_Fr_By
        (fun x hx ↦ Real.rpow_nonneg (hF_nn x (hBy_sub_U hx)) r)]
    have hrhs1 : ⨍⁻ x in B', g x ∂volume = ENNReal.ofReal (⨍ x in B', F x ∂volume) :=
      setLAverage_ofReal_eq measurableSet_ball hInt_F_B' (fun x hx ↦ hF_nn x (hB'_sub_U hx))
    have hrhs2 : ⨍⁻ x in B', h x ^ r ∂volume =
        ENNReal.ofReal (K * ⨍ x in B', G x ^ r ∂volume) := by
      rw [laverage_congr hh_B', TauCeti.laverage_const_mul ENNReal.ofReal_ne_top,
        setLAverage_ofReal_eq measurableSet_ball hInt_Gr_B'
          (fun x hx ↦ Real.rpow_nonneg (hG_nn x (hB'_sub_U hx)) r),
        ← ENNReal.ofReal_mul hK_nn]
    have hF_avg_nn : 0 ≤ ⨍ x in B', F x ∂volume :=
      setAverage_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ hF_nn x (hB'_sub_U hx))
    have hG_avg_nn : 0 ≤ ⨍ x in B', G x ^ r ∂volume :=
      setAverage_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ Real.rpow_nonneg (hG_nn x (hB'_sub_U hx)) r)
    rw [hlhs, hK_coe, hrhs1, hrhs2, ENNReal.ofReal_rpow_of_nonneg hF_avg_nn hr_pos.le,
      ← ENNReal.ofReal_mul hK_nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hAvg

/-- Global `MemLp`-hypothesis specialization of `NormalizedPLaplace.gehring_reverseHolder_ball`:
when nonnegative functions $F \in L^r(U)$ and $G \in L^s(U)$ ($1 < r < s$) satisfy
$\dashint_{B(y, \rho)} F^r \le K (\dashint_{B(y, 2\rho)} F)^r + K \dashint_{B(y, 2\rho)} G^r$
on every ball with $\overline{B(y, 2\rho)} \subseteq U$, there exist $\delta \in (0, s - r)$ and
$C \ge 1$ depending only on $n, r, s, K$ giving $L^{r+\delta}$ self-improvement on concentric
balls. -/
theorem gehring_reverseHolder_ball_of_memLp {n : ℕ} (hn : 1 ≤ n) {r s : ℝ} (hr : 1 < r)
    (hrs : r < s) {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ ∈ Set.Ioo 0 (s - r), ∃ C ≥ 1,
      ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      ∀ (F G : EuclideanSpace ℝ (Fin n) → ℝ),
        MemLp F (ENNReal.ofReal r) (volume.restrict U) →
        MemLp G (ENNReal.ofReal s) (volume.restrict U) →
        (∀ x ∈ U, 0 ≤ F x) →
        (∀ x ∈ U, 0 ≤ G x) →
        (∀ (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
          0 < ρ → Metric.closedBall y (2 * ρ) ⊆ U →
            ⨍ x in Metric.ball y ρ, F x ^ r ∂volume ≤
              K * (⨍ x in Metric.ball y (2 * ρ), F x ∂volume) ^ r +
              K * ⨍ x in Metric.ball y (2 * ρ), G x ^ r ∂volume) →
        ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),
          0 < R → Metric.closedBall z (2 * R) ⊆ U →
            IntegrableOn (fun x ↦ F x ^ (r + δ)) (Metric.ball z R) volume ∧
            (⨍ x in Metric.ball z R, F x ^ (r + δ) ∂volume) ^ (1 / (r + δ)) ≤
              C * (⨍ x in Metric.ball z (2 * R), F x ^ r ∂volume) ^ (1 / r) +
              C * (⨍ x in Metric.ball z (2 * R), G x ^ (r + δ) ∂volume) ^ (1 / (r + δ)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hs_pos : 0 < s := hr_pos.trans hrs
  obtain ⟨δ, hδ, C, hC, hmain⟩ := gehring_reverseHolder_ball hn hr hrs hK
  refine ⟨δ, hδ, C, hC, fun U hU F G hF hG hF_nn hG_nn hRH ↦
    hmain U hU F G hF.aestronglyMeasurable hG.aestronglyMeasurable hF_nn hG_nn
      fun y ρ hρ hsub ↦ ?_⟩
  have hB_sub : Metric.ball y (2 * ρ) ⊆ U := Metric.ball_subset_closedBall.trans hsub
  have hF_B : MemLp F (ENNReal.ofReal r) (volume.restrict (Metric.ball y (2 * ρ))) :=
    hF.mono_measure (Measure.restrict_mono hB_sub le_rfl)
  have hG_B : MemLp G (ENNReal.ofReal s) (volume.restrict (Metric.ball y (2 * ρ))) :=
    hG.mono_measure (Measure.restrict_mono hB_sub le_rfl)
  have hInt_Fr : IntegrableOn (fun x ↦ F x ^ r) (Metric.ball y (2 * ρ)) volume := by
    have hnorm := hF_B.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr_pos.le] at hnorm
    refine hnorm.congr (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hF_nn x (hB_sub hx))]
  have hInt_Gs : IntegrableOn (fun x ↦ G x ^ s) (Metric.ball y (2 * ρ)) volume := by
    have hnorm := hG_B.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hs_pos.le] at hnorm
    refine hnorm.congr (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hG_nn x (hB_sub hx))]
  exact ⟨hInt_Fr, hInt_Gs, hRH y ρ hρ hsub⟩

end BallGehring

end NormalizedPLaplace
