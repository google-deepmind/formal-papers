module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ahlfors–David Regular Measures and Newtonian Kernel Estimates

This module introduces global $n$-Ahlfors–David regular Radon measures `IsADRMeasureWith`, proves
their global upper growth, rescaling invariance, local Hausdorff measure bounds, and Lebesgue
nullity, and develops the fundamental Newtonian kernel `newtonKernel` ($n \ge 1$ uniformly) with
its Fréchet derivative, second-order Taylor remainder estimate, and dyadic-annuli local
integrability bounds.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section ADRMeasure

variable {n : ℕ}

/-- An $(n, C)$-Ahlfors–David regular Radon measure $\mu$ on $\mathbb{R}^{n+1}$ supported on a
nonempty closed set $E$: $\mu(E^c) = 0$ and $C^{-1} r^n \le \mu(B(x, r)) \le C r^n$ for all
$x \in E$ and $r > 0$. -/
def IsADRMeasureWith (n : ℕ) (C : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  0 < C ∧ IsClosed E ∧ E.Nonempty ∧ μ Eᶜ = 0 ∧
    ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (C⁻¹ * r ^ n) ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ n)

lemma IsADRMeasureWith.C_pos {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) : 0 < C := h.1

lemma IsADRMeasureWith.isClosed {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) : IsClosed E :=
  h.2.1

lemma IsADRMeasureWith.nonempty {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) : E.Nonempty :=
  h.2.2.1

lemma IsADRMeasureWith.measure_compl {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) : μ Eᶜ = 0 :=
  h.2.2.2.1

lemma IsADRMeasureWith.ball_le {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ n) :=
  (h.2.2.2.2 x hx r hr).2

lemma IsADRMeasureWith.le_ball {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (C⁻¹ * r ^ n) ≤ μ (Metric.ball x r) :=
  (h.2.2.2.2 x hx r hr).1

lemma IsADRMeasureWith.measure_ball_zero_of_notMem {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∉ E) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball z δ ⊆ Eᶜ ∧ μ (Metric.ball z δ) = 0 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp h.isClosed.isOpen_compl z hz
  exact ⟨δ, hδ, hsub, measure_mono_null hsub h.measure_compl⟩

/-- Every $(n, C)$-ADR measure has global $n$-dimensional upper growth with constant $2^n C$. -/
lemma IsADRMeasureWith.hasUpperGrowth {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) :
    HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := by
  refine ⟨by have := h.C_pos; positivity, fun x r hr ↦ ?_⟩
  by_cases hne : (Metric.ball x r ∩ E).Nonempty
  · obtain ⟨y, hyB, hyE⟩ := hne
    have hsub : Metric.ball x r ∩ E ⊆ Metric.ball y (2 * r) := fun z ⟨hzB, _⟩ ↦ by
      rw [Metric.mem_ball] at hyB hzB ⊢
      linarith [dist_triangle_right z y x]
    calc μ (Metric.ball x r)
        = μ (Metric.ball x r ∩ E) + μ (Metric.ball x r \ E) := by
            rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
              (measurableSet_ball.diff h.isClosed.measurableSet), inter_union_sdiff]
      _ = μ (Metric.ball x r ∩ E) := by
            rw [measure_mono_null (sdiff_subset_iff.mpr (by intro z _; tauto)) h.measure_compl,
              add_zero]
      _ ≤ μ (Metric.ball y (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ n) := h.ball_le hyE (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * C * r ^ n) := by congr 1; ring
  · rw [not_nonempty_iff_eq_empty] at hne
    have hsub : Metric.ball x r ⊆ Eᶜ := fun z hzB hzE ↦ by
      have : z ∈ Metric.ball x r ∩ E := ⟨hzB, hzE⟩
      rw [hne] at this; exact this
    rw [measure_mono_null hsub h.measure_compl]
    exact zero_le

lemma IsADRMeasureWith.isLocallyFiniteMeasure {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  exact (h.hasUpperGrowth.2 x 1 one_pos).trans_lt ENNReal.ofReal_lt_top

lemma IsADRMeasureWith.sigmaFinite {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) :
    SigmaFinite μ :=
  let _ := h.isLocallyFiniteMeasure
  inferInstance

lemma HasUpperGrowth.measure_singleton {C : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : μ {x} = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  by_cases hεtop : ε = ⊤
  · simp [hεtop]
  set r : ℝ := min 1 ((ε.toReal / (C + 1)) / 2)
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hr : 0 < r := lt_min one_pos (by have := hμ.1; positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrn : r ^ n ≤ r := by
    calc r ^ n = r ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
      _ = r ^ (n - 1) * r := pow_succ _ _
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr1) hr.le
      _ = r := one_mul r
  have hcr : C * r ^ n ≤ ε.toReal := by
    have h1 : r ≤ (ε.toReal / (C + 1)) / 2 := min_le_right _ _
    have hC1 : 0 < C + 1 := by linarith [hμ.1]
    have h2 : C * r ≤ C * ((ε.toReal / (C + 1)) / 2) :=
      mul_le_mul_of_nonneg_left h1 hμ.1.le
    have h3 : C * ((ε.toReal / (C + 1)) / 2) ≤ (C + 1) * (ε.toReal / (C + 1)) := by
      have hdiv : 0 ≤ ε.toReal / (C + 1) := by positivity
      nlinarith [hμ.1]
    rw [mul_div_cancel₀ _ hC1.ne'] at h3
    calc C * r ^ n ≤ C * r := mul_le_mul_of_nonneg_left hrn hμ.1.le
      _ ≤ ε.toReal := h2.trans h3
  calc μ {x} ≤ μ (Metric.ball x r) :=
        measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
    _ ≤ ENNReal.ofReal (C * r ^ n) := hμ.2 x r hr
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hcr
    _ = ε := ENNReal.ofReal_toReal hεtop

lemma IsADRMeasureWith.rescaleMeasure {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    IsADRMeasureWith n C (MeasureTheory.rescaleMeasure n x₀ r μ)
      ((fun y ↦ r⁻¹ • (y - x₀)) '' E) := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun y ↦ r⁻¹ • (y - x₀)
      invFun := fun w ↦ x₀ + r • w
      left_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hr.ne']
      right_inv := fun w ↦ by simp [smul_smul, inv_mul_cancel₀ hr.ne']
      continuous_toFun := (continuous_id.sub continuous_const).const_smul r⁻¹
      continuous_invFun := continuous_const.add (continuous_id.const_smul r) }
  refine ⟨h.C_pos, e.isClosed_image.mpr h.isClosed, h.nonempty.image _, ?_, fun z hz s hs ↦ ?_⟩
  · have hmeas : MeasurableSet ((fun y ↦ r⁻¹ • (y - x₀)) '' E)ᶜ :=
      (e.isClosed_image.mpr h.isClosed).measurableSet.compl
    rw [rescaleMeasure_apply x₀ hr μ hmeas]
    have himg : (fun y ↦ x₀ + r • y) '' ((fun y ↦ r⁻¹ • (y - x₀)) '' E)ᶜ ⊆ Eᶜ := by
      rintro y ⟨w, hw, rfl⟩ hE
      exact hw ⟨x₀ + r • w, hE, by simp [smul_smul, inv_mul_cancel₀ hr.ne']⟩
    rw [measure_mono_null himg h.measure_compl, mul_zero]
  · obtain ⟨y, hyE, rfl⟩ := hz
    have hpt : x₀ + r • (r⁻¹ • (y - x₀)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    rw [rescaleMeasure_ball x₀ hr μ _ s, hpt]
    have hpow : ∀ a : ℝ, 0 ≤ a →
        ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal (a * (r * s) ^ n) =
          ENNReal.ofReal (a * s ^ n) := fun a ha ↦ by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_pow,
        show r ^ (-(n : ℝ)) * (a * (r ^ n * s ^ n)) =
            a * ((r ^ (-(n : ℝ)) * r ^ (n : ℝ)) * s ^ n) by rw [Real.rpow_natCast]; ring,
        ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
    constructor
    · rw [← hpow C⁻¹ (inv_nonneg.mpr h.C_pos.le)]
      exact mul_le_mul_right (h.le_ball hyE (mul_pos hr hs)) _
    · rw [← hpow C h.C_pos.le]
      exact mul_le_mul_right (h.ball_le hyE (mul_pos hr hs)) _

/-- Every infinite-diameter $(n, C)$-ADR set defines a global $(n, C)$-ADR measure
`μH[n].restrict E`. -/
lemma IsADRegularSetWith.isADRMeasureWith_of_ediam_eq_top {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (hdiam : Metric.ediam E = ⊤) :
    IsADRMeasureWith n C (μH[n].restrict E) E := by
  refine ⟨hE.pos_constant, hE.isClosed, hE.nonempty, ?_, fun x hx r hr ↦ ?_⟩
  · rw [Measure.restrict_apply hE.isClosed.measurableSet.compl]
    simp
  · rw [Measure.restrict_apply measurableSet_ball, inter_comm]
    have hle : ENNReal.ofReal r ≤ Metric.ediam E := by simp [hdiam]
    exact ⟨hE.lower_bound hx hr hle, hE.upper_bound hx hr hle⟩

/-- Maximal $r$-separated covering net in $E \cap B(x_0, R)$ with cardinality bound
$S.\text{card} \cdot r^n \le 4^n C^2 (R + 1)^n$. -/
private lemma IsADRMeasureWith.exists_net_inter_ball {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (↑S : Set _) ⊆ E ∩ Metric.ball x₀ R ∧
      (∀ y ∈ E ∩ Metric.ball x₀ R, ∃ a ∈ S, dist y a < r) ∧
      (S.card : ℝ) * (r ^ n) ≤ (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n := by
  have hsep_bound : ∀ S : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ E ∩ Metric.ball x₀ R →
      (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).Pairwise (fun a b ↦ r ≤ dist a b) →
      (S.card : ℝ) * (C⁻¹ * (r / 2) ^ n) ≤ (2 : ℝ) ^ n * C * (R + 1) ^ n := by
    intro S hSsub hSsep
    have hdisj : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        (fun a ↦ Metric.ball a (r / 2)) := by
      intro a ha b hb hab
      simp only [Function.onFun, Set.disjoint_left]
      intro z hza hzb
      have h1 : dist z a < r / 2 := Metric.mem_ball.mp hza
      have h2 : dist z b < r / 2 := Metric.mem_ball.mp hzb
      have h3 : r ≤ dist a b := hSsep ha hb hab
      linarith [dist_triangle_left a b z]
    have hsub_big : (⋃ a ∈ S, Metric.ball a (r / 2)) ⊆ Metric.ball x₀ (R + 1) := by
      intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨a, haS, hza⟩ := hz
      have haB : dist a x₀ < R := Metric.mem_ball.mp (hSsub haS).2
      have hza' : dist z a < r / 2 := Metric.mem_ball.mp hza
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z a x₀])
    have hsum_le : ∑ a ∈ S, μ (Metric.ball a (r / 2)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * C * (R + 1) ^ n) := by
      calc ∑ a ∈ S, μ (Metric.ball a (r / 2))
          = μ (⋃ a ∈ S, Metric.ball a (r / 2)) :=
            (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm
        _ ≤ μ (Metric.ball x₀ (R + 1)) := measure_mono hsub_big
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * C * (R + 1) ^ n) :=
            h.hasUpperGrowth.2 x₀ (R + 1) (by positivity)
    have hsum_ge : ENNReal.ofReal ((S.card : ℝ) * (C⁻¹ * (r / 2) ^ n)) ≤
        ∑ a ∈ S, μ (Metric.ball a (r / 2)) := by
      calc ENNReal.ofReal ((S.card : ℝ) * (C⁻¹ * (r / 2) ^ n))
          = ∑ _a ∈ S, ENNReal.ofReal (C⁻¹ * (r / 2) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ∑ a ∈ S, μ (Metric.ball a (r / 2)) :=
            Finset.sum_le_sum fun a ha ↦ h.le_ball (hSsub ha).1 (half_pos hr)
    exact (ENNReal.ofReal_le_ofReal_iff (by have := h.C_pos; positivity)).mp
      (hsum_ge.trans hsum_le)
  set Nmax := Nat.ceil (((2 : ℝ) ^ n * C * (R + 1) ^ n) / (C⁻¹ * (r / 2) ^ n))
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset (EuclideanSpace ℝ (Fin (n + 1))),
    S.card = k ∧ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ E ∩ Metric.ball x₀ R ∧
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).Pairwise (fun a b ↦ r ≤ dist a b)
  have hP_bd : ∀ k, P k → k ≤ Nmax := by
    rintro k ⟨S, hcard, hsub, hsep⟩
    have hpos : 0 < C⁻¹ * (r / 2) ^ n := by have := h.C_pos; positivity
    rw [← hcard]
    have hleR : (S.card : ℝ) ≤ (Nmax : ℝ) :=
      ((le_div_iff₀ hpos).mpr (hsep_bound S hsub hsep)).trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hleR
  have hmax_aux : ∀ m : ℕ, P 0 → ∃ k ≤ m, P k ∧ ∀ j ≤ m, P j → j ≤ k := by
    intro m hP0
    induction m with
    | zero => exact ⟨0, le_rfl, hP0, fun j hj _ ↦ hj⟩
    | succ m ih =>
      by_cases hPm1 : P (m + 1)
      · exact ⟨m + 1, le_rfl, hPm1, fun j hj _ ↦ hj⟩
      · obtain ⟨k, hkm, hPk, hmax⟩ := ih
        refine ⟨k, Nat.le_succ_of_le hkm, hPk, fun j hj hPj ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact (hPm1 hPj).elim
        · exact hmax j (Nat.lt_succ_iff.mp hlt) hPj
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  obtain ⟨kmax, _, ⟨S, hScard, hSsub, hSsep⟩, hkmax⟩ := hmax_aux Nmax hP0
  refine ⟨S, hSsub, fun y hy ↦ ?_, ?_⟩
  · by_contra hnone
    push Not at hnone
    have hy_not : y ∉ S := fun hyS ↦ by
      have := hnone y hyS
      rw [dist_self] at this
      linarith
    have hP_succ : P (kmax + 1) :=
      ⟨insert y S, by rw [Finset.card_insert_of_notMem hy_not, hScard],
        by rw [Finset.coe_insert]; exact insert_subset hy hSsub,
        by
          rw [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨hSsep, fun a ha _ ↦ ⟨hnone a ha, by rw [dist_comm]; exact hnone a ha⟩⟩⟩
    have hle := hkmax (kmax + 1) (hP_bd _ hP_succ) hP_succ
    omega
  · have hb := hsep_bound S hSsub hSsep
    have hCpos : 0 < C := h.C_pos
    have h2 : (r / 2) ^ n = r ^ n / (2 : ℝ) ^ n := div_pow r 2 n
    rw [h2] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * C)
    have hL : (2 : ℝ) ^ n * C * ((S.card : ℝ) * (C⁻¹ * (r ^ n / (2 : ℝ) ^ n))) =
        (S.card : ℝ) * r ^ n := by
      field_simp [hCpos.ne']
    have hR' : (2 : ℝ) ^ n * C * ((2 : ℝ) ^ n * C * (R + 1) ^ n) =
        (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n := by
      have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ n * C * ((2 : ℝ) ^ n * C * (R + 1) ^ n)
          = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * (C * C) * (R + 1) ^ n := by ring
        _ = (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n := by rw [h4, sq]
    linarith

/-- Hausdorff $n$-measure of $E \cap B(x_0, R)$ is bounded by $8^n C^2 (R + 1)^n$ for any
$(n, C)$-ADR measure $\mu$ supported on $E$. -/
lemma IsADRMeasureWith.hausdorffMeasure_inter_ball_le {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    μH[n] (E ∩ Metric.ball x₀ R) ≤
      ENNReal.ofReal ((8 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n) := by
  rw [hausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ ?_
  set δ' : ℝ := if δ = ⊤ then 1 else δ.toReal
  have hδ'_pos : 0 < δ' := by
    by_cases ht : δ = ⊤
    · simp [δ', ht]
    · simp only [δ', ht, ↓reduceIte]
      exact ENNReal.toReal_pos hδ.ne' ht
  have hδ'_le : ENNReal.ofReal δ' ≤ δ := by
    by_cases ht : δ = ⊤
    · simp [ht]
    · simp only [δ', ht, ↓reduceIte, ENNReal.ofReal_toReal ht, le_rfl]
  set r : ℝ := min (δ' / 4) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_δ' : 2 * r ≤ δ' := by linarith [min_le_left (δ' / 4) (1 / 4)]
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨S, _, hScov, hScard⟩ := h.exists_net_inter_ball x₀ hR hr_pos hr_le_one
  let e := S.equivFin
  let t : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    if hi : i < S.card then Metric.ball (e.symm ⟨i, hi⟩).val r else ∅
  have ht_cov : E ∩ Metric.ball x₀ R ⊆ ⋃ i, t i := by
    intro y hy
    obtain ⟨a, haS, hya⟩ := hScov y hy
    refine mem_iUnion.mpr ⟨(e ⟨a, haS⟩).val, ?_⟩
    have hlt : (e ⟨a, haS⟩).val < S.card := (e ⟨a, haS⟩).isLt
    simp only [t, hlt, ↓reduceDIte]
    have heq : (e.symm ⟨(e ⟨a, haS⟩).val, hlt⟩).val = a :=
      congrArg Subtype.val (e.symm_apply_apply ⟨a, haS⟩)
    rw [heq]
    exact Metric.mem_ball.mpr hya
  have hediam_ball : ∀ a : EuclideanSpace ℝ (Fin (n + 1)),
      Metric.ediam (Metric.ball a r) ≤ ENNReal.ofReal (2 * r) := fun a ↦ by
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    have hx' : dist x a < r := Metric.mem_ball.mp hx
    have hy' : dist y a < r := Metric.mem_ball.mp hy
    linarith [dist_triangle_right x y a]
  have ht_diam : ∀ i, Metric.ediam (t i) ≤ δ := fun i ↦ by
    by_cases hi : i < S.card
    · simp only [t, hi, ↓reduceDIte]
      exact (hediam_ball _).trans ((ENNReal.ofReal_le_ofReal hr_le_δ').trans hδ'_le)
    · simp [t, hi]
  refine (iInf₂_le t ht_cov).trans ((iInf_le _ ht_diam).trans ?_)
  have hsum_eq : ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (n : ℝ) =
      ∑ i ∈ Finset.range S.card,
        ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (n : ℝ) := by
    refine tsum_eq_sum fun i hi ↦ ?_
    have hge : ¬ i < S.card := by simpa [Finset.mem_range] using hi
    simp [t, hge]
  rw [hsum_eq]
  have hterm : ∀ i ∈ Finset.range S.card,
      (⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (n : ℝ)) ≤
        ENNReal.ofReal ((2 * r) ^ n) := fun i hi ↦ by
    have hlt : i < S.card := Finset.mem_range.mp hi
    simp only [t, hlt, ↓reduceDIte]
    refine iSup_le fun _ ↦ ?_
    calc Metric.ediam (Metric.ball (e.symm ⟨i, hlt⟩).val r) ^ (n : ℝ)
        ≤ ENNReal.ofReal (2 * r) ^ (n : ℝ) :=
          ENNReal.rpow_le_rpow (hediam_ball _) (Nat.cast_nonneg n)
      _ = ENNReal.ofReal ((2 * r) ^ n) := by
          rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
  calc ∑ i ∈ Finset.range S.card,
        ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (n : ℝ)
      ≤ ∑ _i ∈ Finset.range S.card, ENNReal.ofReal ((2 * r) ^ n) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * r) ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((8 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h8 : (2 : ℝ) ^ n * (4 : ℝ) ^ n = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        calc (S.card : ℝ) * (2 * r) ^ n
            = (2 : ℝ) ^ n * ((S.card : ℝ) * r ^ n) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n) :=
              mul_le_mul_of_nonneg_left hScard (by positivity)
          _ = (8 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n := by rw [← h8]; ring

/-- Every $(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$ has Lebesgue measure zero. -/
lemma IsADRMeasureWith.volume_eq_zero {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsADRMeasureWith n C μ E) :
    volume E = 0 := by
  have hcov : E ⊆ ⋃ k : ℕ, E ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (k + 1) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨k, hx, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  set R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by positivity
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω_nonneg : 0 ≤ ω := ENNReal.toReal_nonneg
  have hle_all : ∀ r : ℝ, 0 < r → r ≤ 1 →
      volume (E ∩ Metric.ball 0 R) ≤
        ENNReal.ofReal ((4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n * ω * r) := by
    intro r hr hr1
    obtain ⟨S, _, hScov, hScard⟩ := h.exists_net_inter_ball 0 hR hr hr1
    have hsub : E ∩ Metric.ball 0 R ⊆ ⋃ a ∈ S, Metric.ball a r := fun y hy ↦ by
      obtain ⟨a, haS, hya⟩ := hScov y hy
      exact mem_iUnion₂.mpr ⟨a, haS, Metric.mem_ball.mpr hya⟩
    have hvol_ball : ∀ a : EuclideanSpace ℝ (Fin (n + 1)),
        volume (Metric.ball a r) = ENNReal.ofReal (r ^ (n + 1) * ω) := fun a ↦ by
      rw [Measure.addHaar_ball_of_pos volume a hr, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      congr 1
      exact (ENNReal.ofReal_toReal (measure_ball_lt_top.ne)).symm
    calc volume (E ∩ Metric.ball 0 R)
        ≤ volume (⋃ a ∈ S, Metric.ball a r) := measure_mono hsub
      _ ≤ ∑ a ∈ S, volume (Metric.ball a r) := measure_biUnion_finset_le S _
      _ = ENNReal.ofReal ((S.card : ℝ) * (r ^ (n + 1) * ω)) := by
          simp_rw [hvol_ball]
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n * ω * r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ]
          calc (S.card : ℝ) * (r ^ n * r * ω)
              = ((S.card : ℝ) * r ^ n) * (ω * r) := by ring
            _ ≤ ((4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n) * (ω * r) :=
                mul_le_mul_of_nonneg_right hScard (by positivity)
            _ = (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n * ω * r := by ring
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
  rw [zero_add]
  by_cases hεtop : ε = ⊤
  · simp [hεtop]
  set M : ℝ := (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n * ω + 1
  have hM : 0 < M := by have := h.C_pos; positivity
  set r : ℝ := min 1 (ε.toReal / M)
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hr : 0 < r := lt_min one_pos (div_pos hεr hM)
  refine (hle_all r hr (min_le_left _ _)).trans ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hεtop)
  have hrM : r ≤ ε.toReal / M := min_le_right _ _
  have h1 : (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n * ω ≤ M := by linarith
  calc (4 : ℝ) ^ n * C ^ 2 * (R + 1) ^ n * ω * r
      ≤ M * (ε.toReal / M) := mul_le_mul h1 hrM hr.le hM.le
    _ = ε.toReal := mul_div_cancel₀ _ hM.ne'

end ADRMeasure

section NewtonianKernel

variable {n : ℕ}

/-- Fundamental Newtonian kernel on $\mathbb{R}^{n+1}$ ($n \ge 1$): $\log \|z\|$ for $n = 1$, and
$-(n - 1)^{-1} \|z\|^{1 - n}$ for $n \ge 2$, normalized so that $\nabla G_n(z) = K_n(z)$ on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
noncomputable def newtonKernel (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if n = 1 then Real.log ‖z‖ else -(((n : ℝ) - 1)⁻¹) * ‖z‖ ^ (1 - (n : ℝ))

@[simp] lemma newtonKernel_one (z : EuclideanSpace ℝ (Fin 2)) :
    newtonKernel 1 z = Real.log ‖z‖ := by
  simp [newtonKernel]

lemma newtonKernel_of_ne_one (hn1 : n ≠ 1) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    newtonKernel n z = -(((n : ℝ) - 1)⁻¹) * ‖z‖ ^ (1 - (n : ℝ)) := by
  simp [newtonKernel, hn1]

lemma continuousOn_newtonKernel :
    ContinuousOn (newtonKernel n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hfun : newtonKernel 1 = fun z ↦ Real.log ‖z‖ := funext newtonKernel_one
    rw [hfun]
    refine ContinuousOn.log continuous_norm.continuousOn fun z hz ↦ ?_
    exact norm_ne_zero_iff.mpr hz
  · have hfun : newtonKernel n = fun z ↦ -(((n : ℝ) - 1)⁻¹) * ‖z‖ ^ (1 - (n : ℝ)) :=
      funext (newtonKernel_of_ne_one hn1)
    rw [hfun]
    refine continuousOn_const.mul (continuous_norm.continuousOn.rpow_const fun z hz ↦ ?_)
    left; exact norm_ne_zero_iff.mpr hz

lemma measurable_newtonKernel : Measurable (newtonKernel n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hfun : newtonKernel 1 = fun z ↦ Real.log ‖z‖ := funext newtonKernel_one
    rw [hfun]
    exact Real.measurable_log.comp continuous_norm.measurable
  · have hfun : newtonKernel n = fun z ↦ -(((n : ℝ) - 1)⁻¹) * ‖z‖ ^ (1 - (n : ℝ)) :=
      funext (newtonKernel_of_ne_one hn1)
    rw [hfun]
    exact measurable_const.mul (continuous_norm.measurable.pow_const _)

/-- Away from $0$, the Fréchet derivative of `newtonKernel n` is `innerSL ℝ (rieszLayerKernel n z)`
for all $n \ge 1$. -/
lemma hasFDerivAt_newtonKernel (hn : 1 ≤ n) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    HasFDerivAt (newtonKernel n) (innerSL ℝ (rieszLayerKernel n z)) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    refine (hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [nsmul_eq_mul]
  by_cases hn1 : n = 1
  · subst hn1
    have hfun : newtonKernel 1 =ᶠ[𝓝 z]
        (fun t : ℝ ↦ (2 : ℝ)⁻¹ * Real.log t) ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      simp only [Function.comp_apply]
      rw [newtonKernel_one, Real.log_pow]
      push_cast; ring
    have hlog : HasDerivAt (fun t : ℝ ↦ (2 : ℝ)⁻¹ * Real.log t) ((2 : ℝ)⁻¹ * (‖z‖ ^ 2)⁻¹)
        (‖z‖ ^ 2) :=
      (Real.hasDerivAt_log hsq_pos.ne').const_mul _
    have hcomp := (hlog.comp_hasFDerivAt z hsq).congr_of_eventuallyEq hfun
    convert hcomp using 1
    ext v
    simp only [rieszLayerKernel_def, smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul, Nat.cast_one]
    have hpow : ‖z‖ ^ (-(1 : ℝ) - 1) = (‖z‖ ^ 2)⁻¹ := by
      rw [show (-(1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hnorm_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    ring
  · have hn2 : (n : ℝ) - 1 ≠ 0 := by
      have : 2 ≤ n := by omega
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hfun : newtonKernel n =ᶠ[𝓝 z]
        (fun t : ℝ ↦ -(((n : ℝ) - 1)⁻¹) * t ^ ((1 - (n : ℝ)) / 2)) ∘
          (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      simp only [Function.comp_apply]
      rw [newtonKernel_of_ne_one hn1, ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul (norm_nonneg x)]
      congr 2; push_cast; ring
    have hrpow : HasDerivAt (fun t : ℝ ↦ -(((n : ℝ) - 1)⁻¹) * t ^ ((1 - (n : ℝ)) / 2))
        (-(((n : ℝ) - 1)⁻¹) * (((1 - (n : ℝ)) / 2) * (‖z‖ ^ 2) ^ ((1 - (n : ℝ)) / 2 - 1)))
        (‖z‖ ^ 2) :=
      (Real.hasDerivAt_rpow_const (Or.inl hsq_pos.ne')).const_mul _
    have hcomp := (hrpow.comp_hasFDerivAt z hsq).congr_of_eventuallyEq hfun
    convert hcomp using 1
    ext v
    simp only [rieszLayerKernel_def, smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    have hpow : (‖z‖ ^ 2) ^ ((1 - (n : ℝ)) / 2 - 1) = ‖z‖ ^ (-(n : ℝ) - 1) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le]
      congr 1; push_cast; ring
    rw [hpow]
    have hcoeff : -(((n : ℝ) - 1)⁻¹) * ((1 - (n : ℝ)) / 2) * 2 = 1 := by
      have : 1 - (n : ℝ) = -((n : ℝ) - 1) := by ring
      rw [this]
      field_simp [hn2]
    calc ‖z‖ ^ (-(n : ℝ) - 1) * ⟪z, v⟫
        = (-(((n : ℝ) - 1)⁻¹) * ((1 - (n : ℝ)) / 2) * 2) *
            (‖z‖ ^ (-(n : ℝ) - 1) * ⟪z, v⟫) := by
          rw [hcoeff, one_mul]
      _ = -(((n : ℝ) - 1)⁻¹) * ((1 - (n : ℝ)) / 2 * ‖z‖ ^ (-(n : ℝ) - 1)) * (2 * ⟪z, v⟫) := by
          ring

/-- Second-order Taylor remainder bound for `newtonKernel`: if `‖z‖ ≥ 2 * ‖h‖` and `z ≠ 0`, then
`|G_n(z + h) - G_n(z) - ⟪K_n(z), h⟫| ≤ (n + 2) * 2^{n + 1} * ‖h‖² * ‖z‖^{-n-1}`. -/
lemma abs_newtonKernel_sub_taylor_le (hn : 1 ≤ n)
    {z h : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) (h2 : 2 * ‖h‖ ≤ ‖z‖) :
    |newtonKernel n (z + h) - newtonKernel n z - ⟪rieszLayerKernel n z, h⟫| ≤
      ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖h‖ ^ 2 * ‖z‖ ^ (-(n : ℝ) - 1) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let g : ℝ → ℝ := fun t ↦ newtonKernel n (z + t • h) - t * ⟪rieszLayerKernel n z, h⟫
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z‖ / 2 ≤ ‖z + t • h‖ := fun t ht ↦ by
    have hth : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have htri : ‖z‖ ≤ ‖z + t • h‖ + ‖t • h‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (z + t • h) (t • h)
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ⟪rieszLayerKernel n (z + t • h) - rieszLayerKernel n z, h⟫ t := by
    intro t ht
    have hne : z + t • h ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hz_pos) (hseg t ht))
    have hlin : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z
    have h1 := (hasFDerivAt_newtonKernel hn hne).comp_hasDerivAt t hlin
    have h2' : HasDerivAt (fun s : ℝ ↦ s * ⟪rieszLayerKernel n z, h⟫)
        ⟪rieszLayerKernel n z, h⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪rieszLayerKernel n z, h⟫
    have hsub := h1.sub h2'
    have hEq : (innerSL ℝ (rieszLayerKernel n (z + t • h))) h - ⟪rieszLayerKernel n z, h⟫ =
        ⟪rieszLayerKernel n (z + t • h) - rieszLayerKernel n z, h⟫ := by
      rw [innerSL_apply_apply, inner_sub_left]
    rw [hEq] at hsub
    exact hsub
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖⟪rieszLayerKernel n (z + t • h) - rieszLayerKernel n z, h⟫‖ ≤
        ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖h‖ ^ 2 * ‖z‖ ^ (-(n : ℝ) - 1) := by
    intro t ht
    have hseg_t : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖z‖ / 2 ≤ ‖((1 - s) • z + s • (z + t • h)) - 0‖ := fun s hs ↦ by
      have heq : ((1 - s) • z + s • (z + t • h)) - 0 = z + (s * t) • h := by module
      rw [heq]
      exact hseg (s * t) ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
    have hdiff := norm_rieszLayerKernel_sub_le_of_segment_dist (n := n)
      (z₁ := z + t • h) (z₂ := z) (y := 0) (half_pos hz_pos) hseg_t
    simp only [sub_zero, add_sub_cancel_left] at hdiff
    have hth : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hpow : (‖z‖ / 2) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (n + 1) * ‖z‖ ^ (-(n : ℝ) - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow hz_pos.le (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(n : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, mul_comm]
    calc ‖⟪rieszLayerKernel n (z + t • h) - rieszLayerKernel n z, h⟫‖
        ≤ ‖rieszLayerKernel n (z + t • h) - rieszLayerKernel n z‖ * ‖h‖ :=
          norm_inner_le_norm _ _
      _ ≤ (((n : ℝ) + 2) * (‖z‖ / 2) ^ (-(n : ℝ) - 1) * ‖t • h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hdiff (norm_nonneg h)
      _ ≤ (((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖z‖ ^ (-(n : ℝ) - 1)) * ‖h‖) * ‖h‖ := by
          rw [hpow]
          gcongr
      _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖h‖ ^ 2 * ‖z‖ ^ (-(n : ℝ) - 1) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg10 : g 1 - g 0 =
      newtonKernel n (z + h) - newtonKernel n z - ⟪rieszLayerKernel n z, h⟫ := by
    simp [g]; ring
  rw [hg10, Real.norm_eq_abs] at hmvt
  simpa using hmvt

private lemma ae_eq_sdiff_singleton {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {x : α} (hx : μ {x} = 0) : s =ᵐ[μ] s \ {x} := by
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun y hy ↦ by
    have hmem : y ∈ s := hy.1
    have hnot : ¬ (y ∈ s ∧ y ≠ x) := hy.2
    exact mem_singleton_iff.mpr (by tauto)) hx, by simp⟩

/-- Shared dyadic-annuli cover of a punctured ball `ball x r \ {x}`. -/
lemma punctured_ball_subset_iUnion_dyadic_annuli {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    Metric.ball x r \ {x} ⊆
      ⋃ k : ℕ, {y | r / (2 : ℝ) ^ (k + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ r / (2 : ℝ) ^ k} := by
  intro y ⟨hyB, hyne⟩
  have hlt : ‖x - y‖ < r := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyB; exact hyB
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyne))
  have hm_pos : 0 < Nat.floor (r / ‖x - y‖) := Nat.floor_pos.mpr ((one_lt_div hpos).mpr hlt).le
  let k : ℕ := Nat.log 2 (Nat.floor (r / ‖x - y‖))
  refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
  · have h2 : r / ‖x - y‖ < ((2 ^ (k + 1) : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
    have hc : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
    rw [hc] at h2
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hpos).mp h2]
  · have h1 : ((2 ^ k : ℕ) : ℝ) ≤ r / ‖x - y‖ :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm_pos.ne')).trans
        (Nat.floor_le (by positivity))
    have hc : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    rw [hc] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ hpos).mp h1]

/-- Dyadic-annuli local integrability bound for the Newtonian kernel on a ball $B(x, r)$ against
any measure $\mu$ with $n$-dimensional upper growth ($n \ge 2$):
$\int_{B(x, r)} \|x - y\|^{1 - n} \, d\mu(y) \le 2^{2n} A r$. -/
lemma setLIntegral_rpow_one_sub_le {A : ℝ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * A * r) := by
  have hn1 : 1 ≤ n := by omega
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    {y | r / (2 : ℝ) ^ (k + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ r / (2 : ℝ) ^ k}
  have hcov := punctured_ball_subset_iUnion_dyadic_annuli x hr
  have hshell : ∀ k : ℕ,
      ∫⁻ y in S k, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * A * r * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hsub : S k ⊆ Metric.ball x (2 * r / (2 : ℝ) ^ k) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      calc ‖x - y‖ ≤ r / (2 : ℝ) ^ k := hy.2
        _ < 2 * r / (2 : ℝ) ^ k := div_lt_div_of_pos_right (by linarith) (by positivity)
    have hpt : ∀ y ∈ S k,
        ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ≤
          ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) := fun y hy ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 - (n : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hy.1.le hexp
    have hmeasS : MeasurableSet (S k) :=
      (measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
        (measurableSet_le (continuous_const.sub continuous_id).norm.measurable measurable_const)
    calc ∫⁻ y in S k, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ
        ≤ ∫⁻ _y in S k, ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) ∂μ :=
          setLIntegral_mono' hmeasS hpt
      _ = ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) * μ (S k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) *
            μ (Metric.ball x (2 * r / (2 : ℝ) ^ k)) :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) *
            ENNReal.ofReal (A * (2 * r / (2 : ℝ) ^ k) ^ n) :=
          mul_le_mul_right (hμ.2 x _ (by positivity)) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * A * r * (1 / 2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          congr 1
          have h1n : (r / (2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ)) =
              r ^ (1 - (n : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) - 1) := by
            rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 2; ring
          have h2pow : ((2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) - 1) =
              (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ k) ^ (n - 1) := by
            rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn1]; simp,
              Real.rpow_natCast, pow_succ', mul_pow]
          have hpow_r : r ^ (1 - (n : ℝ)) * r ^ n = r := by
            rw [← Real.rpow_natCast r n, ← Real.rpow_add hr]
            have : 1 - (n : ℝ) + (n : ℝ) = 1 := by ring
            rw [this, Real.rpow_one]
          have h2n1 : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n - 1) := by
            rw [← pow_add]; congr 1; omega
          have h2k_cancel : ((2 : ℝ) ^ k) ^ (n - 1) / ((2 : ℝ) ^ k) ^ n = (1 / 2 : ℝ) ^ k := by
            have hne : ((2 : ℝ) ^ k) ^ (n - 1) ≠ 0 := by positivity
            have hsucc : ((2 : ℝ) ^ k) ^ n = ((2 : ℝ) ^ k) ^ (n - 1) * (2 : ℝ) ^ k := by
              rw [← pow_succ, Nat.sub_add_cancel hn1]
            rw [hsucc, div_mul_eq_div_div, div_self hne, one_div, ← inv_pow, ← one_div]
          rw [h1n, h2pow, div_pow, mul_pow]
          calc (r ^ (1 - (n : ℝ)) * ((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ k) ^ (n - 1))) *
                (A * ((2 : ℝ) ^ n * r ^ n / ((2 : ℝ) ^ k) ^ n))
              = ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) * A * (r ^ (1 - (n : ℝ)) * r ^ n) *
                  (((2 : ℝ) ^ k) ^ (n - 1) / ((2 : ℝ) ^ k) ^ n) := by ring
            _ = (2 : ℝ) ^ (2 * n - 1) * A * r * (1 / 2 : ℝ) ^ k := by
                rw [h2n1, hpow_r, h2k_cancel]
  have hae : Metric.ball x r =ᵐ[μ] Metric.ball x r \ {x} :=
    ae_eq_sdiff_singleton (hμ.measure_singleton hn1 x)
  have hsum : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * A * r * (1 / 2 : ℝ) ^ k) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * A * r) := by
    have hA : 0 ≤ A := hμ.1.le
    have hsum_real : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (2 * n - 1) * A * r * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    have h2 : (2 : ℝ) ^ (2 * n - 1) * 2 = (2 : ℝ) ^ (2 * n) := by
      rw [← pow_succ]; congr 1; omega
    calc (2 : ℝ) ^ (2 * n - 1) * A * r * (1 - 1 / 2)⁻¹
        = ((2 : ℝ) ^ (2 * n - 1) * 2) * A * r := by ring
      _ = (2 : ℝ) ^ (2 * n) * A * r := by rw [h2]
  calc ∫⁻ y in Metric.ball x r, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ
      = ∫⁻ y in Metric.ball x r \ {x}, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ :=
        setLIntegral_congr hae
    _ ≤ ∫⁻ y in ⋃ k : ℕ, S k, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ y in S k, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ :=
        lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * A * r * (1 / 2 : ℝ) ^ k) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * A * r) := hsum

/-- Dyadic-annuli logarithmic integrability bound for $n = 1$:
$\int_{B(x, r)} |\log(\|x - y\| / r)| \, d\mu(y) \le 16 A r$. -/
lemma setLIntegral_abs_log_div_le {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : HasUpperGrowth 1 A μ)
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ ≤
      ENNReal.ofReal (16 * A * r) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    {y | r / (2 : ℝ) ^ (k + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ r / (2 : ℝ) ^ k}
  have hcov := punctured_ball_subset_iUnion_dyadic_annuli x hr
  have hlin_pow : ∀ k : ℕ, ((k : ℝ) + 1) ≤ 2 * (3 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        rw [pow_succ']
        push_cast
        have hstep : (m : ℝ) + 1 + 1 ≤ (3 / 2 : ℝ) * ((m : ℝ) + 1) := by linarith
        linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hshell : ∀ k : ℕ,
      ∫⁻ y in S k, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ ≤
        ENNReal.ofReal (4 * A * r * (3 / 4 : ℝ) ^ k) := fun k ↦ by
    have hsub : S k ⊆ Metric.ball x (2 * r / (2 : ℝ) ^ k) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      calc ‖x - y‖ ≤ r / (2 : ℝ) ^ k := hy.2
        _ < 2 * r / (2 : ℝ) ^ k := div_lt_div_of_pos_right (by linarith) (by positivity)
    have hpt : ∀ y ∈ S k,
        ENNReal.ofReal |Real.log (‖x - y‖ / r)| ≤ ENNReal.ofReal ((k : ℝ) + 1) := fun y hy ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < ‖x - y‖ / r := div_pos (lt_trans (by positivity) hy.1) hr
      have hle1 : ‖x - y‖ / r ≤ 1 := (div_le_one hr).mpr (hy.2.trans
        (div_le_self hr.le (one_le_pow₀ (by norm_num))))
      rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1), neg_le]
      have hlow : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖x - y‖ / r := by
        rw [le_div_iff₀ hr, inv_mul_eq_div]; exact hy.1.le
      have hlog_ge : -(((k : ℝ) + 1) * Real.log 2) ≤ Real.log (‖x - y‖ / r) := by
        calc -(((k : ℝ) + 1) * Real.log 2)
            = Real.log (((2 : ℝ) ^ (k + 1))⁻¹) := by
              rw [Real.log_inv, Real.log_pow]; push_cast; ring
          _ ≤ Real.log (‖x - y‖ / r) := Real.log_le_log (by positivity) hlow
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hmul : ((k : ℝ) + 1) * Real.log 2 ≤ (k : ℝ) + 1 :=
        mul_le_of_le_one_right (by positivity) hlog2
      linarith
    have hmeasS : MeasurableSet (S k) :=
      (measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
        (measurableSet_le (continuous_const.sub continuous_id).norm.measurable measurable_const)
    calc ∫⁻ y in S k, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ
        ≤ ∫⁻ _y in S k, ENNReal.ofReal ((k : ℝ) + 1) ∂μ := setLIntegral_mono' hmeasS hpt
      _ = ENNReal.ofReal ((k : ℝ) + 1) * μ (S k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((k : ℝ) + 1) * μ (Metric.ball x (2 * r / (2 : ℝ) ^ k)) :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal ((k : ℝ) + 1) * ENNReal.ofReal (A * (2 * r / (2 : ℝ) ^ k) ^ 1) :=
          mul_le_mul_right (hμ.2 x _ (by positivity)) _
      _ = ENNReal.ofReal (((k : ℝ) + 1) * (A * (2 * r / (2 : ℝ) ^ k))) := by
          rw [pow_one, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (4 * A * r * (3 / 4 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hA : 0 ≤ A := hμ.1.le
          have h34 : (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
            rw [← div_pow]; norm_num
          calc ((k : ℝ) + 1) * (A * (2 * r / (2 : ℝ) ^ k))
              ≤ (2 * (3 / 2 : ℝ) ^ k) * (A * (2 * r / (2 : ℝ) ^ k)) :=
                mul_le_mul_of_nonneg_right (hlin_pow k) (by positivity)
            _ = 4 * A * r * ((3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k) := by ring
            _ = 4 * A * r * (3 / 4 : ℝ) ^ k := by rw [h34]
  have hae : Metric.ball x r =ᵐ[μ] Metric.ball x r \ {x} :=
    ae_eq_sdiff_singleton (hμ.measure_singleton le_rfl x)
  have hsum : ∑' k : ℕ, ENNReal.ofReal (4 * A * r * (3 / 4 : ℝ) ^ k) =
      ENNReal.ofReal (16 * A * r) := by
    have hA : 0 ≤ A := hμ.1.le
    have hsum_real : Summable (fun k : ℕ ↦ 4 * A * r * (3 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1; ring
  calc ∫⁻ y in Metric.ball x r, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ
      = ∫⁻ y in Metric.ball x r \ {x}, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ :=
        setLIntegral_congr hae
    _ ≤ ∫⁻ y in ⋃ k : ℕ, S k, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ y in S k, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ :=
        lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * A * r * (3 / 4 : ℝ) ^ k) := tsum_le_tsum hshell
    _ = ENNReal.ofReal (16 * A * r) := hsum

/-- Uniform local integrability of `|newtonKernel n (x - y)|` on balls `ball x r` (`0 < r ≤ 1`)
with an explicit `O(√r)` decay bound valid for all `n ≥ 1`. -/
lemma setLIntegral_abs_newtonKernel_ball_le {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ ≤
      ENNReal.ofReal (((2 : ℝ) ^ (2 * n) + 18) * A * Real.sqrt r) := by
  have hA : 0 ≤ A := hμ.1.le
  have hr_le_sqrt : r ≤ Real.sqrt r := by
    calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr.le).symm
      _ ≤ Real.sqrt r * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hr1) (Real.sqrt_nonneg r)
      _ = Real.sqrt r := mul_one _
  by_cases hn1 : n = 1
  · subst hn1
    have hlog_sqrt : r * |Real.log r| ≤ 2 * Real.sqrt r := by
      rw [abs_of_nonpos (Real.log_nonpos hr.le hr1)]
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      have hinv : -Real.log r = 2 * Real.log (Real.sqrt r)⁻¹ := by
        rw [Real.log_inv, Real.log_sqrt hr.le]; ring
      have hle : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hsr)).trans (by linarith)
      calc r * (-Real.log r) = 2 * r * Real.log (Real.sqrt r)⁻¹ := by rw [hinv]; ring
        _ ≤ 2 * r * (Real.sqrt r)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * Real.sqrt r := by
            have := Real.mul_self_sqrt hr.le
            field_simp [hsr.ne']
            linarith
    have hpt : ∀ y ∈ Metric.ball x r \ {x},
        ENNReal.ofReal |newtonKernel 1 (x - y)| ≤
          ENNReal.ofReal |Real.log (‖x - y‖ / r)| + ENNReal.ofReal |Real.log r| :=
      fun y ⟨_, hyne⟩ ↦ by
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyne))
        rw [newtonKernel_one, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have heq : Real.log ‖x - y‖ = Real.log (‖x - y‖ / r) + Real.log r := by
          rw [Real.log_div hpos.ne' hr.ne', sub_add_cancel]
        rw [heq]
        exact abs_add_le _ _
    have hae : Metric.ball x r =ᵐ[μ] Metric.ball x r \ {x} :=
      ae_eq_sdiff_singleton (hμ.measure_singleton le_rfl x)
    have hmeas_log : Measurable fun y ↦ ENNReal.ofReal |Real.log (‖x - y‖ / r)| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (Real.measurable_log.comp
            ((continuous_const.sub continuous_id).norm.measurable.div_const r)))
    calc ∫⁻ y in Metric.ball x r, ENNReal.ofReal |newtonKernel 1 (x - y)| ∂μ
        = ∫⁻ y in Metric.ball x r \ {x}, ENNReal.ofReal |newtonKernel 1 (x - y)| ∂μ :=
          setLIntegral_congr hae
      _ ≤ ∫⁻ y in Metric.ball x r \ {x},
            (ENNReal.ofReal |Real.log (‖x - y‖ / r)| + ENNReal.ofReal |Real.log r|) ∂μ :=
          setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton x)) hpt
      _ = ∫⁻ y in Metric.ball x r \ {x}, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ +
            ∫⁻ _y in Metric.ball x r \ {x}, ENNReal.ofReal |Real.log r| ∂μ :=
          lintegral_add_left hmeas_log _
      _ = ∫⁻ y in Metric.ball x r, ENNReal.ofReal |Real.log (‖x - y‖ / r)| ∂μ +
            ENNReal.ofReal |Real.log r| * μ (Metric.ball x r) := by
          rw [setLIntegral_congr hae.symm, setLIntegral_const, measure_congr hae.symm]
      _ ≤ ENNReal.ofReal (16 * A * r) +
            ENNReal.ofReal |Real.log r| * ENNReal.ofReal (A * r ^ 1) :=
          add_le_add (setLIntegral_abs_log_div_le hμ x hr) (mul_le_mul_right (hμ.2 x r hr) _)
      _ = ENNReal.ofReal (16 * A * r + A * (r * |Real.log r|)) := by
          rw [pow_one, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * 1) + 18) * A * Real.sqrt r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 16 * A * r ≤ 16 * A * Real.sqrt r := by nlinarith
          have h2 : A * (r * |Real.log r|) ≤ 2 * A * Real.sqrt r := by nlinarith
          have h3 : 0 ≤ A * Real.sqrt r := by positivity
          norm_num; linarith
  · have hn2 : 2 ≤ n := by omega
    have hcoeff : |(-(((n : ℝ) - 1)⁻¹))| ≤ 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ this
    have hpt : ∀ y ∈ Metric.ball x r,
        ENNReal.ofReal |newtonKernel n (x - y)| ≤
          ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) := fun y _ ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [newtonKernel_of_ne_one hn1, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hcoeff
    calc ∫⁻ y in Metric.ball x r, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ
        ≤ ∫⁻ y in Metric.ball x r, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ :=
          setLIntegral_mono' measurableSet_ball hpt
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * n) * A * r) := setLIntegral_rpow_one_sub_le hn2 hμ x hr
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * n) + 18) * A * Real.sqrt r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ (2 * n) * A * r ≤ (2 : ℝ) ^ (2 * n) * A * Real.sqrt r := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) * A := by positivity
            nlinarith
          have h2 : (0 : ℝ) ≤ 18 * A * Real.sqrt r := by positivity
          linarith

/-- Local Lebesgue integrability of `‖x - y‖^{-n}` on balls in `ℝ^{n+1}` with linear bound
in `R`. -/
lemma setLIntegral_volume_rpow_neg_dim_le (y : EuclideanSpace ℝ (Fin (n + 1)))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball y R, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * R) := by
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    {x | R / (2 : ℝ) ^ (k + 1) < ‖y - x‖ ∧ ‖y - x‖ ≤ R / (2 : ℝ) ^ k}
  have hcov := punctured_ball_subset_iUnion_dyadic_annuli y hR
  have hshell : ∀ k : ℕ,
      ∫⁻ x in S k, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 1) * ω * R * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hsub : S k ⊆ Metric.ball y (2 * R / (2 : ℝ) ^ k) := fun x hx ↦ by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      calc ‖y - x‖ ≤ R / (2 : ℝ) ^ k := hx.2
        _ < 2 * R / (2 : ℝ) ^ k := div_lt_div_of_pos_right (by linarith) (by positivity)
    have hpt : ∀ x ∈ S k,
        ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ≤
          ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) := fun x hx ↦ by
      rw [norm_sub_rev x y]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le (neg_nonpos.mpr (Nat.cast_nonneg n)))
    have hvol_ball : volume (Metric.ball y (2 * R / (2 : ℝ) ^ k)) =
        ENNReal.ofReal ((2 * R / (2 : ℝ) ^ k) ^ (n + 1) * ω) := by
      rw [Measure.addHaar_ball_of_pos volume y (by positivity), finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
      congr 1
      exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hmeasS : MeasurableSet (S k) :=
      (measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
        (measurableSet_le (continuous_const.sub continuous_id).norm.measurable measurable_const)
    calc ∫⁻ x in S k, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume
        ≤ ∫⁻ _x in S k, ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) ∂volume :=
          setLIntegral_mono' hmeasS hpt
      _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) * volume (S k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) *
            volume (Metric.ball y (2 * R / (2 : ℝ) ^ k)) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 1) * ω * R * (1 / 2 : ℝ) ^ k) := by
          rw [hvol_ball, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          congr 1
          have h1n : (R / (2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ)) =
              R ^ (-(n : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ n := by
            rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
              Real.rpow_natCast]
          have hRpow : R ^ (-(n : ℝ)) * R ^ (n + 1) = R := by
            rw [pow_succ, ← Real.rpow_natCast R n, ← mul_assoc, ← Real.rpow_add hR,
              neg_add_cancel, Real.rpow_zero, one_mul]
          have h2k_cancel : ((2 : ℝ) ^ k) ^ n / ((2 : ℝ) ^ k) ^ (n + 1) = (1 / 2 : ℝ) ^ k := by
            have hne : ((2 : ℝ) ^ k) ^ n ≠ 0 := by positivity
            rw [pow_succ, div_mul_eq_div_div, div_self hne, one_div, ← inv_pow, ← one_div]
          have h2n1 : (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [h1n, pow_succ', mul_pow, div_pow, mul_pow]
          calc (R ^ (-(n : ℝ)) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n)) *
                ((2 : ℝ) ^ (n + 1) * R ^ (n + 1) / ((2 : ℝ) ^ k) ^ (n + 1) * ω)
              = ((2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1)) * ω * (R ^ (-(n : ℝ)) * R ^ (n + 1)) *
                  (((2 : ℝ) ^ k) ^ n / ((2 : ℝ) ^ k) ^ (n + 1)) := by ring
            _ = (2 : ℝ) ^ (2 * n + 1) * ω * R * (1 / 2 : ℝ) ^ k := by
                rw [h2n1, hRpow, h2k_cancel]
  have hae : Metric.ball y R =ᵐ[volume] Metric.ball y R \ {y} :=
    ae_eq_sdiff_singleton (by simp)
  have hsum : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 1) * ω * R * (1 / 2 : ℝ) ^ k) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) * ω * R) := by
    have hsum_real : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (2 * n + 1) * ω * R * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    have h2 : (2 : ℝ) ^ (2 * n + 1) * 2 = (2 : ℝ) ^ (2 * n + 2) := by rw [← pow_succ]
    calc (2 : ℝ) ^ (2 * n + 1) * ω * R * (1 - 1 / 2)⁻¹
        = ((2 : ℝ) ^ (2 * n + 1) * 2) * ω * R := by ring
      _ = (2 : ℝ) ^ (2 * n + 2) * ω * R := by rw [h2]
  calc ∫⁻ x in Metric.ball y R, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume
      = ∫⁻ x in Metric.ball y R \ {y}, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume :=
        setLIntegral_congr hae
    _ ≤ ∫⁻ x in ⋃ k : ℕ, S k, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume :=
        lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 1) * ω * R * (1 / 2 : ℝ) ^ k) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) * ω * R) := hsum

end NewtonianKernel

end MeasureTheory
