module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Doubling

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# Hagelstein–Parissis Quantitative $A_\infty \subseteq A_p$ Embedding

This module proves the Hagelstein–Parissis quantitative embedding of Fujii–Wilson $A_\infty$
weights into Muckenhoupt $A_p$ classes on `(ι → ℝ)` with Lebesgue measure
(`p = exp(c_n [w]_{A_∞})` and `[w]_{A_p} ≤ exp(exp(c_n [w]_{A_∞}))`), and deduces the
corresponding double-exponential domination of the Hruščev $A_\infty$ constant
`[w]'_{A_∞} ≤ exp(exp(c_n [w]_{A_∞}))`.

## Main declarations

* `MeasureTheory.exists_hagelsteinParissis_embedding`: dimensional constant `c > 1` such that
  every `w ∈ A_∞` on `(ι → ℝ)` belongs to `A_p` at `p = exp(c * [w]_{A_∞})` with
  `[w]_{A_p} ≤ exp(exp(c * [w]_{A_∞}))`.
* `MeasureTheory.exists_hruscevConst_le_exp_exp_fujiiWilson`: dimensional constant `c > 1` such
  that `[w]'_{A_∞} ≤ exp(exp(c * [w]_{A_∞}))` for every `w ∈ A_∞` on `(ι → ℝ)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section HagelsteinParissis

variable {ι : Type*} [Fintype ι]

private lemma real_four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (Real.exp 1) ^ 2 := by gcongr
    _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma dyadicCube_subset_ball_four (q : ℤ × (ι → ℤ)) :
    let c : ι → ℝ := fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
    let r : ℝ := 2 ^ q.1 / 2
    ball c r ⊆ TauCeti.dyadicCube q.1 q.2 ∧
      TauCeti.dyadicCube q.1 q.2 ⊆ closedBall c r ∧
      ∀ x ∈ TauCeti.dyadicCube q.1 q.2,
        TauCeti.dyadicCube (q.1 + 1) (TauCeti.dyadicIndex (q.1 + 1) x) ⊆ ball c (4 * r) := by
  intro c r
  refine ⟨TauCeti.ball_subset_dyadicCube q.1 q.2, TauCeti.dyadicCube_subset_closedBall q.1 q.2,
    fun x hx y hy ↦ mem_ball.2 ?_⟩
  have hsub := TauCeti.dyadicCube_subset_dyadicCube (lt_add_one q.1).le hx
  have hc_mem : c ∈ TauCeti.dyadicCube (q.1 + 1) (TauCeti.dyadicIndex (q.1 + 1) x) :=
    hsub (TauCeti.centre_mem_dyadicCube q.1 q.2)
  calc dist y c < 2 ^ (q.1 + 1) := TauCeti.dist_lt_of_mem_dyadicCube hy hc_mem
    _ = 4 * r := by dsimp [r]; rw [zpow_add_one₀ two_ne_zero]; ring

private lemma dyadicCube_withDensity_eq_ball (v : (ι → ℝ) → ℝ≥0∞) (q : ℤ × (ι → ℤ)) :
    let c : ι → ℝ := fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
    let r : ℝ := 2 ^ q.1 / 2
    (volume.withDensity v) (TauCeti.dyadicCube q.1 q.2) = (volume.withDensity v) (ball c r) ∧
      volume (TauCeti.dyadicCube q.1 q.2) = volume (ball c r) := by
  intro c r
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : ball c r ⊆ TauCeti.dyadicCube q.1 q.2 := TauCeti.ball_subset_dyadicCube q.1 q.2
  have hsup : TauCeti.dyadicCube q.1 q.2 ⊆ closedBall c r :=
    TauCeti.dyadicCube_subset_closedBall q.1 q.2
  have hvol_eq : volume (closedBall c r) = volume (ball c r) := by
    rw [Real.volume_pi_closedBall c hr.le, Real.volume_pi_ball c hr]
  have hnull : volume (closedBall c r \ ball c r) = 0 := by
    rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, hvol_eq, tsub_self]
  have hnull_q : volume (TauCeti.dyadicCube q.1 q.2 \ ball c r) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hsup) hnull
  have hv_null_q : (volume.withDensity v) (TauCeti.dyadicCube q.1 q.2 \ ball c r) = 0 := by
    rw [withDensity_apply _ ((TauCeti.measurableSet_dyadicCube q.1 q.2).diff measurableSet_ball),
      setLIntegral_measure_zero _ _ hnull_q]
  have hq_vol : volume (TauCeti.dyadicCube q.1 q.2) = volume (ball c r) := by
    rw [← union_sdiff_cancel hsub, measure_union disjoint_sdiff_self_right
      ((TauCeti.measurableSet_dyadicCube q.1 q.2).diff measurableSet_ball), hnull_q, add_zero]
  have hq_v : (volume.withDensity v) (TauCeti.dyadicCube q.1 q.2) =
      (volume.withDensity v) (ball c r) := by
    rw [← union_sdiff_cancel hsub, measure_union disjoint_sdiff_self_right
      ((TauCeti.measurableSet_dyadicCube q.1 q.2).diff measurableSet_ball), hv_null_q, add_zero]
  exact ⟨hq_v, hq_vol⟩

private lemma withDensity_dyadicCube_zero_pos {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v) :
    0 < (volume.withDensity v) (TauCeti.dyadicCube 0 (0 : ι → ℤ)) := by
  obtain ⟨hv0_eq, _⟩ := dyadicCube_withDensity_eq_ball v (0, 0)
  rw [hv0_eq]
  exact hv.withDensity_ball_pos (Metric.measure_ball_pos volume _ (by dsimp; positivity))

private lemma withDensity_dyadicCube_zero_lt_top {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v) :
    (volume.withDensity v) (TauCeti.dyadicCube 0 (0 : ι → ℤ)) < ∞ := by
  obtain ⟨hv0_eq, _⟩ := dyadicCube_withDensity_eq_ball v (0, 0)
  rw [hv0_eq]
  exact hv.withDensity_ball_lt_top (by dsimp; positivity)

private lemma dyadicCube_withDensity_div_le_hpr {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v) (q : ℤ × (ι → ℤ))
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) (hEQ : E ⊆ TauCeti.dyadicCube q.1 q.2) :
    (volume.withDensity v) E / (volume.withDensity v) (TauCeti.dyadicCube q.1 q.2) ≤
      2 * (volume E / volume (TauCeti.dyadicCube q.1 q.2)) ^
        (1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal)) := by
  let c : ι → ℝ := fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
  let r : ℝ := 2 ^ q.1 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hq_v, hq_vol⟩ := dyadicCube_withDensity_eq_ball v q
  have hle_ball : (volume.withDensity v) (E ∩ ball c r) / (volume.withDensity v) (ball c r) ≤
      2 * (volume (E ∩ ball c r) / volume (ball c r)) ^
        (1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal)) :=
    hv.withDensity_div_le_of_subset_hpr hr (hE.inter measurableSet_ball) inter_subset_right
  have hsup : TauCeti.dyadicCube q.1 q.2 ⊆ closedBall c r :=
    TauCeti.dyadicCube_subset_closedBall q.1 q.2
  have hnull : volume (TauCeti.dyadicCube q.1 q.2 \ ball c r) = 0 := by
    refine measure_mono_null (sdiff_subset_sdiff_left hsup) ?_
    rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Real.volume_pi_closedBall c hr.le, Real.volume_pi_ball c hr,
      tsub_self]
  have hnull_E : volume (E \ ball c r) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hEQ) hnull
  have hv_null_E : (volume.withDensity v) (E \ ball c r) = 0 := by
    rw [withDensity_apply _ (hE.diff measurableSet_ball), setLIntegral_measure_zero _ _ hnull_E]
  have hE_vol : volume (E ∩ ball c r) = volume E := by
    calc volume (E ∩ ball c r)
      _ = volume (E ∩ ball c r) + volume (E \ ball c r) := by rw [hnull_E, add_zero]
      _ = volume (E ∩ ball c r ∪ E \ ball c r) :=
          (measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
            (hE.diff measurableSet_ball)).symm
      _ = volume E := by rw [inter_union_sdiff]
  have hE_v : (volume.withDensity v) (E ∩ ball c r) = (volume.withDensity v) E := by
    calc (volume.withDensity v) (E ∩ ball c r)
      _ = (volume.withDensity v) (E ∩ ball c r) + (volume.withDensity v) (E \ ball c r) := by
          rw [hv_null_E, add_zero]
      _ = (volume.withDensity v) (E ∩ ball c r ∪ E \ ball c r) :=
          (measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
            (hE.diff measurableSet_ball)).symm
      _ = (volume.withDensity v) E := by rw [inter_union_sdiff]
  rw [hE_v, hE_vol, ← hq_v, ← hq_vol] at hle_ball
  exact hle_ball

private lemma dyadicCube_parent_withDensity_le {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v) (q : ℤ × (ι → ℤ))
    {x : ι → ℝ} (hx : x ∈ TauCeti.dyadicCube q.1 q.2) :
    let D : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) *
      (4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal)))
    (volume.withDensity v) (TauCeti.dyadicCube (q.1 + 1) (TauCeti.dyadicIndex (q.1 + 1) x)) ≤
      D ^ 2 * (volume.withDensity v) (TauCeti.dyadicCube q.1 q.2) := by
  intro D
  let c : ι → ℝ := fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
  let r : ℝ := 2 ^ q.1 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨_, _, hpar_sub⟩ := dyadicCube_subset_ball_four q
  obtain ⟨hq_v, _⟩ := dyadicCube_withDensity_eq_ball v q
  have h1 := withDensity_ball_two_mul_le_exp_hpr hv c (show 0 < 2 * r by positivity)
  have h2 := withDensity_ball_two_mul_le_exp_hpr hv c hr
  calc (volume.withDensity v) (TauCeti.dyadicCube (q.1 + 1) (TauCeti.dyadicIndex (q.1 + 1) x))
    _ ≤ (volume.withDensity v) (ball c (4 * r)) := measure_mono (hpar_sub x hx)
    _ = (volume.withDensity v) (ball c (2 * (2 * r))) := by ring_nf
    _ ≤ D * (volume.withDensity v) (ball c (2 * r)) := h1
    _ ≤ D * (D * (volume.withDensity v) (ball c r)) := mul_le_mul_right h2 D
    _ = D ^ 2 * (volume.withDensity v) (TauCeti.dyadicCube q.1 q.2) := by
        rw [hq_v, sq, mul_assoc]

private lemma dyadicCube_stopping_step [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v)
    (hdiff : ∀ᵐ x ∂volume, x ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) →
      Tendsto (fun k ↦ ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), v y ∂volume)
        atBot (𝓝 (v x)))
    {q : ℤ × (ι → ℤ)}
    (hq_sub : TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube 0 (0 : ι → ℤ))
    {α : ℝ≥0∞} (hα_pos : 0 < α)
    (hα_avg : α ≤ ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, v y ∂volume) :
    let D : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) *
      (4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal)))
    let lam : ℝ≥0∞ := 4⁻¹ * (D ^ 2)⁻¹
    let δ : ℝ := (4 : ℝ) ^ (-(1 + (2 : ℝ) ^ (Fintype.card ι + 1) *
      (fujiiWilsonConst volume v).toReal))
    ∃ T' : Set (ℤ × (ι → ℤ)),
      T'.PairwiseDisjoint (fun p ↦ TauCeti.dyadicCube p.1 p.2) ∧
      (∀ p ∈ T', TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.1 q.2 ∧
        lam * α ≤ ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, v y ∂volume) ∧
      volume (⋃ p ∈ T', TauCeti.dyadicCube p.1 p.2) ≤
        ENNReal.ofReal (1 - δ) * volume (TauCeti.dyadicCube q.1 q.2) ∧
      ∀ᵐ y ∂volume, y ∈ TauCeti.dyadicCube q.1 q.2 → v y < lam * α →
        y ∈ ⋃ p ∈ T', TauCeti.dyadicCube p.1 p.2 := by
  intro D lam δ
  let Q := TauCeti.dyadicCube q.1 q.2
  let vq : ℝ≥0∞ := ⨍⁻ y in Q, v y ∂volume
  have hQ_meas : MeasurableSet Q := TauCeti.measurableSet_dyadicCube q.1 q.2
  have hQ_pos : 0 < volume Q := TauCeti.volume_dyadicCube_pos q.1 q.2
  have hQ_ne : volume Q ≠ ∞ := TauCeti.volume_dyadicCube_ne_top q.1 q.2
  have hvQ_pos : 0 < (volume.withDensity v) Q := by
    rw [withDensity_apply _ hQ_meas]
    calc 0 < α * volume Q := ENNReal.mul_pos hα_pos.ne' hQ_pos.ne'
      _ ≤ vq * volume Q := mul_le_mul_left hα_avg _
      _ = ∫⁻ y in Q, v y ∂volume := by
          dsimp [vq]; rw [setLAverage_eq, ENNReal.div_mul_cancel hQ_pos.ne' hQ_ne]
  have hvQ_lt : (volume.withDensity v) Q < ∞ :=
    (measure_mono hq_sub).trans_lt (withDensity_dyadicCube_zero_lt_top hv)
  have hvq_pos : 0 < vq := hα_pos.trans_le hα_avg
  have hvq_lt : vq < ∞ := by
    have hvq_eq : vq = (volume.withDensity v) Q / volume Q := by
      dsimp [vq]; rw [setLAverage_eq, withDensity_apply _ hQ_meas]
    rw [hvq_eq]
    exact ENNReal.div_lt_top hvQ_lt.ne hQ_pos.ne'
  let T : Set (ℤ × (ι → ℤ)) :=
    {p | p.1 < q.1 ∧ TauCeti.dyadicCube p.1 p.2 ⊆ Q ∧
      ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, v y ∂volume ≤ 4⁻¹ * vq}
  obtain ⟨T', hT'_sub, hT'_disj, hT'_max⟩ :=
    TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset
      (T := T) (N := q.1) fun _ hp ↦ hp.1.le
  refine ⟨T', hT'_disj, ?_, ?_, ?_⟩
  · intro p hp
    have hpT := hT'_sub hp
    have hpq_lt : p.1 < q.1 := hpT.1
    refine ⟨hpT.2.1, ?_⟩
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
    let P := TauCeti.dyadicCube (p.1 + 1) (TauCeti.dyadicIndex (p.1 + 1) x)
    have hP_sub_Q : P ⊆ Q := by
      have hp_sub_P := TauCeti.dyadicCube_subset_dyadicCube (lt_add_one p.1).le hx
      rcases TauCeti.dyadicCube_subset_or_disjoint (by omega : p.1 + 1 ≤ q.1)
          (TauCeti.dyadicIndex (p.1 + 1) x) q.2 with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj (hp_sub_P hx) (hpT.2.1 hx))
    have hP_avg : 4⁻¹ * vq < ⨍⁻ y in P, v y ∂volume := by
      by_contra hle; rw [not_lt] at hle
      rcases lt_or_eq_of_le (by omega : p.1 + 1 ≤ q.1) with hlt | heq
      · have hP_mem : (p.1 + 1, TauCeti.dyadicIndex (p.1 + 1) x) ∈ T := ⟨hlt, hP_sub_Q, hle⟩
        obtain ⟨r, hrT', hPr⟩ := hT'_max _ hP_mem
        have hpr_sub : TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube r.1 r.2 :=
          (TauCeti.dyadicCube_subset_dyadicCube (lt_add_one p.1).le hx).trans hPr
        have hpr_eq : p = r := by
          by_contra hne
          exact Set.disjoint_left.mp (hT'_disj hp hrT' hne) hx (hpr_sub hx)
        have hvol_lt : volume (TauCeti.dyadicCube p.1 p.2) < volume P := by
          dsimp [P]; rw [TauCeti.volume_dyadicCube_add_one p.1 p.2]
          have h2n : (1 : ℝ≥0∞) < 2 ^ Fintype.card ι := by
            have hnat : 1 < 2 ^ Fintype.card ι :=
              Nat.one_lt_pow Fintype.card_pos.ne' one_lt_two
            exact_mod_cast hnat
          calc volume (TauCeti.dyadicCube p.1 p.2)
            _ = 1 * volume (TauCeti.dyadicCube p.1 p.2) := (one_mul _).symm
            _ < 2 ^ Fintype.card ι * volume (TauCeti.dyadicCube p.1 p.2) :=
                (ENNReal.mul_lt_mul_iff_left (TauCeti.volume_dyadicCube_pos _ _).ne'
                  (TauCeti.volume_dyadicCube_ne_top _ _)).mpr h2n
        rw [hpr_eq] at hvol_lt
        exact (hvol_lt.trans_le (measure_mono hPr)).false
      · have hxQ : x ∈ TauCeti.dyadicCube q.1 q.2 := hpT.2.1 hx
        have hPq : P = Q := by
          dsimp [P, Q]; rw [heq, TauCeti.mem_dyadicCube.mp hxQ]
        rw [hPq] at hle
        have h1 : (1 : ℝ≥0∞) ≤ 4⁻¹ := by
          rw [← ENNReal.div_self hvq_pos.ne' hvq_lt.ne]
          exact ENNReal.div_le_of_le_mul (by simpa [mul_comm] using hle)
        norm_num at h1
    have hpar_w := dyadicCube_parent_withDensity_le hv p hx
    have hP_le_vol : volume (TauCeti.dyadicCube p.1 p.2) ≤ volume P := by
      dsimp [P]; rw [TauCeti.volume_dyadicCube_add_one p.1 p.2]
      exact le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
    have hD_pos : D ^ 2 ≠ 0 := by
      dsimp [D]
      exact pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hD_ne : D ^ 2 ≠ ∞ := by
      dsimp [D]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc lam * α ≤ lam * vq := mul_le_mul_right hα_avg _
      _ = (D ^ 2)⁻¹ * (4⁻¹ * vq) := by dsimp [lam]; ring
      _ ≤ (D ^ 2)⁻¹ * ⨍⁻ y in P, v y ∂volume := mul_le_mul_right hP_avg.le _
      _ = (D ^ 2)⁻¹ * ((volume.withDensity v) P / volume P) := by
          rw [setLAverage_eq, withDensity_apply _ (TauCeti.measurableSet_dyadicCube _ _)]
      _ ≤ (D ^ 2)⁻¹ * ((D ^ 2 * (volume.withDensity v) (TauCeti.dyadicCube p.1 p.2)) /
            volume (TauCeti.dyadicCube p.1 p.2)) :=
          mul_le_mul_right (ENNReal.div_le_div hpar_w hP_le_vol) _
      _ = ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, v y ∂volume := by
          rw [setLAverage_eq, withDensity_apply _ (TauCeti.measurableSet_dyadicCube _ _),
            mul_div_assoc', ← mul_assoc, ENNReal.inv_mul_cancel hD_pos hD_ne, one_mul]
  · let U := ⋃ p ∈ T', TauCeti.dyadicCube p.1 p.2
    have hU_meas : MeasurableSet U :=
      MeasurableSet.biUnion T'.to_countable fun p _ ↦ TauCeti.measurableSet_dyadicCube p.1 p.2
    have hU_sub : U ⊆ Q := iUnion₂_subset fun p hp ↦ (hT'_sub hp).2.1
    have hvU_le : (volume.withDensity v) U ≤ 4⁻¹ * (volume.withDensity v) Q := by
      calc (volume.withDensity v) U
        _ = ∑' p : T', (volume.withDensity v) (TauCeti.dyadicCube p.val.1 p.val.2) :=
            measure_biUnion T'.to_countable hT'_disj fun p _ ↦
              TauCeti.measurableSet_dyadicCube p.1 p.2
        _ ≤ ∑' p : T', 4⁻¹ * vq * volume (TauCeti.dyadicCube p.val.1 p.val.2) := by
            refine tsum_le_tsum fun p ↦ ?_
            have hpT := hT'_sub p.property
            have hp_meas := TauCeti.measurableSet_dyadicCube p.val.1 p.val.2
            rw [withDensity_apply _ hp_meas, ← measure_mul_setLAverage _
              (TauCeti.volume_dyadicCube_ne_top _ _), mul_comm (volume _)]
            exact mul_le_mul_left hpT.2.2 _
        _ = 4⁻¹ * vq * ∑' p : T', volume (TauCeti.dyadicCube p.val.1 p.val.2) := by
            rw [ENNReal.tsum_mul_left]
        _ = 4⁻¹ * vq * volume U := by
            rw [← measure_biUnion T'.to_countable hT'_disj fun p _ ↦
              TauCeti.measurableSet_dyadicCube p.1 p.2]
        _ ≤ 4⁻¹ * vq * volume Q := mul_le_mul_right (measure_mono hU_sub) _
        _ = 4⁻¹ * (volume.withDensity v) Q := by
            dsimp [vq]
            rw [setLAverage_eq, withDensity_apply _ hQ_meas, mul_assoc,
              ENNReal.div_mul_cancel hQ_pos.ne' hQ_ne]
    have hv_diff :
        (volume.withDensity v) (Q \ U) ≥ (2 : ℝ≥0∞)⁻¹ * (volume.withDensity v) Q := by
      have hsplit : (volume.withDensity v) Q =
          (volume.withDensity v) U + (volume.withDensity v) (Q \ U) := by
        rw [← measure_union disjoint_sdiff_self_right (hQ_meas.diff hU_meas),
          union_sdiff_cancel hU_sub]
      have hvU_ne : (volume.withDensity v) U ≠ ∞ :=
        ((measure_mono hU_sub).trans_lt hvQ_lt).ne
      have h34 : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ ≤ 1 := by
        calc (2 : ℝ≥0∞)⁻¹ + 4⁻¹
          _ ≤ (2 : ℝ≥0∞)⁻¹ + 2⁻¹ := add_le_add_right (by norm_num) _
          _ = 1 := ENNReal.inv_two_add_inv_two
      have h1 : (2 : ℝ≥0∞)⁻¹ * (volume.withDensity v) Q + (volume.withDensity v) U ≤
          (volume.withDensity v) (Q \ U) + (volume.withDensity v) U := by
        calc (2 : ℝ≥0∞)⁻¹ * (volume.withDensity v) Q + (volume.withDensity v) U
          _ ≤ (2 : ℝ≥0∞)⁻¹ * (volume.withDensity v) Q +
                4⁻¹ * (volume.withDensity v) Q := add_le_add_right hvU_le _
          _ = ((2 : ℝ≥0∞)⁻¹ + 4⁻¹) * (volume.withDensity v) Q := (add_mul _ _ _).symm
          _ ≤ 1 * (volume.withDensity v) Q := mul_le_mul_left h34 _
          _ = (volume.withDensity v) Q := one_mul _
          _ = (volume.withDensity v) (Q \ U) + (volume.withDensity v) U := by
              rw [hsplit, add_comm]
      exact (ENNReal.add_le_add_iff_right hvU_ne).mp h1
    have hconc := dyadicCube_withDensity_div_le_hpr hv q (hQ_meas.diff hU_meas) sdiff_subset
    have hdiv_ge :
        (2 : ℝ≥0∞)⁻¹ ≤ (volume.withDensity v) (Q \ U) / (volume.withDensity v) Q :=
      ENNReal.le_div_iff_mul_le (.inl hvQ_pos.ne') (.inl hvQ_lt.ne) |>.mpr hv_diff
    have hpow_ge : (4 : ℝ≥0∞)⁻¹ ≤
        (volume (Q \ U) / volume Q) ^
          (1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal)) := by
      have h := hdiv_ge.trans hconc
      have h2 := mul_le_mul_right h (2 : ℝ≥0∞)⁻¹
      have h4inv : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      rwa [← mul_assoc, ENNReal.inv_mul_cancel h2ne ENNReal.ofNat_ne_top, one_mul, h4inv] at h2
    have hθ_pos :
        0 < 1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal) := by
      have : 0 ≤ (fujiiWilsonConst volume v).toReal := ENNReal.toReal_nonneg
      positivity
    have hcomp_ge : ENNReal.ofReal δ ≤ volume (Q \ U) / volume Q := by
      have hpow_inv := ENNReal.rpow_le_rpow hpow_ge (show 0 ≤
        1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal by positivity)
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]
        at hpow_inv
      refine le_trans ?_ hpow_inv
      dsimp [δ]
      rw [show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4 : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
        ENNReal.ofReal_rpow_of_pos (by norm_num), Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num)]
    have hvol_comp : ENNReal.ofReal δ * volume Q ≤ volume (Q \ U) :=
      (ENNReal.le_div_iff_mul_le (.inl hQ_pos.ne') (.inl hQ_ne)).mp hcomp_ge
    have hvol_split : volume Q = volume U + volume (Q \ U) := by
      rw [← measure_union disjoint_sdiff_self_right (hQ_meas.diff hU_meas),
        union_sdiff_cancel hU_sub]
    have hadd : volume U + ENNReal.ofReal δ * volume Q ≤ volume Q := by
      calc volume U + ENNReal.ofReal δ * volume Q
        _ ≤ volume U + volume (Q \ U) := add_le_add_right hvol_comp _
        _ = volume Q := hvol_split.symm
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
    have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have : 0 ≤ (fujiiWilsonConst volume v).toReal := ENNReal.toReal_nonneg
          linarith [show 0 ≤ (2 : ℝ) ^ (Fintype.card ι + 1) *
            (fujiiWilsonConst volume v).toReal by positivity])
    have hadd_eq :
        ENNReal.ofReal (1 - δ) * volume Q + ENNReal.ofReal δ * volume Q = volume Q := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hδ_pos.le, sub_add_cancel,
        ENNReal.ofReal_one, one_mul]
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_ne)).mp
      (hadd.trans_eq hadd_eq.symm)
  · filter_upwards [hdiff] with y hy_diff hyQ hy_lt
    have hlam_le : lam ≤ 4⁻¹ := by
      dsimp [lam]
      refine le_trans (mul_le_mul_right ?_ _) (mul_one _).le
      rw [ENNReal.inv_le_one]
      dsimp [D]
      exact one_le_pow₀ (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity)))
    have hy_lt' : v y < 4⁻¹ * vq := by
      calc v y < lam * α := hy_lt
        _ ≤ 4⁻¹ * α := mul_le_mul_left hlam_le _
        _ ≤ 4⁻¹ * vq := mul_le_mul_right hα_avg _
    have htend := hy_diff (hq_sub hyQ)
    obtain ⟨K, hK⟩ := eventually_atBot.mp ((tendsto_order.1 htend).2 (4⁻¹ * vq) hy_lt')
    let k := min K (q.1 - 1)
    have hk_lt : k < q.1 := (min_le_right K (q.1 - 1)).trans_lt (sub_one_lt q.1)
    have hk_avg :
        ⨍⁻ z in TauCeti.dyadicCube k (TauCeti.dyadicIndex k y), v z ∂volume < 4⁻¹ * vq :=
      hK k (min_le_left _ _)
    have hk_sub_Q : TauCeti.dyadicCube k (TauCeti.dyadicIndex k y) ⊆ Q := by
      rcases TauCeti.dyadicCube_subset_or_disjoint hk_lt.le (TauCeti.dyadicIndex k y) q.2 with
        hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj
          (TauCeti.mem_dyadicCube_dyadicIndex k y) hyQ)
    obtain ⟨p, hpT', hkp⟩ :=
      hT'_max (k, TauCeti.dyadicIndex k y) ⟨hk_lt, hk_sub_Q, hk_avg.le⟩
    exact mem_biUnion hpT' (hkp (TauCeti.mem_dyadicCube_dyadicIndex k y))

private lemma dyadicCube_zero_level_measure_le [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v) :
    let v₀ : ℝ≥0∞ := ⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume
    let D : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) *
      (4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume v).toReal)))
    let lam : ℝ≥0∞ := 4⁻¹ * (D ^ 2)⁻¹
    let δ : ℝ := (4 : ℝ) ^ (-(1 + (2 : ℝ) ^ (Fintype.card ι + 1) *
      (fujiiWilsonConst volume v).toReal))
    ∀ k : ℕ, volume {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) | v y < lam ^ k * v₀} ≤
      ENNReal.ofReal ((1 - δ) ^ k) := by
  intro v₀ D lam δ k
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  have hQ₀_meas : MeasurableSet Q₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  have hv₀_pos : 0 < v₀ := by
    have hv₀_eq : v₀ = (volume.withDensity v) Q₀ / volume Q₀ := by
      dsimp [v₀]; rw [setLAverage_eq, withDensity_apply _ hQ₀_meas]
    rw [hv₀_eq]
    exact ENNReal.div_pos (withDensity_dyadicCube_zero_pos hv).ne'
      (TauCeti.volume_dyadicCube_ne_top 0 0)
  have hv₀_lt : v₀ < ∞ := by
    have hv₀_eq : v₀ = (volume.withDensity v) Q₀ / volume Q₀ := by
      dsimp [v₀]; rw [setLAverage_eq, withDensity_apply _ hQ₀_meas]
    rw [hv₀_eq]
    exact ENNReal.div_lt_top (withDensity_dyadicCube_zero_lt_top hv).ne
      (TauCeti.volume_dyadicCube_pos 0 0).ne'
  have hdiff_ae : ∀ᵐ x ∂volume, x ∈ Q₀ →
      Tendsto (fun j ↦ ⨍⁻ y in TauCeti.dyadicCube j (TauCeti.dyadicIndex j x), v y ∂volume)
        atBot (𝓝 (v x)) := by
    have hv_int : ∫⁻ x, Q₀.indicator v x ≠ ∞ := by
      rw [lintegral_indicator hQ₀_meas,
        show ∫⁻ x in Q₀, v x ∂volume = v₀ from by
          dsimp [v₀]; rw [setLAverage_eq, volume_dyadicCube_zero, div_one]]
      exact hv₀_lt.ne
    have hv_loc : LocallyIntegrable (Q₀.indicator v) volume :=
      Integrable.locallyIntegrable
        ⟨(hv.1.indicator hQ₀_meas).aestronglyMeasurable, by
          simpa [HasFiniteIntegral, eNorm_eq_self] using hv_int.lt_top⟩
    have hae := TauCeti.ae_tendsto_setLAverage_dyadicCube hv_loc
    filter_upwards [hae] with x hx hxQ₀
    rw [Set.indicator_of_mem hxQ₀] at hx
    refine hx.congr' ?_
    have hsub : ∀ᶠ j in atBot, TauCeti.dyadicCube j (TauCeti.dyadicIndex j x) ⊆ Q₀ := by
      refine eventually_atBot.mpr ⟨0, fun j hj ↦ ?_⟩
      rcases TauCeti.dyadicCube_subset_or_disjoint hj (TauCeti.dyadicIndex j x) 0 with
        hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj
          (TauCeti.mem_dyadicCube_dyadicIndex j x) hxQ₀)
    filter_upwards [hsub] with j hj
    exact setLAverage_congr_fun (TauCeti.measurableSet_dyadicCube _ _) fun y hy ↦
      Set.indicator_of_mem (hj hy) _
  have hlam_pos : lam ≠ 0 := by
    dsimp [lam]
    refine mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.mpr ?_)
    dsimp [D]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hlam_le_one : lam ≤ 1 := by
    dsimp [lam]
    calc 4⁻¹ * (D ^ 2)⁻¹ ≤ 4⁻¹ * 1 := by
          refine mul_le_mul_right ?_ _
          rw [ENNReal.inv_le_one]
          dsimp [D]
          exact one_le_pow₀ (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity)))
      _ ≤ 1 := by norm_num
  have hδ_nonneg : 0 ≤ 1 - δ := by
    have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith [show 0 ≤ (2 : ℝ) ^ (Fintype.card ι + 1) *
        (fujiiWilsonConst volume v).toReal by positivity])
    linarith
  have hfam : ∀ n : ℕ, ∃ S : Set (ℤ × (ι → ℤ)),
      S.PairwiseDisjoint (fun p ↦ TauCeti.dyadicCube p.1 p.2) ∧
      (∀ p ∈ S, TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ ∧
        lam ^ n * v₀ ≤ ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, v y ∂volume) ∧
      volume (⋃ p ∈ S, TauCeti.dyadicCube p.1 p.2) ≤ ENNReal.ofReal ((1 - δ) ^ n) ∧
      ∀ᵐ y ∂volume, y ∈ Q₀ → v y < lam ^ n * v₀ →
        y ∈ ⋃ p ∈ S, TauCeti.dyadicCube p.1 p.2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨{(0, 0)}, Set.pairwiseDisjoint_singleton _ _, ?_, ?_, ?_⟩
      · intro p hp
        rw [Set.mem_singleton_iff.mp hp]
        exact ⟨subset_rfl, by simp [v₀]⟩
      · simp [volume_dyadicCube_zero]
      · exact .of_forall fun y hy _ ↦ mem_biUnion (Set.mem_singleton _) hy
    | succ m ih =>
      obtain ⟨S, hS_disj, hS_prop, hS_vol, hS_cov⟩ := ih
      have hα_pos : 0 < lam ^ m * v₀ :=
        ENNReal.mul_pos (pow_ne_zero m hlam_pos) hv₀_pos.ne'
      have hchoose : ∀ q ∈ S, ∃ T' : Set (ℤ × (ι → ℤ)),
          T'.PairwiseDisjoint (fun p ↦ TauCeti.dyadicCube p.1 p.2) ∧
          (∀ p ∈ T', TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.1 q.2 ∧
            lam * (lam ^ m * v₀) ≤ ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, v y ∂volume) ∧
          volume (⋃ p ∈ T', TauCeti.dyadicCube p.1 p.2) ≤
            ENNReal.ofReal (1 - δ) * volume (TauCeti.dyadicCube q.1 q.2) ∧
          ∀ᵐ y ∂volume, y ∈ TauCeti.dyadicCube q.1 q.2 → v y < lam * (lam ^ m * v₀) →
            y ∈ ⋃ p ∈ T', TauCeti.dyadicCube p.1 p.2 := fun q hq ↦
        dyadicCube_stopping_step hv hdiff_ae (hS_prop q hq).1 hα_pos (hS_prop q hq).2
      choose T' hT'_spec using fun q : S ↦ hchoose q.val q.property
      let S' : Set (ℤ × (ι → ℤ)) := ⋃ q : S, T' q
      refine ⟨S', ?_, ?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        obtain ⟨q₁, hq₁⟩ := mem_iUnion.mp hp₁
        obtain ⟨q₂, hq₂⟩ := mem_iUnion.mp hp₂
        by_cases hq_eq : q₁ = q₂
        · subst hq_eq
          exact (hT'_spec q₁).1 hq₁ hq₂ hne
        · have hdisj_q := hS_disj q₁.property q₂.property fun h ↦ hq_eq (Subtype.ext h)
          exact hdisj_q.mono ((hT'_spec q₁).2.1 p₁ hq₁).1 ((hT'_spec q₂).2.1 p₂ hq₂).1
      · intro p hp
        obtain ⟨q, hq⟩ := mem_iUnion.mp hp
        obtain ⟨hp_sub, hp_avg⟩ := (hT'_spec q).2.1 p hq
        refine ⟨hp_sub.trans (hS_prop q.val q.property).1, ?_⟩
        rwa [pow_succ', mul_assoc]
      · have hbi_eq : (⋃ p ∈ S', TauCeti.dyadicCube p.1 p.2) =
            ⋃ q : S, ⋃ p ∈ T' q, TauCeti.dyadicCube p.1 p.2 := by
          ext y; simp only [S', mem_iUnion, exists_prop]
          exact ⟨fun ⟨p, ⟨q, hp⟩, hyp⟩ ↦ ⟨q, p, hp, hyp⟩,
            fun ⟨q, p, hp, hyp⟩ ↦ ⟨p, ⟨q, hp⟩, hyp⟩⟩
        have hdisj_U : Pairwise fun q₁ q₂ : S ↦
            Disjoint (⋃ p ∈ T' q₁, TauCeti.dyadicCube p.1 p.2)
              (⋃ p ∈ T' q₂, TauCeti.dyadicCube p.1 p.2) := by
          intro q₁ q₂ hne
          refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
          obtain ⟨p₁, hp₁, hy₁'⟩ := mem_iUnion₂.mp hy₁
          obtain ⟨p₂, hp₂, hy₂'⟩ := mem_iUnion₂.mp hy₂
          exact Set.disjoint_left.mp (hS_disj q₁.property q₂.property fun h ↦ hne (Subtype.ext h))
            (((hT'_spec q₁).2.1 p₁ hp₁).1 hy₁') (((hT'_spec q₂).2.1 p₂ hp₂).1 hy₂')
        rw [hbi_eq, measure_iUnion hdisj_U fun q ↦ MeasurableSet.biUnion (T' q).to_countable
          fun p _ ↦ TauCeti.measurableSet_dyadicCube p.1 p.2]
        calc ∑' q : S, volume (⋃ p ∈ T' q, TauCeti.dyadicCube p.1 p.2)
          _ ≤ ∑' q : S, ENNReal.ofReal (1 - δ) * volume (TauCeti.dyadicCube q.val.1 q.val.2) :=
              tsum_le_tsum fun q ↦ (hT'_spec q).2.2.1
          _ = ENNReal.ofReal (1 - δ) * ∑' q : S, volume (TauCeti.dyadicCube q.val.1 q.val.2) :=
              ENNReal.tsum_mul_left
          _ = ENNReal.ofReal (1 - δ) * volume (⋃ q ∈ S, TauCeti.dyadicCube q.1 q.2) := by
              rw [measure_biUnion S.to_countable hS_disj fun q _ ↦
                TauCeti.measurableSet_dyadicCube q.1 q.2]
          _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ m) :=
              mul_le_mul_right hS_vol _
          _ = ENNReal.ofReal ((1 - δ) ^ (m + 1)) := by
              rw [← ENNReal.ofReal_mul hδ_nonneg, pow_succ']
      · have hae_T' : ∀ᵐ y ∂volume, ∀ q : S, y ∈ TauCeti.dyadicCube q.val.1 q.val.2 →
            v y < lam * (lam ^ m * v₀) → y ∈ ⋃ p ∈ T' q, TauCeti.dyadicCube p.1 p.2 :=
          ae_all_iff.mpr fun q ↦ (hT'_spec q).2.2.2
        filter_upwards [hS_cov, hae_T'] with y hy_cov hy_T' hyQ₀ hy_lt
        have hy_lt_m : v y < lam ^ m * v₀ := by
          calc v y < lam ^ (m + 1) * v₀ := hy_lt
            _ = lam * (lam ^ m * v₀) := by rw [pow_succ', mul_assoc]
            _ ≤ 1 * (lam ^ m * v₀) := mul_le_mul_left hlam_le_one _
            _ = lam ^ m * v₀ := one_mul _
        obtain ⟨q, hqS, hyq⟩ := mem_iUnion₂.mp (hy_cov hyQ₀ hy_lt_m)
        obtain ⟨p, hpT', hyp⟩ := mem_iUnion₂.mp
          (hy_T' ⟨q, hqS⟩ hyq (by rwa [pow_succ', mul_assoc] at hy_lt))
        exact mem_biUnion (mem_iUnion.mpr ⟨⟨q, hqS⟩, hpT'⟩) hyp
  obtain ⟨S, _, _, hS_vol, hS_cov⟩ := hfam k
  have hsub_ae : {y ∈ Q₀ | v y < lam ^ k * v₀} ≤ᵐ[volume]
      ⋃ p ∈ S, TauCeti.dyadicCube p.1 p.2 := by
    filter_upwards [hS_cov] with y hy_cov ⟨hyQ₀, hy_lt⟩
    exact hy_cov hyQ₀ hy_lt
  exact (measure_mono_ae hsub_ae).trans hS_vol

private lemma hagelsteinParissis_dyadicCube_zero [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv : IsFujiiWilsonWeight volume v) :
    let A : ℝ := (fujiiWilsonConst volume v).toReal
    let c : ℝ := 4 * (Fintype.card ι : ℝ) + 2 ^ (Fintype.card ι + 5)
    let p₀ : ℝ := 1 + 6 * (Fintype.card ι : ℝ) *
      ((4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * A)) ^ 2
    p₀ ≤ Real.exp (c * A) ∧
      (⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume) *
        (⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ),
          v y ^ (-(1 / (p₀ - 1))) ∂volume) ^ (p₀ - 1) ≤
        ENNReal.ofReal (Real.exp (Real.exp (c * A))) := by
  intro A c p₀
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  have hQ₀_meas : MeasurableSet Q₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  let n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have h1_le_A_enn : 1 ≤ fujiiWilsonConst volume v := by
    have hr₀ : (0 : ℝ) < (2 : ℝ) ^ (0 : ℤ) / 2 := by norm_num
    exact one_le_fujiiWilsonConst hr₀ measure_ball_lt_top
      (hv.withDensity_ball_pos (Metric.measure_ball_pos volume (fun _ ↦ (2⁻¹ : ℝ)) hr₀))
  have hA1 : 1 ≤ A := by
    have h := ENNReal.toReal_mono hv.2.2.ne h1_le_A_enn
    simpa [A] using h
  let δ : ℝ := (4 : ℝ) ^ (-(1 + (2 : ℝ) ^ (n + 1) * A))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ_inv : δ⁻¹ = (4 : ℝ) ^ (1 + (2 : ℝ) ^ (n + 1) * A) := by
    dsimp [δ]; rw [Real.rpow_neg (by norm_num), inv_inv]
  have hδ_inv_ge4 : 4 ≤ δ⁻¹ := by
    rw [hδ_inv]
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (n + 1) * A := by positivity
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (1 + (2 : ℝ) ^ (n + 1) * A) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 4⁻¹ := by
    rw [← inv_inv δ, inv_le_inv₀ (inv_pos.mpr hδ_pos) (by norm_num)]
    linarith [inv_inv (4 : ℝ)]
  let ε : ℝ := δ ^ 2 / (6 * n)
  have hε_pos : 0 < ε := by positivity
  have hp₀_sub : p₀ - 1 = 1 / ε := by
    dsimp [p₀, ε, n]; rw [← hδ_inv]; field_simp [hn_pos.ne', hδ_pos.ne']; ring
  have hp₀1_pos : 0 < p₀ - 1 := by rw [hp₀_sub]; positivity
  have hlog4 : Real.log 4 ≤ 2 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr real_four_le_exp_two
  have hδ_inv_exp : δ⁻¹ ≤ Real.exp ((2 : ℝ) ^ (n + 3) * A) := by
    rw [hδ_inv, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * A := by
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    calc Real.log 4 * (1 + (2 : ℝ) ^ (n + 1) * A)
      _ ≤ 2 * (1 + (2 : ℝ) ^ (n + 1) * A) := mul_le_mul_of_nonneg_right hlog4 (by linarith)
      _ ≤ 2 * ((2 : ℝ) ^ (n + 1) * A + (2 : ℝ) ^ (n + 1) * A) := by gcongr
      _ = (2 : ℝ) ^ (n + 3) * A := by rw [pow_add]; ring
  have hδ_inv_sq_exp : δ⁻¹ ^ 2 ≤ Real.exp ((2 : ℝ) ^ (n + 4) * A) := by
    calc δ⁻¹ ^ 2 ≤ (Real.exp ((2 : ℝ) ^ (n + 3) * A)) ^ 2 := by gcongr
      _ = Real.exp (2 * ((2 : ℝ) ^ (n + 3) * A)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ = Real.exp ((2 : ℝ) ^ (n + 4) * A) := by congr 1; rw [pow_add]; ring
  have h8n_exp : 8 * (n : ℝ) ≤ Real.exp (4 * (n : ℝ) * A) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have hn_exp : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    calc 8 * (n : ℝ)
      _ ≤ Real.exp 3 * Real.exp n := mul_le_mul hexp3 hn_exp hn_pos.le (by positivity)
      _ = Real.exp (3 + n) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * n) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (4 * n * A) := Real.exp_le_exp.mpr (by nlinarith)
  have hp₀_le_exp : p₀ ≤ Real.exp ((4 * (n : ℝ) + 2 ^ (n + 4)) * A) := by
    have hnd_ge1 : 1 ≤ (n : ℝ) * δ⁻¹ ^ 2 := by
      have h16 : (16 : ℝ) ≤ δ⁻¹ ^ 2 := by nlinarith
      nlinarith
    have hp₀_le8 : p₀ ≤ 8 * (n : ℝ) * δ⁻¹ ^ 2 := by
      have hp_eq : p₀ = 1 + 6 * (n : ℝ) * δ⁻¹ ^ 2 := by dsimp [p₀, n]; rw [← hδ_inv]
      nlinarith
    calc p₀ ≤ 8 * (n : ℝ) * δ⁻¹ ^ 2 := hp₀_le8
      _ ≤ Real.exp (4 * (n : ℝ) * A) * Real.exp ((2 : ℝ) ^ (n + 4) * A) :=
          mul_le_mul h8n_exp hδ_inv_sq_exp (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((4 * (n : ℝ) + 2 ^ (n + 4)) * A) := by rw [← Real.exp_add]; ring_nf
  have hp₀_le_cA : p₀ ≤ Real.exp (c * A) := by
    refine hp₀_le_exp.trans (Real.exp_le_exp.mpr ?_)
    have hc_le : 4 * (n : ℝ) + 2 ^ (n + 4) ≤ c := by
      dsimp [c, n]
      have h2n4 : (0 : ℝ) ≤ 2 ^ (Fintype.card ι + 4) := by positivity
      have h2n5 : (2 : ℝ) ^ (Fintype.card ι + 5) = 2 * 2 ^ (Fintype.card ι + 4) := by
        rw [pow_succ]; ring
      linarith
    exact mul_le_mul_of_nonneg_right hc_le (by linarith)
  refine ⟨hp₀_le_cA, ?_⟩
  let v₀ : ℝ≥0∞ := ⨍⁻ y in Q₀, v y ∂volume
  have hv₀_pos : 0 < v₀ := by
    have hv₀_eq : v₀ = (volume.withDensity v) Q₀ / volume Q₀ := by
      dsimp [v₀]; rw [setLAverage_eq, withDensity_apply _ hQ₀_meas]
    rw [hv₀_eq]
    exact ENNReal.div_pos (withDensity_dyadicCube_zero_pos hv).ne'
      (TauCeti.volume_dyadicCube_ne_top 0 0)
  have hv₀_lt : v₀ < ∞ := by
    have hv₀_eq : v₀ = (volume.withDensity v) Q₀ / volume Q₀ := by
      dsimp [v₀]; rw [setLAverage_eq, withDensity_apply _ hQ₀_meas]
    rw [hv₀_eq]
    exact ENNReal.div_lt_top (withDensity_dyadicCube_zero_lt_top hv).ne
      (TauCeti.volume_dyadicCube_pos 0 0).ne'
  let D_r : ℝ := Real.exp ((n : ℝ) * δ⁻¹)
  have hD_r_pos : 0 < D_r := Real.exp_pos _
  let D : ℝ≥0∞ := ENNReal.ofReal D_r
  let lam_r : ℝ := (4 * D_r ^ 2)⁻¹
  have hlam_r_pos : 0 < lam_r := by positivity
  have hlam_r_lt1 : lam_r < 1 := by
    have hD1 : 1 ≤ D_r := Real.one_le_exp (by positivity)
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  let lam : ℝ≥0∞ := 4⁻¹ * (D ^ 2)⁻¹
  have hlam_eq : lam = ENNReal.ofReal lam_r := by
    dsimp [lam, lam_r, D]
    rw [← ENNReal.ofReal_pow hD_r_pos.le, ← ENNReal.ofReal_inv_of_pos (pow_pos hD_r_pos 2),
      show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4 : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), mul_inv]
  have hlam_r_inv_pow : lam_r ^ (-ε) ≤ Real.exp (δ / 2) := by
    rw [Real.rpow_neg hlam_r_pos.le, ← Real.inv_rpow hlam_r_pos.le]
    have hinv : lam_r⁻¹ = 4 * Real.exp (2 * n * δ⁻¹) := by
      dsimp [lam_r, D_r]; rw [inv_inv, ← Real.exp_natCast_mul]; push_cast; ring_nf
    have hinv_le : lam_r⁻¹ ≤ Real.exp (3 * n * δ⁻¹) := by
      rw [hinv]
      calc 4 * Real.exp (2 * n * δ⁻¹)
        _ ≤ Real.exp 2 * Real.exp (2 * n * δ⁻¹) := mul_le_mul_of_nonneg_right
            real_four_le_exp_two (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * n * δ⁻¹) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 * n * δ⁻¹) := Real.exp_le_exp.mpr (by nlinarith)
    have hlog_le : Real.log lam_r⁻¹ ≤ 3 * n * δ⁻¹ :=
      (Real.log_le_iff_le_exp (inv_pos.mpr hlam_r_pos)).mpr hinv_le
    rw [Real.rpow_def_of_pos (inv_pos.mpr hlam_r_pos)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log lam_r⁻¹ * ε
      _ ≤ (3 * n * δ⁻¹) * (δ ^ 2 / (6 * n)) :=
          mul_le_mul_of_nonneg_right hlog_le hε_pos.le
      _ = δ / 2 := by field_simp [hn_pos.ne', hδ_pos.ne']; ring
  have hlam_exp_neg : lam_r ^ (-ε) ≤ 2 := by
    refine hlam_r_inv_pow.trans ?_
    have h1 : Real.exp (-(δ / 2)) ≥ 1 - δ / 2 := by linarith [Real.add_one_le_exp (-(δ / 2))]
    have h2 : 1 / 2 ≤ 1 - δ / 2 := by linarith
    calc Real.exp (δ / 2) = (Real.exp (-(δ / 2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 2 := by norm_num
  have hgeo_r : lam_r ^ (-ε) * (1 - δ) ≤ 1 - δ / 4 := by
    have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hcomb : lam_r ^ (-ε) * (1 - δ) ≤ Real.exp (-(δ / 2)) := by
      calc lam_r ^ (-ε) * (1 - δ)
        _ ≤ Real.exp (δ / 2) * Real.exp (-δ) :=
            mul_le_mul hlam_r_inv_pow hexp_neg (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(δ / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hinv_le : Real.exp (-(δ / 2)) ≤ (1 + δ / 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (δ / 2)])
    refine hcomb.trans (hinv_le.trans ?_)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 - δ / 4) * (1 + δ / 2) = 1 + δ * (1 - δ / 2) / 4 := by ring
    rw [this]
    have : 0 ≤ δ * (1 - δ / 2) / 4 := by nlinarith
    linarith
  let v_m := hv.1.mk v
  have hv_ae : v =ᵐ[volume] v_m := hv.1.ae_eq_mk
  have hv_m_meas : Measurable v_m := hv.1.measurable_mk
  let A_top : Set (ι → ℝ) := {y ∈ Q₀ | v₀ ≤ v_m y}
  let A_lvl : ℕ → Set (ι → ℝ) :=
    fun k ↦ {y ∈ Q₀ | lam ^ (k + 1) * v₀ ≤ v_m y ∧ v_m y < lam ^ k * v₀}
  have hA_top_meas : MeasurableSet A_top :=
    hQ₀_meas.inter (measurableSet_le measurable_const hv_m_meas)
  have hA_lvl_meas : ∀ k : ℕ, MeasurableSet (A_lvl k) := fun k ↦
    hQ₀_meas.inter ((measurableSet_le measurable_const hv_m_meas).inter
      (measurableSet_lt hv_m_meas measurable_const))
  have hcover_ae :
      ∀ᵐ y ∂volume, y ∈ Q₀ → y ∈ A_top ∨ ∃ k : ℕ, y ∈ A_lvl k := by
    filter_upwards [hv.2.1, hv_ae] with y ⟨hy0, hytop⟩ hym hyQ₀
    rw [hym] at hy0 hytop
    by_cases htop : v₀ ≤ v_m y
    · exact .inl ⟨hyQ₀, htop⟩
    · refine .inr ?_
      rw [not_le] at htop
      have hlim : Tendsto (fun k : ℕ ↦ lam ^ k * v₀) atTop (𝓝 0) := by
        have hlim_r : Tendsto (fun k : ℕ ↦ lam_r ^ k * v₀.toReal) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_r_pos.le hlam_r_lt1).mul_const
            v₀.toReal
        have heq_f : (fun k : ℕ ↦ lam ^ k * v₀) = fun k : ℕ ↦
            ENNReal.ofReal (lam_r ^ k * v₀.toReal) := by
          ext k
          rw [hlam_eq, ← ENNReal.ofReal_pow hlam_r_pos.le]
          nth_rw 1 [← ENNReal.ofReal_toReal hv₀_lt.ne]
          rw [← ENNReal.ofReal_mul (pow_nonneg hlam_r_pos.le _)]
        rw [heq_f, ← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_r
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 (v_m y) hy0)
      have hex : ∃ k : ℕ, lam ^ k * v₀ ≤ v_m y := ⟨N, (hN N le_rfl).le⟩
      classical
      let k₀ := Nat.find hex
      have hk₀_pos : 0 < k₀ := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        have hspec : lam ^ k₀ * v₀ ≤ v_m y := Nat.find_spec hex
        rw [h0, pow_zero, one_mul] at hspec
        exact htop.not_ge hspec
      refine ⟨k₀ - 1, hyQ₀, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hk₀_pos]; exact Nat.find_spec hex
      · exact not_le.mp (Nat.find_min hex (Nat.sub_lt hk₀_pos one_pos))
  have h_lvl_bd : ∀ k : ℕ, volume (A_lvl k) ≤ ENNReal.ofReal ((1 - δ) ^ k) := fun k ↦ by
    have hsub : A_lvl k ≤ᵐ[volume] {y ∈ Q₀ | v y < lam ^ k * v₀} := by
      filter_upwards [hv_ae] with y hym ⟨hyQ₀, _, hy_lt⟩
      exact ⟨hyQ₀, by rwa [hym]⟩
    have hdy : volume {y ∈ Q₀ | v y < lam ^ k * v₀} ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
      have h := dyadicCube_zero_level_measure_le hv k
      dsimp only [Q₀, lam, D, D_r, v₀, δ]
      rw [hδ_inv]
      simpa only [n, A] using h
    exact (measure_mono_ae hsub).trans hdy
  have hv_m_int : ∫⁻ y in Q₀, v_m y ^ (-ε) ∂volume ≤
      v₀ ^ (-ε) * ENNReal.ofReal (9 * δ⁻¹) := by
    have h1 : ∫⁻ y in Q₀, v_m y ^ (-ε) ∂volume ≤
        ∫⁻ y in A_top, v_m y ^ (-ε) ∂volume +
          ∑' k : ℕ, ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume := by
      have hmono : ∫⁻ y in Q₀, v_m y ^ (-ε) ∂volume ≤
          ∫⁻ y in A_top ∪ ⋃ k : ℕ, A_lvl k, v_m y ^ (-ε) ∂volume := by
        rw [← lintegral_indicator hQ₀_meas,
          ← lintegral_indicator (hA_top_meas.union (MeasurableSet.iUnion hA_lvl_meas))]
        refine lintegral_mono_ae ?_
        filter_upwards [hcover_ae] with y hy
        by_cases hyQ : y ∈ Q₀
        · rcases hy hyQ with h | ⟨k, hk⟩
          · simp [hyQ, h]
          · simp [hyQ, mem_iUnion.mpr ⟨k, hk⟩]
        · simp [hyQ]
      calc ∫⁻ y in Q₀, v_m y ^ (-ε) ∂volume
        _ ≤ ∫⁻ y in A_top ∪ ⋃ k : ℕ, A_lvl k, v_m y ^ (-ε) ∂volume := hmono
        _ ≤ ∫⁻ y in A_top, v_m y ^ (-ε) ∂volume +
              ∫⁻ y in ⋃ k : ℕ, A_lvl k, v_m y ^ (-ε) ∂volume := lintegral_union_le _ _ _
        _ ≤ ∫⁻ y in A_top, v_m y ^ (-ε) ∂volume +
              ∑' k : ℕ, ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume :=
            add_le_add_right (lintegral_iUnion_le _ _) _
    have htop_bd : ∫⁻ y in A_top, v_m y ^ (-ε) ∂volume ≤ v₀ ^ (-ε) := by
      have hpow_le : ∀ y ∈ A_top, v_m y ^ (-ε) ≤ v₀ ^ (-ε) := fun y hy ↦ by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
        exact ENNReal.rpow_le_rpow hy.2 hε_pos.le
      calc ∫⁻ y in A_top, v_m y ^ (-ε) ∂volume
        _ ≤ ∫⁻ _ in A_top, v₀ ^ (-ε) ∂volume := setLIntegral_mono' hA_top_meas hpow_le
        _ = v₀ ^ (-ε) * volume A_top := setLIntegral_const _ _
        _ ≤ v₀ ^ (-ε) * volume Q₀ := mul_le_mul_right (measure_mono (sep_subset Q₀ _)) _
        _ = v₀ ^ (-ε) := by rw [volume_dyadicCube_zero, mul_one]
    have hlvl_bd : ∀ k : ℕ, ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume ≤
        v₀ ^ (-ε) * ENNReal.ofReal (lam_r ^ (-ε)) *
          (ENNReal.ofReal (lam_r ^ (-ε) * (1 - δ))) ^ k := fun k ↦ by
      have hpow_le :
          ∀ y ∈ A_lvl k, v_m y ^ (-ε) ≤ (lam ^ (k + 1) * v₀) ^ (-ε) := fun y hy ↦ by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
        exact ENNReal.rpow_le_rpow hy.2.1 hε_pos.le
      have hpow_eq : (lam ^ (k + 1) * v₀) ^ (-ε) =
          v₀ ^ (-ε) * ENNReal.ofReal (lam_r ^ (-ε)) * ENNReal.ofReal (lam_r ^ (-ε)) ^ k := by
        have hlam_k_ne : lam ^ (k + 1) ≠ ∞ := by
          rw [hlam_eq]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        rw [ENNReal.mul_rpow_of_ne_top hlam_k_ne hv₀_lt.ne, hlam_eq,
          ← ENNReal.ofReal_pow hlam_r_pos.le,
          ENNReal.ofReal_rpow_of_pos (pow_pos hlam_r_pos _),
          ← Real.rpow_natCast, ← Real.rpow_mul hlam_r_pos.le,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_comm (k : ℝ) (-ε),
          Real.rpow_add hlam_r_pos, ENNReal.ofReal_mul (Real.rpow_nonneg hlam_r_pos.le _),
          Real.rpow_mul hlam_r_pos.le, Real.rpow_natCast,
          ENNReal.ofReal_pow (Real.rpow_nonneg hlam_r_pos.le _)]
        ring
      have h1_sub_nn : 0 ≤ 1 - δ := by
        have h4 : (4⁻¹ : ℝ) ≤ 1 := by norm_num
        linarith
      calc ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume
        _ ≤ ∫⁻ _ in A_lvl k, (lam ^ (k + 1) * v₀) ^ (-ε) ∂volume :=
            setLIntegral_mono' (hA_lvl_meas k) hpow_le
        _ = (lam ^ (k + 1) * v₀) ^ (-ε) * volume (A_lvl k) := setLIntegral_const _ _
        _ ≤ (v₀ ^ (-ε) * ENNReal.ofReal (lam_r ^ (-ε)) * ENNReal.ofReal (lam_r ^ (-ε)) ^ k) *
              ENNReal.ofReal ((1 - δ) ^ k) :=
            mul_le_mul' hpow_eq.le (h_lvl_bd k)
        _ = v₀ ^ (-ε) * ENNReal.ofReal (lam_r ^ (-ε)) *
              (ENNReal.ofReal (lam_r ^ (-ε) * (1 - δ))) ^ k := by
            rw [ENNReal.ofReal_pow h1_sub_nn,
              ENNReal.ofReal_mul (Real.rpow_nonneg hlam_r_pos.le _), mul_pow]
            ring
    have hsum_bd : ∑' k : ℕ, ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume ≤
        v₀ ^ (-ε) * ENNReal.ofReal (8 * δ⁻¹) := by
      have hgeom : ∑' k : ℕ, (ENNReal.ofReal (lam_r ^ (-ε) * (1 - δ))) ^ k ≤
          ENNReal.ofReal (4 * δ⁻¹) := by
        rw [ENNReal.tsum_geometric]
        have h1_sub : 1 - ENNReal.ofReal (lam_r ^ (-ε) * (1 - δ)) =
            ENNReal.ofReal (1 - lam_r ^ (-ε) * (1 - δ)) := by
          rw [ENNReal.ofReal_sub _ (mul_nonneg (Real.rpow_nonneg hlam_r_pos.le _) (by linarith)),
            ENNReal.ofReal_one]
        rw [h1_sub, ← ENNReal.ofReal_inv_of_pos (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_le_iff_one_le_mul₀ (by linarith), mul_comm]
        calc (1 : ℝ) = (δ / 4) * (4 * δ⁻¹) := by field_simp [hδ_pos.ne']
          _ ≤ (1 - lam_r ^ (-ε) * (1 - δ)) * (4 * δ⁻¹) := by gcongr; linarith
      calc ∑' k : ℕ, ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume
        _ ≤ ∑' k : ℕ, v₀ ^ (-ε) * ENNReal.ofReal (lam_r ^ (-ε)) *
              (ENNReal.ofReal (lam_r ^ (-ε) * (1 - δ))) ^ k := tsum_le_tsum hlvl_bd
        _ = v₀ ^ (-ε) * ENNReal.ofReal (lam_r ^ (-ε)) *
              ∑' k : ℕ, (ENNReal.ofReal (lam_r ^ (-ε) * (1 - δ))) ^ k := ENNReal.tsum_mul_left
        _ ≤ v₀ ^ (-ε) * ENNReal.ofReal 2 * ENNReal.ofReal (4 * δ⁻¹) := by gcongr
        _ = v₀ ^ (-ε) * ENNReal.ofReal (8 * δ⁻¹) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    calc ∫⁻ y in Q₀, v_m y ^ (-ε) ∂volume
      _ ≤ ∫⁻ y in A_top, v_m y ^ (-ε) ∂volume +
            ∑' k : ℕ, ∫⁻ y in A_lvl k, v_m y ^ (-ε) ∂volume := h1
      _ ≤ v₀ ^ (-ε) + v₀ ^ (-ε) * ENNReal.ofReal (8 * δ⁻¹) := add_le_add htop_bd hsum_bd
      _ = v₀ ^ (-ε) * (1 + ENNReal.ofReal (8 * δ⁻¹)) := by rw [mul_add, mul_one]
      _ = v₀ ^ (-ε) * ENNReal.ofReal (1 + 8 * δ⁻¹) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ v₀ ^ (-ε) * ENNReal.ofReal (9 * δ⁻¹) := by gcongr; linarith
  have hv_int : (⨍⁻ y in Q₀, v y ^ (-(1 / (p₀ - 1))) ∂volume) ≤
      v₀ ^ (-ε) * ENNReal.ofReal (9 * δ⁻¹) := by
    rw [setLAverage_eq, volume_dyadicCube_zero, div_one, hp₀_sub, one_div_one_div]
    refine (lintegral_congr_ae ((ae_restrict_of_ae hv_ae).mono fun y hy ↦ by
      rw [hy])).le.trans hv_m_int
  have hreal_bound : (9 * δ⁻¹) ^ (p₀ - 1) ≤ Real.exp (Real.exp (c * A)) := by
    have h16 : (9 : ℝ) ≤ Real.exp 4 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := by gcongr
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    have h9δ : 9 * δ⁻¹ ≤ Real.exp ((2 : ℝ) ^ (n + 4) * A) := by
      have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 3) * A := by
        have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 3) := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      calc 9 * δ⁻¹ ≤ Real.exp 4 * Real.exp ((2 : ℝ) ^ (n + 3) * A) :=
            mul_le_mul h16 hδ_inv_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (4 + (2 : ℝ) ^ (n + 3) * A) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((2 : ℝ) ^ (n + 4) * A) := by
            refine Real.exp_le_exp.mpr ?_
            have hpow :
                (2 : ℝ) ^ (n + 4) * A = (2 : ℝ) ^ (n + 3) * A + (2 : ℝ) ^ (n + 3) * A := by
              rw [pow_succ]; ring
            linarith
    have hlog9 : Real.log (9 * δ⁻¹) ≤ (2 : ℝ) ^ (n + 4) * A :=
      (Real.log_le_iff_le_exp (by positivity)).mpr h9δ
    have hp₀_sub_exp : p₀ - 1 ≤ Real.exp ((4 * (n : ℝ) + 2 ^ (n + 4)) * A) := by
      linarith [hp₀_le_exp]
    have h2n4_exp : (2 : ℝ) ^ (n + 4) * A ≤ Real.exp ((2 : ℝ) ^ (n + 4) * A) := by
      linarith [Real.add_one_le_exp ((2 : ℝ) ^ (n + 4) * A)]
    have hexp_prod : Real.log (9 * δ⁻¹) * (p₀ - 1) ≤ Real.exp (c * A) := by
      calc Real.log (9 * δ⁻¹) * (p₀ - 1)
        _ ≤ ((2 : ℝ) ^ (n + 4) * A) * Real.exp ((4 * (n : ℝ) + 2 ^ (n + 4)) * A) :=
            mul_le_mul hlog9 hp₀_sub_exp hp₀1_pos.le (by positivity)
        _ ≤ Real.exp ((2 : ℝ) ^ (n + 4) * A) * Real.exp ((4 * (n : ℝ) + 2 ^ (n + 4)) * A) :=
            mul_le_mul_of_nonneg_right h2n4_exp (Real.exp_pos _).le
        _ = Real.exp ((4 * (n : ℝ) + 2 ^ (n + 5)) * A) := by
            rw [← Real.exp_add, show (2 : ℝ) ^ (n + 5) = 2 * 2 ^ (n + 4) by rw [pow_succ]; ring]
            ring_nf
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr hexp_prod
  calc (⨍⁻ y in Q₀, v y ∂volume) *
        (⨍⁻ y in Q₀, v y ^ (-(1 / (p₀ - 1))) ∂volume) ^ (p₀ - 1)
    _ ≤ v₀ * (v₀ ^ (-ε) * ENNReal.ofReal (9 * δ⁻¹)) ^ (p₀ - 1) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hv_int hp₀1_pos.le) v₀
    _ = (v₀ * v₀ ^ (-1 : ℝ)) * (ENNReal.ofReal (9 * δ⁻¹)) ^ (p₀ - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀1_pos.le, ← ENNReal.rpow_mul, hp₀_sub,
          show -ε * (1 / ε) = -1 by field_simp [hε_pos.ne'], mul_assoc]
    _ = ENNReal.ofReal ((9 * δ⁻¹) ^ (p₀ - 1)) := by
        rw [ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hv₀_pos.ne' hv₀_lt.ne, one_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀1_pos.le]
    _ ≤ ENNReal.ofReal (Real.exp (Real.exp (c * A))) := ENNReal.ofReal_le_ofReal hreal_bound

/-- **Hagelstein–Parissis quantitative embedding $A_\infty \subseteq A_p$**: there is a
dimensional constant `c > 1` (depending only on `Fintype.card ι`) such that every Fujii–Wilson
$A_\infty$ weight `w` on `(ι → ℝ)` belongs to Muckenhoupt $A_p$ for
`p = Real.exp (c * (fujiiWilsonConst volume w).toReal)` with
`muckenhouptConst volume p w ≤ ENNReal.ofReal (Real.exp (Real.exp (c * [w]_{A_∞})))`. -/
theorem exists_hagelsteinParissis_embedding :
    ∃ c : ℝ, 1 < c ∧ ∀ {w : (ι → ℝ) → ℝ≥0∞}, IsFujiiWilsonWeight volume w →
      let p : ℝ := Real.exp (c * (fujiiWilsonConst volume w).toReal)
      1 < p ∧ IsMuckenhouptWeight volume p w ∧
        muckenhouptConst volume p w ≤
          ENNReal.ofReal (Real.exp (Real.exp (c * (fujiiWilsonConst volume w).toReal))) := by
  let c : ℝ := 4 * (Fintype.card ι : ℝ) + (2 : ℝ) ^ (Fintype.card ι + 5)
  have hc1 : 1 < c := by
    have h2 : (32 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι + 5) := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ (Fintype.card ι + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (0 : ℝ) ≤ 4 * (Fintype.card ι : ℝ) := by positivity
    dsimp [c]; linarith
  refine ⟨c, hc1, fun {w} hw ↦ ?_⟩
  let A : ℝ := (fujiiWilsonConst volume w).toReal
  let p : ℝ := Real.exp (c * A)
  have h1_le_A : 1 ≤ fujiiWilsonConst volume w :=
    one_le_fujiiWilsonConst one_pos measure_ball_lt_top
      (hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 one_pos))
  have hA1 : 1 ≤ A := by
    have h := ENNReal.toReal_mono hw.2.2.ne h1_le_A
    simpa [A] using h
  have hp1 : 1 < p := Real.one_lt_exp_iff.mpr (by nlinarith)
  have hp_bd : muckenhouptConst volume p w ≤ ENNReal.ofReal (Real.exp (Real.exp (c * A))) := by
    rcases isEmpty_or_nonempty ι with hE | hNE
    · refine muckenhouptConst_le_iff.mpr fun z r hr ↦ ?_
      have hsub : Subsingleton (ι → ℝ) := inferInstance
      have hball_univ : ball z r = univ := eq_univ_of_forall fun y ↦ by
        rw [Subsingleton.elim y z]; exact mem_ball_self hr
      have hvol_pos : volume (ball z r) ≠ 0 := (Metric.measure_ball_pos volume z hr).ne'
      have hvol_ne : volume (ball z r) ≠ ∞ := measure_ball_lt_top.ne
      have hz_ae : 0 < w z ∧ w z < ∞ := by
        by_contra hnot
        have hnull : volume ({z} : Set (ι → ℝ)) = 0 :=
          measure_mono_null (fun _ hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hnot)
            (ae_iff.mp hw.2.1)
        have huniv : ({z} : Set (ι → ℝ)) = univ :=
          eq_univ_of_forall fun y ↦ Subsingleton.elim y z
        rw [huniv, ← hball_univ] at hnull
        exact hvol_pos hnull
      have hw_avg : ⨍⁻ y in ball z r, w y ∂volume = w z := by
        rw [laverage_congr (g := fun _ ↦ w z)
            (.of_forall fun y ↦ by rw [Subsingleton.elim y z]),
          setLAverage_const hvol_pos hvol_ne]
      have hσ_avg :
          ⨍⁻ y in ball z r, w y ^ (-(1 / (p - 1))) ∂volume = w z ^ (-(1 / (p - 1))) := by
        rw [laverage_congr (g := fun _ ↦ w z ^ (-(1 / (p - 1))))
            (.of_forall fun y ↦ by dsimp; rw [Subsingleton.elim y z]),
          setLAverage_const hvol_pos hvol_ne]
      rw [hw_avg, hσ_avg, ← ENNReal.rpow_mul,
        show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [(sub_pos.mpr hp1).ne'],
        ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hz_ae.1.ne' hz_ae.2.ne]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (Real.exp_pos _).le)
    · refine muckenhouptConst_le_iff.mpr fun z r hr ↦ ?_
      let v := w ∘ fwCubeEquiv z hr
      have hv : IsFujiiWilsonWeight volume v := isFujiiWilsonWeight_comp_fwCubeEquiv z hr hw
      have hvA : (fujiiWilsonConst volume v).toReal = A := by
        dsimp [A, v]; rw [fujiiWilsonConst_comp_fwCubeEquiv z hr w]
      obtain ⟨hp₀_le_p, hdyad⟩ := hagelsteinParissis_dyadicCube_zero hv
      rw [hvA] at hp₀_le_p hdyad
      let p₀ : ℝ := 1 + 6 * (Fintype.card ι : ℝ) *
        ((4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * A)) ^ 2
      have hp₀1 : 1 < p₀ := by
        have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
        have hpos : 0 < 6 * (Fintype.card ι : ℝ) *
            ((4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * A)) ^ 2 := by positivity
        dsimp [p₀]; linarith
      have hp₀_sub_pos : 0 < p₀ - 1 := sub_pos.mpr hp₀1
      have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
      have hr_ge : 1 ≤ (p - 1) / (p₀ - 1) :=
        (one_le_div hp₀_sub_pos).mpr (sub_le_sub_right hp₀_le_p 1)
      let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
      have hjensen :
          (⨍⁻ y in Q₀, v y ^ (-(1 / (p - 1))) ∂volume) ^ ((p - 1) / (p₀ - 1)) ≤
            ⨍⁻ y in Q₀, v y ^ (-(1 / (p₀ - 1))) ∂volume :=
        (TauCeti.rpow_laverage_le_laverage_rpow hr_ge).trans_eq <|
          laverage_congr (.of_forall fun y ↦ by
            dsimp; rw [← ENNReal.rpow_mul]; congr 1
            field_simp [hp₀_sub_pos.ne', hp_sub_pos.ne'])
      have hpow_le : (⨍⁻ y in Q₀, v y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
          (⨍⁻ y in Q₀, v y ^ (-(1 / (p₀ - 1))) ∂volume) ^ (p₀ - 1) := by
        calc (⨍⁻ y in Q₀, v y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)
          _ = ((⨍⁻ y in Q₀, v y ^ (-(1 / (p - 1))) ∂volume) ^
                ((p - 1) / (p₀ - 1))) ^ (p₀ - 1) := by
              rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₀_sub_pos.ne']
          _ ≤ (⨍⁻ y in Q₀, v y ^ (-(1 / (p₀ - 1))) ∂volume) ^ (p₀ - 1) :=
              ENNReal.rpow_le_rpow hjensen hp₀_sub_pos.le
      have havg_w : ⨍⁻ y in ball z r, w y ∂volume = ⨍⁻ y in Q₀, v y ∂volume := by
        rw [setLAverage_ball_eq_dyadicCube_zero z hr w, setLAverage_eq, volume_dyadicCube_zero,
          div_one]
        rfl
      have havg_σ : ⨍⁻ y in ball z r, w y ^ (-(1 / (p - 1))) ∂volume =
          ⨍⁻ y in Q₀, v y ^ (-(1 / (p - 1))) ∂volume := by
        rw [setLAverage_ball_eq_dyadicCube_zero z hr (fun y ↦ w y ^ (-(1 / (p - 1)))),
          setLAverage_eq, volume_dyadicCube_zero, div_one]
        rfl
      rw [havg_w, havg_σ]
      exact (mul_le_mul_right hpow_le _).trans hdyad
  exact ⟨hp1, ⟨hw.1, hw.2.1, hp_bd.trans_lt ENNReal.ofReal_lt_top⟩, hp_bd⟩

/-- Double-exponential domination of the Hruščev $A_\infty$ constant by the Fujii–Wilson
$A_\infty$ constant on `(ι → ℝ)`: there exists a dimensional constant `c > 1` such that for
every Fujii–Wilson weight `w`,
`hruscevConst volume w ≤ ENNReal.ofReal (Real.exp (Real.exp (c * [w]_{A_∞})))`. -/
theorem exists_hruscevConst_le_exp_exp_fujiiWilson :
    ∃ c : ℝ, 1 < c ∧ ∀ {w : (ι → ℝ) → ℝ≥0∞}, IsFujiiWilsonWeight volume w →
      hruscevConst volume w ≤
        ENNReal.ofReal (Real.exp (Real.exp (c * (fujiiWilsonConst volume w).toReal))) := by
  obtain ⟨c, hc, h⟩ := exists_hagelsteinParissis_embedding (ι := ι)
  refine ⟨c, hc, fun {w} hw ↦ ?_⟩
  obtain ⟨hp, _, hAp⟩ := h hw
  exact (hruscevConst_le_muckenhouptConst hp hw.1 hw.2.1).trans hAp

end HagelsteinParissis

end MeasureTheory

end
