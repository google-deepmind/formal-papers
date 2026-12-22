module

public import PaperLib.Analysis.Harmonic.DyadicCarleson.Defs
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Dyadic Superlevel Packing, Sharp Doob Inequality, and Carleson Embedding

This module establishes the disjoint dyadic superlevel packing bound, the unconditional maximal
`Lᵖ` Carleson control (`1 ≤ p`), the sharp dimension-free strong-type `(p, p)` dyadic Doob
maximal inequality (`1 < p`) with constant `(p / (p - 1)) ^ p`, and the sharp `Lᵖ` dyadic Carleson
embedding theorem via Calderón–Zygmund superlevel decompositions and layer-cake integration.

## Main declarations

* `MeasureTheory.tsum_ite_lt_setLAverage_le_dyadicCarlesonConst_mul_volume`: disjoint dyadic
  superlevel packing inequality bounding `∑_{⨍_Q ‖f‖ₑ > t} λ_Q` by
  `dyadicCarlesonConst lam * volume {x | t < TauCeti.dyadicMaximalFunction f x}`.
* `MeasureTheory.tsum_mul_setLAverage_rpow_le_dyadicCarlesonConst_mul_lintegral`: unconditional
  maximal `Lᵖ` Carleson control (`1 ≤ p`, without measurability or integrability hypotheses).
* `MeasureTheory.lintegral_rpow_dyadicMaximalFunction_le`: sharp dimension-free strong-type
  `(p, p)` dyadic Doob maximal inequality (`1 < p`) with constant `(p / (p - 1)) ^ p`.
* `MeasureTheory.tsum_mul_setLAverage_rpow_le_lintegral`: sharp `Lᵖ` dyadic Carleson embedding
  theorem (`1 < p`).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Superlevel Set Bound, Sharp Dyadic Doob Inequality, and Carleson Embedding -/

section CarlesonEmbedding

variable {ι : Type*} [Fintype ι] {F : Type*} [ENorm F]

private def ballHeightTrunc (w : (ι → ℝ) → ℝ≥0∞) (N : ℕ) : (ι → ℝ) → ℝ≥0∞ :=
  (closedBall 0 (N : ℝ)).indicator fun y ↦ min (w y) N

private lemma measurable_ballHeightTrunc {w : (ι → ℝ) → ℝ≥0∞} (hw : Measurable w) (N : ℕ) :
    Measurable (ballHeightTrunc w N) :=
  (hw.min measurable_const).indicator isClosed_closedBall.measurableSet

private lemma lintegral_ballHeightTrunc_ne_top (w : (ι → ℝ) → ℝ≥0∞) (N : ℕ) :
    ∫⁻ x, ballHeightTrunc w N x ∂volume ≠ ∞ := by
  refine ne_top_of_le_ne_top
    (b := ∫⁻ x, (closedBall (0 : ι → ℝ) N).indicator (fun _ ↦ (N : ℝ≥0∞)) x ∂volume) ?_
    (lintegral_mono fun x ↦ indicator_le_indicator (min_le_right _ _))
  rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) measure_closedBall_lt_top.ne

private lemma monotone_ballHeightTrunc (w : (ι → ℝ) → ℝ≥0∞) : Monotone (ballHeightTrunc w) :=
  fun N₁ N₂ hle x ↦ by
    by_cases hx : x ∈ closedBall (0 : ι → ℝ) N₁
    · simp only [ballHeightTrunc, indicator_of_mem hx,
        indicator_of_mem (closedBall_subset_closedBall (Nat.cast_le.mpr hle) hx)]
      exact min_le_min_left _ (Nat.cast_le.mpr hle)
    · simp [ballHeightTrunc, indicator_of_notMem hx]

private lemma ballHeightTrunc_le (w : (ι → ℝ) → ℝ≥0∞) (N : ℕ) (x : ι → ℝ) :
    ballHeightTrunc w N x ≤ w x := indicator_le (fun _ _ ↦ min_le_left _ _) x

private lemma iSup_ballHeightTrunc (w : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) :
    ⨆ N : ℕ, ballHeightTrunc w N x = w x := by
  refine le_antisymm (iSup_le fun N ↦ ballHeightTrunc_le w N x) (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨N₁, hN₁⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ‖x‖
  have hxB : x ∈ closedBall (0 : ι → ℝ) (max N₁ N₂ : ℕ) := by
    simp only [mem_closedBall, dist_zero_right]
    exact hN₂.trans (Nat.cast_le.mpr (le_max_right N₁ N₂))
  exact lt_iSup_iff.mpr ⟨max N₁ N₂, by
    simp only [ballHeightTrunc, indicator_of_mem hxB]
    exact lt_min hc (hN₁.trans_le (Nat.cast_le.mpr (le_max_left N₁ N₂)))⟩

/-- **Disjoint dyadic superlevel packing bound**: in positive dimension, for any `f : (ι → ℝ) → F`
with `∫⁻ y, ‖f y‖ₑ ∂volume ≠ ∞` and `t ≠ 0`, the `lam`-weight of dyadic cubes on which the average
of `‖f‖ₑ` exceeds `t` is at most `dyadicCarlesonConst lam * volume {x | t < M_d f x}`. -/
theorem tsum_ite_lt_setLAverage_le_dyadicCarlesonConst_mul_volume [Nonempty ι]
    (lam : ℤ × (ι → ℤ) → ℝ≥0∞) (f : (ι → ℝ) → F)
    (hf : ∫⁻ y, ‖f y‖ₑ ∂volume ≠ ∞) {t : ℝ≥0∞} (ht : t ≠ 0) :
    (∑' q : ℤ × (ι → ℤ),
      if t < ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume then lam q else 0) ≤
      dyadicCarlesonConst lam * volume {x : ι → ℝ | t < TauCeti.dyadicMaximalFunction f x} := by
  set 𝒬 := TauCeti.calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) t
  have hpt (p : ℤ × (ι → ℤ)) :
      (if t < ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, ‖f y‖ₑ ∂volume then lam p else 0) ≤
        ∑' q : 𝒬,
          if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.val.1 q.val.2 then lam p else 0 := by
    split_ifs with hlt
    · obtain ⟨q, hq, -, hsub⟩ := TauCeti.exists_mem_calderonZygmundCubes_of_lt_setLAverage
        le_rfl (by simpa only [ENNReal.rpow_one] using hf) ht hlt
      exact le_trans (ite_eq_left hsub).symm.le (le_tsum (fun r : 𝒬 ↦
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube r.val.1 r.val.2 then lam p else 0) ⟨q,
            hq⟩)
    · exact zero_le
  calc (∑' p : ℤ × (ι → ℤ),
          if t < ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, ‖f y‖ₑ ∂volume then lam p else 0)
      ≤ ∑' p : ℤ × (ι → ℤ), ∑' q : 𝒬,
          if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.val.1 q.val.2 then lam p else 0 :=
        tsum_le_tsum hpt
    _ = ∑' q : 𝒬, ∑' p : ℤ × (ι → ℤ),
          if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.val.1 q.val.2 then lam p else 0 :=
        tsum_comm
    _ ≤ ∑' q : 𝒬, dyadicCarlesonConst lam * volume (TauCeti.dyadicCube q.val.1 q.val.2) :=
        tsum_le_tsum fun q ↦ tsum_ite_subset_dyadicCube_le lam q.val.1 q.val.2
    _ = dyadicCarlesonConst lam * ∑' q : 𝒬, volume (TauCeti.dyadicCube q.val.1 q.val.2) :=
        ENNReal.tsum_mul_left
    _ = dyadicCarlesonConst lam * volume (⋃ q ∈ 𝒬, TauCeti.dyadicCube q.1 q.2) := by
        rw [measure_biUnion 𝒬.to_countable TauCeti.pairwiseDisjoint_calderonZygmundCubes
          fun q _ ↦ TauCeti.measurableSet_dyadicCube q.1 q.2]
    _ = dyadicCarlesonConst lam * volume {x : ι → ℝ | t < TauCeti.dyadicMaximalFunction f x} := by
        rw [TauCeti.setOf_lt_dyadicMaximalFunction_eq hf ht]

private lemma tsum_mul_setLAverage_rpow_le_of_lintegral_ne_top [Nonempty ι]
    (lam : ℤ × (ι → ℤ) → ℝ≥0∞) (f : (ι → ℝ) → F)
    (hf : ∫⁻ y, ‖f y‖ₑ ∂volume ≠ ∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' q : ℤ × (ι → ℤ), lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume) ^ p) ≤
      dyadicCarlesonConst lam * ∫⁻ x, TauCeti.dyadicMaximalFunction f x ^ p ∂volume := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  set A : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦ ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume
  have hAq (q : ℤ × (ι → ℤ)) : A q ^ p = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      (if ENNReal.ofReal t < A q then 1 else 0) * ENNReal.ofReal (t ^ (p - 1)) := by
    have h1 := TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := p - 1) (by linarith) one_pos (A q)
    rw [sub_add_cancel p 1] at h1; simp only [one_mul, Real.one_rpow, one_div] at h1
    have hinv : ENNReal.ofReal p * ENNReal.ofReal p⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hp0.le, mul_inv_cancel₀ hp0.ne', ENNReal.ofReal_one]
    calc A q ^ p = ENNReal.ofReal p * (ENNReal.ofReal p⁻¹ * A q ^ p) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            {t : ℝ | ENNReal.ofReal t < A q}.indicator
              (fun t ↦ ENNReal.ofReal (t ^ (p - 1))) t := by rw [h1]
      _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (if ENNReal.ofReal t < A q then 1 else 0) * ENNReal.ofReal (t ^ (p - 1)) := by
          congr 2 with t; by_cases ht : ENNReal.ofReal t < A q <;> simp [ht]
  have hmeas_inner (q : ℤ × (ι → ℤ)) : Measurable fun t : ℝ ↦
      (if ENNReal.ofReal t < A q then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (t ^ (p - 1)) := by
    have hind : ({t : ℝ | ENNReal.ofReal t < A q}.indicator fun _ ↦ (1 : ℝ≥0∞)) =
        fun t : ℝ ↦ if ENNReal.ofReal t < A q then (1 : ℝ≥0∞) else 0 :=
      funext fun t ↦ by simp [Set.indicator_apply]
    exact (hind ▸ (measurable_const (a := (1 : ℝ≥0∞))).indicator
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).mul
      ((measurable_id.pow measurable_const).ennreal_ofReal)
  calc (∑' q : ℤ × (ι → ℤ), lam q * A q ^ p)
      = ENNReal.ofReal p * ∑' q : ℤ × (ι → ℤ), ∫⁻ t in Ioi (0 : ℝ),
          lam q * ((if ENNReal.ofReal t < A q then 1 else 0) * ENNReal.ofReal (t ^ (p - 1))) := by
        simp_rw [hAq, ← ENNReal.tsum_mul_left]; refine tsum_congr fun q ↦ ?_
        rw [← mul_assoc, mul_comm (lam q) (ENNReal.ofReal p), mul_assoc,
          lintegral_const_mul (lam q) (hmeas_inner q)]
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (∑' q : ℤ × (ι → ℤ), if ENNReal.ofReal t < A q then lam q else 0) *
            ENNReal.ofReal (t ^ (p - 1)) := by
        have htsum_int := lintegral_tsum (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun (q : ℤ × (ι → ℤ)) (t : ℝ) ↦
            lam q * ((if ENNReal.ofReal t < A q then 1 else 0) * ENNReal.ofReal (t ^ (p - 1))))
          (fun q ↦ (measurable_const.mul (hmeas_inner q)).aemeasurable)
        rw [← htsum_int]; congr 2 with t; rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun _ ↦ by split_ifs <;> ring
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (dyadicCarlesonConst lam *
            volume {x : ι → ℝ | ENNReal.ofReal t < TauCeti.dyadicMaximalFunction f x}) *
            ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ mul_le_mul_left
          (tsum_ite_lt_setLAverage_le_dyadicCarlesonConst_mul_volume lam f hf
            (ENNReal.ofReal_pos.mpr ht).ne') _) _
    _ = dyadicCarlesonConst lam * ∫⁻ x, TauCeti.dyadicMaximalFunction f x ^ p ∂volume := by
        have hanti : Antitone fun t : ℝ ↦
            volume {x : ι → ℝ | ENNReal.ofReal t < TauCeti.dyadicMaximalFunction f x} :=
          fun _ _ hle ↦ measure_mono fun _ hx ↦ (ENNReal.ofReal_le_ofReal hle).trans_lt hx
        have hm : Measurable fun t : ℝ ↦
            volume {x : ι → ℝ | ENNReal.ofReal t < TauCeti.dyadicMaximalFunction f x} *
              ENNReal.ofReal (t ^ (p - 1)) :=
          hanti.measurable.mul ((measurable_id.pow measurable_const).ennreal_ofReal)
        simp_rw [mul_assoc (dyadicCarlesonConst lam)]
        rw [lintegral_const_mul (dyadicCarlesonConst lam) hm, ← mul_assoc,
          mul_comm (ENNReal.ofReal p) (dyadicCarlesonConst lam), mul_assoc,
          TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume
            (TauCeti.measurable_dyadicMaximalFunction f).aemeasurable hp0]

/-- **Dyadic Carleson embedding theorem, Part (1) (unconditional maximal `Lᵖ` control)**: for any
`1 ≤ p`, any weight sequence `lam : ℤ × (ι → ℤ) → ℝ≥0∞`, and any function `f : (ι → ℝ) → F`
(without measurability or integrability assumptions),
`∑' q, lam q * (⨍⁻_{Q_q} ‖f‖ₑ) ^ p ≤ dyadicCarlesonConst lam * ∫⁻ x, (M_d f x) ^ p`. -/
theorem tsum_mul_setLAverage_rpow_le_dyadicCarlesonConst_mul_lintegral
    (lam : ℤ × (ι → ℤ) → ℝ≥0∞) (f : (ι → ℝ) → F) {p : ℝ} (hp : 1 ≤ p) :
    (∑' q : ℤ × (ι → ℤ), lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume) ^ p) ≤
      dyadicCarlesonConst lam * ∫⁻ x, TauCeti.dyadicMaximalFunction f x ^ p ∂volume := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hQ (k : ℤ) (m : ι → ℤ) : TauCeti.dyadicCube k m = univ :=
      eq_univ_of_forall fun _ ↦ TauCeti.mem_dyadicCube.mpr (Subsingleton.elim _ _)
    have hvol : volume (univ : Set (ι → ℝ)) = 1 := by
      rw [← hQ 0 0, TauCeti.volume_dyadicCube, Fintype.card_eq_zero, pow_zero, ENNReal.ofReal_one]
    let J := ∫⁻ y, ‖f y‖ₑ ∂volume
    have hA (q : ℤ × (ι → ℤ)) : ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume = J := by
      simp [J, laverage_eq, hvol]
    have hM (x : ι → ℝ) : TauCeti.dyadicMaximalFunction f x = J := by
      simp [J, TauCeti.dyadicMaximalFunction_def, laverage_eq, hvol]
    simp_rw [hA, hM, lintegral_const, hvol, mul_one, ENNReal.tsum_mul_right]
    exact mul_le_mul_left (by simpa only [hQ, Subset.rfl, ↓reduceIte, hvol, mul_one] using
      tsum_ite_subset_dyadicCube_le lam 0 0) (J ^ p)
  have hex (q : ℤ × (ι → ℤ)) : ∃ v : (ι → ℝ) → ℝ≥0∞, Measurable v ∧ (∀ x, v x ≤ ‖f x‖ₑ) ∧
      ∫⁻ y in TauCeti.dyadicCube q.1 q.2, v y ∂volume =
        ∫⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume := by
    obtain ⟨w, hwm, hwf, hwint⟩ := exists_measurable_le_lintegral_eq
      (volume.restrict (TauCeti.dyadicCube q.1 q.2)) (fun y ↦ ‖f y‖ₑ)
    exact ⟨(TauCeti.dyadicCube q.1 q.2).indicator w,
      hwm.indicator (TauCeti.measurableSet_dyadicCube q.1 q.2),
      fun x ↦ indicator_le (fun y _ ↦ hwf y) x,
      (setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube q.1 q.2)
        (fun y hy ↦ indicator_of_mem hy w)).trans hwint.symm⟩
  choose v hvm hvf hvint using hex
  set u : (ι → ℝ) → ℝ≥0∞ := fun x ↦ ⨆ q, v q x
  have hum : Measurable u := .iSup hvm
  have huA (q : ℤ × (ι → ℤ)) : ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, u y ∂volume =
      ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume := by
    simp only [u, setLAverage_eq]; congr 1
    exact le_antisymm (lintegral_mono fun x ↦ iSup_le fun r ↦ hvf r x)
      ((hvint q).symm.le.trans (lintegral_mono fun x ↦ le_iSup (fun r ↦ v r x) q))
  have huM (x : ι → ℝ) : TauCeti.dyadicMaximalFunction u x = TauCeti.dyadicMaximalFunction f x := by
    simp only [TauCeti.dyadicMaximalFunction_def, eNorm_eq_self]
    exact iSup_congr fun k ↦ huA (k, TauCeti.dyadicIndex k x)
  simp_rw [← huA, ← huM]
  have hterm_mono (q : ℤ × (ι → ℤ)) : Monotone fun N : ℕ ↦
      lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ballHeightTrunc u N y ∂volume) ^ p :=
    fun _ _ hle ↦ mul_le_mul_right
      (ENNReal.rpow_le_rpow (setLAverage_mono_ae _ (.of_forall (monotone_ballHeightTrunc u hle)))
        hp0.le) _
  have hterm_sup (q : ℤ × (ι → ℤ)) : lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, u y ∂volume) ^ p =
      ⨆ N : ℕ, lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ballHeightTrunc u N y ∂volume) ^ p := by
    have hA_sup : ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, u y ∂volume =
        ⨆ N : ℕ, ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ballHeightTrunc u N y ∂volume := by
      simp only [setLAverage_eq, ENNReal.div_eq_inv_mul, ← ENNReal.mul_iSup]; congr 1
      rw [← lintegral_iSup (measurable_ballHeightTrunc hum) (monotone_ballHeightTrunc u)]
      exact lintegral_congr fun y ↦ (iSup_ballHeightTrunc u y).symm
    rw [hA_sup, ← ENNReal.mul_iSup]; congr 1
    exact Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hp0.le) (by simp [hp0])
  simp_rw [hterm_sup]
  have htsum_iSup : (∑' q : ℤ × (ι → ℤ), ⨆ N : ℕ, lam q *
        (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ballHeightTrunc u N y ∂volume) ^ p) =
      ⨆ N : ℕ, ∑' q : ℤ × (ι → ℤ),
        lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ballHeightTrunc u N y ∂volume) ^ p := by
    let : MeasurableSpace (ℤ × (ι → ℤ)) := ⊤
    have : MeasurableSingletonClass (ℤ × (ι → ℤ)) := ⟨fun _ ↦ trivial⟩
    simp_rw [← lintegral_count]
    exact lintegral_iSup (fun _ ↦ measurable_of_countable _) (fun _ _ hle q ↦ hterm_mono q hle)
  refine htsum_iSup.le.trans (iSup_le fun N ↦ ?_)
  have hg_int : ∫⁻ x, ‖ballHeightTrunc u N x‖ₑ ∂volume ≠ ∞ := by
      simpa only [eNorm_eq_self] using lintegral_ballHeightTrunc_ne_top u N
  have hstep := tsum_mul_setLAverage_rpow_le_of_lintegral_ne_top lam (ballHeightTrunc u N)
    hg_int hp
  simp only [eNorm_eq_self] at hstep
  refine hstep.trans (mul_le_mul_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le) _)
  simp only [TauCeti.dyadicMaximalFunction_def, eNorm_eq_self]
  exact iSup_mono fun k ↦ setLAverage_mono_ae _ (.of_forall (ballHeightTrunc_le u N))

private lemma lintegral_rpow_dyadicMaximalFunction_le_of_lintegral_ne_top
    {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) (hg1 : ∫⁻ x, g x ∂volume ≠ ∞)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.dyadicMaximalFunction g x ^ p ∂volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, g x ^ p ∂volume := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  have hp1 : (0 : ℝ) < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne (∫⁻ x, g x ^ p ∂volume) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (div_pos hp0 hp1) p)).ne']; exact le_top
  have hMg_fin : ∫⁻ x, TauCeti.dyadicMaximalFunction g x ^ p ∂volume ≠ ∞ := by
    have hpt (x : ι → ℝ) : TauCeti.dyadicMaximalFunction g x ^ p ≤
        (2 ^ Fintype.card ι) ^ p * TauCeti.maximalFunction volume g x ^ p := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      exact ENNReal.rpow_le_rpow
        (TauCeti.dyadicMaximalFunction_le_two_pow_mul_maximalFunction g x) hp0.le
    have hM := TauCeti.lintegral_rpow_maximalFunction_le (volume : Measure (ι → ℝ)) (f := g)
      (by simpa only [eNorm_eq_self] using hg.aemeasurable) hp
    simp only [eNorm_eq_self] at hM
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono hpt).trans_eq
      (lintegral_const_mul _ ((TauCeti.measurable_maximalFunction volume g).pow_const p)) |>.trans
      (mul_le_mul_right hM _))
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness))
      (ENNReal.mul_ne_top (by finiteness) htop)
  set M := TauCeti.dyadicMaximalFunction g
  have hM_meas : Measurable M := TauCeti.measurable_dyadicMaximalFunction g
  set S : Set (ℝ × (ι → ℝ)) := {q | ENNReal.ofReal q.1 < M q.2}
  set G : ℝ × (ι → ℝ) → ℝ≥0∞ := S.indicator fun q ↦ ENNReal.ofReal (q.1 ^ (p - 2)) * g q.2
  have hG_meas : Measurable G :=
    (((measurable_fst.pow measurable_const).ennreal_ofReal).mul (hg.comp measurable_snd)).indicator
      (measurableSet_lt measurable_fst.ennreal_ofReal (hM_meas.comp measurable_snd))
  have hslice (t : ℝ) : ∫⁻ x, G (t, x) ∂volume =
      ENNReal.ofReal (t ^ (p - 2)) * ∫⁻ x in {x | ENNReal.ofReal t < M x}, g x ∂volume := by
    have hSt : MeasurableSet {x | ENNReal.ofReal t < M x} :=
      measurableSet_lt measurable_const hM_meas
    rw [← lintegral_indicator hSt, ← lintegral_const_mul _ (hg.indicator hSt)]
    exact lintegral_congr fun _ ↦ by
      simp only [G, S, indicator_apply, mem_ofPred_eq]; split_ifs <;> ring
  have hinner (x : ι → ℝ) : ∫⁻ t in Ioi (0 : ℝ), G (t, x) =
      ENNReal.ofReal (1 / (p - 1)) * (M x ^ (p - 1) * g x) := by
    have hrpow : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2)) :=
      (measurable_id.pow measurable_const).ennreal_ofReal
    have hcut : MeasurableSet {t : ℝ | ENNReal.ofReal (1 * t) < M x} :=
      measurableSet_lt ((measurable_id.const_mul 1).ennreal_ofReal) measurable_const
    have hval (t : ℝ) : G (t, x) = {t : ℝ | ENNReal.ofReal (1 * t) < M x}.indicator
        (fun t ↦ ENNReal.ofReal (t ^ (p - 2))) t * g x := by
      simp only [G, S, one_mul, indicator_apply, mem_ofPred_eq]; split_ifs <;> ring
    rw [lintegral_congr hval, lintegral_mul_const (g x) (hrpow.indicator hcut),
      TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by linarith) one_pos (M x),
      show p - 2 + 1 = p - 1 by ring]
    simp only [Real.one_rpow, one_div, mul_assoc]
  have hsub_meas (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal t * volume {x | ENNReal.ofReal t < M x} ≤
        ∫⁻ x in {x | ENNReal.ofReal t < M x}, g x ∂volume := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have hQ (k : ℤ) (m : ι → ℤ) : TauCeti.dyadicCube k m = univ :=
        eq_univ_of_forall fun _ ↦ TauCeti.mem_dyadicCube.mpr (Subsingleton.elim _ _)
      have hvol : volume (univ : Set (ι → ℝ)) = 1 := by
        rw [← hQ 0 0, TauCeti.volume_dyadicCube, Fintype.card_eq_zero, pow_zero, ENNReal.ofReal_one]
      have hMc (x : ι → ℝ) : M x = ∫⁻ y, g y ∂volume := by
        simp [M, TauCeti.dyadicMaximalFunction_def, laverage_eq, hvol]
      simp only [hMc]; by_cases hlt : ENNReal.ofReal t < ∫⁻ y, g y ∂volume <;>
        simp [hlt, hvol, le_of_lt]
    · have hg1' : ∫⁻ y, ‖g y‖ₑ ∂volume ≠ ∞ := by simpa only [eNorm_eq_self] using hg1
      rw [show M = TauCeti.dyadicMaximalFunction g from rfl,
        TauCeti.setOf_lt_dyadicMaximalFunction_eq hg1' (ENNReal.ofReal_pos.mpr ht).ne']
      simpa only [eNorm_eq_self] using
        (TauCeti.mul_volume_biUnion_calderonZygmundCubes_le (g := g) (t := ENNReal.ofReal t))
  have hdoob : ∫⁻ x, M x ^ p ∂volume ≤
      ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x * M x ^ (p - 1) ∂volume := by
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hM_meas.aemeasurable hp0]
    calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            volume {x | ENNReal.ofReal t < M x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, G (t, x) ∂volume := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
          have ht' : (0 : ℝ) < t := ht
          have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
            rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht', Real.rpow_one]
          calc volume {x | ENNReal.ofReal t < M x} * ENNReal.ofReal (t ^ (p - 1))
              = (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < M x}) *
                  ENNReal.ofReal (t ^ (p - 2)) := by rw [hpow, ENNReal.ofReal_mul ht'.le]; ring
            _ ≤ ∫⁻ x, G (t, x) ∂volume :=
                (mul_le_mul_left (hsub_meas t ht') _).trans_eq (by rw [hslice t, mul_comm])
      _ = ENNReal.ofReal p * ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), G (t, x)) ∂volume := by
          rw [lintegral_lintegral_swap (f := fun t x ↦ G (t, x)) hG_meas.aemeasurable]
      _ = ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x * M x ^ (p - 1) ∂volume := by
          have hgm : Measurable fun x ↦ g x * M x ^ (p - 1) :=
            hg.mul (hM_meas.pow_const (p - 1))
          simp_rw [hinner, mul_comm (M _ ^ (p - 1)) (g _)]
          rw [lintegral_const_mul (ENNReal.ofReal (1 / (p - 1))) hgm,
            ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, mul_one_div]
  let hq_conj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hp, by field_simp; ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hq_conj hg.aemeasurable
    (hM_meas.pow_const (p - 1)).aemeasurable
  simp_rw [← ENNReal.rpow_mul, show (p - 1) * (p / (p - 1)) = p by field_simp] at hholder
  set I_M := ∫⁻ x, M x ^ p ∂volume
  have hle : I_M ≤ (ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, g x ^ p ∂volume) ^ (1 / p)) *
      I_M ^ (1 / (p / (p - 1))) :=
    hdoob.trans ((mul_le_mul_right hholder _).trans_eq (mul_assoc _ _ _).symm)
  have hle_root : I_M ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, g x ^ p ∂volume) ^ (1 / p) := by
    have hcancel := ENNReal.rpow_one_sub_le_of_le_mul_rpow
      (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hq_conj.symm.lt) hMg_fin hle
    rwa [one_div (p / (p - 1)), hq_conj.symm.one_sub_inv, ← one_div] at hcancel
  have hpow_p := ENNReal.rpow_le_rpow hle_root hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (div_pos hp0 hp1)] at hpow_p

/-- **Sharp strong-type `(p, p)` dyadic Doob maximal inequality (`1 < p`)**: for `f : (ι → ℝ) → F`
with `AEMeasurable (fun x ↦ ‖f x‖ₑ) volume`,
`∫⁻ x, (TauCeti.dyadicMaximalFunction f x) ^ p ∂volume ≤ ((p / (p - 1)) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p`,
with constant completely independent of `Fintype.card ι`. -/
theorem lintegral_rpow_dyadicMaximalFunction_le
    {f : (ι → ℝ) → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.dyadicMaximalFunction f x ^ p ∂volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂volume := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  set g₀ : (ι → ℝ) → ℝ≥0∞ := hf.mk (fun x ↦ ‖f x‖ₑ)
  have hM_eq : TauCeti.dyadicMaximalFunction f = TauCeti.dyadicMaximalFunction g₀ := by
    ext x; simp only [TauCeti.dyadicMaximalFunction_def, eNorm_eq_self]
    exact iSup_congr fun k ↦ laverage_congr (ae_restrict_of_ae hf.ae_eq_mk)
  have hrpow_eq : ∫⁻ x, ‖f x‖ₑ ^ p ∂volume = ∫⁻ x, g₀ x ^ p ∂volume :=
    lintegral_congr_ae (hf.ae_eq_mk.mono fun x (hx : ‖f x‖ₑ = g₀ x) ↦
      congrArg (fun z : ℝ≥0∞ ↦ z ^ p) hx)
  rw [hM_eq, hrpow_eq]
  have hM_mono : Monotone fun N ↦ TauCeti.dyadicMaximalFunction (ballHeightTrunc g₀ N) :=
    fun _ _ hle _ ↦ by
      simp only [TauCeti.dyadicMaximalFunction_def, eNorm_eq_self]
      exact iSup_mono fun _ ↦ setLAverage_mono_ae _ (.of_forall (monotone_ballHeightTrunc g₀ hle))
  have hMrpow_sup (x : ι → ℝ) : TauCeti.dyadicMaximalFunction g₀ x ^ p =
      ⨆ N : ℕ, TauCeti.dyadicMaximalFunction (ballHeightTrunc g₀ N) x ^ p := by
    have hM_sup : ⨆ N : ℕ, TauCeti.dyadicMaximalFunction (ballHeightTrunc g₀ N) x =
        TauCeti.dyadicMaximalFunction g₀ x := by
      simp only [TauCeti.dyadicMaximalFunction_def, eNorm_eq_self]
      rw [iSup_comm]; refine iSup_congr fun k ↦ ?_
      simp only [setLAverage_eq, ENNReal.div_eq_inv_mul, ← ENNReal.mul_iSup]; congr 1
      rw [← lintegral_iSup (measurable_ballHeightTrunc hf.measurable_mk)
        (monotone_ballHeightTrunc g₀)]
      exact lintegral_congr (iSup_ballHeightTrunc g₀)
    rw [← hM_sup]
    exact Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hp0.le) (by simp [hp0])
  simp_rw [hMrpow_sup]
  rw [lintegral_iSup (fun N ↦ (TauCeti.measurable_dyadicMaximalFunction _).pow_const p)
    (fun _ _ hle x ↦ ENNReal.rpow_le_rpow (hM_mono hle x) hp0.le)]
  refine iSup_le fun N ↦ (lintegral_rpow_dyadicMaximalFunction_le_of_lintegral_ne_top
    (measurable_ballHeightTrunc hf.measurable_mk N)
    (lintegral_ballHeightTrunc_ne_top g₀ N) hp).trans ?_
  gcongr with x; exact ballHeightTrunc_le g₀ N x

/-- **Dyadic Carleson embedding theorem, Part (2) (sharp dimension-free strong `Lᵖ` bound)**:
for `1 < p`, any weight sequence `lam : ℤ × (ι → ℤ) → ℝ≥0∞`, and any `f : (ι → ℝ) → F` with
`AEMeasurable (fun x ↦ ‖f x‖ₑ) volume`,
`∑' q, lam q * (⨍⁻_{Q_q} ‖f‖ₑ) ^ p ≤ ((p / (p - 1)) ^ p) * dyadicCarlesonConst lam * ∫⁻ ‖f‖ₑ ^ p`.
-/
theorem tsum_mul_setLAverage_rpow_le_lintegral
    (lam : ℤ × (ι → ℤ) → ℝ≥0∞) {f : (ι → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 < p) :
    (∑' q : ℤ × (ι → ℤ), lam q * (⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * dyadicCarlesonConst lam *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂volume :=
  (tsum_mul_setLAverage_rpow_le_dyadicCarlesonConst_mul_lintegral lam f hp.le).trans <|
    (mul_le_mul_right (lintegral_rpow_dyadicMaximalFunction_le hf hp) _).trans_eq (by ring)

end CarlesonEmbedding

end MeasureTheory

end
