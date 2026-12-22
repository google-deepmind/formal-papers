module

public import PaperLib.Analysis.Gabor.ZibulskiZeevi

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Gabor Analysis: Zak Strip Measure, `L²` Representatives, and Fiberization

Quasi-periodic `L²` Zak representatives `zakTransformLpFun`, the fundamental strip measure
`zakStripMeasure p` on `[0, 1) × [0, 1 / p)`, the `L²` Zibulski–Zeevi matrix
`zibulskiZeeviMatrixLp` and normalized column family `zibulskiZeeviColsLp`, shift and rank
invariances, Wiener shift-space compatibility, finite-dimensional frame-rank equivalences, and the
`L²` Zak fiberization identity `hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp`.

## Main declarations

- Strip measure & quasi-periodic `L²` Zak representative (`Gabor`): `zakStripMeasure`,
  `zakStripMeasure_def`, `zakStripMeasure_eq_restrict`, `zakStripMeasure_le_unitSquareMeasure`,
  `zakStripMeasure_univ_ne_zero`, `quasiMeasurePreserving_add_div_unitSquare`,
  `zakTransformLpFun`, `zakTransformLpFun_def`, `zakTransformLpFun_apply`,
  `zakTransformLpFun_eq_of_mem_unitSquare`, `zakTransformLpFun_ae_eq_zakTransformLp`,
  `zakTransformLpFun_add_int_right`, `zakTransformLpFun_add_int_left`,
  `stronglyMeasurable_zakTransformLpFun`, `zakTransformLpFun_toLp_ae_eq`.
- `L²` Zibulski–Zeevi matrix & column vectors (`Gabor`): `zibulskiZeeviMatrixLp`,
  `zibulskiZeeviMatrixLp_def`, `zibulskiZeeviMatrixLp_apply`, `zibulskiZeeviColsLp`,
  `zibulskiZeeviColsLp_def`, `zibulskiZeeviColsLp_apply`,
  `zibulskiZeeviColsLp_eq_smul_matrix`, `zibulskiZeeviColsLp_apply_of_mem_strip`,
  `stronglyMeasurable_zibulskiZeeviColsLp`,
  `isBesselFamily_zibulskiZeeviColsLp_add_int_left`,
  `isBesselFamily_zibulskiZeeviColsLp_add_inv_right`,
  `isBesselFamily_zibulskiZeeviColsLp_add_int_div_right`,
  `isHilbertFrame_zibulskiZeeviColsLp_add_int_left`,
  `isHilbertFrame_zibulskiZeeviColsLp_add_inv_right`,
  `isHilbertFrame_zibulskiZeeviColsLp_add_int_div_right`,
  `rank_zibulskiZeeviMatrixLp_add_int_left`, `rank_zibulskiZeeviMatrixLp_add_inv_right`,
  `ae_isBesselFamily_zibulskiZeeviColsLp_unitSquare_iff_strip`,
  `ae_isHilbertFrame_zibulskiZeeviColsLp_unitSquare_iff_strip`,
  `zibulskiZeeviMatrixLp_toLp_ae_eq`, `zibulskiZeeviColsLp_toLp_ae_eq`,
  `isHilbertFrame_zibulskiZeeviColsLp_iff_quadForm`,
  `isHilbertFrame_zibulskiZeeviColsLp_iff_rank`.
- `L²` Zak fiberization (`Gabor`): `zakStripVec`, `zakStripVec_def`, `zakStripVec_apply`,
  `zakStripVec_apply_of_mem_strip`, `stronglyMeasurable_zakStripVec`,
  `integrable_zakStripVec_norm_sq`, `norm_sq_eq_integral_zakStripVec`,
  `hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp`.

## References

* Alexander Stangl, Christina Frederick, *The frameset of the second-order B-Spline along
  $ab=1/q$*, arXiv:2609.00481 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### 1. Strip measure, partition helpers, and quasi-periodic `L²` Zak representative -/

/-- Canonical Lebesgue measure on the Zibulski–Zeevi fundamental strip
`[0, 1) × [0, 1 / p) ⊆ ℝ × ℝ`. -/
def zakStripMeasure (p : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ))))

/-- Definitional equation for `Gabor.zakStripMeasure`. -/
theorem zakStripMeasure_def (p : ℕ) :
    zakStripMeasure p =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))) := by rfl

/-- Restriction characterization of `Gabor.zakStripMeasure`. -/
theorem zakStripMeasure_eq_restrict (p : ℕ) :
    zakStripMeasure p =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ))) := by
  rw [zakStripMeasure_def, Measure.prod_restrict]; rfl

/-- For `0 < p`, `zakStripMeasure p ≤ unitSquareMeasure`. -/
theorem zakStripMeasure_le_unitSquareMeasure {p : ℕ} (hp : 0 < p) :
    zakStripMeasure p ≤ unitSquareMeasure := by
  have hsub : Set.Ico (0 : ℝ) (1 / (p : ℝ)) ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦
    ⟨hx.1, hx.2.trans_le (div_le_one (Nat.cast_pos.mpr hp) |>.mpr (by exact_mod_cast hp))⟩
  rw [zakStripMeasure_def, unitSquareMeasure_def]
  exact Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)

private lemma isFiniteMeasure_Ico_one : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_Ico_inv (p : ℕ) :
    IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_zakStripMeasure (p : ℕ) : IsFiniteMeasure (zakStripMeasure p) := by
  have := isFiniteMeasure_Ico_one; have := isFiniteMeasure_Ico_inv p; rw [zakStripMeasure_def]
  infer_instance

private lemma isFiniteMeasure_unitSquareMeasure : IsFiniteMeasure unitSquareMeasure := by
  have := isFiniteMeasure_Ico_one; rw [unitSquareMeasure_def]; infer_instance

/-- For `0 < p`, `zakStripMeasure p` is a nonzero measure. -/
theorem zakStripMeasure_univ_ne_zero {p : ℕ} (hp : 0 < p) : zakStripMeasure p Set.univ ≠ 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [zakStripMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero,
    ENNReal.ofReal_one, one_mul]
  exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hp_pos)).ne'

private lemma neBot_ae_zakStripMeasure {p : ℕ} (hp : 0 < p) : (ae (zakStripMeasure p)).NeBot :=
  ae_neBot.mpr fun h0 ↦ zakStripMeasure_univ_ne_zero hp (by simp [h0])

private lemma neBot_ae_unitSquareMeasure : (ae unitSquareMeasure).NeBot :=
  ae_neBot.mpr fun h0 ↦ zakStripMeasure_univ_ne_zero one_pos
    (le_antisymm ((zakStripMeasure_le_unitSquareMeasure one_pos Set.univ).trans_eq (by simp [h0]))
      bot_le)

private lemma exp_two_pi_I_int_mul (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma norm_exp_two_pi_I_mul_real (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
    ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_phase (m n : ℤ) (p : ℕ) (t x : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      ((m : ℂ) * (t : ℂ) - (p : ℂ) * (n : ℂ) * (x : ℂ))))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I *
      ((m : ℂ) * (t : ℂ) - (p : ℂ) * (n : ℂ) * (x : ℂ))) =
      ((-(2 * Real.pi * ((m : ℝ) * t - (p : ℝ) * (n : ℝ) * x)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma iUnion_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    (⋃ r : Fin p, Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) =
      Set.Ico (0 : ℝ) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  ext y; simp only [mem_iUnion, mem_Ico]; constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨(div_nonneg (Nat.cast_nonneg _) hp_pos.le).trans h1,
      h2.trans_le ((div_le_one hp_pos).mpr (by exact_mod_cast r.isLt))⟩
  · rintro ⟨hy0, hy1⟩
    let k : ℕ := ⌊(p : ℝ) * y⌋₊
    have hk_lt : k < p := (Nat.floor_lt (mul_nonneg hp_pos.le hy0)).mpr (by nlinarith)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hp_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hp_pos.le hy0)
    · rw [lt_div_iff₀ hp_pos, mul_comm]; exact Nat.lt_floor_add_one ((p : ℝ) * y)

private lemma pairwiseDisjoint_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    Pairwise (Function.onFun Disjoint fun r : Fin p ↦
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y ⟨h1, h2⟩ ⟨h3, h4⟩
  have ha' : r₁.val < r₂.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h1.trans_lt h4)
  have hb' : r₂.val < r₁.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h3.trans_lt h2)
  exact hne (Fin.ext (by omega))

private def stripSliceMeasure (p : ℕ) (r : Fin p) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).prod
    (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))

private lemma sum_stripSliceMeasure {p : ℕ} (hp : 0 < p) :
    unitSquareMeasure = Measure.sum (stripSliceMeasure p) := by
  have hμ : volume.restrict (Set.Ico (0 : ℝ) 1) = Measure.sum fun r : Fin p ↦
      volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
    rw [← iUnion_Ico_div_fin hp,
      Measure.restrict_iUnion (pairwiseDisjoint_Ico_div_fin hp) (fun _ ↦ measurableSet_Ico)]
  rw [unitSquareMeasure_def]; nth_rw 2 [hμ]; rw [Measure.prod_sum_right]; rfl

private lemma stripSliceMeasure_le_unitSquare {p : ℕ} (hp : 0 < p) (r : Fin p) :
    stripSliceMeasure p r ≤ unitSquareMeasure := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hsub : Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ ⟨h1, h2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hp_pos.le).trans h1,
      h2.trans_le ((div_le_one hp_pos).mpr (by exact_mod_cast r.isLt))⟩
  rw [stripSliceMeasure, unitSquareMeasure_def]
  exact Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)

private lemma measurePreserving_add_div_strip {p : ℕ} (hp : 0 < p) (r : Fin p) :
    MeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ))) (zakStripMeasure p)
      (stripSliceMeasure p r) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpre : (fun x : ℝ ↦ x + (r : ℝ) / (p : ℝ)) ⁻¹'
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) =
      Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    ext x; simp only [mem_preimage, mem_Ico]
    rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
      field_simp [hpR]; ring]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1))).prod
    (hpre ▸ (measurePreserving_add_right volume ((r : ℝ) / (p : ℝ))).restrict_preimage_emb
      (measurableEmbedding_addRight _) _)

private lemma measurePreserving_sub_div_strip {p : ℕ} (hp : 0 < p) (r : Fin p) :
    MeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, u.2 - (r : ℝ) / (p : ℝ))) (stripSliceMeasure p r)
      (zakStripMeasure p) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpre : (fun x : ℝ ↦ x - (r : ℝ) / (p : ℝ)) ⁻¹' Set.Ico (0 : ℝ) (1 / (p : ℝ)) =
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) := by
    ext x; simp only [mem_preimage, mem_Ico]
    rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
      field_simp [hpR]; ring]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1))).prod
    (hpre ▸ (measurePreserving_sub_right volume ((r : ℝ) / (p : ℝ))).restrict_preimage_emb
      (measurableEmbedding_subRight _) _)

/-- Translation by `(0, r / p)` maps `zakStripMeasure p` quasi-measure-preservingly into
`unitSquareMeasure`. -/
theorem quasiMeasurePreserving_add_div_unitSquare {p : ℕ} (hp : 0 < p) (r : Fin p) :
    QuasiMeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ)))
      (zakStripMeasure p) unitSquareMeasure :=
  ⟨(measurePreserving_add_div_strip hp r).measurable.aemeasurable,
   (measurePreserving_add_div_strip hp r).map_eq ▸
     Measure.absolutelyContinuous_of_le (stripSliceMeasure_le_unitSquare hp r)⟩

private lemma measurePreserving_fract_add_Ico (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract (x + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let c₀ : ℝ := Int.fract c
  have hc0 : 0 ≤ c₀ := Int.fract_nonneg c
  have hc1 : c₀ < 1 := Int.fract_lt_one c
  have hfract_eq : (fun x : ℝ ↦ Int.fract (x + c)) = fun x : ℝ ↦ Int.fract (x + c₀) := by
    funext x; dsimp only [c₀]
    rw [show x + c = (x + Int.fract c) + (⌊c⌋ : ℤ) by rw [Int.fract]; ring, Int.fract_add_intCast]
  rw [hfract_eq]
  have hmeas_fc : Measurable (fun x : ℝ ↦ Int.fract (x + c₀)) :=
    measurable_fract.comp (measurable_id.add_const c₀)
  refine ⟨hmeas_fc, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas_fc hs]
  let A : Set ℝ := Set.Ico (0 : ℝ) (1 - c₀)
  let B : Set ℝ := Set.Ico (1 - c₀) 1
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ h1.not_ge h2
  have hAB_union : A ∪ B = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_union, mem_Ico, A, B]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; by_cases hx : x < 1 - c₀ <;>
        [exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨not_lt.mp hx, h2⟩]
  have hA_pre : ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) ∩ A =
      (fun x : ℝ ↦ x + c₀) ⁻¹' (s ∩ Set.Ico c₀ 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, A]; constructor
    · rintro ⟨hsx, hx0, hx1⟩
      have hxc : x + c₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨add_nonneg hx0 hc0, by linarith⟩
      rw [Int.fract_eq_self.mpr hxc] at hsx
      exact ⟨hsx, by linarith, by linarith⟩
    · rintro ⟨hsx, hx1, hx2⟩
      have hxc : x + c₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, hx2⟩
      rw [Int.fract_eq_self.mpr hxc]; exact ⟨hsx, by linarith, by linarith⟩
  have hB_pre : ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) ∩ B =
      (fun x : ℝ ↦ x + (c₀ - 1)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) c₀) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, B]; constructor
    · rintro ⟨hsx, hx0, hx1⟩
      have hxc : x + c₀ - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hfr : Int.fract (x + c₀) = x + (c₀ - 1) := by
        rw [show x + c₀ = (x + c₀ - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr hxc]; ring
      rw [hfr] at hsx; exact ⟨hsx, by linarith, by linarith⟩
    · rintro ⟨hsx, hx0, hx1⟩
      have hxc : x + (c₀ - 1) ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, by linarith⟩
      have hfr : Int.fract (x + c₀) = x + (c₀ - 1) := by
        rw [show x + c₀ = (x + (c₀ - 1)) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr hxc]
      rw [hfr]; exact ⟨hsx, by linarith, by linarith⟩
  have hIco_part : (s ∩ Set.Ico c₀ 1) ∪ (s ∩ Set.Ico (0 : ℝ) c₀) = s ∩ Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ico]; constructor
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) <;> exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, h1, h2⟩; by_cases hc : x < c₀ <;>
        [exact Or.inr ⟨hx, h1, hc⟩; exact Or.inl ⟨hx, not_lt.mp hc, h2⟩]
  have hdisj_s : Disjoint (s ∩ Set.Ico c₀ 1) (s ∩ Set.Ico (0 : ℝ) c₀) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, _, h2⟩ ↦ h1.not_gt h2
  have hpre_meas : MeasurableSet ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) :=
    hs.preimage hmeas_fc
  rw [show μ₁ ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) =
      volume (((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) ∩ (A ∪ B)) by
        rw [hAB_union, Measure.restrict_apply hpre_meas],
    Set.inter_union_distrib_left,
    measure_union (hAB_disj.mono Set.inter_subset_right Set.inter_subset_right)
      (hpre_meas.inter measurableSet_Ico),
    hA_pre, hB_pre,
    (measurePreserving_add_right volume c₀).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet,
    (measurePreserving_add_right volume (c₀ - 1)).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet,
    ← measure_union hdisj_s (hs.inter measurableSet_Ico), hIco_part,
    ← Measure.restrict_apply hs]

private lemma measurePreserving_id_prod_fract_add {p : ℕ} (r : Fin p) :
    MeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, Int.fract (u.2 + (r : ℝ) / (p : ℝ))))
      unitSquareMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  exact (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1))).prod
    (measurePreserving_fract_add_Ico ((r : ℝ) / (p : ℝ)))

private lemma integral_finset_sum_measure_aux {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    exact ⟨by rw [Finset.sum_insert ha]; exact ha_int.add_measure ht_int,
      by rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int ht_int, ht_eq]⟩

private lemma integral_unitSquare_eq_sum_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 0 < p) {G : ℝ × ℝ → E} (hG : Integrable G unitSquareMeasure) :
    ∫ u, G u ∂unitSquareMeasure =
      ∫ u, (∑ r : Fin p, G (u.1, u.2 + (r : ℝ) / (p : ℝ))) ∂(zakStripMeasure p) := by
  have hsum_meas : unitSquareMeasure = ∑ r : Fin p, stripSliceMeasure p r := by
    rw [sum_stripSliceMeasure hp, Measure.sum_fintype]
  have hG_r : ∀ r : Fin p, Integrable G (stripSliceMeasure p r) := fun r ↦
    hG.mono_measure (stripSliceMeasure_le_unitSquare hp r)
  have hemb : ∀ r : Fin p,
      MeasurableEmbedding (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ))) := fun r ↦
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight ((r : ℝ) / (p : ℝ)))).measurableEmbedding
  have hG_strip : ∀ r : Fin p,
      Integrable (fun u : ℝ × ℝ ↦ G (u.1, u.2 + (r : ℝ) / (p : ℝ))) (zakStripMeasure p) :=
    fun r ↦ ((measurePreserving_add_div_strip hp r).integrable_comp_emb (hemb r)).mpr (hG_r r)
  rw [integral_finsetSum Finset.univ fun r _ ↦ hG_strip r, hsum_meas,
    (integral_finset_sum_measure_aux Finset.univ (stripSliceMeasure p) fun r _ ↦ hG_r r).2]
  exact Finset.sum_congr rfl fun r _ ↦
    ((measurePreserving_add_div_strip hp r).integral_comp (hemb r) G).symm

private def stripPhase (p : ℕ) (n m : ℤ) (u : ℝ × ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I *
    ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ))))

private lemma norm_stripPhase (p : ℕ) (n m : ℤ) (u : ℝ × ℝ) : ‖stripPhase p n m u‖ = 1 :=
  norm_exp_neg_phase m n p u.1 u.2

private lemma parseval_strip {p : ℕ} (hp : 0 < p) {w : ℝ × ℝ → ℂ}
    (hw : MemLp w 2 (zakStripMeasure p)) :
    HasSum (fun nm : ℤ × ℤ ↦ ‖∫ u : ℝ × ℝ, stripPhase p nm.1 nm.2 u * w u ∂(zakStripMeasure p)‖ ^ 2)
      ((1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖w u‖ ^ 2 ∂(zakStripMeasure p)) := by
  have := isFiniteMeasure_Ico_one; have := isFiniteMeasure_Ico_inv p
  have := isFiniteMeasure_zakStripMeasure p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_inv_pos : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))
  have hw_int : Integrable w (μ₁.prod μ₂) := hw.integrable one_le_two
  have hsq : Integrable (fun u : ℝ × ℝ ↦ ‖w u‖ ^ 2) (μ₁.prod μ₂) := hw.norm.integrable_sq
  have hslice_memLp : ∀ᵐ t ∂μ₁, MemLp (fun x : ℝ ↦ w (t, x)) 2 μ₂ := by
    obtain ⟨W, hW_meas, hW_eq⟩ := hw.aestronglyMeasurable
    filter_upwards [hsq.prod_right_ae, Measure.ae_ae_of_ae_prod hW_eq] with t ht_int ht_eq
    exact (memLp_two_iff_integrable_sq_norm ((hW_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (ht_eq.mono fun _ hx ↦ hx.symm))).mpr ht_int
  let c : ℤ → ℝ → ℂ := fun n t ↦ ∫ x : ℝ,
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (n : ℂ) * (x : ℂ)) * w (t, x) ∂μ₂
  have hc_fourier : ∀ (n : ℤ) (t : ℝ),
      AddCircle.fourierCoeffOn hp_inv_pos (fun x : ℝ ↦ w (t, x)) (-n) = (p : ℂ) * c n t :=
          fun n t ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div_one_div,
      intervalIntegral.integral_of_le hp_inv_pos.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      Complex.real_smul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [neg_neg, AddCircle.fourier_coe_apply, smul_eq_mul, one_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, div_inv_eq_mul]; congr 2; ring)
  have hc_slice_hasSum : ∀ᵐ t ∂μ₁, HasSum (fun n : ℤ ↦ ‖c n t‖ ^ 2)
      ((1 / (p : ℝ)) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂) := by
    filter_upwards [hslice_memLp] with t ht
    have hP := AddCircle.hasSum_sq_fourierCoeffOn hp_inv_pos
      (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact ht :
        MemLp (fun x : ℝ ↦ w (t, x)) 2 (volume.restrict (Set.Ioc (0 : ℝ) (1 / (p : ℝ)))))
    have hP' := ((Equiv.neg ℤ).hasSum_iff.mpr hP).mul_left ((1 / (p : ℝ)) ^ 2)
    simp only [Function.comp_apply, Equiv.neg_apply, hc_fourier, norm_mul, Complex.norm_natCast,
      mul_pow, sub_zero, inv_div, div_one, smul_eq_mul, intervalIntegral.integral_of_le
      hp_inv_pos.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP'
    have hP'' : HasSum (fun n : ℤ ↦ ‖c n t‖ ^ 2)
        ((1 / (p : ℝ)) ^ 2 * ((p : ℝ) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂)) :=
      hP'.congr_fun fun _ ↦ by field_simp [hp_pos.ne']
    rwa [show (1 / (p : ℝ)) ^ 2 * ((p : ℝ) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂) =
      (1 / (p : ℝ)) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂ by field_simp [hp_pos.ne']] at hP''
  have hc_meas : ∀ n : ℤ, AEStronglyMeasurable (c n) μ₁ := fun n ↦
    (hw_int.norm.mono' ((by fun_prop : Continuous fun u : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (n : ℂ) * (u.2 : ℂ))).aestronglyMeasurable
        |>.mul hw.aestronglyMeasurable) (.of_forall fun u ↦ by
      rw [Pi.mul_apply, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (n : ℂ) * (u.2 : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (((p : ℝ) * (n : ℝ) : ℝ) : ℂ) * (u.2 : ℂ) by
            push_cast; ring,
        norm_exp_two_pi_I_mul_real, one_mul])).integral_prod_left.aestronglyMeasurable
  have hc_memLp : ∀ n : ℤ, MemLp (c n) 2 μ₁ := fun n ↦
    (memLp_two_iff_integrable_sq_norm (hc_meas n)).mpr
      ((hsq.integral_prod_left.const_mul (1 / (p : ℝ))).mono' ((hc_meas n).norm.pow 2)
        (hc_slice_hasSum.mono fun _ ht ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (ht.summable.le_tsum n fun _ _ ↦ sq_nonneg _).trans_eq ht.tsum_eq))
  have hcoeff : ∀ n m : ℤ, AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (c n) m =
      ∫ u : ℝ × ℝ, stripPhase p n m u * w u ∂(zakStripMeasure p) := fun n m ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hprod_int : Integrable (fun u : ℝ × ℝ ↦ stripPhase p n m u * w u) (μ₁.prod μ₂) :=
      hw_int.norm.mono' ((by unfold stripPhase; fun_prop :
        Continuous (stripPhase p n m)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (.of_forall fun _ ↦ by rw [norm_mul, norm_stripPhase, one_mul])
    rw [zakStripMeasure_def, integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul, c, ← integral_const_mul, stripPhase]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
  have hrow : ∀ n : ℤ, HasSum (fun m : ℤ ↦
      ‖∫ u : ℝ × ℝ, stripPhase p n m u * w u ∂(zakStripMeasure p)‖ ^ 2)
      (∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁) := fun n ↦ by
    have hP := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
      (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hc_memLp n :
        MemLp (c n) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    simpa only [sub_zero, inv_one, one_smul, hcoeff, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] using hP
  have hlint_eq : ∑' n : ℤ, ∫⁻ t : ℝ, ‖‖c n t‖ ^ 2‖ₑ ∂μ₁ =
      ENNReal.ofReal ((1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖w u‖ ^ 2 ∂(zakStripMeasure p)) := by
    rw [← lintegral_tsum (f := fun (n : ℤ) (t : ℝ) ↦ ‖‖c n t‖ ^ 2‖ₑ)
      fun n ↦ ((hc_meas n).norm.pow 2).eNorm]
    have hl : ∫⁻ t : ℝ, ∑' n : ℤ, ‖‖c n t‖ ^ 2‖ₑ ∂μ₁ =
        ∫⁻ t : ℝ, ENNReal.ofReal ((1 / (p : ℝ)) * ∫ x : ℝ, ‖w (t, x)‖ ^ 2 ∂μ₂) ∂μ₁ :=
      lintegral_congr_ae (hc_slice_hasSum.mono fun _ ht ↦ by
        dsimp only
        rw [← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ht.summable]
        exact tsum_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal (hsq.integral_prod_left.const_mul (1 / (p : ℝ)))
      (.of_forall fun _ ↦ mul_nonneg hp_inv_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)),
      integral_const_mul, zakStripMeasure_def, integral_prod _ hsq]
  have hofReal : ∀ n : ℤ, ENNReal.ofReal (∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁) =
      ∫⁻ t : ℝ, ‖‖c n t‖ ^ 2‖ₑ ∂μ₁ := fun n ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hc_memLp n).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  have houter_sum : Summable (fun n : ℤ ↦ ∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁) :=
    (ENNReal.summable_toReal (by
      simpa only [hofReal] using hlint_eq.trans_lt ENNReal.ofReal_lt_top |>.ne)).congr fun _ ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have houter_tsum : ∑' n : ℤ, ∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁ =
      (1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖w u‖ ^ 2 ∂(zakStripMeasure p) :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hp_inv_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))).mp (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) houter_sum]
      simpa only [hofReal] using hlint_eq)
  have hprod_sum : Summable (fun nm : ℤ × ℤ ↦
      ‖∫ u : ℝ × ℝ, stripPhase p nm.1 nm.2 u * w u ∂(zakStripMeasure p)‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun n ↦ (hrow n).summable,
      by simpa only [fun n ↦ (hrow n).tsum_eq] using houter_sum⟩
  rw [← houter_tsum]
  have heq : ∑' nm : ℤ × ℤ, ‖∫ u : ℝ × ℝ, stripPhase p nm.1 nm.2 u * w u ∂(zakStripMeasure p)‖ ^ 2 =
      ∑' n : ℤ, ∫ t : ℝ, ‖c n t‖ ^ 2 ∂μ₁ := by
    rw [hprod_sum.tsum_prod]; exact tsum_congr fun n ↦ (hrow n).tsum_eq
  exact heq ▸ hprod_sum.hasSum

/-- Canonical quasi-periodic representative on `ℝ × ℝ` of the unitary `L²` Zak transform
`zakTransformLp h`, extending `(zakTransformLp h : ℝ × ℝ → ℂ)` from `[0, 1) × [0, 1)` by
`1`-periodicity in `x` and `exp (2π i ⌊t⌋ x)` quasi-periodicity in `t`. -/
def zakTransformLpFun (h : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * x) *
    (zakTransformLp h : ℝ × ℝ → ℂ) (Int.fract t, Int.fract x)

/-- Definitional equation for `Gabor.zakTransformLpFun`. -/
theorem zakTransformLpFun_def (h : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) :
    zakTransformLpFun h t x =
      Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * x) *
        (zakTransformLp h : ℝ × ℝ → ℂ) (Int.fract t, Int.fract x) := by rfl

/-- Evaluation formula for `Gabor.zakTransformLpFun`. -/
@[simp, grind =] theorem zakTransformLpFun_apply (h : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) :
    zakTransformLpFun h t x =
      Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * x) *
        (zakTransformLp h : ℝ × ℝ → ℂ) (Int.fract t, Int.fract x) := by rfl

/-- On `[0, 1) × [0, 1)`, `zakTransformLpFun h` agrees literally with the `Lp` coercion
`(zakTransformLp h : ℝ × ℝ → ℂ)`. -/
theorem zakTransformLpFun_eq_of_mem_unitSquare (h : Lp ℂ 2 (volume : Measure ℝ)) {t x : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    zakTransformLpFun h t x = (zakTransformLp h : ℝ × ℝ → ℂ) (t, x) := by
  rw [zakTransformLpFun_apply, Int.floor_eq_zero_iff.mpr ht, Int.fract_eq_self.mpr ht,
    Int.fract_eq_self.mpr hx]
  simp

/-- Almost-everywhere agreement of `zakTransformLpFun h` with `(zakTransformLp h : ℝ × ℝ → ℂ)`
on `unitSquareMeasure`. -/
theorem zakTransformLpFun_ae_eq_zakTransformLp (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (fun u : ℝ × ℝ ↦ zakTransformLpFun h u.1 u.2) =ᵐ[unitSquareMeasure]
      (zakTransformLp h : ℝ × ℝ → ℂ) := by
  have hmem : ∀ᵐ u ∂unitSquareMeasure, u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    rw [unitSquareMeasure_def, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  exact hmem.mono fun u hu ↦ zakTransformLpFun_eq_of_mem_unitSquare h hu.1 hu.2

/-- Exact `1`-periodicity of `zakTransformLpFun h` in the frequency variable `x`. -/
theorem zakTransformLpFun_add_int_right (h : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) (n : ℤ) :
    zakTransformLpFun h t (x + n) = zakTransformLpFun h t x := by
  rw [zakTransformLpFun_apply, zakTransformLpFun_apply, Int.fract_add_intCast]
  congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((⌊t⌋ : ℤ) : ℂ) * ((x + (n : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((⌊t⌋ : ℤ) : ℂ) * (x : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (((⌊t⌋ * n : ℤ) : ℂ)) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int_mul, mul_one]

/-- Exact quasi-periodicity of `zakTransformLpFun h` in the time variable `t`. -/
theorem zakTransformLpFun_add_int_left (h : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) (n : ℤ) :
    zakTransformLpFun h (t + n) x =
      Complex.exp (2 * Real.pi * Complex.I * n * x) * zakTransformLpFun h t x := by
  rw [zakTransformLpFun_apply, zakTransformLpFun_apply, Int.floor_add_intCast,
    Int.fract_add_intCast, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Joint strong measurability of `zakTransformLpFun h` on `ℝ × ℝ`. -/
theorem stronglyMeasurable_zakTransformLpFun (h : Lp ℂ 2 (volume : Measure ℝ)) :
    StronglyMeasurable (fun u : ℝ × ℝ ↦ zakTransformLpFun h u.1 u.2) := by
  have hfloor : Measurable (fun u : ℝ × ℝ ↦ ((⌊u.1⌋ : ℤ) : ℂ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp measurable_fst)
  have hphase : Measurable (fun u : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ⌊u.1⌋ * u.2)) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul hfloor).mul (Complex.continuous_ofReal.measurable.comp measurable_snd))
  have hrep : StronglyMeasurable (fun u : ℝ × ℝ ↦
      (zakTransformLp h : ℝ × ℝ → ℂ) (Int.fract u.1, Int.fract u.2)) :=
    (Lp.stronglyMeasurable (zakTransformLp h)).comp_measurable
      ((measurable_fract.comp measurable_fst).prodMk (measurable_fract.comp measurable_snd))
  exact hphase.stronglyMeasurable.mul hrep

/-- For `g ∈ W(L∞, ℓ¹)`, `zakTransformLpFun (hg.memLp_two.toLp g)` agrees `unitSquareMeasure`-a.e.
with the pointwise Zak transform `zakTransform g`. -/
theorem zakTransformLpFun_toLp_ae_eq {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    (fun u : ℝ × ℝ ↦ zakTransformLpFun (hg.memLp_two.toLp g) u.1 u.2) =ᵐ[unitSquareMeasure]
      fun u : ℝ × ℝ ↦ zakTransform g u.1 u.2 :=
  (zakTransformLpFun_ae_eq_zakTransformLp _).trans (coeFn_zakTransformLp_toLp hg)

/-! ### 2. `L²` Zibulski–Zeevi matrix, column family, and shift invariances -/

/-- The `q × p` Zibulski–Zeevi matrix of an `L²` window `g : Lp ℂ 2 (volume : Measure ℝ)` at
`(t, x) ∈ ℝ × ℝ`, using the canonical quasi-periodic Zak representative `zakTransformLpFun`. -/
def zibulskiZeeviMatrixLp (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) (t x : ℝ) :
    Matrix (Fin q) (Fin p) ℂ :=
  Matrix.of fun (s : Fin q) (r : Fin p) ↦
    zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) t (x + (r : ℝ) / p)

/-- Definitional equation for `Gabor.zibulskiZeeviMatrixLp`. -/
theorem zibulskiZeeviMatrixLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) (t x : ℝ) :
    zibulskiZeeviMatrixLp g p q t x = Matrix.of fun (s : Fin q) (r : Fin p) ↦
      zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) t (x + (r : ℝ) / p) := by rfl

/-- Entrywise evaluation formula for `Gabor.zibulskiZeeviMatrixLp`. -/
@[simp, grind =] theorem zibulskiZeeviMatrixLp_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ)
    (t x : ℝ) (s : Fin q) (r : Fin p) :
    zibulskiZeeviMatrixLp g p q t x s r =
      zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) t (x + (r : ℝ) / p) := by rfl

/-- The normalized Zibulski–Zeevi column family in `EuclideanSpace ℂ (Fin p)` for `g ∈ L²(ℝ, ℂ)`
with scaling factor `p ^ (-(1 / 2 : ℝ))` so that frame bounds match `gaborSystemLp` verbatim. -/
def zibulskiZeeviColsLp (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) (t x : ℝ) :
    Fin q → EuclideanSpace ℂ (Fin p) :=
  fun (s : Fin q) ↦ WithLp.toLp 2 fun r : Fin p ↦
    (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) t (x + (r : ℝ) / p)

/-- Definitional equation for `Gabor.zibulskiZeeviColsLp`. -/
theorem zibulskiZeeviColsLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) (t x : ℝ) :
    zibulskiZeeviColsLp g p q t x = fun (s : Fin q) ↦ WithLp.toLp 2 fun r : Fin p ↦
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) t (x + (r : ℝ) / p) := by rfl

/-- Coordinate evaluation formula for `Gabor.zibulskiZeeviColsLp`. -/
@[simp, grind =] theorem zibulskiZeeviColsLp_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ)
    (t x : ℝ) (s : Fin q) (r : Fin p) :
    zibulskiZeeviColsLp g p q t x s r =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) t (x + (r : ℝ) / p) := by rfl

/-- Relation between `zibulskiZeeviColsLp` and `zibulskiZeeviMatrixLp`. -/
theorem zibulskiZeeviColsLp_eq_smul_matrix (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ)
    (t x : ℝ) (s : Fin q) (r : Fin p) :
    zibulskiZeeviColsLp g p q t x s r =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * zibulskiZeeviMatrixLp g p q t x s r := by rfl

/-- On the fundamental strip `[0, 1) × [0, 1 / p)`, `zibulskiZeeviColsLp` evaluates directly
via `(zakTransformLp _ : ℝ × ℝ → ℂ)`. -/
theorem zibulskiZeeviColsLp_apply_of_mem_strip (g : Lp ℂ 2 (volume : Measure ℝ)) {p : ℕ}
    (hp : 0 < p) (q : ℕ) {t x : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ))) (s : Fin q) (r : Fin p) :
    zibulskiZeeviColsLp g p q t x s r =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (zakTransformLp (translateLp (((p : ℝ) / q) * s) g) : ℝ × ℝ → ℂ)
          (t, x + (r : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hr_mem : x + (r : ℝ) / (p : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨add_nonneg hx.1 (div_nonneg (Nat.cast_nonneg _) hp_pos.le), ?_⟩
    have hr1 : ((r : ℕ) + 1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast r.isLt)
    have hlt : x + (r : ℝ) / (p : ℝ) < ((r : ℕ) + 1 : ℝ) / (p : ℝ) := by
      rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
        field_simp [hp_pos.ne']; ring]
      linarith [hx.2]
    exact hlt.trans_le hr1
  rw [zibulskiZeeviColsLp_apply, zakTransformLpFun_eq_of_mem_unitSquare _ ht hr_mem]

private lemma stronglyMeasurable_zibulskiZeeviColsLp_coord (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (s : Fin q) :
    StronglyMeasurable (fun u : ℝ × ℝ ↦ zibulskiZeeviColsLp g p q u.1 u.2 s) := by
  have hpi : Measurable (fun (u : ℝ × ℝ) (r : Fin p) ↦
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        zakTransformLpFun (translateLp (((p : ℝ) / q) * s) g) u.1 (u.2 + (r : ℝ) / p)) :=
    measurable_pi_iff.mpr fun r ↦
      (((stronglyMeasurable_zakTransformLpFun _).comp_measurable
        (measurable_fst.prodMk (measurable_snd.add_const _))).measurable).const_mul _
  exact (PiLp.continuous_toLp 2 fun _ : Fin p ↦ ℂ).comp_stronglyMeasurable hpi.stronglyMeasurable

/-- Joint strong measurability of `(t, x) ↦ zibulskiZeeviColsLp g p q t x` on `ℝ × ℝ`. -/
theorem stronglyMeasurable_zibulskiZeeviColsLp (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) :
    StronglyMeasurable (fun u : ℝ × ℝ ↦ zibulskiZeeviColsLp g p q u.1 u.2) :=
  (measurable_pi_iff.mpr fun s ↦
    (stronglyMeasurable_zibulskiZeeviColsLp_coord g p q s).measurable).stronglyMeasurable

private def diagPhaseEquiv (p : ℕ) (k : ℤ) (x : ℝ) :
    EuclideanSpace ℂ (Fin p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin p) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin p ↦
            Complex.exp (2 * Real.pi * Complex.I * k * (x + (r : ℝ) / p)) * v r
          map_add' := fun u v ↦ by ext r; simp [mul_add]
          map_smul' := fun c v ↦ by ext r; simp; ring }
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [PiLp.toLp_apply, norm_mul]
        have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * k * (x + (r : ℝ) / p))‖ = 1 := by
          convert norm_exp_two_pi_I_mul_real (k : ℝ) (x + (r : ℝ) / p) using 2
          push_cast; ring
        rw [h1, one_mul] }
    { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin p ↦
        Complex.exp (-(2 * Real.pi * Complex.I * k * (x + (r : ℝ) / p))) * v r
      map_add' := fun u v ↦ by ext r; simp [mul_add]
      map_smul' := fun c v ↦ by ext r; simp; ring }
    (LinearMap.ext fun v ↦ by ext r; simp [← mul_assoc, ← Complex.exp_add])
    (LinearMap.ext fun v ↦ by ext r; simp [← mul_assoc, ← Complex.exp_add])

private def cycleCoordEquiv (p : ℕ) (hp : 0 < p) : Fin p ≃ Fin p where
  toFun := fun r ↦ ⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩
  invFun := fun r ↦ ⟨(r.val + (p - 1)) % p, Nat.mod_lt _ hp⟩
  left_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show r + 1 + (p - 1) = r + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr])
  right_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show r + (p - 1) + 1 = r + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr])

private def permCoordEquiv (p : ℕ) (σ : Fin p ≃ Fin p) :
    EuclideanSpace ℂ (Fin p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin p) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin p ↦ v (σ r)
          map_add' := fun _ _ ↦ by ext r; rfl
          map_smul' := fun _ _ ↦ by ext r; rfl }
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1; exact σ.sum_comp (fun r ↦ ‖v r‖ ^ 2) }
    { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin p ↦ v (σ.symm r)
      map_add' := fun _ _ ↦ by ext r; rfl
      map_smul' := fun _ _ ↦ by ext r; rfl }
    (LinearMap.ext fun v ↦ by ext r; simp)
    (LinearMap.ext fun v ↦ by ext r; simp)

private lemma zibulskiZeeviColsLp_add_int_left_eq (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ)
    (t x : ℝ) (k : ℤ) :
    zibulskiZeeviColsLp g p q (t + k) x =
      fun s ↦ diagPhaseEquiv p k x (zibulskiZeeviColsLp g p q t x s) := by
  funext s; ext r
  simp only [zibulskiZeeviColsLp_apply, diagPhaseEquiv, LinearIsometryEquiv.coe_ofLinearIsometry,
    LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    zakTransformLpFun_add_int_left]
  push_cast; ring

private lemma zibulskiZeeviColsLp_add_inv_right_eq (g : Lp ℂ 2 (volume : Measure ℝ)) {p : ℕ}
    (hp : 0 < p) (q : ℕ) (t x : ℝ) :
    zibulskiZeeviColsLp g p q t (x + 1 / (p : ℝ)) =
      fun s ↦ permCoordEquiv p (cycleCoordEquiv p hp) (zibulskiZeeviColsLp g p q t x s) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  funext s; ext r
  simp only [zibulskiZeeviColsLp_apply, permCoordEquiv, LinearIsometryEquiv.coe_ofLinearIsometry,
    LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, cycleCoordEquiv,
    Equiv.coe_fn_mk]
  congr 1
  by_cases hlt : r.val + 1 < p
  · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; field_simp [hpR]; ring
  · have heq : r.val + 1 = p := by omega
    rw [heq, Nat.mod_self, Nat.cast_zero, zero_div, add_zero,
      show x + 1 / (p : ℝ) + (r.val : ℝ) / (p : ℝ) = x + ((1 : ℤ) : ℝ) by
        have hr : (r.val : ℝ) + 1 = (p : ℝ) := by exact_mod_cast heq
        push_cast; field_simp [hpR]; linarith,
      zakTransformLpFun_add_int_right]

/-- Shifting `t` by an integer `k : ℤ` preserves `IsBesselFamily` of `zibulskiZeeviColsLp`. -/
theorem isBesselFamily_zibulskiZeeviColsLp_add_int_left (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (t x : ℝ) (k : ℤ) (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q (t + k) x) B ↔
      InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q t x) B := by
  rw [zibulskiZeeviColsLp_add_int_left_eq]
  exact InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff (diagPhaseEquiv p k x)

/-- Shifting `x` by `1 / p` preserves `IsBesselFamily` of `zibulskiZeeviColsLp`. -/
theorem isBesselFamily_zibulskiZeeviColsLp_add_inv_right (g : Lp ℂ 2 (volume : Measure ℝ))
    {p : ℕ} (hp : 0 < p) (q : ℕ) (t x : ℝ) (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q t (x + 1 / (p : ℝ))) B ↔
      InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q t x) B := by
  rw [zibulskiZeeviColsLp_add_inv_right_eq g hp]
  exact InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff
    (permCoordEquiv p (cycleCoordEquiv p hp))

/-- Shifting `x` by `n / p` (`n : ℤ`) preserves `IsBesselFamily` of `zibulskiZeeviColsLp`. -/
theorem isBesselFamily_zibulskiZeeviColsLp_add_int_div_right (g : Lp ℂ 2 (volume : Measure ℝ))
    {p : ℕ} (hp : 0 < p) (q : ℕ) (t x : ℝ) (n : ℤ) (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q t (x + (n : ℝ) / p)) B ↔
      InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q t x) B := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [show x + (((m : ℤ) + 1 : ℤ) : ℝ) / (p : ℝ) =
        (x + 1 / (p : ℝ)) + ((m : ℤ) : ℝ) / (p : ℝ) by push_cast; ring,
      ih, isBesselFamily_zibulskiZeeviColsLp_add_inv_right g hp]
  | pred m ih =>
    rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ) =
        (x - 1 / (p : ℝ)) + ((-(m : ℤ) : ℤ) : ℝ) / (p : ℝ) by push_cast; ring, ih]
    have h := isBesselFamily_zibulskiZeeviColsLp_add_inv_right g hp q t (x - 1 / (p : ℝ)) B
    rw [sub_add_cancel] at h; exact h.symm

/-- Shifting `t` by an integer `k : ℤ` preserves `IsHilbertFrame` of `zibulskiZeeviColsLp`. -/
theorem isHilbertFrame_zibulskiZeeviColsLp_add_int_left (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (t x : ℝ) (k : ℤ) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q (t + k) x) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q t x) A B := by
  rw [zibulskiZeeviColsLp_add_int_left_eq]
  exact InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (diagPhaseEquiv p k x)

/-- Shifting `x` by `1 / p` preserves `IsHilbertFrame` of `zibulskiZeeviColsLp`. -/
theorem isHilbertFrame_zibulskiZeeviColsLp_add_inv_right (g : Lp ℂ 2 (volume : Measure ℝ))
    {p : ℕ} (hp : 0 < p) (q : ℕ) (t x : ℝ) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q t (x + 1 / (p : ℝ))) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q t x) A B := by
  rw [zibulskiZeeviColsLp_add_inv_right_eq g hp]
  exact InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff
    (permCoordEquiv p (cycleCoordEquiv p hp))

/-- Shifting `x` by `n / p` (`n : ℤ`) preserves `IsHilbertFrame` of `zibulskiZeeviColsLp`. -/
theorem isHilbertFrame_zibulskiZeeviColsLp_add_int_div_right (g : Lp ℂ 2 (volume : Measure ℝ))
    {p : ℕ} (hp : 0 < p) (q : ℕ) (t x : ℝ) (n : ℤ) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q t (x + (n : ℝ) / p)) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q t x) A B := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [show x + (((m : ℤ) + 1 : ℤ) : ℝ) / (p : ℝ) =
        (x + 1 / (p : ℝ)) + ((m : ℤ) : ℝ) / (p : ℝ) by push_cast; ring,
      ih, isHilbertFrame_zibulskiZeeviColsLp_add_inv_right g hp]
  | pred m ih =>
    rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℝ) / (p : ℝ) =
        (x - 1 / (p : ℝ)) + ((-(m : ℤ) : ℤ) : ℝ) / (p : ℝ) by push_cast; ring, ih]
    have h := isHilbertFrame_zibulskiZeeviColsLp_add_inv_right g hp q t (x - 1 / (p : ℝ)) A B
    rw [sub_add_cancel] at h; exact h.symm

/-- Shifting `t` by `k : ℤ` preserves the rank of `zibulskiZeeviMatrixLp`. -/
theorem rank_zibulskiZeeviMatrixLp_add_int_left (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ)
    (t x : ℝ) (k : ℤ) :
    (zibulskiZeeviMatrixLp g p q (t + k) x).rank = (zibulskiZeeviMatrixLp g p q t x).rank := by
  let d : Fin p → ℂ := fun r ↦ Complex.exp (2 * Real.pi * Complex.I * k * (x + (r : ℝ) / p))
  have hmul : zibulskiZeeviMatrixLp g p q (t + k) x =
      zibulskiZeeviMatrixLp g p q t x * Matrix.diagonal d := by
    ext s r; simp only [zibulskiZeeviMatrixLp_apply, Matrix.mul_diagonal, d,
      zakTransformLpFun_add_int_left]
    push_cast; ring
  rw [hmul, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _)]

/-- Shifting `x` by `1 / p` cyclically permutes the columns of `zibulskiZeeviMatrixLp` and
preserves its rank. -/
theorem rank_zibulskiZeeviMatrixLp_add_inv_right (g : Lp ℂ 2 (volume : Measure ℝ)) {p : ℕ}
    (hp : 0 < p) (q : ℕ) (t x : ℝ) :
    (zibulskiZeeviMatrixLp g p q t (x + 1 / (p : ℝ))).rank =
      (zibulskiZeeviMatrixLp g p q t x).rank := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let σ : Fin p ≃ Fin p := cycleCoordEquiv p hp
  have hsub : zibulskiZeeviMatrixLp g p q t (x + 1 / (p : ℝ)) =
      (zibulskiZeeviMatrixLp g p q t x).submatrix (Equiv.refl (Fin q)) σ := by
    ext s r
    simp only [zibulskiZeeviMatrixLp_apply, Matrix.submatrix_apply, Equiv.refl_apply, σ,
      cycleCoordEquiv, Equiv.coe_fn_mk]
    by_cases hlt : r.val + 1 < p
    · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; field_simp [hpR]; ring
    · have heq : r.val + 1 = p := by omega
      rw [heq, Nat.mod_self, Nat.cast_zero, zero_div, add_zero,
        show x + 1 / (p : ℝ) + (r.val : ℝ) / (p : ℝ) = x + ((1 : ℤ) : ℝ) by
          have hr : (r.val : ℝ) + 1 = (p : ℝ) := by exact_mod_cast heq
          push_cast; field_simp [hpR]; linarith,
        zakTransformLpFun_add_int_right]
  rw [hsub, Matrix.rank_submatrix]

/-- Equivalence between `unitSquareMeasure`-a.e. and `(zakStripMeasure p)`-a.e. Bessel property of
`zibulskiZeeviColsLp`. -/
theorem ae_isBesselFamily_zibulskiZeeviColsLp_unitSquare_iff_strip
    (g : Lp ℂ 2 (volume : Measure ℝ)) {p : ℕ} (hp : 0 < p) (q : ℕ) (B : ℝ) :
    (∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B) ↔
      ∀ᵐ u ∂(zakStripMeasure p),
        InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B := by
  refine ⟨fun h ↦ ae_mono (zakStripMeasure_le_unitSquareMeasure hp) h, fun h ↦ ?_⟩
  rw [sum_stripSliceMeasure hp, Measure.ae_sum_iff]; intro r
  have hae := (measurePreserving_sub_div_strip hp r).quasiMeasurePreserving.ae h
  refine hae.mono fun u hu ↦ ?_
  have hshift := (isBesselFamily_zibulskiZeeviColsLp_add_int_div_right g hp q u.1
    (u.2 - (r : ℝ) / p) (r : ℤ) B).mpr hu
  simpa only [Int.cast_natCast, sub_add_cancel] using hshift

/-- Equivalence between `unitSquareMeasure`-a.e. and `(zakStripMeasure p)`-a.e. Hilbert frame
property of `zibulskiZeeviColsLp`. -/
theorem ae_isHilbertFrame_zibulskiZeeviColsLp_unitSquare_iff_strip
    (g : Lp ℂ 2 (volume : Measure ℝ)) {p : ℕ} (hp : 0 < p) (q : ℕ) (A B : ℝ) :
    (∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q u.1 u.2) A B) ↔
      ∀ᵐ u ∂(zakStripMeasure p),
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q u.1 u.2) A B := by
  refine ⟨fun h ↦ ae_mono (zakStripMeasure_le_unitSquareMeasure hp) h, fun h ↦ ?_⟩
  rw [sum_stripSliceMeasure hp, Measure.ae_sum_iff]; intro r
  have hae := (measurePreserving_sub_div_strip hp r).quasiMeasurePreserving.ae h
  refine hae.mono fun u hu ↦ ?_
  have hshift := (isHilbertFrame_zibulskiZeeviColsLp_add_int_div_right g hp q u.1
    (u.2 - (r : ℝ) / p) (r : ℤ) A B).mpr hu
  simpa only [Int.cast_natCast, sub_add_cancel] using hshift

private lemma memWienerShiftSpace_translate {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (a : ℝ) :
    MemWienerShiftSpace (translateFun a g) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let k₀ : ℤ := ⌊a⌋; let frac : ℝ := a - (k₀ : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Int.floor_le a)
  have hfrac1 : frac < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  refine memWienerShiftSpace_iff.mpr ⟨by
      rw [show translateFun a g = g ∘ (fun x : ℝ ↦ x - a) from
        funext fun _ ↦ translateFun_apply a g _]
      exact hmeas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume a).quasiMeasurePreserving,
    fun k ↦ w (k - k₀) + w (k - k₀ - 1), fun _ ↦ add_nonneg (hw0 _) (hw0 _),
    ((Equiv.subRight k₀).summable_iff.mpr hwsum).add
      ((Equiv.subRight (k₀ + 1)).summable_iff.mpr hwsum |>.congr fun _ ↦ by simp [sub_sub]),
    fun k x hx ↦ ?_⟩
  rw [translateFun_apply]
  by_cases hle : frac ≤ x
  · rw [show x + (k : ℝ) - a = (x - frac) + ((k - k₀ : ℤ) : ℝ) by dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀) (x - frac) ⟨sub_nonneg.mpr hle, by linarith [hx.2]⟩).trans
      (le_add_of_nonneg_right (hw0 _))
  · rw [show x + (k : ℝ) - a = (x - frac + 1) + ((k - k₀ - 1 : ℤ) : ℝ) by
      dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀ - 1) (x - frac + 1) ⟨by linarith [hx.1], by linarith⟩).trans
      (le_add_of_nonneg_left (hw0 _))

/-- Wiener-space compatibility: for `g ∈ W(L∞, ℓ¹)`, `zibulskiZeeviMatrixLp (hg.memLp_two.toLp g)`
agrees `unitSquareMeasure`-almost everywhere with the pointwise matrix `zibulskiZeeviMatrix g`. -/
theorem zibulskiZeeviMatrixLp_toLp_ae_eq {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (p q : ℕ) :
    (fun u : ℝ × ℝ ↦ zibulskiZeeviMatrixLp (hg.memLp_two.toLp g) p q u.1 u.2) =ᵐ[unitSquareMeasure]
      fun u : ℝ × ℝ ↦ zibulskiZeeviMatrix g p q u.1 u.2 := by
  have hIco : ∀ᵐ u ∂unitSquareMeasure, u.1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [unitSquareMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ico)
  have htr : ∀ (s : Fin q) (r : Fin p), ∀ᵐ u ∂unitSquareMeasure,
      zakTransformLpFun (translateLp (((p : ℝ) / q) * s) (hg.memLp_two.toLp g))
        u.1 (u.2 + (r : ℝ) / p) =
      zakTransform g (u.1 - ((p : ℝ) / q) * s) (u.2 + (r : ℝ) / p) := fun s r ↦ by
    let g_s : ℝ → ℂ := translateFun (((p : ℝ) / q) * s) g
    have hg_s : MemWienerShiftSpace g_s := memWienerShiftSpace_translate hg (((p : ℝ) / q) * s)
    have htr_eq : translateLp (((p : ℝ) / q) * s) (hg.memLp_two.toLp g) =
        hg_s.memLp_two.toLp g_s :=
      Lp.ext ((coeFn_translateLp_toLp (((p : ℝ) / q) * s) hg.memLp_two).trans
        hg_s.memLp_two.coeFn_toLp.symm)
    have hae := (measurePreserving_id_prod_fract_add r).quasiMeasurePreserving.ae_eq_comp
      (coeFn_zakTransformLp_toLp hg_s)
    filter_upwards [hIco, hae] with u hu1 hu2
    rw [htr_eq, zakTransformLpFun_apply, Int.floor_eq_zero_iff.mpr hu1, Int.fract_eq_self.mpr hu1]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      Function.comp_apply] at hu2 ⊢
    rw [hu2, ← zakTransform_add_int_right g_s u.1 (Int.fract (u.2 + (r : ℝ) / p))
        ⌊u.2 + (r : ℝ) / p⌋,
      show Int.fract (u.2 + (r : ℝ) / p) + (⌊u.2 + (r : ℝ) / p⌋ : ℝ) =
        u.2 + (r : ℝ) / p by rw [Int.fract_add_floor],
      zakTransform_translateFun]
  have hall : ∀ᵐ u ∂unitSquareMeasure, ∀ (s : Fin q) (r : Fin p),
      zakTransformLpFun (translateLp (((p : ℝ) / q) * s) (hg.memLp_two.toLp g))
        u.1 (u.2 + (r : ℝ) / p) =
      zakTransform g (u.1 - ((p : ℝ) / q) * s) (u.2 + (r : ℝ) / p) :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun r ↦ htr s r
  filter_upwards [hall] with u hu
  ext s r
  rw [zibulskiZeeviMatrixLp_apply, zibulskiZeeviMatrix_apply]
  exact hu s r

/-- Wiener-space compatibility: for `g ∈ W(L∞, ℓ¹)`, `zibulskiZeeviColsLp (hg.memLp_two.toLp g)`
agrees `unitSquareMeasure`-a.e. with `p ^ (-(1 / 2 : ℝ)) • zibulskiZeeviMatrix g`. -/
theorem zibulskiZeeviColsLp_toLp_ae_eq {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (p q : ℕ) :
    ∀ᵐ u ∂unitSquareMeasure, ∀ (s : Fin q) (r : Fin p),
      zibulskiZeeviColsLp (hg.memLp_two.toLp g) p q u.1 u.2 s r =
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * zibulskiZeeviMatrix g p q u.1 u.2 s r :=
  (zibulskiZeeviMatrixLp_toLp_ae_eq hg p q).mono fun _ hu s r ↦ by
    have h := congrFun (congrFun hu s) r
    simpa only [zibulskiZeeviColsLp_eq_smul_matrix] using congrArg
      ((((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ·) h

/-- Pointwise equivalence between `IsHilbertFrame ℂ` of `p ^ (-1/2)`-normalized columns of a
matrix `M : Matrix (Fin q) (Fin p) ℂ` and the `p`-scaled quadratic form bounds `(p A, p B)` on
`Fin p → ℂ`. -/
theorem isHilbertFrame_zibulskiZeeviColsLp_iff_quadForm {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin q) (Fin p) ℂ) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (fun s : Fin q ↦ WithLp.toLp 2 fun r : Fin p ↦
          (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * M s r) A B ↔
      0 < A ∧ A ≤ B ∧ ∀ v : Fin p → ℂ,
        ((p : ℝ) * A) * (∑ r : Fin p, ‖v r‖ ^ 2) ≤
          ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2 ∧
        ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2 ≤
          ((p : ℝ) * B) * (∑ r : Fin p, ‖v r‖ ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_inv : (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (p : ℝ) := by
    rw [← Real.rpow_add hp_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  simp only [InnerProductSpace.isHilbertFrame_iff, Summable.of_finite, true_and, tsum_fintype]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hinner : ∀ (v : EuclideanSpace ℂ (Fin p)) (s : Fin q),
      ‖⟪WithLp.toLp 2 (fun r : Fin p ↦ (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * M s r), v⟫_ℂ‖ ^ 2 =
        (1 / (p : ℝ)) * ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2 := fun v s ↦ by
    rw [PiLp.inner_apply]
    have hterm : (∑ r : Fin p, ⟪(((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * M s r, v r⟫_ℂ) =
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ r : Fin p, star (M s r) * v r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_ofReal]; ring
    rw [hterm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _), mul_pow, sq, hp_inv]
  constructor
  · intro h v
    have hv := h (WithLp.toLp 2 v)
    have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ r : Fin p, ‖v r‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)
    simp_rw [hinner, ← Finset.mul_sum, hnorm] at hv
    refine ⟨?_, ?_⟩
    · calc (p : ℝ) * A * ∑ r : Fin p, ‖v r‖ ^ 2 =
            (p : ℝ) * (A * ∑ r : Fin p, ‖v r‖ ^ 2) := by ring
        _ ≤ (p : ℝ) * ((1 / (p : ℝ)) * ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv.1 hp_pos.le
        _ = ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2 := by field_simp [hp_pos.ne']
    · calc ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2
          = (p : ℝ) * ((1 / (p : ℝ)) * ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2) := by
            field_simp [hp_pos.ne']
        _ ≤ (p : ℝ) * (B * ∑ r : Fin p, ‖v r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv.2 hp_pos.le
        _ = (p : ℝ) * B * ∑ r : Fin p, ‖v r‖ ^ 2 := by ring
  · intro h x
    have hx := h (fun r ↦ x r)
    have hnorm : ‖x‖ ^ 2 = ∑ r : Fin p, ‖x r‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    simp_rw [hinner, ← Finset.mul_sum, hnorm]
    refine ⟨?_, ?_⟩
    · calc A * ∑ r : Fin p, ‖x r‖ ^ 2
          = (1 / (p : ℝ)) * ((p : ℝ) * A * ∑ r : Fin p, ‖x r‖ ^ 2) := by field_simp [hp_pos.ne']
        _ ≤ (1 / (p : ℝ)) * ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * x r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hx.1 (one_div_nonneg.mpr hp_pos.le)
    · calc (1 / (p : ℝ)) * ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * x r‖ ^ 2
          ≤ (1 / (p : ℝ)) * ((p : ℝ) * B * ∑ r : Fin p, ‖x r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hx.2 (one_div_nonneg.mpr hp_pos.le)
        _ = B * ∑ r : Fin p, ‖x r‖ ^ 2 := by field_simp [hp_pos.ne']

/-- Finite-dimensional equivalence: the columns of `zibulskiZeeviMatrixLp g p q t x` span
`EuclideanSpace ℂ (Fin p)` (i.e. form a frame for some `0 < A ≤ B`) if and only if
`zibulskiZeeviMatrixLp g p q t x` has full column rank `p`. -/
theorem isHilbertFrame_zibulskiZeeviColsLp_iff_rank (g : Lp ℂ 2 (volume : Measure ℝ))
    {p : ℕ} (hp : 0 < p) (q : ℕ) (t x : ℝ) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q t x) A B) ↔
      (zibulskiZeeviMatrixLp g p q t x).rank = p := by
  let M := zibulskiZeeviMatrixLp g p q t x
  let cols : Fin q → EuclideanSpace ℂ (Fin p) := zibulskiZeeviColsLp g p q t x
  let S : Set (Fin p → ℂ) := {v : Fin p → ℂ | ∑ r : Fin p, ‖v r‖ ^ 2 = 1}
  let ψ : (Fin p → ℂ) → ℝ := fun v ↦ ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    have hsub : S ⊆ Metric.closedBall (0 : Fin p → ℂ) 1 := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro r
      have hle : ‖v r‖ ^ 2 ≤ 1 := hv ▸ Finset.single_le_sum
        (f := fun r' : Fin p ↦ ‖v r'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
      nlinarith [norm_nonneg (v r)]
    exact (isCompact_closedBall (0 : Fin p → ℂ) 1).of_isClosed_subset hclosed hsub
  have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, hp⟩ 1, by
    dsimp only [S]; rw [Set.mem_ofPred_eq, Finset.sum_eq_single ⟨0, hp⟩
      (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp⟩
  have hψ_cont : Continuous ψ := by fun_prop
  have hrank_iff : M.rank = p ↔ ∀ v ∈ S, 0 < ψ v := by
    have hrank_inj : M.rank = p ↔ Function.Injective M.mulVecLin := by
      have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
      rw [← Matrix.finrank_range_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      omega
    rw [hrank_inj]
    constructor
    · intro hinj v hv
      have hv_ne : (fun r ↦ star (v r)) ≠ 0 := fun h0 ↦ by
        have hv0 : ∀ r, v r = 0 := fun r ↦ by
          simpa using congrFun h0 r
        simp [S, hv0] at hv
      have hAv : M.mulVecLin (fun r ↦ star (v r)) ≠ 0 := fun h0 ↦
        hv_ne (hinj (h0.trans (map_zero M.mulVecLin).symm))
      have hex : ∃ s : Fin q, ∑ r : Fin p, M s r * star (v r) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hAv (funext fun s ↦ by
          simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
            using hall s)
      obtain ⟨s₀, hs₀⟩ := hex
      have hpos : 0 < ‖∑ r : Fin p, star (M s₀ r) * v r‖ ^ 2 := by
        refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
        rw [show (∑ r : Fin p, star (M s₀ r) * v r) = star (∑ r : Fin p, M s₀ r * star (v r)) by
          rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star, mul_comm]]
        exact star_ne_zero.mpr hs₀
      exact hpos.trans_le (Finset.single_le_sum
        (f := fun s : Fin q ↦ ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s₀))
    · intro hpos
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hw_ne
      have hnorm_pos : 0 < ∑ r : Fin p, ‖w r‖ ^ 2 := by
        have hex : ∃ r : Fin p, w r ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨r₀, hr₀⟩ := hex
        exact (sq_pos_of_pos (norm_pos_iff.mpr hr₀)).trans_le
          (Finset.single_le_sum (f := fun r : Fin p ↦ ‖w r‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
      let c : ℝ := Real.sqrt (∑ r : Fin p, ‖w r‖ ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hnorm_pos
      let v : Fin p → ℂ := fun r ↦ star (w r) / (c : ℂ)
      have hv_S : v ∈ S := by
        dsimp only [S, v]; rw [Set.mem_ofPred_eq]
        simp_rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hnorm_pos.le, div_self hnorm_pos.ne']
      have hzero : ψ v = 0 := Finset.sum_eq_zero fun s _ ↦ by
        have hws : ∑ r : Fin p, M s r * w r = 0 := by
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
            congrFun (LinearMap.mem_ker.mp hw) s
        have hsum0 : ∑ r : Fin p, star (M s r) * v r = 0 := by
          calc ∑ r : Fin p, star (M s r) * v r
              = star (∑ r : Fin p, M s r * w r) / (c : ℂ) := by
                rw [star_sum, Finset.sum_div]
                exact Finset.sum_congr rfl fun r _ ↦ by
                  simp only [v, star_mul, mul_div_assoc]; ring
            _ = 0 := by rw [hws, star_zero, zero_div]
        rw [hsum0, norm_zero, zero_pow two_ne_zero]
      linarith [hpos v hv_S]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  constructor
  · rintro ⟨A, B, hframe⟩
    have hqf := (isHilbertFrame_zibulskiZeeviColsLp_iff_quadForm hp M A B).mp hframe
    exact hrank_iff.mpr fun v hv ↦ by
      have hv_ge := (hqf.2.2 v).1; rw [hv, mul_one] at hv_ge
      exact (mul_pos hp_pos hqf.1).trans_le hv_ge
  · intro hrank
    obtain ⟨v_min, hv_min, hmin⟩ := hS_compact.exists_isMinOn hS_ne hψ_cont.continuousOn
    obtain ⟨v_max, _, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hψ_cont.continuousOn
    have hmin_pos : 0 < ψ v_min := hrank_iff.mp hrank v_min hv_min
    have hle_max : ψ v_min ≤ ψ v_max := hmax hv_min
    refine ⟨ψ v_min / (p : ℝ), ψ v_max / (p : ℝ),
      (isHilbertFrame_zibulskiZeeviColsLp_iff_quadForm hp M (ψ v_min / p) (ψ v_max / p)).mpr
        ⟨div_pos hmin_pos hp_pos, div_le_div_of_nonneg_right hle_max hp_pos.le, fun v ↦ ?_⟩⟩
    rw [mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ hp_pos.ne']
    by_cases hv : ∑ r : Fin p, ‖v r‖ ^ 2 = 0
    · have hv0 : ∀ r : Fin p, v r = 0 := fun r ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hv r (Finset.mem_univ r)))
      simp [ψ, hv0]
    · have hv_pos : 0 < ∑ r : Fin p, ‖v r‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv)
      let normv : ℝ := Real.sqrt (∑ r : Fin p, ‖v r‖ ^ 2)
      have hnv_pos : 0 < normv := Real.sqrt_pos.mpr hv_pos
      let v' : Fin p → ℂ := fun r ↦ v r / (normv : ℂ)
      have hv'_S : v' ∈ S := by
        dsimp only [S, v']; rw [Set.mem_ofPred_eq]
        simp_rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le, div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
      have hscale : ∑ s : Fin q, ‖∑ r : Fin p, star (M s r) * v r‖ ^ 2 =
          (∑ r : Fin p, ‖v r‖ ^ 2) * ψ v' := by
        simp only [ψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hpull : ∑ r : Fin p, star (M s r) * v' r =
            (∑ r : Fin p, star (M s r) * v r) / (normv : ℂ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [v', mul_div_assoc]
        rw [hpull, norm_div, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le, div_pow,
          Real.sq_sqrt hv_pos.le, mul_div_cancel₀ _ hv_pos.ne']
      rw [hscale, mul_comm (∑ r : Fin p, ‖v r‖ ^ 2)]
      exact ⟨mul_le_mul_of_nonneg_right (hmin hv'_S) hv_pos.le,
        mul_le_mul_of_nonneg_right (hmax hv'_S) hv_pos.le⟩

/-! ### 3. Zak-domain fiber vector and `L²` fiberization -/

/-- The `EuclideanSpace ℂ (Fin p)` Zak fiber vector of `f : Lp ℂ 2 (volume : Measure ℝ)` at
`(t, x)`, with `r`-th coordinate `zakTransformLpFun f t (x + r / p)`. -/
def zakStripVec (p : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) :
    EuclideanSpace ℂ (Fin p) :=
  WithLp.toLp 2 fun r : Fin p ↦ zakTransformLpFun f t (x + (r : ℝ) / p)

/-- Definitional equation for `Gabor.zakStripVec`. -/
theorem zakStripVec_def (p : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) (t x : ℝ) :
    zakStripVec p f t x =
      WithLp.toLp 2 fun r : Fin p ↦ zakTransformLpFun f t (x + (r : ℝ) / p) := by rfl

/-- Coordinate evaluation formula for `Gabor.zakStripVec`. -/
@[simp, grind =] theorem zakStripVec_apply (p : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (t x : ℝ) (r : Fin p) :
    zakStripVec p f t x r = zakTransformLpFun f t (x + (r : ℝ) / p) := by rfl

/-- On the fundamental strip `[0, 1) × [0, 1 / p)`, `zakStripVec p f` agrees coordinatewise
with `(zakTransformLp f : ℝ × ℝ → ℂ)`. -/
theorem zakStripVec_apply_of_mem_strip {p : ℕ} (hp : 0 < p)
    (f : Lp ℂ 2 (volume : Measure ℝ)) {t x : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (0 : ℝ) (1 / (p : ℝ))) (r : Fin p) :
    zakStripVec p f t x r = (zakTransformLp f : ℝ × ℝ → ℂ) (t, x + (r : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hr_mem : x + (r : ℝ) / (p : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨add_nonneg hx.1 (div_nonneg (Nat.cast_nonneg _) hp_pos.le), ?_⟩
    have hr1 : ((r : ℕ) + 1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast r.isLt)
    have hlt : x + (r : ℝ) / (p : ℝ) < ((r : ℕ) + 1 : ℝ) / (p : ℝ) := by
      rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
        field_simp [hp_pos.ne']; ring]
      linarith [hx.2]
    exact hlt.trans_le hr1
  rw [zakStripVec_apply, zakTransformLpFun_eq_of_mem_unitSquare f ht hr_mem]

private lemma memLp_zakTransformLp_strip {p : ℕ} (hp : 0 < p) (f : Lp ℂ 2 (volume : Measure ℝ))
    (r : Fin p) :
    MemLp (fun u : ℝ × ℝ ↦ (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ))) 2
      (zakStripMeasure p) :=
  ((Lp.memLp (zakTransformLp f)).mono_measure
    (stripSliceMeasure_le_unitSquare hp r)).comp_measurePreserving
    (measurePreserving_add_div_strip hp r)

private lemma memLp_zakStripVec_coord {p : ℕ} (hp : 0 < p) (f : Lp ℂ 2 (volume : Measure ℝ))
    (r : Fin p) :
    MemLp (fun u : ℝ × ℝ ↦ zakStripVec p f u.1 u.2 r) 2 (zakStripMeasure p) := by
  have hmem : ∀ᵐ u ∂(zakStripMeasure p),
      u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    rw [zakStripMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  exact (memLp_zakTransformLp_strip hp f r).ae_eq (hmem.mono fun u hu ↦
    (zakStripVec_apply_of_mem_strip hp f hu.1 hu.2 r).symm)

/-- Joint strong measurability of `(t, x) ↦ zakStripVec p f t x` on `ℝ × ℝ`. -/
theorem stronglyMeasurable_zakStripVec (p : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    StronglyMeasurable (fun u : ℝ × ℝ ↦ zakStripVec p f u.1 u.2) := by
  have hpi : Measurable (fun (u : ℝ × ℝ) (r : Fin p) ↦
      zakTransformLpFun f u.1 (u.2 + (r : ℝ) / p)) :=
    measurable_pi_iff.mpr fun r ↦
      ((stronglyMeasurable_zakTransformLpFun f).comp_measurable
        (measurable_fst.prodMk (measurable_snd.add_const _))).measurable
  exact (PiLp.continuous_toLp 2 fun _ : Fin p ↦ ℂ).comp_stronglyMeasurable hpi.stronglyMeasurable

/-- Parseval identity on the strip `[0, 1) × [0, 1 / p)`:
`‖f‖ ^ 2 = ∫ u, ‖zakStripVec p f u.1 u.2‖ ^ 2 ∂(zakStripMeasure p)` for every `f ∈ L²(ℝ, ℂ)`. -/
theorem norm_sq_eq_integral_zakStripVec {p : ℕ} (hp : 0 < p) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ u : ℝ × ℝ, ‖zakStripVec p f u.1 u.2‖ ^ 2 ∂(zakStripMeasure p) := by
  have hnorm : ‖f‖ ^ 2 =
      ∫ u : ℝ × ℝ, ‖(zakTransformLp f : ℝ × ℝ → ℂ) u‖ ^ 2 ∂unitSquareMeasure := by
    rw [← zakTransformLp.norm_map f]
    have h := congrArg (RCLike.re (K := ℂ))
      (L2.inner_def (f := zakTransformLp f) (g := zakTransformLp f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at h
    simpa only [inner_self_eq_norm_sq] using h
  rw [hnorm, integral_unitSquare_eq_sum_strip hp (Lp.memLp (zakTransformLp f)).norm.integrable_sq]
  have hmem : ∀ᵐ u ∂(zakStripMeasure p),
      u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    rw [zakStripMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  refine integral_congr_ae (hmem.mono fun u hu ↦ ?_)
  dsimp only; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [zakStripVec_apply_of_mem_strip hp f hu.1 hu.2 r]

/-- Integrability of `‖zakStripVec p f‖ ^ 2` with respect to `zakStripMeasure p`. -/
theorem integrable_zakStripVec_norm_sq {p : ℕ} (hp : 0 < p)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun u : ℝ × ℝ ↦ ‖zakStripVec p f u.1 u.2‖ ^ 2) (zakStripMeasure p) := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    (memLp_zakStripVec_coord hp f r).norm.integrable_sq

private lemma inner_gaborSystemLp_rat_one_eq_integral_strip {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) (s : Fin q) (n m : ℤ) :
    ⟪gaborSystemLp g ((p : ℝ) / q) 1 ((s : ℤ) + (q : ℤ) * n, m), f⟫_ℂ =
      ∫ u : ℝ × ℝ, stripPhase p n m u * ((((p : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ)
        ∂(zakStripMeasure p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let g_s : Lp ℂ 2 (volume : Measure ℝ) := translateLp (((p : ℝ) / q) * s) g
  have hatom : gaborSystemLp g ((p : ℝ) / q) 1 ((s : ℤ) + (q : ℤ) * n, m) =
      timeFreqShiftLp (((p : ℤ) * n : ℤ) : ℝ) (m : ℝ) g_s := by
    simp only [gaborSystemLp_apply, one_mul, timeFreqShiftLp_apply, g_s, ← translateLp_add]
    rw [show ((p : ℝ) / (q : ℝ)) * (((s : ℤ) + (q : ℤ) * n : ℤ) : ℝ) =
      (((p : ℤ) * n : ℤ) : ℝ) + ((p : ℝ) / (q : ℝ)) * (s : ℝ) by
        push_cast; field_simp [hqR]; ring]
  rw [hatom, ← zakTransformLp.inner_map_map, L2.inner_def]
  have hae_integrand : (fun u : ℝ × ℝ ↦
        ⟪zakTransformLp (timeFreqShiftLp (((p : ℤ) * n : ℤ) : ℝ) (m : ℝ) g_s) u,
          zakTransformLp f u⟫_ℂ) =ᵐ[unitSquareMeasure]
      fun u : ℝ × ℝ ↦ stripPhase p n m u *
        (star (zakTransformLp g_s u) * zakTransformLp f u) := by
    filter_upwards [coeFn_zakTransformLp_timeFreqShiftLp_int ((p : ℤ) * n) m g_s] with u hu
    rw [hu, RCLike.inner_apply, map_mul, ← Complex.exp_conj, stripPhase]
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast,
      map_natCast, Int.cast_mul, Int.cast_natCast, ← Complex.star_def]
    rw [show 2 * (Real.pi : ℂ) * -Complex.I *
          ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I *
          ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ))) by ring]; ring
  have hint : Integrable (fun u : ℝ × ℝ ↦
      stripPhase p n m u * (star (zakTransformLp g_s u) * zakTransformLp f u))
      unitSquareMeasure :=
    (L2.integrable_inner (zakTransformLp (timeFreqShiftLp (((p : ℤ) * n : ℤ) : ℝ) (m : ℝ) g_s))
      (zakTransformLp f)).congr hae_integrand
  rw [integral_congr_ae hae_integrand, integral_unitSquare_eq_sum_strip hp hint]
  have hmem : ∀ᵐ u ∂(zakStripMeasure p),
      u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    rw [zakStripMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  refine integral_congr_ae (hmem.mono fun u hu ↦ ?_)
  dsimp only
  have hexp : ∀ r : Fin p,
      stripPhase p n m (u.1, u.2 + (r : ℝ) / (p : ℝ)) = stripPhase p n m u := fun r ↦ by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [stripPhase]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I *
        ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * ((u.2 + (r : ℝ) / (p : ℝ) : ℝ) : ℂ))) =
        -(2 * (Real.pi : ℂ) * Complex.I *
          ((m : ℂ) * (u.1 : ℂ) - (p : ℂ) * (n : ℂ) * (u.2 : ℂ))) +
          (((n * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
        push_cast; field_simp [hpC]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hprod : (((p : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ =
      ∑ r : Fin p, star ((zakTransformLp g_s : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ))) *
        (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ)) := by
    rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, zibulskiZeeviColsLp_apply_of_mem_strip g hp q hu.1 hu.2 s r,
      zakStripVec_apply_of_mem_strip hp f hu.1 hu.2 r, Complex.star_def, map_mul,
      Complex.conj_ofReal, ← Complex.star_def]
    rw [show (((p : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p) *
          ((((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            star ((zakTransformLp g_s : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p)))) =
        ((((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          (star ((zakTransformLp g_s : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p)) *
            (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p)) by push_cast; ring,
      ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  calc ∑ r : Fin p, stripPhase p n m (u.1, u.2 + (r : ℝ) / p) *
          (star ((zakTransformLp g_s : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p)) *
            (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p))
      = stripPhase p n m u * ∑ r : Fin p,
          star ((zakTransformLp g_s : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p)) *
            (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hexp r]
    _ = stripPhase p n m u * ((((p : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ) := by
        rw [← hprod]

/-- `L²` Zibulski–Zeevi fiberization: whenever the fiber inner-product functions
`u ↦ ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ` lie in
`L²(zakStripMeasure p)` for every `s : Fin q`, the squared Gabor analysis sum equals the
integral of `∑ s, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2`. -/
theorem hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g f : Lp ℂ 2 (volume : Measure ℝ))
    (hmem : ∀ s : Fin q, MemLp (fun u : ℝ × ℝ ↦
      ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ) 2 (zakStripMeasure p)) :
    HasSum (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp g ((p : ℝ) / q) 1 km, f⟫_ℂ‖ ^ 2)
      (∫ u : ℝ × ℝ, ∑ s : Fin q,
        ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
        ∂(zakStripMeasure p)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let W : Fin q → ℝ × ℝ → ℂ := fun s u ↦
    (((p : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ
  have hW_memLp : ∀ s : Fin q, MemLp (W s) 2 (zakStripMeasure p) := fun s ↦
    (hmem s).const_mul _
  let e : (Fin q × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
    { toFun := fun snm ↦ ((snm.1 : ℤ) + (q : ℤ) * snm.2.1, snm.2.2)
      invFun := fun km ↦
        (⟨(km.1 % (q : ℤ)).toNat, by
          have h1 := Int.emod_nonneg km.1 (Int.natCast_ne_zero.mpr hq.ne')
          have h2 := Int.emod_lt_of_pos km.1 (Int.natCast_pos.mpr hq)
          omega⟩, (km.1 / (q : ℤ), km.2))
      left_inv := fun ⟨⟨s, hs⟩, n, m⟩ ↦ by
        ext
        · simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg s)
            (Int.ofNat_lt.mpr hs), Int.toNat_natCast]
        · simp only [Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr hq.ne'),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg s) (Int.ofNat_lt.mpr hs), zero_add]
        · rfl
      right_inv := fun ⟨k, m⟩ ↦ by
        ext
        · dsimp only
          have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hq.ne')
          rw [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]
        · rfl }
  have hW_norm : ∀ s : Fin q,
      (1 / (p : ℝ)) * ∫ u : ℝ × ℝ, ‖W s u‖ ^ 2 ∂(zakStripMeasure p) =
        ∫ u : ℝ × ℝ, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
          ∂(zakStripMeasure p) := fun s ↦ by
    have hsq : ∀ u : ℝ × ℝ,
        ‖W s u‖ ^ 2 = (p : ℝ) *
          ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2 := fun u ↦ by
      rw [show W s u = _ from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
        Real.rpow_one]
    simp_rw [hsq, integral_const_mul]
    field_simp [hp_pos.ne']
  have hsum_s : ∀ s : Fin q, HasSum (fun nm : ℤ × ℤ ↦
        ‖⟪gaborSystemLp g ((p : ℝ) / q) 1 (e (s, nm)), f⟫_ℂ‖ ^ 2)
      (∫ u : ℝ × ℝ, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
        ∂(zakStripMeasure p)) := fun s ↦ by
    rw [← hW_norm s]
    simpa only [e, Equiv.coe_fn_mk, inner_gaborSystemLp_rat_one_eq_integral_strip hp hq g f s] using
      parseval_strip hp (hW_memLp s)
  have hsum_prod : HasSum (fun snm : Fin q × (ℤ × ℤ) ↦
        ‖⟪gaborSystemLp g ((p : ℝ) / q) 1 (e snm), f⟫_ℂ‖ ^ 2)
      (∑ s : Fin q, ∫ u : ℝ × ℝ,
        ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
        ∂(zakStripMeasure p)) := by
    have hsum_f : Summable (fun snm : Fin q × (ℤ × ℤ) ↦
        ‖⟪gaborSystemLp g ((p : ℝ) / q) 1 (e snm), f⟫_ℂ‖ ^ 2) :=
      (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
        ⟨fun s ↦ (hsum_s s).summable, Summable.of_finite⟩
    have heq : ∑' snm : Fin q × (ℤ × ℤ),
        ‖⟪gaborSystemLp g ((p : ℝ) / q) 1 (e snm), f⟫_ℂ‖ ^ 2 =
        ∑ s : Fin q, ∫ u : ℝ × ℝ,
          ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
          ∂(zakStripMeasure p) := by
      rw [hsum_f.tsum_prod, tsum_fintype]
      exact Finset.sum_congr rfl fun s _ ↦ (hsum_s s).tsum_eq
    exact heq ▸ hsum_f.hasSum
  have hrhs : (∑ s : Fin q, ∫ u : ℝ × ℝ,
        ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
        ∂(zakStripMeasure p)) =
      ∫ u : ℝ × ℝ, ∑ s : Fin q,
        ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
        ∂(zakStripMeasure p) :=
    (integral_finsetSum Finset.univ fun s _ ↦ (hmem s).norm.integrable_sq).symm
  rw [← hrhs]
  exact e.hasSum_iff.mp hsum_prod

end Gabor
