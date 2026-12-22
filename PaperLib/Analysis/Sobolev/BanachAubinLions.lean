module

public import PaperLib.Analysis.Sobolev.AubinLions
public import PaperLib.Analysis.Sobolev.Compactness
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Banach-Space Aubin--Lions--Simon Parabolic Compactness

Generalizes Hilbert-space Aubin--Lions compactness (`p = q = 2`) to real Banach triple embeddings
`X₀ → X₁ → X₂` with `1 ≤ p < ∞` and `1 < q ≤ ∞`, establishes the three-dimensional ball embedding
`H^1(B_R) ⋐ L^2(B_R) ↪ (W^{1,r}_0(B_R))^*` (`6/5 ≤ r < ∞`), proves space-time `L^2` and Hölder
`L^p` interpolation bridges, and records positive and negative sharpness witnesses.

## Main declarations

* `TauCeti.steklovLp`, `TauCeti.steklovLp_def`, `TauCeti.coeFn_steklovLp`,
  `TauCeti.norm_steklovLp_apply_le`, `TauCeti.norm_steklovLp_le`, `TauCeti.compLp_steklovLp`,
  `TauCeti.isCompactOperator_steklovLp_comp_compLpL`: Steklov--Bochner averaging on `L^p((a,b);X)`.
* `TauCeti.hasWeakLineDerivOn_Ioo_of_integral_deriv_smul`,
  `TauCeti.exists_ae_eq_add_intervalIntegral_of_integral_deriv_smul`: Distributional-to-antideriv.
* `TauCeti.exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral`,
  `TauCeti.exists_subseq_tendsto_compLp_of_hasWeakLineDerivOn`,
  `TauCeti.exists_subseq_tendsto_compLp_of_integral_deriv_smul`: Banach Aubin--Lions compactness.
* `TauCeti.W1p0.toL2EmbeddingL`,
  `TauCeti.W1p0.toL2EmbeddingL_def`, `TauCeti.W1p0.coeFn_toL2EmbeddingL`,
  `TauCeti.l2ToW1p0DualL`, `TauCeti.l2ToW1p0DualL_def`, `TauCeti.l2ToW1p0DualL_apply`,
  `TauCeti.l2ToW1p0DualL_injective`, `TauCeti.inv_le_inv_two_add_inv_three_of_le`,
  `TauCeti.exists_subseq_tendsto_L2_ball_of_H1_and_dualTimeDeriv`: Ball `H^1 ⋐ L^2 ↪ (W^{1,r}_0)^*`.
* `TauCeti.tendsto_eLpNorm_spaceTime_two_of_tendsto_Lp_Lp`,
  `TauCeti.tendsto_eLpNorm_of_tendsto_eLpNorm_two_of_eLpNorm_le`,
  `TauCeti.tendsto_Lp_of_tendsto_L2_of_eLpNorm_le`: Space-time `L^2` and `L^p` interpolation.
* `TauCeti.exists_nontrivial_banach_aubin_lions_Ioo`,
  `TauCeti.exists_bounded_zero_timeDeriv_no_convergent_subseq_id_L2`: Sharpness witnesses.

## References

* Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz, *Feedback boundary stabilization for the
  Hirota-Satsuma system with time-delay*, arXiv:2408.15705 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Part 1: Steklov--Bochner Time-Averaging on `L^p((a, b); X)` -/

section SteklovLp

private def indicatorConstLpCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : Measure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : X →L[ℝ] Lp X p μ :=
  LinearMap.mkContinuous
    { toFun := indicatorConstLp p hs hμs
      map_add' := fun x y ↦ (indicatorConstLp_add (p := p) (hs := hs) (hμs := hμs) (c := x)
        (c' := y)).symm
      map_smul' := fun r c ↦ by simpa using TauCeti.indicatorConstLp_smul hs hμs r c }
    (μ.real s ^ (1 / p.toReal)) fun c ↦
      (norm_indicatorConstLp_le (p := p) (hs := hs) (hμs := hμs) (c := c)).trans_eq (mul_comm _ _)

private lemma steklovCell_subset_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : k < N) : EvolutionSpace.steklovCell a b N k ⊆ Ioo a b := by
  intro t ht; rw [EvolutionSpace.steklovCell_def] at ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) hNpos
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
  have hk1 : ((k : ℝ) + 1) * ((b - a) / N) ≤ b - a :=
    (mul_le_mul_of_nonneg_right hkN hstep.le).trans_eq (mul_div_cancel₀ _ hNpos.ne')
  exact ⟨by linarith [ht.1, mul_nonneg (Nat.cast_nonneg k) hstep.le], by linarith [ht.2]⟩

private lemma steklovCell_disjoint (a b : ℝ) (N : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (EvolutionSpace.steklovCell a b N j) (EvolutionSpace.steklovCell a b N k) := by
  rw [Set.disjoint_left]; intro t htj htk; rw [EvolutionSpace.steklovCell_def] at htj htk
  rcases le_or_gt b a with hba | hab
  · linarith [htj.1, htj.2, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) (Nat.cast_nonneg N)]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp at htj
  have hstep : 0 < (b - a) / N :=
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [htj.2, htk.1, mul_le_mul_of_nonneg_right hj1 hstep.le]
  · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [htk.2, htj.1, mul_le_mul_of_nonneg_right hk1 hstep.le]

private lemma volume_steklovCell_lt_top (a b : ℝ) (N k : ℕ) :
    volume (EvolutionSpace.steklovCell a b N k) < ∞ :=
  EvolutionSpace.steklovCell_def a b N k ▸ measure_Ioo_lt_top

private lemma volume_real_steklovCell {a b : ℝ} (hab : a < b) (N k : ℕ) :
    volume.real (EvolutionSpace.steklovCell a b N k) = (b - a) / N := by
  have hstep : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg N)
  rw [EvolutionSpace.steklovCell_def, Real.volume_real_Ioo_of_le (by linarith)]; ring

private lemma iUnion_steklovCell_ae_eq_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (⋃ k ∈ Finset.range N, EvolutionSpace.steklovCell a b N k) =ᵐ[volume] Ioo a b := by
  have hsub : (⋃ k ∈ Finset.range N, EvolutionSpace.steklovCell a b N k) ⊆ Ioo a b :=
    iUnion₂_subset fun k hk ↦ steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk)
  let pts : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ a + (k : ℝ) * ((b - a) / N)
  have hdiff : Ioo a b \ (⋃ k ∈ Finset.range N, EvolutionSpace.steklovCell a b N k) ⊆
      (pts : Set ℝ) := fun t ⟨htIoo, htU⟩ ↦ by
    have hstep : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
    set k : ℕ := ⌊(t - a) / ((b - a) / N)⌋₊
    have hq : 0 < (t - a) / ((b - a) / N) := div_pos (sub_pos.mpr htIoo.1) hstep
    have hk_lt_N : k < N := (Nat.floor_lt hq.le).2 <|
      calc (t - a) / ((b - a) / N) < (b - a) / ((b - a) / N) := by gcongr; linarith [htIoo.2]
        _ = N := by field_simp [(sub_pos.mpr hab).ne']
    have hk_le : (k : ℝ) ≤ (t - a) / ((b - a) / N) := Nat.floor_le hq.le
    have hk_lt : (t - a) / ((b - a) / N) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hleft : a + (k : ℝ) * ((b - a) / N) ≤ t := by linarith [(le_div_iff₀ hstep).mp hk_le]
    have hright : t < a + ((k : ℝ) + 1) * ((b - a) / N) := by
      linarith [(div_lt_iff₀ hstep).mp hk_lt]
    rcases hleft.eq_or_lt with heq | hlt
    · exact heq ▸ Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    · exact False.elim (htU (mem_biUnion (Finset.mem_range.mpr hk_lt_N)
        (by rw [EvolutionSpace.steklovCell_def]; exact ⟨hlt, hright⟩)))
  refine ae_eq_set.mpr ⟨?_, measure_mono_null hdiff (pts.finite_toSet.measure_zero volume)⟩
  rw [sdiff_eq_empty.mpr (by simpa using hsub), measure_empty]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Piecewise-constant Steklov--Bochner time-averaging operator on `L^p((a, b); X)`. -/
def steklovLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (N : ℕ) :
    Lp X p (volume.restrict (Ioo a b)) →L[ℝ] Lp X p (volume.restrict (Ioo a b)) :=
  ∑ k ∈ Finset.range N,
    (indicatorConstLpCLM p (EvolutionSpace.measurableSet_steklovCell a b N k)
      (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne).comp
      ((((b - a) / N)⁻¹) • Set.setIntegralLp (𝕜 := ℝ) (EvolutionSpace.steklovCell a b N k)
        (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Unfolding formula for `TauCeti.steklovLp` evaluated at `u` on `a < b` and `0 < N`. -/
@[simp, grind =]
theorem steklovLp_def {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (u : Lp X p (volume.restrict (Ioo a b))) :
    steklovLp p a b N u = ∑ k ∈ Finset.range N,
      indicatorConstLp p (EvolutionSpace.measurableSet_steklovCell a b N k)
        (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne
        (((b - a) / N)⁻¹ • ∫ s in EvolutionSpace.steklovCell a b N k, u s) := by
  simp only [steklovLp, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, Set.setIntegralLp_apply, indicatorConstLpCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Measure.restrict_restrict_of_subset (steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk))]

/-- Pointwise almost-everywhere evaluation of `TauCeti.steklovLp` on `(a, b)`. -/
theorem coeFn_steklovLp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (u : Lp X p (volume.restrict (Ioo a b))) :
    steklovLp p a b N u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ∑ k ∈ Finset.range N,
      (EvolutionSpace.steklovCell a b N k).indicator
        (fun _ ↦ ((b - a) / N)⁻¹ • ∫ s in EvolutionSpace.steklovCell a b N k, u s) t := by
  rw [steklovLp_def hab hN u]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun k ↦
      indicatorConstLp p (EvolutionSpace.measurableSet_steklovCell a b N k)
        (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne
        (((b - a) / N)⁻¹ • ∫ s in EvolutionSpace.steklovCell a b N k, u s),
    ae_all_iff.mpr fun k ↦
      indicatorConstLp_coeFn (p := p) (hs := EvolutionSpace.measurableSet_steklovCell a b N k)
        (hμs := (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne)
        (c := ((b - a) / N)⁻¹ • ∫ s in EvolutionSpace.steklovCell a b N k, u s)] with t hsum hind
  exact hsum.trans (Finset.sum_congr rfl fun k _ ↦ hind k)

/-- Pointwise norm contraction `‖steklovLp p a b N u‖ ≤ ‖u‖` for `1 ≤ p < ∞`. -/
theorem norm_steklovLp_apply_le (hp : p ≠ ∞) (a b : ℝ) (N : ℕ)
    (u : Lp X p (volume.restrict (Ioo a b))) : ‖steklovLp p a b N u‖ ≤ ‖u‖ := by
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Ioo a b) = 0 := by
      rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty]
    rw [show steklovLp p a b N u = 0 from Lp.ext (by simp [h0, EventuallyEq]), norm_zero]
    exact norm_nonneg u
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [steklovLp]
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hdecomp (w : Lp X p (volume.restrict (Ioo a b))) : ‖w‖ ^ p.toReal =
      ∑ k ∈ Finset.range N, ∫ t in EvolutionSpace.steklovCell a b N k, ‖w t‖ ^ p.toReal := by
    have hw_int : IntegrableOn (fun t ↦ ‖w t‖ ^ p.toReal) (Ioo a b) :=
      (Lp.memLp w).integrable_norm_rpow hp0 hp
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp w,
      ← setIntegral_congr_set (iUnion_steklovCell_ae_eq_Ioo hab hN),
      integral_biUnion_finset (Finset.range N)
        (fun k _ ↦ EvolutionSpace.measurableSet_steklovCell a b N k)
        (fun _ _ _ _ hjk ↦ steklovCell_disjoint a b N hjk)
        fun k hk ↦ hw_int.mono_set (steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk))]
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg u) hpr).mp ?_
  rw [hdecomp, hdecomp]; refine Finset.sum_le_sum fun k hk_mem ↦ ?_
  have hk : k < N := Finset.mem_range.mp hk_mem
  set Ik := EvolutionSpace.steklovCell a b N k; set h := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hsub : Ik ⊆ Ioo a b := steklovCell_subset_Ioo hab hN hk
  have hvol : volume.real Ik = h := volume_real_steklovCell hab N k
  have hIk_fin : volume Ik ≠ ∞ := (volume_steklovCell_lt_top a b N k).ne
  have : IsFiniteMeasure (volume.restrict Ik) := isFiniteMeasure_restrict.2 hIk_fin
  have hu_Ik : MemLp u p (volume.restrict Ik) := by
    simpa [Measure.restrict_restrict_of_subset hsub] using (Lp.memLp u).restrict Ik
  have hae_cell : ∀ᵐ t ∂volume.restrict Ik,
      ‖steklovLp p a b N u t‖ ^ p.toReal = ‖h⁻¹ • ∫ s in Ik, u s‖ ^ p.toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (coeFn_steklovLp hab hN u),
      ae_restrict_mem (EvolutionSpace.measurableSet_steklovCell a b N k)] with t hstek ht_k
    rw [hstek, Finset.sum_eq_single k (fun j _ hjk ↦ indicator_of_notMem
        (Set.disjoint_left.mp (steklovCell_disjoint a b N hjk.symm) ht_k) _)
      (fun hk_not ↦ False.elim (hk_not hk_mem)), indicator_of_mem ht_k]
  have hj : ‖∫ s in Ik, u s‖ ^ p.toReal ≤ h ^ (p.toReal - 1) * ∫ s in Ik, ‖u s‖ ^ p.toReal := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _)
      hpr.le).trans <| (Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _)
        (hu_Ik.integral_norm_le_mul_eLpNorm Fact.out) hpr.le).trans_eq ?_
    rw [Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_rpow,
      ← measureReal_def, measureReal_restrict_apply_univ, ← Real.rpow_mul measureReal_nonneg, hvol,
      show (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 by field_simp [hpr.ne'],
      ← Lp.norm_toLp (hf := hu_Ik), ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    exact congrArg _ (integral_congr_ae (hu_Ik.coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs]))
  rw [integral_congr_ae hae_cell, setIntegral_const, hvol, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hh, Real.mul_rpow (inv_nonneg.2 hh.le) (norm_nonneg _), Real.inv_rpow hh.le]
  have hh_pow : h * (h ^ p.toReal)⁻¹ * h ^ (p.toReal - 1) = 1 := by
    have hmul : h * h ^ (p.toReal - 1) = h ^ p.toReal := by
      nth_rw 1 [← Real.rpow_one h]; rw [← Real.rpow_add hh]; ring_nf
    rw [show h * (h ^ p.toReal)⁻¹ * h ^ (p.toReal - 1) =
      (h * h ^ (p.toReal - 1)) * (h ^ p.toReal)⁻¹ by ring,
      hmul, mul_inv_cancel₀ (Real.rpow_pos_of_pos hh _).ne']
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (inv_nonneg.2
    (Real.rpow_nonneg hh.le _))) hh.le).trans_eq (by
      rw [show h * ((h ^ p.toReal)⁻¹ * (h ^ (p.toReal - 1) * ∫ s in Ik, ‖u s‖ ^ p.toReal)) =
        (h * (h ^ p.toReal)⁻¹ * h ^ (p.toReal - 1)) * ∫ s in Ik, ‖u s‖ ^ p.toReal by ring,
        hh_pow, one_mul])

/-- Operator-norm bound `‖steklovLp p a b N‖ ≤ 1` for `1 ≤ p < ∞`. -/
theorem norm_steklovLp_le (hp : p ≠ ∞) (a b : ℝ) (N : ℕ) : ‖steklovLp (X := X) p a b N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_steklovLp_apply_le hp a b N u

/-- Commutation of `steklovLp` with a continuous linear map `T : X →L[ℝ] Y`. -/
theorem compLp_steklovLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (a b : ℝ) (N : ℕ) (u : Lp X p (volume.restrict (Ioo a b))) :
    T.compLp (steklovLp p a b N u) = steklovLp p a b N (T.compLp u) := by
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Ioo a b) = 0 := by
      rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty]
    exact Lp.ext (by simp [h0, EventuallyEq])
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [steklovLp, Finset.range_zero, Finset.sum_empty, zero_apply]
    exact (T.compLpL p (volume.restrict (Ioo a b))).map_zero
  have hN : 0 < N := Nat.pos_of_ne_zero hN0; refine Lp.ext ?_
  filter_upwards [T.coeFn_compLp (steklovLp p a b N u),
    coeFn_steklovLp hab hN u, coeFn_steklovLp hab hN (T.compLp u)] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3, map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub := steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk)
  by_cases htk : t ∈ EvolutionSpace.steklovCell a b N k
  · rw [indicator_of_mem htk, indicator_of_mem htk, map_smul,
      ← T.integral_comp_comm ((Lp.memLp u).integrableOn_of_subset Fact.out hsub
        (volume_steklovCell_lt_top a b N k).ne)]
    exact congrArg (((b - a) / N)⁻¹ • ·) (integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset hsub (T.coeFn_compLp u)).mono fun _ hs ↦ hs.symm))
  · rw [indicator_of_notMem htk, indicator_of_notMem htk, map_zero]

/-- If `ι : X₀ →L[ℝ] X₁` is compact, `(steklovLp p a b N).comp (ι.compLpL p _)` is compact. -/
theorem isCompactOperator_steklovLp_comp_compLpL
    {X₀ X₁ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {ι : X₀ →L[ℝ] X₁} (hι : IsCompactOperator ι) (a b : ℝ) (N : ℕ) :
    IsCompactOperator
      ((steklovLp (X := X₁) p a b N).comp (ι.compLpL p (volume.restrict (Ioo a b)))) := by
  let cellAvg (k : ℕ) : Lp X₀ p (volume.restrict (Ioo a b)) →L[ℝ] X₀ :=
    (((b - a) / N)⁻¹) • Set.setIntegralLp (𝕜 := ℝ) (EvolutionSpace.steklovCell a b N k)
      (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k)
  let cellInd0 (k : ℕ) := indicatorConstLpCLM (X := X₀) p
    (EvolutionSpace.measurableSet_steklovCell a b N k)
    (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne
  let cellInd1 (k : ℕ) := indicatorConstLpCLM (X := X₁) p
    (EvolutionSpace.measurableSet_steklovCell a b N k)
    (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne
  have heq : (steklovLp (X := X₁) p a b N).comp (ι.compLpL p (volume.restrict (Ioo a b))) =
      ∑ k ∈ Finset.range N, (cellInd1 k).comp (ι.comp (cellAvg k)) := by
    ext1 u
    have hstk : steklovLp p a b N u = ∑ k ∈ Finset.range N, cellInd0 k (cellAvg k u) := by
      simp [steklovLp, cellInd0, cellAvg]
    rw [ContinuousLinearMap.comp_apply, show ι.compLpL p (volume.restrict (Ioo a b)) u =
      ι.compLp u from rfl, ← compLp_steklovLp ι a b N u, hstk,
      show ι.compLp (∑ k ∈ Finset.range N, cellInd0 k (cellAvg k u)) =
        ∑ k ∈ Finset.range N, ι.compLp (cellInd0 k (cellAvg k u)) from
        map_sum (ι.compLpL p (volume.restrict (Ioo a b))) _ (Finset.range N)]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Lp.ext ?_
    filter_upwards [ι.coeFn_compLp (cellInd0 k (cellAvg k u)),
      indicatorConstLp_coeFn (p := p) (hs := EvolutionSpace.measurableSet_steklovCell a b N k)
        (hμs := (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne) (c := cellAvg k u),
      indicatorConstLp_coeFn (p := p) (hs := EvolutionSpace.measurableSet_steklovCell a b N k)
        (hμs := (EvolutionSpace.volume_restrict_steklovCell_lt_top a b N k).ne)
        (c := ι (cellAvg k u))] with t ht1 ht2 ht3
    dsimp only [cellInd0, cellInd1, indicatorConstLpCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk] at ht1 ⊢
    rw [ht1, ht2, ht3]; by_cases htk : t ∈ EvolutionSpace.steklovCell a b N k <;> simp [htk]
  rw [heq]
  change _ ∈ compactOperator (RingHom.id ℝ)
    (Lp X₀ p (volume.restrict (Ioo a b))) (Lp X₁ p (volume.restrict (Ioo a b)))
  exact Submodule.sum_mem _ fun k _ ↦ (hι.comp_clm (cellAvg k)).clm_comp (cellInd1 k)

end SteklovLp

/-! ### Part 2: Abstract Banach-Space Aubin--Lions--Simon Compactness -/

section AbstractBanachAubinLions

/-- Distributional-to-weak-derivative bridge on `(a, b)`. -/
theorem hasWeakLineDerivOn_Ioo_of_integral_deriv_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ} {w v : ℝ → X}
    (hw : LocallyIntegrableOn w (Ioo a b) volume) (hv : LocallyIntegrableOn v (Ioo a b) volume)
    (hdist : ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t • w t = -∫ t in Ioo a b, (φ : ℝ → ℝ) t • v t) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w v 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨‹_›, hw, hv, fun φ ↦ ?_⟩
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (w := w) φ 1,
    ← setIntegral_smul_eq_integral_smul (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (w := v) φ]
  simpa using hdist φ

/-- Distributional-to-antiderivative bridge on `(a, b)`: `w =ᵐ c + ∫_a^t v` on `(a, b)`. -/
theorem exists_ae_eq_add_intervalIntegral_of_integral_deriv_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ} {w v : ℝ → X}
    (hw : LocallyIntegrableOn w (Ioo a b) volume) (hv : IntegrableOn v (Ioo a b) volume)
    (hdist : ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t • w t = -∫ t in Ioo a b, (φ : ℝ → ℝ) t • v t) :
    ∃ c : X, w =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in a..t, v s :=
  (hasWeakLineDerivOn_Ioo_of_integral_deriv_smul hw hv.locallyIntegrableOn
    hdist).exists_ae_eq_add_intervalIntegral_left hv

variable {X₀ X₁ X₂ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

private lemma norm_sub_steklovLp_le_of_ae_add_intervalIntegral
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) {w : Lp X₂ p (volume.restrict (Ioo a b))}
    {v : Lp X₂ q (volume.restrict (Ioo a b))} {c : X₂}
    (hw : (w : ℝ → X₂) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in a..t, v s) :
    ‖w - steklovLp p a b N w‖ ≤
      (b - a) ^ (1 / p.toReal) * (((b - a) / N) ^ (1 - 1 / q.toReal) * ‖v‖) := by
  set h : ℝ := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hv_int : IntegrableOn (v : ℝ → X₂) (Ioo a b) volume :=
    (Lp.memLp v).integrableOn_of_subset Fact.out Subset.rfl measure_Ioo_lt_top.ne
  have hv_ii : IntervalIntegrable (v : ℝ → X₂) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hv_int
  let prim : ℝ → X₂ := fun t ↦ c + ∫ s in a..t, v s
  have hprim_diff {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
      prim t - prim s = ∫ r in s..t, v r := by
    have hsub : Ioo a b ⊆ uIcc a b := Ioo_subset_Icc_self.trans Icc_subset_uIcc
    dsimp only [prim]
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
      (hv_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (hsub hs)))
      (hv_ii.mono_set (uIcc_subset_uIcc (hsub hs) (hsub ht)))]; abel
  have hcell_bound {k : ℕ} (hk : k < N) :
      ∀ᵐ t ∂volume.restrict (EvolutionSpace.steklovCell a b N k),
        ‖(w - steklovLp p a b N w) t‖ ≤ h ^ (1 - 1 / q.toReal) * ‖v‖ := by
    set Ik := EvolutionSpace.steklovCell a b N k
    have hsub : Ik ⊆ Ioo a b := steklovCell_subset_Ioo hab hN hk
    have hvol : volume.real Ik = h := volume_real_steklovCell hab N k
    have hIk_fin : volume Ik ≠ ∞ := (volume_steklovCell_lt_top a b N k).ne
    have : IsFiniteMeasure (volume.restrict Ik) := isFiniteMeasure_restrict.2 hIk_fin
    have hw_Ik : (w : ℝ → X₂) =ᵐ[volume.restrict Ik] prim :=
      ae_restrict_of_ae_restrict_of_subset hsub hw
    have hprim_int : IntegrableOn prim Ik volume :=
      ((Lp.memLp w).integrableOn_of_subset Fact.out hsub hIk_fin).congr_fun_ae hw_Ik
    have hv_Ik_mem : MemLp (v : ℝ → X₂) q (volume.restrict Ik) := by
      simpa [Measure.restrict_restrict_of_subset hsub] using (Lp.memLp v).restrict Ik
    have hv_cell_int : ∫ r in Ik, ‖v r‖ ≤ h ^ (1 - 1 / q.toReal) * ‖v‖ := by
      refine (hv_Ik_mem.integral_norm_le_mul_eLpNorm Fact.out).trans ?_
      rw [← ENNReal.toReal_rpow, ← measureReal_def, measureReal_restrict_apply_univ, hvol]
      exact mul_le_mul_of_nonneg_left (Lp.norm_def v ▸ ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))) (Real.rpow_nonneg hh.le _)
    filter_upwards
      [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub w (steklovLp p a b N w)),
      ae_restrict_of_ae_restrict_of_subset hsub (coeFn_steklovLp hab hN w),
      hw_Ik, ae_restrict_mem (EvolutionSpace.measurableSet_steklovCell a b N k)] with
      t hsub_fn hstek hwt ht_k
    rw [hsub_fn, Pi.sub_apply, hwt, hstek, Finset.sum_eq_single k
        (fun j _ hjk ↦ indicator_of_notMem
          (Set.disjoint_left.mp (steklovCell_disjoint a b N hjk.symm) ht_k) _)
        (fun hk_not ↦ False.elim (hk_not (Finset.mem_range.mpr hk))),
      indicator_of_mem ht_k, integral_congr_ae hw_Ik]
    change ‖prim t - h⁻¹ • ∫ s in Ik, prim s‖ ≤ _
    have havg_const : prim t = h⁻¹ • ∫ _ in Ik, prim t := by
      rw [setIntegral_const, hvol, inv_smul_smul₀ hh.ne']
    nth_rw 1 [havg_const]
    rw [← smul_sub, ← integral_sub (integrableOn_const hIk_fin) hprim_int,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    have hpt (s : ℝ) (hs : s ∈ Ik) : ‖prim t - prim s‖ ≤ h ^ (1 - 1 / q.toReal) * ‖v‖ := by
      rw [hprim_diff (hsub hs) (hsub ht_k)]
      have hconv : uIoc s t ⊆ Ik := Ioc_subset_Icc_self.trans fun r hr ↦ by
        dsimp only [Ik] at hs ht_k ⊢; rw [EvolutionSpace.steklovCell_def, mem_Ioo] at hs ht_k ⊢
        exact ⟨lt_of_lt_of_le (lt_min hs.1 ht_k.1) hr.1, lt_of_le_of_lt hr.2 (max_lt hs.2 ht_k.2)⟩
      exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <|
        (setIntegral_mono_set (hv_int.mono_set hsub).norm (.of_forall fun _ ↦ norm_nonneg _)
          hconv.eventuallySubset).trans hv_cell_int
    exact (mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (integrableOn_const hIk_fin |>.sub hprim_int).norm
        (integrableOn_const hIk_fin) (EvolutionSpace.measurableSet_steklovCell a b N k)
        hpt).trans_eq (by rw [setIntegral_const, hvol, smul_eq_mul]))
      (inv_nonneg.2 hh.le)).trans_eq (inv_mul_cancel_left₀ hh.ne' _)
  have hae_all : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖(w - steklovLp p a b N w) t‖ ≤ h ^ (1 - 1 / q.toReal) * ‖v‖ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).2 fun k hk ↦
        (ae_restrict_iff' (EvolutionSpace.measurableSet_steklovCell a b N k)).1
          (hcell_bound (Finset.mem_range.mp hk)),
      (iUnion_steklovCell_ae_eq_Ioo hab hN).symm.subset] with t ht htu htIoo
    rcases mem_iUnion₂.1 (htu htIoo) with ⟨k, hk, htk⟩; exact ht k hk htk
  have hbound := (Lp.memLp (w - steklovLp p a b N w)).norm_toLp_le_measureReal_rpow_mul hp
    measure_Ioo_lt_top.ne hae_all
  rw [Lp.toLp_coeFn, Real.volume_real_Ioo_of_le hab.le] at hbound; simpa only [one_div] using hbound

private lemma norm_compLp_sub_steklovLp_le
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞)
    {ι₁ : X₀ →L[ℝ] X₁} {ι₂ : X₁ →L[ℝ] X₂} {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (hEhr : ∀ x, ‖ι₁ x‖ ≤ η * ‖x‖ + C * ‖ι₂ (ι₁ x)‖)
    {u : Lp X₀ p (volume.restrict (Ioo a b))} {v : Lp X₂ q (volume.restrict (Ioo a b))} {c : X₂}
    (hc : (fun t ↦ ι₂ (ι₁ (u t))) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in a..t, v s) :
    ‖ι₁.compLp u - steklovLp p a b N (ι₁.compLp u)‖ ≤
      η * (2 * ‖u‖) +
        C * ((b - a) ^ (1 / p.toReal) * (((b - a) / N) ^ (1 - 1 / q.toReal) * ‖v‖)) := by
  let z : Lp X₀ p (volume.restrict (Ioo a b)) := u - steklovLp p a b N u
  let w : Lp X₂ p (volume.restrict (Ioo a b)) := (ι₂.comp ι₁).compLp u
  have hz_ι₁ : ι₁.compLp z = ι₁.compLp u - steklovLp p a b N (ι₁.compLp u) :=
    (map_sub (ι₁.compLpL p (volume.restrict (Ioo a b))) u (steklovLp p a b N u)).trans
      (congrArg (ι₁.compLp u - ·) (compLp_steklovLp ι₁ a b N u))
  have hz_ι₂ : (ι₂.comp ι₁).compLp z = w - steklovLp p a b N w :=
    (map_sub ((ι₂.comp ι₁).compLpL p (volume.restrict (Ioo a b))) u (steklovLp p a b N u)).trans
      (congrArg (w - ·) (compLp_steklovLp (ι₂.comp ι₁) a b N u))
  have hLp_ehr : ‖ι₁.compLp z‖ ≤ η * ‖z‖ + C * ‖(ι₂.comp ι₁).compLp z‖ := by
    refine Lp.norm_le_add_of_ae_norm_le hη hC ?_
    filter_upwards [ι₁.coeFn_compLp z, (ι₂.comp ι₁).coeFn_compLp z] with s hs1 hs2
    rw [hs1, hs2, ContinuousLinearMap.comp_apply]; exact hEhr (z s)
  have hz_norm : ‖z‖ ≤ 2 * ‖u‖ := (norm_sub_le _ _).trans <|
    (add_le_add_right (norm_steklovLp_apply_le hp a b N u) _).trans_eq (two_mul _).symm
  have hw_osc : ‖w - steklovLp p a b N w‖ ≤
      (b - a) ^ (1 / p.toReal) * (((b - a) / N) ^ (1 - 1 / q.toReal) * ‖v‖) := by
    refine norm_sub_steklovLp_le_of_ae_add_intervalIntegral (c := c) hp hab hN ?_
    filter_upwards [(ι₂.comp ι₁).coeFn_compLp u, hc] with s hs1 hs2
    rwa [hs1, ContinuousLinearMap.comp_apply]
  rw [← hz_ι₁]; rw [hz_ι₂] at hLp_ehr
  exact hLp_ehr.trans (add_le_add (mul_le_mul_of_nonneg_left hz_norm hη)
    (mul_le_mul_of_nonneg_left hw_osc hC))

/-- **Abstract Banach-space Aubin--Lions--Simon compactness (Bochner antiderivative form).** -/
theorem exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq1 : 1 < q)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))} {v : ℕ → Lp X₂ q (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hanti : ∀ n, ∃ c : X₂,
      (fun t ↦ ι₂ (ι₁ (u n t))) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ s in a..t, v n s) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ p (volume.restrict (Ioo a b))),
      StrictMono φ ∧ Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hS_tb : TotallyBounded (range fun n ↦ ι₁.compLp (u n)) := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    let B₀ : ℝ := max M₀ 1; let B₁ : ℝ := max M₁ 1
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    let η : ℝ := ε / (8 * B₀); have hη : 0 < η := div_pos hε (by positivity)
    have hι₁_lin : IsCompactOperator ι₁.toLinearMap := hι₁
    obtain ⟨C, hC0, hEhrling⟩ := hι₁_lin.exists_norm_le_mul_norm_add_mul_norm hι₂ hη
    let α : ℝ := 1 - 1 / q.toReal
    have hα_pos : 0 < α := by
      rcases eq_or_ne q ∞ with rfl | hq_top
      · simp [α]
      · have hq_gt : (1 : ℝ) < q.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
        exact sub_pos.2 ((div_lt_one (zero_lt_one.trans hq_gt)).2 hq_gt)
    have hrpow : Tendsto (fun N : ℕ ↦ ((b - a) / (N : ℝ)) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [Real.zero_rpow hα_pos.ne'] at hrpow
    have hlim : Tendsto (fun N : ℕ ↦
        C * ((b - a) ^ (1 / p.toReal) * (((b - a) / (N : ℝ)) ^ α * B₁))) atTop (𝓝 0) := by
      simpa using ((hrpow.mul_const B₁).const_mul ((b - a) ^ (1 / p.toReal))).const_mul C
    obtain ⟨N, hN_small, hN_pos⟩ := ((hlim.eventually (gt_mem_nhds
      (show 0 < ε / 4 by positivity))).and (eventually_ge_atTop 1)).exists
    let P : Lp X₀ p (volume.restrict (Ioo a b)) →L[ℝ] Lp X₁ p (volume.restrict (Ioo a b)) :=
      (steklovLp (X := X₁) p a b N).comp (ι₁.compLpL p (volume.restrict (Ioo a b)))
    have hP_tb : TotallyBounded (P '' Metric.closedBall 0 B₀) :=
      IsCompactOperator.totallyBounded_image_closedBall
        (f := P.toLinearMap) (isCompactOperator_steklovLp_comp_compLpL hι₁ a b N) B₀
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hP_tb (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, ?_⟩; rintro _ ⟨n, rfl⟩
    have hu_mem_ball : u n ∈ Metric.closedBall (0 : Lp X₀ p (volume.restrict (Ioo a b))) B₀ :=
      mem_closedBall_zero_iff.2 ((hu_bdd n).trans (le_max_left M₀ 1))
    rcases mem_iUnion₂.1 (ht_cov ⟨u n, hu_mem_ball, rfl⟩) with ⟨y, hy, hdist_y⟩
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩; obtain ⟨c, hc⟩ := hanti n
    have hP_apply : P (u n) = steklovLp p a b N (ι₁.compLp (u n)) := rfl
    have hdiff_lt : dist (ι₁.compLp (u n)) (P (u n)) < ε / 2 := by
      rw [dist_eq_norm, hP_apply]
      have hstep := norm_compLp_sub_steklovLp_le hp hab hN_pos hη.le hC0 hEhrling hc
      have hterm1 : η * (2 * ‖u n‖) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((hu_bdd n).trans (le_max_left M₀ 1)) zero_le_two) hη.le).trans_eq
          (by dsimp only [η]; field_simp [hB₀_pos.ne']; ring)
      have hterm2 :
          C * ((b - a) ^ (1 / p.toReal) * (((b - a) / N) ^ α * ‖v n‖)) < ε / 4 := by
        refine lt_of_le_of_lt ?_ hN_small
        have hba_pos : 0 < b - a := sub_pos.mpr hab
        gcongr; exact (hv_bdd n).trans (le_max_left M₁ 1)
      linarith
    exact (dist_triangle _ (P (u n)) _).trans_lt
      ((add_lt_add hdiff_lt hdist_y).trans_eq (add_halves ε))
  obtain ⟨u_lim, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (hS_tb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      fun n ↦ subset_closure ⟨n, rfl⟩
  exact ⟨φ, u_lim, hφ_mono, hφ_tendsto⟩

/-- **Abstract Banach-space Aubin--Lions--Simon compactness (weak derivative form).** -/
theorem exists_subseq_tendsto_compLp_of_hasWeakLineDerivOn
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq1 : 1 < q)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))} {v : ℕ → Lp X₂ q (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hderiv : ∀ n,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι₂ (ι₁ (u n t))) (v n) 1) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ p (volume.restrict (Ioo a b))),
      StrictMono φ ∧ Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  refine exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral hp hq1 hι₁ hι₂ hab hu_bdd hv_bdd
    fun n ↦ (hderiv n).exists_ae_eq_add_intervalIntegral_left ?_
  exact (Lp.memLp (v n)).integrableOn_of_subset Fact.out Subset.rfl measure_Ioo_lt_top.ne

/-- **Abstract Banach-space Aubin--Lions--Simon compactness (distributional form).** -/
theorem exists_subseq_tendsto_compLp_of_integral_deriv_smul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq1 : 1 < q)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))} {v : ℕ → Lp X₂ q (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hdist : ∀ n (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)),
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t • ι₂ (ι₁ (u n t)) =
        -∫ t in Ioo a b, (φ : ℝ → ℝ) t • v n t) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ p (volume.restrict (Ioo a b))),
      StrictMono φ ∧ Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  refine exists_subseq_tendsto_compLp_of_hasWeakLineDerivOn hp hq1 hι₁ hι₂ hab hu_bdd hv_bdd
    fun n ↦ hasWeakLineDerivOn_Ioo_of_integral_deriv_smul ?_ ?_ (hdist n)
  · exact (((Lp.memLp ((ι₂.comp ι₁).compLp (u n))).ae_eq
      ((ι₂.comp ι₁).coeFn_compLp (u n))).integrableOn_of_subset Fact.out Subset.rfl
      measure_Ioo_lt_top.ne).locallyIntegrableOn
  · exact ((Lp.memLp (v n)).integrableOn_of_subset Fact.out Subset.rfl
      measure_Ioo_lt_top.ne).locallyIntegrableOn

end AbstractBanachAubinLions

/-! ### Part 3: Ball Parabolic Compactness and `L^p` Interpolation -/

section BallParabolicCompactness

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
attribute [local instance] W1p0.instNormedAddCommGroup

/-- Sobolev embedding `W^{1,r}_0(Ω, μ) →L[ℝ] L²(Ω, μ)` when `r⁻¹ ≤ 2⁻¹ + (finrank ℝ E)⁻¹`. -/
def W1p0.toL2EmbeddingL [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (hOmega : IsBounded (Omega : Set E)) :
    W1p0 mu Omega r →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  if hlt : r⁻¹ < (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ then
    W1p0.subcriticalEmbeddingL hr ENNReal.ofNat_ne_top hlt hOmega
  else W1p0.sobolevEmbeddingL ENNReal.ofNat_ne_top (le_antisymm hr_sob (not_lt.1 hlt)).symm

/-- Unfolding identity for `W1p0.toL2EmbeddingL`. -/
theorem W1p0.toL2EmbeddingL_def [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (hOmega : IsBounded (Omega : Set E)) :
    W1p0.toL2EmbeddingL (mu := mu) hr hr_sob hOmega =
      if hlt : r⁻¹ < (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ then
        W1p0.subcriticalEmbeddingL hr ENNReal.ofNat_ne_top hlt hOmega
      else
        W1p0.sobolevEmbeddingL ENNReal.ofNat_ne_top (le_antisymm hr_sob (not_lt.1 hlt)).symm := by
  rfl

/-- `W1p0.toL2EmbeddingL` agrees almost everywhere on `Ω` with `W1p.value`. -/
theorem W1p0.coeFn_toL2EmbeddingL [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) (w : W1p0 mu Omega r) :
    W1p0.toL2EmbeddingL (mu := mu) hr hr_sob hOmega w =ᵐ[mu.restrict Omega]
      W1p.value (w : W1p mu Omega r) := by
  rw [W1p0.toL2EmbeddingL_def]; split_ifs with hlt
  · exact W1p0.coeFn_subcriticalEmbeddingL hr ENNReal.ofNat_ne_top hlt hOmega w
  · exact W1p0.coeFn_sobolevEmbeddingL ENNReal.ofNat_ne_top
      (le_antisymm hr_sob (not_lt.1 hlt)).symm w

/-- Canonical pairing `L²(Ω, μ) →L[ℝ] (W^{1,r}_0(Ω, μ))^*` mapping `f` to `w ↦ ∫_Ω f w dμ`. -/
def l2ToW1p0DualL [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (hOmega : IsBounded (Omega : Set E)) :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] StrongDual ℝ (W1p0 mu Omega r) :=
  ((ContinuousLinearMap.compL ℝ (W1p0 mu Omega r) (Lp ℝ 2 (mu.restrict Omega)) ℝ).flip
    (W1p0.toL2EmbeddingL (mu := mu) hr hr_sob hOmega)).comp (innerSL ℝ)

/-- Unfolding identity for `TauCeti.l2ToW1p0DualL`. -/
theorem l2ToW1p0DualL_def [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (hOmega : IsBounded (Omega : Set E)) :
    l2ToW1p0DualL (mu := mu) (Omega := Omega) hr hr_sob hOmega =
      ((ContinuousLinearMap.compL ℝ (W1p0 mu Omega r) (Lp ℝ 2 (mu.restrict Omega)) ℝ).flip
        (W1p0.toL2EmbeddingL (mu := mu) hr hr_sob hOmega)).comp (innerSL ℝ) := by rfl

/-- Evaluation formula `(l2ToW1p0DualL hr hr_sob hOmega f) w = ∫ x in Ω, f x * W1p.value w x ∂μ`. -/
@[simp, grind =]
theorem l2ToW1p0DualL_apply [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (hOmega : IsBounded (Omega : Set E))
    (f : Lp ℝ 2 (mu.restrict Omega)) (w : W1p0 mu Omega r) :
    l2ToW1p0DualL (mu := mu) hr hr_sob hOmega f w =
      ∫ x in Omega, f x * W1p.value (w : W1p mu Omega r) x ∂mu := by
  rw [l2ToW1p0DualL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    L2.inner_def]
  refine integral_congr_ae <| (W1p0.coeFn_toL2EmbeddingL (mu := mu) hr hr_sob hOmega w).mono
    fun x hx ↦ by dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The canonical pairing `l2ToW1p0DualL : L²(Ω, μ) →L[ℝ] (W^{1,r}_0(Ω, μ))^*` is injective. -/
theorem l2ToW1p0DualL_injective [Nontrivial E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (hr_sob : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (hOmega : IsBounded (Omega : Set E)) :
    Function.Injective (l2ToW1p0DualL (mu := mu) (Omega := Omega) hr hr_sob hOmega) := by
  rw [injective_iff_map_eq_zero]; intro f hf; apply Lp.ext
  refine (?_ : (f : E → ℝ) =ᵐ[mu.restrict Omega] 0).trans
    (Lp.coeFn_zero ℝ 2 (mu.restrict Omega)).symm
  rw [EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
  refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero Omega.isOpen
    (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
  let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : W1p0 mu Omega r :=
    ⟨W1p.ofTestFunctionₗ mu Omega r phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hval0 : l2ToW1p0DualL (mu := mu) hr hr_sob hOmega f w = 0 := by rw [hf]; rfl
  rw [l2ToW1p0DualL_apply, W1p.value_ofTestFunctionₗ] at hval0
  have hind : (Omega : Set E).indicator (fun x ↦ g x • f x) = fun x ↦ g x • f x :=
    Set.indicator_eq_self.2 ((Function.support_smul_subset_left g fun x ↦ f x).trans
      ((subset_tsupport g).trans hgs))
  rw [← hind, integral_indicator Omega.isOpen.measurableSet, ← hval0]
  exact integral_congr_ae <| (testFunctionLp_apply_ae (mu := mu) r phi).mono fun x hx ↦ by
    dsimp only; rw [hx, smul_eq_mul, mul_comm]; rfl

end

attribute [local instance] W1p0.instNormedAddCommGroup

/-- Helper showing that `r⁻¹ ≤ 2⁻¹ + 3⁻¹` holds in `ℝ³` whenever `(6 / 5 : ℝ≥0∞) ≤ r`. -/
theorem inv_le_inv_two_add_inv_three_of_le {r : ℝ≥0∞} (hr : (6 : ℝ≥0∞) / 5 ≤ r) :
    r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hsum : (2 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = ((6 : ℝ≥0∞) / 5)⁻¹ := by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hof (x y : ℝ) (hy : 0 < y) :
        ENNReal.ofReal x / ENNReal.ofReal y = ENNReal.ofReal (x / y) :=
      (ENNReal.ofReal_div_of_pos hy).symm
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp,
      show (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) by simp,
      show (5 : ℝ≥0∞) / 6 = ENNReal.ofReal (5 / 6) by simpa using hof 5 6 (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  exact hsum ▸ ENNReal.inv_le_inv.2 hr

/-- **Concrete Euclidean ball $H^1(B_R) \Subset L^2(B_R) \hookrightarrow (W^{1,r}_0(B_R))^*$
parabolic compactness** (`R > 0`, `a < b`, `1 ≤ p < ∞`, `1 < q ≤ ∞`, `6/5 ≤ r < ∞`). -/
theorem exists_subseq_tendsto_L2_ball_of_H1_and_dualTimeDeriv
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (_hR : 0 < R) {a b : ℝ} (hab : a < b)
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq1 : 1 < q)
    [Fact (1 ≤ r)] (hr : r ≠ ∞) (hr65 : (6 : ℝ≥0∞) / 5 ≤ r)
    {u : ℕ → Lp (W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) 2)
      p (volume.restrict (Ioo a b))}
    {v : ℕ → Lp (StrongDual ℝ
        (W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) r))
      q (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hdist : ∀ n (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)),
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t •
        l2ToW1p0DualL (mu := volume)
          (Omega := (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))))
          hr (inv_le_inv_two_add_inv_three_of_le hr65) Metric.isBounded_ball
          (W1p.value (u n t)) = -∫ t in Ioo a b, (φ : ℝ → ℝ) t • v n t) :
    ∃ (φ : ℕ → ℕ)
      (u_lim : Lp (Lp ℝ 2 (volume.restrict (ball x₀ R))) p (volume.restrict (Ioo a b))),
      StrictMono φ ∧ Tendsto (fun k ↦ (W1p.value (mu := volume)
        (Omega := (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))))
        (p := 2)).compLp (u (φ k))) atTop (𝓝 u_lim) :=
  exists_subseq_tendsto_compLp_of_integral_deriv_smul hp hq1
    (W1p.isCompactOperator_value_ball (p := 2) x₀ R)
    (l2ToW1p0DualL_injective hr (inv_le_inv_two_add_inv_three_of_le hr65) Metric.isBounded_ball)
    hab hu_bdd hv_bdd hdist

private lemma spaceTime_sub_eLpNorm_two_eq
    {E : Type*} [MeasurableSpace E]
    {mu : Measure E} [SFinite mu] {S : Set E} {a b : ℝ}
    {f g : Lp (Lp ℝ 2 (mu.restrict S)) 2 (volume.restrict (Ioo a b))} {F G : E × ℝ → ℝ}
    (hF : AEStronglyMeasurable F ((mu.restrict S).prod (volume.restrict (Ioo a b))))
    (hG : AEStronglyMeasurable G ((mu.restrict S).prod (volume.restrict (Ioo a b))))
    (hFs : ∀ᵐ t ∂volume.restrict (Ioo a b), (fun x ↦ F (x, t)) =ᵐ[mu.restrict S] (f t : E → ℝ))
    (hGs : ∀ᵐ t ∂volume.restrict (Ioo a b), (fun x ↦ G (x, t)) =ᵐ[mu.restrict S] (g t : E → ℝ)) :
    eLpNorm (fun z ↦ F z - G z) 2 ((mu.restrict S).prod (volume.restrict (Ioo a b))) =
      ENNReal.ofReal ‖f - g‖ := by
  let ν : Measure (E × ℝ) := (mu.restrict S).prod (volume.restrict (Ioo a b))
  let F₀ := hF.mk F; let G₀ := hG.mk G
  have hae_s : ∀ᵐ t ∂volume.restrict (Ioo a b), (fun x ↦ F₀ (x, t) - G₀ (x, t)) =ᵐ[mu.restrict S]
      ((f t - g t : Lp ℝ 2 (mu.restrict S)) : E → ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF.ae_eq_mk), hFs,
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hG.ae_eq_mk), hGs]
      with t hmF htF hmG htG
    filter_upwards [hmF, htF, hmG, htG, Lp.coeFn_sub (f t) (g t)] with x hx1 hx2 hx3 hx4 hsub
    dsimp only [F₀, G₀, Prod.swap] at hx1 hx3 ⊢
    rw [hsub, Pi.sub_apply, ← hx1, hx2, ← hx3, hx4]
  have hslice_eq : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∫ x in S, ‖F₀ (x, t) - G₀ (x, t)‖ ^ 2 ∂mu = ‖(f - g) t‖ ^ 2 := by
    filter_upwards [hae_s, Lp.coeFn_sub f g] with t hs hsub_t
    rw [hsub_t, Pi.sub_apply, ← Lp.integral_norm_sq_eq_norm_sq (f t - g t)]
    exact integral_congr_ae (hs.mono fun x hx ↦ by simp [hx])
  have hsm : StronglyMeasurable (fun z ↦ F₀ z - G₀ z) :=
    hF.stronglyMeasurable_mk.sub hG.stronglyMeasurable_mk
  have hsq_int : Integrable (fun z ↦ ‖F₀ z - G₀ z‖ ^ 2) ν := by
    refine (integrable_prod_iff' (hsm.norm.pow 2).aestronglyMeasurable).2
      ⟨hae_s.mono fun t hs ↦ ((Lp.memLp (f t - g t)).ae_eq hs.symm).integrable_norm_pow two_ne_zero,
       ((Lp.memLp (f - g)).integrable_norm_pow two_ne_zero).congr (hslice_eq.mono fun t ht ↦ ?_)⟩
    dsimp only; rw [← ht]
    exact integral_congr_ae (.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)
  have hmem : MemLp (fun z ↦ F₀ z - G₀ z) 2 ν :=
    (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).2 hsq_int
  have hsq_eq : ‖hmem.toLp _‖ ^ 2 = ‖f - g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq,
      show (∫ a, ‖hmem.toLp (fun z ↦ F₀ z - G₀ z) a‖ ^ 2 ∂ν) = ∫ z, ‖F₀ z - G₀ z‖ ^ 2 ∂ν from
        integral_congr_ae (hmem.coeFn_toLp.mono fun _ hz ↦ by dsimp only; rw [hz])]
    dsimp only [ν]
    rw [integral_prod_symm _ hsq_int, ← Lp.integral_norm_sq_eq_norm_sq (f - g)]
    exact integral_congr_ae hslice_eq
  rw [eLpNorm_congr_ae (show (fun z ↦ F z - G z) =ᵐ[ν] fun z ↦ F₀ z - G₀ z from
      hF.ae_eq_mk.sub hG.ae_eq_mk),
    ← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne,
    ← Lp.norm_toLp (f := fun z ↦ F₀ z - G₀ z) (hf := hmem),
    show ‖hmem.toLp _‖ = ‖f - g‖ by nlinarith [norm_nonneg (hmem.toLp _), norm_nonneg (f - g)]]

/-- **Space-time $L^2(S \times (a, b))$ convergence from iterated $L^2((a, b); L^2(S))$
convergence.** -/
theorem tendsto_eLpNorm_spaceTime_two_of_tendsto_Lp_Lp
    {E : Type*} [MeasurableSpace E] {mu : Measure E} [SFinite mu] {S : Set E} {a b : ℝ}
    {u : ℕ → Lp (Lp ℝ 2 (mu.restrict S)) 2 (volume.restrict (Ioo a b))}
    {u_lim : Lp (Lp ℝ 2 (mu.restrict S)) 2 (volume.restrict (Ioo a b))}
    (hu_lim : Tendsto u atTop (𝓝 u_lim)) {U : ℕ → E × ℝ → ℝ}
    (hU_meas : ∀ n, AEStronglyMeasurable (U n) ((mu.restrict S).prod (volume.restrict (Ioo a b))))
    (hU_slice : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x ↦ U n (x, t)) =ᵐ[mu.restrict S] (u n t : E → ℝ)) :
    ∃ U_lim : E × ℝ → ℝ,
      AEStronglyMeasurable U_lim ((mu.restrict S).prod (volume.restrict (Ioo a b))) ∧
      Tendsto (fun n ↦ eLpNorm (fun z ↦ U n z - U_lim z) 2
        ((mu.restrict S).prod (volume.restrict (Ioo a b)))) atTop (𝓝 0) := by
  let ν : Measure (E × ℝ) := (mu.restrict S).prod (volume.restrict (Ioo a b))
  have hmem_diff (n : ℕ) : MemLp (fun z ↦ U n z - U 0 z) 2 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      spaceTime_sub_eLpNorm_two_eq (hU_meas n) (hU_meas 0) (hU_slice n) (hU_slice 0)]
    exact ENNReal.ofReal_lt_top
  let W : ℕ → Lp ℝ 2 ν := fun n ↦ (hmem_diff n).toLp _
  have hW_cau : CauchySeq W := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hu_lim.cauchySeq) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_ae : ((W m - W n : Lp ℝ 2 ν) : E × ℝ → ℝ) =ᵐ[ν] fun z ↦ U m z - U n z := by
      filter_upwards [Lp.coeFn_sub (W m) (W n), (hmem_diff m).coeFn_toLp,
        (hmem_diff n).coeFn_toLp] with z hz hm_z hn_z; rw [hz, Pi.sub_apply, hm_z, hn_z]; ring
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff_ae,
      spaceTime_sub_eLpNorm_two_eq (hU_meas m) (hU_meas n) (hU_slice m) (hU_slice n),
      ENNReal.toReal_ofReal (norm_nonneg _), ← dist_eq_norm]; exact hN m hm n hn
  obtain ⟨W_lim, hW_lim⟩ := cauchySeq_tendsto_of_complete hW_cau
  refine ⟨fun z ↦ W_lim z + U 0 z, (Lp.aestronglyMeasurable W_lim).add (hU_meas 0), ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' W W_lim).1 hW_lim).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(hmem_diff n).coeFn_toLp] with z hz
  change (W n : E × ℝ → ℝ) z - W_lim z = U n z - (W_lim z + U 0 z); rw [hz]; ring

/-- **Hölder interpolation convergence on finite measure spaces** (`1 ≤ p < s`, `s ≤ ∞`). -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_two_of_eLpNorm_le
    {α F : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] {p s : ℝ≥0∞} (hp1 : 1 ≤ p) (hps : p < s) {u : ℕ → α → F} {u_lim : α → F}
    (htend2 : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u_lim x) 2 μ) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hMs : ∀ n, eLpNorm (u n) s μ ≤ M) (hM_lim : eLpNorm u_lim s μ ≤ M) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u_lim x) p μ) atTop (𝓝 0) := by
  have h2M : (2 : ℝ≥0∞) * M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM
  have hu_diff_s (n : ℕ) : eLpNorm (fun x ↦ u n x - u_lim x) s μ ≤ 2 * M :=
    (eLpNorm_sub_le (hp1.trans hps.le)).trans
      ((add_le_add (hMs n) hM_lim).trans_eq (two_mul M).symm)
  rcases le_or_gt p 2 with hp2 | h2p
  · have hp0 : 0 < p := zero_lt_one.trans_le hp1
    have hC_ne : μ univ ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le
        (ENNReal.toReal_pos hp0.ne' (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2))
        (ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2))) (measure_ne_top μ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const htend2 (Or.inr hC_ne)) (fun _ ↦ bot_le) fun n ↦ ?_
    simpa [one_div] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (f := fun x ↦ u n x - u_lim x) (μ := μ) hp2 hp0
  · obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_inv_eq_of_mem_Ioo two_ne_zero ⟨h2p, hps⟩
    have hrpow : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u_lim x) 2 μ ^ (1 - θ))
        atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 - θ))) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp htend2
    rw [ENNReal.zero_rpow_of_pos (sub_pos.2 hθ_mem.2)] at hrpow
    have hlim : Tendsto
        (fun n ↦ eLpNorm (fun x ↦ u n x - u_lim x) 2 μ ^ (1 - θ) * (2 * M) ^ θ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hrpow
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ_mem.1.le h2M))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun n ↦ (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ_mem.1.le, hθ_mem.2.le⟩ hθ_eq).trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow (hu_diff_s n) hθ_mem.1.le) _)

/-- **Hölder interpolation convergence for `Lp` elements on a finite measure space.** -/
theorem tendsto_Lp_of_tendsto_L2_of_eLpNorm_le
    {α F : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] {p s : ℝ≥0∞} [Fact (1 ≤ p)] (hps : p < s)
    {u : ℕ → Lp F 2 μ} {u_lim : Lp F 2 μ} (htend2 : Tendsto u atTop (𝓝 u_lim))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hMs : ∀ n, eLpNorm (u n) s μ ≤ M) :
    ∃ (hu_mem : ∀ n, MemLp (u n) p μ) (hulim_mem : MemLp u_lim p μ),
      Tendsto (fun n ↦ (hu_mem n).toLp (u n)) atTop (𝓝 (hulim_mem.toLp u_lim)) := by
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend2).exists_seq_tendsto_ae
  have hM_lim : eLpNorm (u_lim : α → F) s μ ≤ M :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable _) hae).trans
      ((liminf_le_liminf (.of_forall fun k ↦ hMs (φ k))).trans_eq (liminf_const M))
  have hmem_of (f : Lp F 2 μ) (hfM : eLpNorm (f : α → F) s μ ≤ M) : MemLp (f : α → F) p μ := by
    rcases le_or_gt p 2 with hp2 | h2p
    · exact (Lp.memLp f).mono_exponent hp2
    · exact MemLp.of_le_of_le (Lp.memLp f)
        (memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hfM.trans_lt hM.lt_top)) two_ne_zero h2p.le hps.le
  have hu_mem : ∀ n, MemLp (u n : α → F) p μ := fun n ↦ hmem_of (u n) (hMs n)
  have hulim_mem : MemLp (u_lim : α → F) p μ := hmem_of u_lim hM_lim
  refine ⟨hu_mem, hulim_mem, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun n ↦ (hu_mem n).toLp (u n)) (hulim_mem.toLp u_lim)).2 <|
      (tendsto_eLpNorm_of_tendsto_eLpNorm_two_of_eLpNorm_le Fact.out hps
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u_lim).1 htend2)
        hM hMs hM_lim).congr fun n ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [(hu_mem n).coeFn_toLp, hulim_mem.coeFn_toLp] with x h1 h2; simp [h1, h2]

/-! ### Part 4: Positive & Negative Sharpness Witnesses -/

/-- **Positive non-vacuity witness** for Banach Aubin--Lions compactness on `(0, 1)`. -/
theorem exists_nontrivial_banach_aubin_lions_Ioo
    {X₀ X₁ X₂ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {x₀ : X₀} (hx₀ : ι₁ x₀ ≠ 0) :
    ∃ (u : ℕ → Lp X₀ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (v : ℕ → Lp X₂ 2 (volume.restrict (Ioo (0 : ℝ) 1))),
      (∀ n, 0 < ‖u n‖) ∧ (∀ n, 0 < ‖v n‖) ∧
      ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ 2 (volume.restrict (Ioo (0 : ℝ) 1))),
        StrictMono φ ∧ Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu_mem : MemLp (fun t : ℝ ↦ t • x₀) 2 μ :=
    MemLp.of_bound ((continuous_id.smul continuous_const).aestronglyMeasurable) ‖x₀‖
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_of_le_one_left (norm_nonneg x₀) ht.2.le)
  let u₀ : Lp X₀ 2 μ := hu_mem.toLp (fun t : ℝ ↦ t • x₀)
  let v₀ : Lp X₂ 2 μ := Lp.const 2 μ (ι₂ (ι₁ x₀))
  have hv_pos : 0 < ‖v₀‖ := by
    change 0 < ‖Lp.const 2 μ (ι₂ (ι₁ x₀))‖
    rw [Lp.norm_const' 2 μ (ι₂ (ι₁ x₀)) two_ne_zero ENNReal.ofNat_ne_top,
      measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
      Real.one_rpow, mul_one, norm_pos_iff]
    exact fun h ↦ hx₀ (hι₂ (h.trans (map_zero ι₂).symm))
  have hu_pos : 0 < ‖u₀‖ := by
    by_contra h0; have hu0 : u₀ = 0 := norm_le_zero_iff.1 (not_lt.1 h0)
    have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t • x₀ = 0 :=
      hu_mem.coeFn_toLp.symm.trans (by dsimp only [u₀] at hu0; rw [hu0]; exact Lp.coeFn_zero _ _ _)
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
    have hsub : Ioo (0 : ℝ) 1 ⊆ {t | t • x₀ ≠ 0} ∩ Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨fun htz ↦ by
        rcases smul_eq_zero.1 htz with rfl | hx
        · linarith [ht.1]
        · exact hx₀ (by simp [hx]), ht⟩
    have hvol_pos : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
    exact hvol_pos.ne' (measure_mono_null hsub hae)
  have hanti : ∃ c : X₂,
      (fun t ↦ ι₂ (ι₁ (u₀ t))) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ c + ∫ s in 0..t, v₀ s :=
    ⟨0, by
      filter_upwards [hu_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t hut ht
      have hsub : uIoc (0 : ℝ) t ⊆ Ioo 0 1 := uIoc_of_le ht.1.le ▸ Ioc_subset_Ioo_right ht.2
      rw [hut, zero_add, intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
        (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_const 2 μ (ι₂ (ι₁ x₀)))))]
      dsimp only [Function.const_apply]
      rw [intervalIntegral.integral_const, sub_zero, map_smul, map_smul]⟩
  obtain ⟨φ, u_lim, hφ_mono, hφ_tendsto⟩ :=
    exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral (X₀ := X₀) (X₁ := X₁) (X₂ := X₂)
      (p := 2) (q := 2) (by norm_num) (by norm_num) hι₁ hι₂ zero_lt_one
      (u := fun _ ↦ u₀) (v := fun _ ↦ v₀) (M₀ := ‖u₀‖) (M₁ := ‖v₀‖)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ hanti)
  exact ⟨fun _ ↦ u₀, fun _ ↦ v₀, fun _ ↦ hu_pos, fun _ ↦ hv_pos, φ, u_lim, hφ_mono, hφ_tendsto⟩

/-- **Negative sharpness witness** showing that compactness of `ι₁` cannot be dropped in Banach
Aubin--Lions compactness (`X₀ = X₁ = X₂ = L²(ℝ)`, `ι₁ = ι₂ = id`, `1 ≤ p < ∞`). -/
theorem exists_bounded_zero_timeDeriv_no_convergent_subseq_id_L2 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    ∃ u : ℕ → Lp (Lp ℝ 2 (volume : Measure ℝ)) p (volume.restrict (Ioo (0 : ℝ) 1)),
      (∀ n, ‖u n‖ = 1) ∧
      (∀ n, HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (fun t ↦ (u n t : Lp ℝ 2 (volume : Measure ℝ))) 0 1) ∧
      ¬ ∃ (φ : ℕ → ℕ)
          (u_lim : Lp (Lp ℝ 2 (volume : Measure ℝ)) p (volume.restrict (Ioo (0 : ℝ) 1))),
        StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u_lim) := by
  let cell (n : ℕ) : Set ℝ := Ioo (n : ℝ) ((n : ℝ) + 1)
  have hfin (n : ℕ) : volume (cell n) ≠ ∞ := measure_Ioo_lt_top.ne
  let e (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioo (hfin n) (1 : ℝ)
  have hcell_one (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ)
      (hf : ∀ᵐ x ∂volume.restrict (cell k), ‖f x‖ ^ 2 = 1) : 1 ≤ ‖f‖ := by
    have hsq : 1 ≤ ‖f‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine le_trans ?_ (setIntegral_le_integral (s := cell k)
        ((Lp.memLp f).integrable_norm_pow two_ne_zero) (.of_forall fun _ ↦ sq_nonneg _))
      rw [integral_congr_ae hf, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left]
    nlinarith [norm_nonneg f]
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    refine le_antisymm (norm_indicatorConstLp_le.trans_eq (by
        rw [Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left, Real.one_rpow,
          norm_one, mul_one])) (hcell_one (e n) n ?_)
    filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_Ioo) (hμs := hfin n) (c := (1 : ℝ))),
      ae_restrict_mem measurableSet_Ioo] with x hx hxn
    rw [hx, indicator_of_mem hxn, norm_one, one_pow]
  have he_sep {m n : ℕ} (hmn : m < n) : 1 ≤ ‖e m - e n‖ := by
    refine hcell_one (e m - e n) m ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (e m) (e n)),
      ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
        (hμs := hfin m) (c := (1 : ℝ))),
      ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
        (hμs := hfin n) (c := (1 : ℝ))),
      ae_restrict_mem measurableSet_Ioo] with x hdiff hm hn hxm
    have hxn : x ∉ cell n := fun hxn ↦ by
      have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
      linarith [hxm.2, hxn.1]
    rw [hdiff, Pi.sub_apply, hm, hn, indicator_of_mem hxm, indicator_of_notMem hxn,
      sub_zero, norm_one, one_pow]
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let u : ℕ → Lp (Lp ℝ 2 (volume : Measure ℝ)) p μ := fun n ↦ Lp.const p μ (e n)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hunorm (n : ℕ) : ‖u n‖ = 1 := by
    change ‖Lp.const p μ (e n)‖ = 1
    rw [Lp.norm_const' p μ (e n) hp0 hp, measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero, Real.one_rpow, mul_one, he_norm n]
  have hudiff {m n : ℕ} (hmn : m < n) : 1 ≤ ‖u m - u n‖ := by
    rw [show u m - u n = Lp.const p μ (e m - e n) from (map_sub (Lp.constₗ p μ ℝ) (e m) (e n)).symm,
      Lp.norm_const' p μ (e m - e n) hp0 hp, measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero, Real.one_rpow, mul_one]
    exact he_sep hmn
  refine ⟨u, hunorm, fun n ↦ (hasWeakLineDerivOn_const (μ := volume)
    (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (v := (1 : ℝ)) (e n)).congr_ae
    (Lp.coeFn_const p μ (e n)).symm, fun ⟨φ, u_lim, hφ_mono, hφ_lim⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hφ_lim.cauchySeq) 1 zero_lt_one
  have hdist : ‖u (φ N) - u (φ (N + 1))‖ < 1 := by
    simpa [dist_eq_norm] using hN N le_rfl (N + 1) (Nat.le_succ N)
  linarith [hudiff (hφ_mono (Nat.lt_succ_self N))]

end BallParabolicCompactness

end TauCeti

end
