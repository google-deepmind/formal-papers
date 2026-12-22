/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Set.Card

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Krengel's Spatial Birkhoff–Khinchin Ergodic Theorem on Regular Lattice Følner Sequences

Spatial ergodic theory on $(\mathbb{Z}^d, \mu_{\mathrm{cnt}})$ and real-valued
random fields $(\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{R}$, building on
`PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise`:
lattice box doubling (`count_Icc_sub_self_le`), finite counting-measure averages
(`addActionSetAvg_count_finset`), the coordinate Følner criterion
(`isAddFoelner_fin_int_of_tendsto_single`), Tempelman–Krengel pointwise averaging for regular Følner
sequences (`isPointwiseAveragingSetSeq_of_regular_isAddFoelner`), the canonical shift
(`fieldShift`), the strict invariant $\sigma$-algebra (`strictFieldInvariantSigma`), Krengel's
spatial Birkhoff–Khinchin theorem (`ae_tendsto_fieldShift_avg_condExp`,
`ae_tendsto_fieldShift_avg_integral`), and nontrivial `d = 2` witnesses (`symmBox`, non-convex
`lShapedBox`, and ergodic `chessboardProb`).

## Main declarations

- `PaperLib.MeasureTheory.count_Icc_sub_self_le`,
  `PaperLib.MeasureTheory.addActionSetAvg_count_finset`.
- `PaperLib.MeasureTheory.isAddFoelner_fin_int_of_tendsto_single_count`,
  `PaperLib.MeasureTheory.isAddFoelner_fin_int_of_tendsto_single`,
  `PaperLib.MeasureTheory.isAddFoelner_fin_int_of_tendsto_single_finset`.
- `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_regular_isAddFoelner`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_eventually_regular_isAddFoelner`.
- `PaperLib.MeasureTheory.fieldShift`, `PaperLib.MeasureTheory.fieldShiftEquiv`,
  `PaperLib.MeasureTheory.isMeasurePreservingAddAction_fieldShift_iff`,
  `PaperLib.MeasureTheory.isMeasurePreservingAddAction_fieldShift_of_single`.
- `PaperLib.MeasureTheory.strictFieldInvariantSigma`,
  `PaperLib.MeasureTheory.strictFieldInvariantSigma_le`,
  `PaperLib.MeasureTheory.measurableSet_strictFieldInvariantSigma_iff_forall`,
  `PaperLib.MeasureTheory.strictFieldInvariantSigma_le_addActionInvariantSigma`,
  `PaperLib.MeasureTheory.condExp_strictFieldInvariantSigma_ae_eq`,
  `PaperLib.MeasureTheory.isErgodicAddAction_fieldShift_iff_strict`,
  `PaperLib.MeasureTheory.condExp_strictFieldInvariantSigma_ae_eq_integral`,
  `PaperLib.MeasureTheory.condExp_strictFieldInvariantSigma_comp_fieldShift_eq`,
  `PaperLib.MeasureTheory.condExp_strictFieldInvariantSigma_comp_fieldShift`,
  `PaperLib.MeasureTheory.condExp_comp_fieldShift_strictFieldInvariantSigma`.
- `PaperLib.MeasureTheory.IsPointwiseAveragingSetSeq.ae_tendsto_fieldShift_avg_condExp`,
  `PaperLib.MeasureTheory.ae_tendsto_fieldShift_avg_condExp`,
  `PaperLib.MeasureTheory.ae_tendsto_fieldShift_avg_integral`.
- `PaperLib.MeasureTheory.symmBox`, `PaperLib.MeasureTheory.isAddFoelner_symmBox`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_symmBox`,
  `PaperLib.MeasureTheory.lShapedBox`,
  `PaperLib.MeasureTheory.lShapedBox_not_convex_latticePoints`,
  `PaperLib.MeasureTheory.isAddFoelner_lShapedBox`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_lShapedBox`,
  `PaperLib.MeasureTheory.chessboardField`, `PaperLib.MeasureTheory.chessboardProb`,
  `PaperLib.MeasureTheory.ae_tendsto_lShapedBox_chessboardProb`.

## References

- A. A. Tempel'man, *Ergodic theorems for general dynamical systems*, Trudy Moskov. Mat. Obshch.
  **26** (1972), 95–132.
- A. Tempelman, *Ergodic Theorems for Group Actions*, Kluwer Academic Publishers, 1992.
- U. Krengel, *Ergodic Theorems*, De Gruyter Studies in Mathematics **6**, Walter de Gruyter,
  Berlin, 1985, Chapter 6.
* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace PaperLib.MeasureTheory

universe u v

/-! ### 1. Integer Lattice Box Doubling and Counting-Measure Set Averages -/

section BoxDoublingAndAvg

/-- Difference-set doubling for nonempty integer lattice boxes `Finset.Icc a b` in `Fin d → ℤ`
(`a ≤ b`), with doubling constant `(2 : ℝ) ^ d`. -/
theorem count_Icc_sub_self_le {d : ℕ} {a b : Fin d → ℤ} (hab : a ≤ b) :
    Measure.count (((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) -
        ((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) *
        Measure.count ((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
  have hsub : ((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) -
      ((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆
      ((Finset.Icc (a - b) (b - a) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    rintro z ⟨x, hx, y, hy, rfl⟩; simp only [Finset.coe_Icc, mem_Icc] at hx hy ⊢
    exact ⟨fun i ↦ sub_le_sub (hx.1 i) (hy.2 i), fun i ↦ sub_le_sub (hx.2 i) (hy.1 i)⟩
  have hcard_le : (Finset.Icc (a - b) (b - a)).card ≤ 2 ^ d * (Finset.Icc a b).card := by
    rw [Pi.card_Icc, Pi.card_Icc]
    calc ∏ i : Fin d, (Finset.Icc ((a - b) i) ((b - a) i)).card
        ≤ ∏ i : Fin d, (2 * (Finset.Icc (a i) (b i)).card) := by
          gcongr with i _; rw [Int.card_Icc, Int.card_Icc]
          have hi : a i ≤ b i := hab i; simp only [Pi.sub_apply]; omega
      _ = 2 ^ d * ∏ i : Fin d, (Finset.Icc (a i) (b i)).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have h2d : ENNReal.ofReal ((2 : ℝ) ^ d) = ((2 ^ d : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  calc Measure.count (((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) -
          ((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
      ≤ ((Finset.Icc (a - b) (b - a)).card : ℝ≥0∞) :=
        (measure_mono hsub).trans_eq (Measure.count_apply_finset _)
    _ ≤ ((2 ^ d * (Finset.Icc a b).card : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hcard_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ d) *
          Measure.count ((Finset.Icc a b : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
        rw [Nat.cast_mul, h2d, Measure.count_apply_finset]

/-- Explicit finite-sum formula for `addActionSetAvg Measure.count` over a `Finset`:
`addActionSetAvg Measure.count (s : Set G) γ f ω = (s.card : ℝ)⁻¹ * ∑ v ∈ s, f (γ v ω)`. -/
theorem addActionSetAvg_count_finset {G Ω : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] (s : Finset G) (γ : G → Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    addActionSetAvg (Measure.count : Measure G) (s : Set G) γ f ω =
      (s.card : ℝ)⁻¹ * ∑ v ∈ s, f (γ v ω) := by
  rw [addActionSetAvg_eq_addActionMeasureAvg, addActionMeasureAvg_def]
  by_cases hs : s.Nonempty
  · have _ : IsFiniteMeasure (Measure.count.restrict (s : Set G)) :=
      ⟨by simp [Measure.count_apply_finset]⟩
    have hint : IntegrableOn (fun v ↦ f (γ v ω)) (s : Set G) Measure.count := by
      simpa only [IntegrableOn, Measure.restrict_restrict s.measurableSet, inter_self] using
        (IntegrableOn.finset (μ := Measure.count.restrict (s : Set G)) (s := s)
          (f := fun v ↦ f (γ v ω)))
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.count_apply_finset,
      ENNReal.toReal_natCast, setIntegral_finset s hint]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp

end BoxDoublingAndAvg

/-! ### 2. Coordinate Følner Criterion on `Fin d → ℤ` -/

section CoordinateFoelner

private lemma vadd_set_symmDiff {G : Type*} [AddGroup G] (g : G) (A B : Set G) :
    g +ᵥ (A ∆ B) = (g +ᵥ A) ∆ (g +ᵥ B) :=
  Set.image_symmDiff (add_right_injective g) A B

section SymmDiffBound

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant]

private lemma measure_vadd_symmDiff_add_le (a b : G) (s : Set G) :
    μ (((a + b) +ᵥ s) ∆ s) ≤ μ ((a +ᵥ s) ∆ s) + μ ((b +ᵥ s) ∆ s) := by
  have h1 : μ (((a + b) +ᵥ s) ∆ (a +ᵥ s)) = μ ((b +ᵥ s) ∆ s) := by
    rw [add_vadd, ← vadd_set_symmDiff, measure_vadd]
  exact (measure_symmDiff_le _ (a +ᵥ s) _).trans_eq (by rw [h1, add_comm])

private lemma measure_vadd_symmDiff_zsmul_le (z : ℤ) (a : G) (s : Set G) :
    μ (((z • a) +ᵥ s) ∆ s) ≤ (z.natAbs : ℝ≥0∞) * μ ((a +ᵥ s) ∆ s) := by
  have hneg : ∀ w : G, μ ((-w +ᵥ s) ∆ s) = μ ((w +ᵥ s) ∆ s) := fun w ↦ by
    have heq : (-w +ᵥ s) ∆ s = (-w) +ᵥ (s ∆ (w +ᵥ s)) := by
      rw [vadd_set_symmDiff, ← add_vadd, neg_add_cancel, zero_vadd]
    rw [heq, measure_vadd, symmDiff_comm]
  have hnat : ∀ k : ℕ, μ (((k • a) +ᵥ s) ∆ s) ≤ (k : ℝ≥0∞) * μ ((a +ᵥ s) ∆ s) := fun k ↦ by
    induction k with
    | zero => rw [zero_nsmul, zero_vadd, symmDiff_self, Set.bot_eq_empty, measure_empty,
        Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (measure_vadd_symmDiff_add_le (k • a) a s).trans (add_le_add ih le_rfl)
  cases z with
  | ofNat k => simpa [Int.ofNat_eq_natCast, natCast_zsmul] using hnat k
  | negSucc k => rw [negSucc_zsmul, hneg]; simpa [Int.natAbs_negSucc] using hnat (k + 1)

private lemma measure_vadd_symmDiff_sum_le {ι : Type*} (F : Finset ι) (f : ι → G) (s : Set G) :
    μ (((∑ i ∈ F, f i) +ᵥ s) ∆ s) ≤ ∑ i ∈ F, μ (((f i) +ᵥ s) ∆ s) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (measure_vadd_symmDiff_add_le (f i) (∑ j ∈ F, f j) s).trans (add_le_add le_rfl ih)

end SymmDiffBound

private lemma tendsto_finset_sum_zero_ennreal {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fin_int_eq_sum_single {d : ℕ} (v : Fin d → ℤ) :
    v = ∑ l : Fin d, (v l) • (Pi.single l 1 : Fin d → ℤ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate Følner criterion on `(Fin d → ℤ, Measure.count)` for general set sequences:
if `T n` is eventually nonempty and finite, and the relative symmetric-difference measure along
every coordinate unit vector `(Pi.single l 1 : Fin d → ℤ)` tends to `0`, then `T` satisfies
`IsAddFoelner (Fin d → ℤ) Measure.count atTop T`. -/
theorem isAddFoelner_fin_int_of_tendsto_single_count {d : ℕ} (T : ℕ → Set (Fin d → ℤ))
    (hpos : ∀ᶠ n in atTop, (T n).Nonempty) (htop : ∀ᶠ n in atTop, (T n).Finite)
    (hcoord : ∀ l : Fin d, Tendsto (fun n ↦
      Measure.count (((Pi.single l 1 : Fin d → ℤ) +ᵥ T n) ∆ T n) / Measure.count (T n))
      atTop (𝓝 0)) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop T where
  eventually_measurableSet := Eventually.of_forall fun _ ↦ .of_discrete
  eventually_meas_ne_zero := hpos.mono fun _ h ↦ Measure.count_ne_zero h
  eventually_meas_ne_top := htop.mono fun _ h ↦ (Measure.count_apply_lt_top.mpr h).ne
  tendsto_meas_vadd_symmDiff g := by
    have hbound (n : ℕ) :
        Measure.count ((g +ᵥ T n) ∆ T n) / Measure.count (T n) ≤
          ∑ l : Fin d, ((g l).natAbs : ℝ≥0∞) *
            (Measure.count (((Pi.single l 1 : Fin d → ℤ) +ᵥ T n) ∆ T n) /
              Measure.count (T n)) := by
      have hnum : Measure.count ((g +ᵥ T n) ∆ T n) ≤ ∑ l : Fin d, ((g l).natAbs : ℝ≥0∞) *
          Measure.count (((Pi.single l 1 : Fin d → ℤ) +ᵥ T n) ∆ T n) := by
        conv_lhs => rw [fin_int_eq_sum_single g]
        exact (measure_vadd_symmDiff_sum_le Finset.univ
          (fun l ↦ (g l) • (Pi.single l 1 : Fin d → ℤ)) (T n)).trans
          (Finset.sum_le_sum fun l _ ↦
            measure_vadd_symmDiff_zsmul_le (g l) (Pi.single l 1 : Fin d → ℤ) (T n))
      calc Measure.count ((g +ᵥ T n) ∆ T n) / Measure.count (T n)
          ≤ (∑ l : Fin d, ((g l).natAbs : ℝ≥0∞) *
              Measure.count (((Pi.single l 1 : Fin d → ℤ) +ᵥ T n) ∆ T n)) /
                Measure.count (T n) := ENNReal.div_le_div_right hnum _
        _ = _ := by simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    have hlim : Tendsto (fun n ↦ ∑ l : Fin d, ((g l).natAbs : ℝ≥0∞) *
        (Measure.count (((Pi.single l 1 : Fin d → ℤ) +ᵥ T n) ∆ T n) / Measure.count (T n)))
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero_ennreal Finset.univ fun l _ ↦ by
        simpa using ENNReal.Tendsto.const_mul (hcoord l)
          (Or.inr (ENNReal.natCast_ne_top (g l).natAbs))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hbound)

/-- Coordinate Følner criterion for `Finset` sequences `D : ℕ → Finset (Fin d → ℤ)` using
`Set.ncard`: eventual nonemptiness and vanishing relative `ncard` boundary along every coordinate
unit vector `(Pi.single l 1 : Fin d → ℤ)` imply `IsAddFoelner`. -/
theorem isAddFoelner_fin_int_of_tendsto_single {d : ℕ} (D : ℕ → Finset (Fin d → ℤ))
    (hne : ∀ᶠ n in atTop, (D n).Nonempty)
    (hcoord : ∀ l : Fin d, Tendsto (fun n ↦
      (((D n : Set (Fin d → ℤ)) ∆
        ((Pi.single l 1 : Fin d → ℤ) +ᵥ (D n : Set (Fin d → ℤ)))).ncard : ℝ) / (D n).card)
      atTop (𝓝 0)) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ))) := by
  refine isAddFoelner_fin_int_of_tendsto_single_count (fun n ↦ (D n : Set (Fin d → ℤ))) hne
    (Eventually.of_forall fun n ↦ (D n).finite_toSet) fun l ↦ ?_
  have hlim := ENNReal.tendsto_ofReal (hcoord l)
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr' (hne.mono fun n hn ↦ ?_); dsimp only
  have hcoe₁ : ((D n ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ D n) : Finset (Fin d → ℤ)) :
      Set (Fin d → ℤ)) =
      (D n : Set (Fin d → ℤ)) ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ (D n : Set (Fin d → ℤ))) := by
    rw [Finset.coe_symmDiff, Finset.coe_vadd_finset]
  have hcoe₂ : ((((Pi.single l 1 : Fin d → ℤ) +ᵥ D n) ∆ D n : Finset (Fin d → ℤ)) :
      Set (Fin d → ℤ)) =
      ((Pi.single l 1 : Fin d → ℤ) +ᵥ (D n : Set (Fin d → ℤ))) ∆ (D n : Set (Fin d → ℤ)) := by
    rw [Finset.coe_symmDiff, Finset.coe_vadd_finset]
  rw [← hcoe₁, Set.ncard_coe_finset, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← hcoe₂, Measure.count_apply_finset,
    Measure.count_apply_finset]
  congr 2; exact Nat.cast_inj.mpr (by rw [symmDiff_comm])

/-- Equivalent `Finset.symmDiff` coordinate Følner criterion for `D : ℕ → Finset (Fin d → ℤ)`. -/
theorem isAddFoelner_fin_int_of_tendsto_single_finset {d : ℕ} (D : ℕ → Finset (Fin d → ℤ))
    (hne : ∀ᶠ n in atTop, (D n).Nonempty)
    (hcoord : ∀ l : Fin d, Tendsto (fun n ↦
      ((D n ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ D n)).card : ℝ) / (D n).card) atTop (𝓝 0)) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ))) :=
  isAddFoelner_fin_int_of_tendsto_single D hne fun l ↦ (hcoord l).congr fun n ↦ by
    rw [← Finset.coe_vadd_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

end CoordinateFoelner

/-! ### 3. Tempelman–Krengel Pointwise Averaging for Regular Følner Sequences -/

section RegularAveraging

private lemma isPointwiseAveragingSetSeq_of_shift {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {μ : Measure G} {T : ℕ → Set G} (n₀ : ℕ)
    (hT : ∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞)
    (hshift : IsPointwiseAveragingSetSeq.{u, v} μ (fun k ↦ T (k + n₀))) :
    IsPointwiseAveragingSetSeq.{u, v} μ T := by
  refine isPointwiseAveragingSetSeq_iff.mpr ⟨hT, fun P _ γ hγ f hf ↦ ?_⟩
  filter_upwards [(isPointwiseAveragingSetSeq_iff.mp hshift).2 P γ hγ f hf] with ω hω
  exact (tendsto_add_atTop_iff_nat n₀).mp hω

/-- **Tempelman–Krengel Pointwise Averaging for Regular Lattice Følner Sequences**:
every additive Følner sequence `D : ℕ → Finset (Fin d → ℤ)` dominated by a monotone sequence of
nonempty lattice boxes `Finset.Icc (a n) (b n)` with bounded cardinality ratio
`(Finset.Icc (a n) (b n)).card ≤ c * (D n).card` is a pointwise averaging sequence of sets on
`(Fin d → ℤ, Measure.count)`. -/
theorem isPointwiseAveragingSetSeq_of_regular_isAddFoelner {d : ℕ}
    (D : ℕ → Finset (Fin d → ℤ)) {a b : ℕ → Fin d → ℤ} {c : ℝ}
    (hab : ∀ n, a n ≤ b n) (hmono : Monotone fun n ↦ Finset.Icc (a n) (b n))
    (hsub : ∀ n, D n ⊆ Finset.Icc (a n) (b n))
    (hreg : ∀ n, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card)
    (hfoel : IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ)))) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n ↦ (D n : Set (Fin d → ℤ))) := by
  have hD_ne : ∀ n, (D n).Nonempty := fun n ↦ by
    have hbox : (0 : ℝ) < (Finset.Icc (a n) (b n)).card :=
      Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (hab n)).card_pos
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hreg n; rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at h0; linarith
  have hc_pos : 0 < c := pos_of_mul_pos_left
    ((Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (hab 0)).card_pos).trans_le (hreg 0))
    (Nat.cast_nonneg _)
  let S : ℕ → Set (Fin d → ℤ) := fun n ↦ ((Finset.Icc (a n) (b n) : Finset (Fin d → ℤ)) : Set _)
  let p : ℕ → (Fin d → ℤ) → ℝ := fun n v ↦ if v ∈ D n then ((D n).card : ℝ)⁻¹ else 0
  have hS_pos : ∀ n, 0 < Measure.count (S n) := fun n ↦ by
    dsimp only [S]; rw [Measure.count_apply_finset]
    exact Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (hab n)).card_pos
  have hS_top : ∀ n, Measure.count (S n) ≠ ∞ := fun n ↦ by
    dsimp only [S]; rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _
  have hp_int1 : ∀ n, ∫ v, p n v ∂Measure.count = 1 := fun n ↦ by
    have hind : p n = (D n : Set (Fin d → ℤ)).indicator (fun _ ↦ ((D n).card : ℝ)⁻¹) :=
      funext fun v ↦ by by_cases hv : v ∈ D n <;> simp [p, hv]
    rw [hind, integral_indicator (D n).measurableSet, setIntegral_const, smul_eq_mul,
      Measure.real_def, Measure.count_apply_finset, ENNReal.toReal_natCast]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (hD_ne n).card_pos).ne'
  have hp_dom : ∀ n, ∀ᵐ v ∂Measure.count,
      p n v ≤ c / (Measure.count (S n)).toReal * (S n).indicator 1 v := fun n ↦
    Eventually.of_forall fun v ↦ by
      by_cases hv : v ∈ D n
      · simp only [p, hv, ↓reduceIte, Set.indicator_of_mem (hsub n hv), Pi.one_apply, mul_one, S,
          Measure.count_apply_finset, ENNReal.toReal_natCast]
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (hab n)).card_pos),
          inv_mul_le_iff₀ (Nat.cast_pos.mpr (hD_ne n).card_pos)]
        exact (hreg n).trans_eq (mul_comm c _)
      · simp only [p, hv, ↓reduceIte]
        exact mul_nonneg (div_nonneg hc_pos.le ENNReal.toReal_nonneg)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hp_inv : ∀ h : Fin d → ℤ,
      Tendsto (fun n ↦ ∫ v, |p n (v + h) - p n v| ∂Measure.count) atTop (𝓝 0) := fun h ↦ by
    have hlim : Tendsto (fun n ↦ (Measure.count (((-h) +ᵥ (D n : Set (Fin d → ℤ))) ∆
        (D n : Set (Fin d → ℤ)))).toReal / ((D n).card : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_div, Measure.count_apply_finset,
        ENNReal.toReal_natCast, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hfoel.tendsto_meas_vadd_symmDiff (-h))
    refine hlim.congr fun n ↦ ?_
    let E : Set (Fin d → ℤ) := ((-h) +ᵥ (D n : Set (Fin d → ℤ))) ∆ (D n : Set (Fin d → ℤ))
    have hfun : (fun v ↦ |p n (v + h) - p n v|) = E.indicator (fun _ ↦ ((D n).card : ℝ)⁻¹) := by
      ext v
      have hv_add : v + h ∈ D n ↔ v ∈ (-h) +ᵥ (D n : Set (Fin d → ℤ)) := by
        simp only [mem_vadd_set, vadd_eq_add, Finset.mem_coe]
        exact ⟨fun hv ↦ ⟨v + h, hv, by abel⟩, fun ⟨u, hu, huv⟩ ↦ by
          rw [← huv]; simpa [add_comm, add_assoc] using hu⟩
      by_cases hv1 : v + h ∈ D n <;> [have hv1' := hv_add.mp hv1;
        have hv1' := mt hv_add.mpr hv1] <;> by_cases hv2 : v ∈ D n <;>
        simp [p, E, Set.mem_symmDiff, hv1, hv1', hv2]
    rw [hfun, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, Measure.real_def,
      div_eq_mul_inv, mul_comm]
  have havg_m := isPointwiseAveragingMeasureSeq_withDensity_of_monotone_doubling (S := S)
    (C := (2 : ℝ) ^ d) (by positivity) (fun i j hij ↦ Finset.coe_subset.mpr (hmono hij))
    (fun _ ↦ .of_discrete) hS_pos hS_top (fun n ↦ count_Icc_sub_self_le (hab n))
    (fun _ ↦ measurable_of_countable _) (fun n v ↦ by dsimp only [p]; split_ifs <;> positivity)
    hp_int1 hc_pos.le hp_dom hp_inv
  have hmeas_eq : (fun n ↦ Measure.count.withDensity fun v ↦ ENNReal.ofReal (p n v)) =
      fun n ↦ (Measure.count (D n : Set (Fin d → ℤ)))⁻¹ •
        Measure.count.restrict (D n : Set (Fin d → ℤ)) := funext fun n ↦ by
    have hfun : (fun v ↦ ENNReal.ofReal (p n v)) = (D n : Set (Fin d → ℤ)).indicator
        (fun _ ↦ (Measure.count (D n : Set (Fin d → ℤ)))⁻¹) := funext fun v ↦ by
      by_cases hv : v ∈ D n
      · simp [p, hv, Measure.count_apply_finset,
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (hD_ne n).card_pos)]
      · simp [p, hv]
    rw [hfun, withDensity_indicator (D n).measurableSet, withDensity_const]
  rw [hmeas_eq] at havg_m
  exact (isPointwiseAveragingSetSeq_iff_measureSeq (Eventually.of_forall fun n ↦
    ⟨.of_discrete, Measure.count_ne_zero (hD_ne n),
      by rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _⟩)).mpr havg_m

/-- Eventual (shifted) form of `isPointwiseAveragingSetSeq_of_regular_isAddFoelner`, allowing
finitely many initial indices to violate nonemptiness, box ordering, or the volume ratio. -/
theorem isPointwiseAveragingSetSeq_of_eventually_regular_isAddFoelner {d : ℕ}
    (D : ℕ → Finset (Fin d → ℤ)) {a b : ℕ → Fin d → ℤ} {c : ℝ}
    (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hmono : ∀ᶠ m in atTop, ∀ n, m ≤ n → Finset.Icc (a m) (b m) ⊆ Finset.Icc (a n) (b n))
    (hsub : ∀ᶠ n in atTop, D n ⊆ Finset.Icc (a n) (b n))
    (hreg : ∀ᶠ n in atTop, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card)
    (hfoel : IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ)))) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n ↦ (D n : Set (Fin d → ℤ))) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hab.and (hmono.and (hsub.and hreg)))
  exact isPointwiseAveragingSetSeq_of_shift n₀
    (hfoel.eventually_measurableSet.and
      (hfoel.eventually_meas_ne_zero.and hfoel.eventually_meas_ne_top))
    (isPointwiseAveragingSetSeq_of_regular_isAddFoelner (fun k ↦ D (k + n₀))
      (a := fun k ↦ a (k + n₀)) (b := fun k ↦ b (k + n₀)) (c := c)
      (fun k ↦ (hn₀ _ (Nat.le_add_left n₀ k)).1)
      (fun i j hij ↦ (hn₀ _ (Nat.le_add_left n₀ i)).2.1 _ (Nat.add_le_add_right hij n₀))
      (fun k ↦ (hn₀ _ (Nat.le_add_left n₀ k)).2.2.1)
      (fun k ↦ (hn₀ _ (Nat.le_add_left n₀ k)).2.2.2)
      (hfoel.comp_tendsto (tendsto_add_atTop_nat n₀)))

end RegularAveraging

/-! ### 4. Canonical Field Shift, Strict Invariant $\sigma$-Algebra, and Krengel's Theorem -/

section FieldShiftAndBirkhoff

/-- Canonical coordinate shift action of `v : Fin d → ℤ` on real-valued random fields
`(Fin d → ℤ) → ℝ`, defined by `(fieldShift d v x) u = x (u + v)`. -/
@[expose] def fieldShift (d : ℕ) (v : Fin d → ℤ) (x : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  fun u ↦ x (u + v)

lemma fieldShift_def (d : ℕ) (v : Fin d → ℤ) (x : (Fin d → ℤ) → ℝ) :
    fieldShift d v x = fun u ↦ x (u + v) := rfl

@[grind =]
lemma fieldShift_apply (d : ℕ) (v : Fin d → ℤ) (x : (Fin d → ℤ) → ℝ) (u : Fin d → ℤ) :
    fieldShift d v x u = x (u + v) := rfl

/-- Shifting by `0` acts as the identity on real-valued fields. -/
@[simp] theorem fieldShift_zero (d : ℕ) (x : (Fin d → ℤ) → ℝ) : fieldShift d 0 x = x := by
  ext u; simp [fieldShift_apply]

/-- Additivity `fieldShift d (v + w) x = fieldShift d v (fieldShift d w x)` of the field shift. -/
theorem fieldShift_add (d : ℕ) (v w : Fin d → ℤ) (x : (Fin d → ℤ) → ℝ) :
    fieldShift d (v + w) x = fieldShift d v (fieldShift d w x) := by
  ext u; simp [fieldShift_apply, add_assoc, add_comm v w]

/-- Every shift `fieldShift d v` is measurable on `(Fin d → ℤ) → ℝ`. -/
theorem measurable_fieldShift (d : ℕ) (v : Fin d → ℤ) : Measurable (fieldShift d v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u + v)

/-- The uncurried shift map `(v, x) ↦ fieldShift d v x` is jointly measurable. -/
theorem measurable_fieldShift_uncurry (d : ℕ) : Measurable (uncurry (fieldShift d)) :=
  measurable_from_prod_countable_right fun v ↦ measurable_fieldShift d v

/-- `fieldShift d v` bundled as a measurable equivalence on `(Fin d → ℤ) → ℝ`. -/
@[expose] def fieldShiftEquiv (d : ℕ) (v : Fin d → ℤ) :
    ((Fin d → ℤ) → ℝ) ≃ᵐ ((Fin d → ℤ) → ℝ) where
  toFun := fieldShift d v
  invFun := fieldShift d (-v)
  left_inv x := by rw [← fieldShift_add, neg_add_cancel, fieldShift_zero]
  right_inv x := by rw [← fieldShift_add, add_neg_cancel, fieldShift_zero]
  measurable_toFun := measurable_fieldShift d v
  measurable_invFun := measurable_fieldShift d (-v)

@[simp] lemma fieldShiftEquiv_apply (d : ℕ) (v : Fin d → ℤ) (x : (Fin d → ℤ) → ℝ) :
    fieldShiftEquiv d v x = fieldShift d v x := rfl

@[simp] lemma fieldShiftEquiv_symm_apply (d : ℕ) (v : Fin d → ℤ) (x : (Fin d → ℤ) → ℝ) :
    (fieldShiftEquiv d v).symm x = fieldShift d (-v) x := rfl

private lemma forall_of_add_closure_single {d : ℕ} (P : (Fin d → ℤ) → Prop)
    (h0 : P 0) (hneg : ∀ v, P v → P (-v)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ l : Fin d, P (Pi.single l 1 : Fin d → ℤ)) (v : Fin d → ℤ) : P v := by
  have hnsmul : ∀ (k : ℕ) (w : Fin d → ℤ), P w → P (k • w) := fun k w hw ↦ by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [succ_nsmul]; exact hadd (k • w) w ih hw
  have hzsmul : ∀ (z : ℤ) (w : Fin d → ℤ), P w → P (z • w) := fun z w hw ↦ by
    cases z with
    | ofNat k => simpa [Int.ofNat_eq_natCast, natCast_zsmul] using hnsmul k w hw
    | negSucc k => rw [negSucc_zsmul]; exact hneg _ (hnsmul (k + 1) w hw)
  have hsum : ∀ (F : Finset (Fin d)) (g : Fin d → Fin d → ℤ),
      (∀ l ∈ F, P (g l)) → P (∑ l ∈ F, g l) := fun F g hg ↦ by
    classical
    induction F using Finset.induction with
    | empty => simpa using h0
    | @insert l F hl ih =>
      rw [Finset.sum_insert hl]
      exact hadd _ _ (hg l (Finset.mem_insert_self l F))
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  rw [fin_int_eq_sum_single v]
  exact hsum Finset.univ _ fun l _ ↦ hzsmul (v l) (Pi.single l 1 : Fin d → ℤ) (hsingle l)

/-- Characterization of `IsMeasurePreservingAddAction (fieldShift d) μ`. -/
theorem isMeasurePreservingAddAction_fieldShift_iff {d : ℕ} (μ : Measure ((Fin d → ℤ) → ℝ)) :
    IsMeasurePreservingAddAction (fieldShift d) μ ↔
      ∀ v : Fin d → ℤ, MeasurePreserving (fieldShift d v) μ μ := by
  rw [isMeasurePreservingAddAction_iff]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨fieldShift_zero d, fieldShift_add d,
    measurable_fieldShift_uncurry d, h⟩⟩

/-- Stationarity under every coordinate unit shift `fieldShift d (Pi.single l 1 : Fin d → ℤ)`
implies full `IsMeasurePreservingAddAction (fieldShift d) μ`. -/
theorem isMeasurePreservingAddAction_fieldShift_of_single {d : ℕ}
    {μ : Measure ((Fin d → ℤ) → ℝ)}
    (hcoord : ∀ l : Fin d, MeasurePreserving (fieldShift d (Pi.single l 1 : Fin d → ℤ)) μ μ) :
    IsMeasurePreservingAddAction (fieldShift d) μ := by
  rw [isMeasurePreservingAddAction_fieldShift_iff]
  refine forall_of_add_closure_single (fun v ↦ MeasurePreserving (fieldShift d v) μ μ)
    (by rw [show fieldShift d 0 = id from funext (fieldShift_zero d)]; exact MeasurePreserving.id μ)
    (fun v hv ↦ MeasurePreserving.symm (fieldShiftEquiv d v) hv)
    (fun a b ha hb ↦ by
      rw [show fieldShift d (a + b) = fieldShift d a ∘ fieldShift d b from
        funext (fieldShift_add d a b)]; exact ha.comp hb)
    hcoord

/-- Strict coordinate-shift-invariant sub-$\sigma$-algebra on `(Fin d → ℤ) → ℝ`. -/
@[expose, instance_reducible]
def strictFieldInvariantSigma (d : ℕ) : MeasurableSpace ((Fin d → ℤ) → ℝ) where
  MeasurableSet' s :=
    MeasurableSet s ∧ ∀ l : Fin d, fieldShift d (Pi.single l 1 : Fin d → ℤ) ⁻¹' s = s
  measurableSet_empty := ⟨.empty, fun _ ↦ preimage_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun l ↦ by rw [preimage_compl, hs.2 l]⟩
  measurableSet_iUnion f hf := ⟨.iUnion fun n ↦ (hf n).1, fun l ↦ by
    rw [preimage_iUnion]; ext x; simp only [mem_iUnion]
    exact exists_congr fun n ↦ by
      have hn := (hf n).2 l; exact ⟨fun h ↦ by rwa [← hn], fun h ↦ by rwa [hn]⟩⟩

lemma measurableSet_strictFieldInvariantSigma_def (d : ℕ) (s : Set ((Fin d → ℤ) → ℝ)) :
    MeasurableSet[strictFieldInvariantSigma d] s =
      (MeasurableSet s ∧ ∀ l : Fin d, fieldShift d (Pi.single l 1 : Fin d → ℤ) ⁻¹' s = s) := rfl

@[grind =]
lemma measurableSet_strictFieldInvariantSigma_iff {d : ℕ} {s : Set ((Fin d → ℤ) → ℝ)} :
    MeasurableSet[strictFieldInvariantSigma d] s ↔
      MeasurableSet s ∧ ∀ l : Fin d, fieldShift d (Pi.single l 1 : Fin d → ℤ) ⁻¹' s = s :=
  Iff.rfl

/-- `strictFieldInvariantSigma d` is a sub-$\sigma$-algebra of the product $\sigma$-algebra. -/
theorem strictFieldInvariantSigma_le (d : ℕ) :
    strictFieldInvariantSigma d ≤ MeasurableSpace.pi := fun _ hs ↦ hs.1

/-- Strict coordinate invariance is equivalent to strict invariance under all `fieldShift d v`. -/
theorem measurableSet_strictFieldInvariantSigma_iff_forall {d : ℕ}
    {s : Set ((Fin d → ℤ) → ℝ)} :
    MeasurableSet[strictFieldInvariantSigma d] s ↔
      MeasurableSet s ∧ ∀ v : Fin d → ℤ, fieldShift d v ⁻¹' s = s := by
  refine ⟨fun ⟨hs, hcoord⟩ ↦ ⟨hs, ?_⟩,
    fun ⟨hs, hall⟩ ↦ ⟨hs, fun l ↦ hall (Pi.single l 1 : Fin d → ℤ)⟩⟩
  refine forall_of_add_closure_single (fun v ↦ fieldShift d v ⁻¹' s = s)
    (by rw [show fieldShift d 0 = id from funext (fieldShift_zero d), preimage_id])
    (fun v hv ↦ by
      ext x; have hx := Set.ext_iff.mp hv (fieldShift d (-v) x)
      rw [mem_preimage, ← fieldShift_add, add_neg_cancel, fieldShift_zero] at hx
      simpa [mem_preimage] using hx.symm)
    (fun a b ha hb ↦ by
      rw [show fieldShift d (a + b) = fieldShift d a ∘ fieldShift d b from
        funext (fieldShift_add d a b), preimage_comp, ha, hb])
    hcoord

/-- Every strictly shift-invariant measurable set belongs to
`addActionInvariantSigma (fieldShift d) μ`. -/
theorem strictFieldInvariantSigma_le_addActionInvariantSigma (d : ℕ)
    (μ : Measure ((Fin d → ℤ) → ℝ)) :
    strictFieldInvariantSigma d ≤ addActionInvariantSigma (fieldShift d) μ := by
  intro s hs; rw [measurableSet_addActionInvariantSigma_iff]
  obtain ⟨hs_meas, hs_inv⟩ := measurableSet_strictFieldInvariantSigma_iff_forall.mp hs
  exact ⟨hs_meas, fun v ↦ by simp [hs_inv v]⟩

private lemma exists_strictFieldInvariantSigma_ae_eq {d : ℕ} {μ : Measure ((Fin d → ℤ) → ℝ)}
    {s : Set ((Fin d → ℤ) → ℝ)} (hs : MeasurableSet[addActionInvariantSigma (fieldShift d) μ] s) :
    ∃ s' : Set ((Fin d → ℤ) → ℝ),
      MeasurableSet[strictFieldInvariantSigma d] s' ∧ (s' : Set ((Fin d → ℤ) → ℝ)) =ᵐ[μ] s := by
  let s' : Set ((Fin d → ℤ) → ℝ) := ⋂ v : Fin d → ℤ, fieldShift d v ⁻¹' s
  have hs'_meas : MeasurableSet s' := MeasurableSet.iInter fun v ↦ (measurable_fieldShift d v) hs.1
  have hs'_inv : ∀ w : Fin d → ℤ, fieldShift d w ⁻¹' s' = s' := fun w ↦ by
    ext x; simp only [s', mem_preimage, mem_iInter]
    exact ⟨fun hx u ↦ by simpa [← fieldShift_add, add_sub_cancel] using hx (u - w),
      fun hx v ↦ by rw [← fieldShift_add]; exact hx (v + w)⟩
  have hs'_sub : s' ⊆ s := fun x hx ↦ by
    have h0 := mem_iInter.mp hx 0; rwa [mem_preimage, fieldShift_zero] at h0
  have hae : (s' : Set ((Fin d → ℤ) → ℝ)) =ᵐ[μ] s := by
    rw [ae_eq_set, sdiff_eq_empty.mpr hs'_sub, measure_empty]
    refine ⟨rfl, ?_⟩
    rw [show s \ s' = ⋃ v : Fin d → ℤ, s \ (fieldShift d v ⁻¹' s) by ext x; simp [s']]
    exact measure_iUnion_null fun v ↦
      measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ Or.inl ⟨hx1, hx2⟩) (hs.2 v)
  exact ⟨s', measurableSet_strictFieldInvariantSigma_iff_forall.mpr ⟨hs'_meas, hs'_inv⟩, hae⟩

/-- On any finite measure space over `(Fin d → ℤ) → ℝ`, conditional expectations with respect to
`strictFieldInvariantSigma d` and `addActionInvariantSigma (fieldShift d) μ` agree `μ`-a.e. -/
theorem condExp_strictFieldInvariantSigma_ae_eq {d : ℕ} (μ : Measure ((Fin d → ℤ) → ℝ))
    [IsFiniteMeasure μ] {h : ((Fin d → ℤ) → ℝ) → ℝ} (hh : Integrable h μ) :
    μ[h | strictFieldInvariantSigma d] =ᵐ[μ] μ[h | addActionInvariantSigma (fieldShift d) μ] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (addActionInvariantSigma_le (fieldShift d) μ) hh
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.mono
      (strictFieldInvariantSigma_le_addActionInvariantSigma d μ)).aestronglyMeasurable
  obtain ⟨s', hs'_strict, hs'_ae⟩ := exists_strictFieldInvariantSigma_ae_eq hs
  rw [setIntegral_congr_set hs'_ae.symm,
    setIntegral_condExp (strictFieldInvariantSigma_le d) hh hs'_strict,
    setIntegral_congr_set hs'_ae]

/-- On a probability space, ergodicity of `fieldShift d` in the mod-`μ` sense is equivalent to
`0`/`1` triviality of `strictFieldInvariantSigma d`. -/
theorem isErgodicAddAction_fieldShift_iff_strict {d : ℕ} (μ : Measure ((Fin d → ℤ) → ℝ))
    [IsProbabilityMeasure μ] :
    IsErgodicAddAction (fieldShift d) μ ↔
      ∀ s : Set ((Fin d → ℤ) → ℝ),
        MeasurableSet[strictFieldInvariantSigma d] s → μ s = 0 ∨ μ s = 1 := by
  rw [isErgodicAddAction_iff_prob]
  refine ⟨fun h s hs ↦ h (strictFieldInvariantSigma_le_addActionInvariantSigma d μ s hs),
    fun h s hs ↦ ?_⟩
  obtain ⟨s', hs'_strict, hs'_ae⟩ := exists_strictFieldInvariantSigma_ae_eq hs
  rw [← measure_congr hs'_ae]; exact h s' hs'_strict

/-- Under `0`/`1` triviality of `strictFieldInvariantSigma d`, conditional expectation collapses
`μ`-a.e. to the total integral `∫ y, h y ∂μ`. -/
theorem condExp_strictFieldInvariantSigma_ae_eq_integral {d : ℕ}
    (μ : Measure ((Fin d → ℤ) → ℝ)) [IsProbabilityMeasure μ]
    (htriv : ∀ s : Set ((Fin d → ℤ) → ℝ),
      MeasurableSet[strictFieldInvariantSigma d] s → μ s = 0 ∨ μ s = 1)
    {h : ((Fin d → ℤ) → ℝ) → ℝ} (hh : Integrable h μ) :
    μ[h | strictFieldInvariantSigma d] =ᵐ[μ] fun _ ↦ ∫ y, h y ∂μ :=
  (condExp_strictFieldInvariantSigma_ae_eq μ hh).trans
    (((isErgodicAddAction_fieldShift_iff_strict μ).mpr htriv).condExp_ae_eq_integral hh)

/-- Pointwise shift invariance of `μ[h | strictFieldInvariantSigma d]` for `v : Fin d → ℤ`. -/
theorem condExp_strictFieldInvariantSigma_comp_fieldShift_eq {d : ℕ}
    (μ : Measure ((Fin d → ℤ) → ℝ)) (h : ((Fin d → ℤ) → ℝ) → ℝ) (v : Fin d → ℤ)
    (y : (Fin d → ℤ) → ℝ) :
    μ[h | strictFieldInvariantSigma d] (fieldShift d v y) =
      μ[h | strictFieldInvariantSigma d] y := by
  let g := μ[h | strictFieldInvariantSigma d]
  have hg_meas : Measurable[strictFieldInvariantSigma d] g := stronglyMeasurable_condExp.measurable
  have hs_inv := (measurableSet_strictFieldInvariantSigma_iff_forall.mp
    (hg_meas (measurableSet_singleton (g y)))).2 v
  have hy_pre : y ∈ fieldShift d v ⁻¹' (g ⁻¹' {g y}) := by rw [hs_inv]; exact mem_singleton (g y)
  exact hy_pre

/-- Almost-everywhere shift invariance of `μ[h | strictFieldInvariantSigma d]`. -/
theorem condExp_strictFieldInvariantSigma_comp_fieldShift {d : ℕ}
    (μ : Measure ((Fin d → ℤ) → ℝ)) (h : ((Fin d → ℤ) → ℝ) → ℝ) (v : Fin d → ℤ) :
    (fun y ↦ μ[h | strictFieldInvariantSigma d] (fieldShift d v y)) =ᵐ[μ]
      μ[h | strictFieldInvariantSigma d] :=
  Eventually.of_forall (condExp_strictFieldInvariantSigma_comp_fieldShift_eq μ h v)

/-- Shift invariance inside conditional expectation:
`μ[fun y ↦ h (fieldShift d v y) | strictFieldInvariantSigma d]` agrees `μ`-a.e. with
`μ[h | strictFieldInvariantSigma d]`. -/
theorem condExp_comp_fieldShift_strictFieldInvariantSigma {d : ℕ}
    {μ : Measure ((Fin d → ℤ) → ℝ)} [IsFiniteMeasure μ]
    (hμ : IsMeasurePreservingAddAction (fieldShift d) μ)
    {h : ((Fin d → ℤ) → ℝ) → ℝ} (hh : Integrable h μ) (v : Fin d → ℤ) :
    μ[fun y ↦ h (fieldShift d v y) | strictFieldInvariantSigma d] =ᵐ[μ]
      μ[h | strictFieldInvariantSigma d] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (strictFieldInvariantSigma_le d)
    ((hμ.measurePreserving v).integrable_comp_of_integrable hh)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp (strictFieldInvariantSigma_le d) hh hs]
  have hinv := (measurableSet_strictFieldInvariantSigma_iff_forall.mp hs).2 v
  have hmap := (hμ.measurePreserving v).map_eq
  have htr : ∫ y in s, h y ∂Measure.map (fieldShift d v) μ =
      ∫ y in fieldShift d v ⁻¹' s, h (fieldShift d v y) ∂μ :=
    setIntegral_map hs.1 (by rw [hmap]; exact hh.aestronglyMeasurable)
      (hμ.measurable_apply v).aemeasurable
  rwa [hmap, hinv] at htr

/-- Bridge from any `IsPointwiseAveragingSetSeq` of `Finset`s on `(Fin d → ℤ, Measure.count)` to
almost-everywhere convergence of spatial shift averages to `μ[h | strictFieldInvariantSigma d]`. -/
theorem IsPointwiseAveragingSetSeq.ae_tendsto_fieldShift_avg_condExp {d : ℕ}
    {D : ℕ → Finset (Fin d → ℤ)}
    (hD : IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (D n : Set (Fin d → ℤ))))
    {μ : Measure ((Fin d → ℤ) → ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsMeasurePreservingAddAction (fieldShift d) μ)
    {h : ((Fin d → ℤ) → ℝ) → ℝ} (hh : Integrable h μ) :
    ∀ᵐ y ∂μ, Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, h (fieldShift d v y))
      atTop (𝓝 (μ[h | strictFieldInvariantSigma d] y)) := by
  filter_upwards [(isPointwiseAveragingSetSeq_iff.mp hD).2 μ (fieldShift d) hμ h hh,
    condExp_strictFieldInvariantSigma_ae_eq μ hh] with y hy_lim hy_ce
  rw [hy_ce]; simpa only [addActionSetAvg_count_finset] using hy_lim

/-- **Krengel's Spatial Birkhoff–Khinchin Pointwise Ergodic Theorem**:
for any regular additive Følner sequence `D : ℕ → Finset (Fin d → ℤ)` dominated by a monotone
sequence of nonempty boxes `Finset.Icc (a n) (b n)` with
`(Finset.Icc (a n) (b n)).card ≤ c * (D n).card`, any stationary probability measure `μ` on
`(Fin d → ℤ) → ℝ`, and any `Integrable h μ`, the spatial averages
`((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, h (fieldShift d v y)` converge `μ`-a.e. to
`μ[h | strictFieldInvariantSigma d] y`. -/
theorem ae_tendsto_fieldShift_avg_condExp {d : ℕ} (D : ℕ → Finset (Fin d → ℤ))
    {a b : ℕ → Fin d → ℤ} {c : ℝ} (hab : ∀ n, a n ≤ b n)
    (hmono : Monotone fun n ↦ Finset.Icc (a n) (b n))
    (hsub : ∀ n, D n ⊆ Finset.Icc (a n) (b n))
    (hreg : ∀ n, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card)
    (hfoel : IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ))))
    {μ : Measure ((Fin d → ℤ) → ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsMeasurePreservingAddAction (fieldShift d) μ)
    {h : ((Fin d → ℤ) → ℝ) → ℝ} (hh : Integrable h μ) :
    ∀ᵐ y ∂μ, Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, h (fieldShift d v y))
      atTop (𝓝 (μ[h | strictFieldInvariantSigma d] y)) :=
  (isPointwiseAveragingSetSeq_of_regular_isAddFoelner D hab hmono hsub hreg
    hfoel).ae_tendsto_fieldShift_avg_condExp hμ hh

/-- **Ergodic Spatial Birkhoff–Khinchin Ergodic Theorem**:
under `ae_tendsto_fieldShift_avg_condExp`, if `strictFieldInvariantSigma d` is `μ`-trivial
(`μ s = 0 ∨ μ s = 1`), the spatial averages converge `μ`-a.e. to `∫ z, h z ∂μ`. -/
theorem ae_tendsto_fieldShift_avg_integral {d : ℕ} (D : ℕ → Finset (Fin d → ℤ))
    {a b : ℕ → Fin d → ℤ} {c : ℝ} (hab : ∀ n, a n ≤ b n)
    (hmono : Monotone fun n ↦ Finset.Icc (a n) (b n))
    (hsub : ∀ n, D n ⊆ Finset.Icc (a n) (b n))
    (hreg : ∀ n, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card)
    (hfoel : IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ))))
    {μ : Measure ((Fin d → ℤ) → ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsMeasurePreservingAddAction (fieldShift d) μ)
    (htriv : ∀ s : Set ((Fin d → ℤ) → ℝ),
      MeasurableSet[strictFieldInvariantSigma d] s → μ s = 0 ∨ μ s = 1)
    {h : ((Fin d → ℤ) → ℝ) → ℝ} (hh : Integrable h μ) :
    ∀ᵐ y ∂μ, Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, h (fieldShift d v y))
      atTop (𝓝 (∫ z, h z ∂μ)) := by
  filter_upwards [ae_tendsto_fieldShift_avg_condExp D hab hmono hsub hreg hfoel hμ hh,
    condExp_strictFieldInvariantSigma_ae_eq_integral μ htriv hh] with y hlim hint
  rwa [hint] at hlim

end FieldShiftAndBirkhoff

/-! ### 5. Concrete Nontrivial Witnesses in `d = 2` -/

section Witnesses

private lemma card_Icc_vadd_single_symmDiff_le {d : ℕ} (u v : Fin d → ℤ) (l : Fin d) :
    (Finset.Icc u v ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ Finset.Icc u v)).card ≤
      2 * ∏ i ∈ Finset.univ.erase l, (Finset.Icc (u i) (v i)).card := by
  classical
  let e : Fin d → ℤ := (Pi.single l 1 : Fin d → ℤ)
  let B : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ if i = l then ({u l, v l + 1} : Finset ℤ) else Finset.Icc (u i) (v i)
  have hsub : Finset.Icc u v ∆ (e +ᵥ Finset.Icc u v) ⊆ B := by
    intro x hx; rw [Finset.mem_symmDiff] at hx; simp only [B, Fintype.mem_piFinset]
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hlo : ∀ j, u j ≤ x j := (Finset.mem_Icc.mp hx1).1
      have hhi : ∀ j, x j ≤ v j := (Finset.mem_Icc.mp hx1).2
      have hxl : x l = u l := by
        by_contra hne; apply hx2
        refine Finset.mem_vadd_finset.mpr ⟨x - e, Finset.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
          add_sub_cancel _ _⟩ <;> by_cases hj : j = l
        · subst hj; have := hlo j; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [e, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hlo j
        · subst hj; have := hhi j; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [e, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hhi j
      intro i; split_ifs with hil
      · subst hil; simp [hxl]
      · exact Finset.mem_Icc.mpr ⟨hlo i, hhi i⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx1
      have hlo : ∀ j, u j ≤ y j := (Finset.mem_Icc.mp hy).1
      have hhi : ∀ j, y j ≤ v j := (Finset.mem_Icc.mp hy).2
      have hyl : (e +ᵥ y) l = v l + 1 := by
        simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_same]
        by_contra hne; apply hx2
        refine Finset.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j = l
        · subst hj; have := hlo j
          simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]; exact hlo j
        · subst hj; have := hhi j
          simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]; exact hhi j
      intro i; split_ifs with hil
      · subst hil; simp [hyl]
      · simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_of_ne hil, zero_add, Finset.mem_Icc]
        exact ⟨hlo i, hhi i⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  simp only [↓reduceIte]
  have hprod : ∏ i ∈ Finset.univ.erase l,
      (if i = l then ({u l, v l + 1} : Finset ℤ) else Finset.Icc (u i) (v i)).card =
      ∏ i ∈ Finset.univ.erase l, (Finset.Icc (u i) (v i)).card :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [hprod]; exact Nat.mul_le_mul_right _ Finset.card_le_two

/-- Symmetric integer box `[-n, n]^d` in `Fin d → ℤ`. -/
@[expose] def symmBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun _ ↦ -(n : ℤ)) (fun _ ↦ n)

lemma symmBox_def (d n : ℕ) : symmBox d n = Finset.Icc (fun _ ↦ -(n : ℤ)) (fun _ ↦ n) := rfl

@[grind =]
lemma mem_symmBox_iff {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ symmBox d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ v i ∧ v i ≤ n := by
  simp [symmBox, Finset.mem_Icc, Pi.le_def, forall_and]

/-- Symmetric boxes `symmBox d n` form an additive Følner sequence on `(Fin d → ℤ, Measure.count)`.
-/
theorem isAddFoelner_symmBox (d : ℕ) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (symmBox d n : Set (Fin d → ℤ))) := by
  refine isAddFoelner_fin_int_of_tendsto_single_finset (symmBox d)
    (Eventually.of_forall fun n ↦ ⟨0, by simp [mem_symmBox_iff]⟩) fun l ↦ ?_
  have hle (n : ℕ) : ((symmBox d n ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ symmBox d n)).card : ℝ) /
      (symmBox d n).card ≤ 2 * (2 * (n : ℝ) + 1)⁻¹ := by
    have hcard1 : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
    have hnum : ((symmBox d n ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ symmBox d n)).card : ℝ) ≤
        ((2 * ∏ _i ∈ Finset.univ.erase l, (Finset.Icc (-(n : ℤ)) n).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_Icc_vadd_single_symmDiff_le _ _ l)
    have hpe : ∏ _i ∈ Finset.univ.erase l, (Finset.Icc (-(n : ℤ)) n).card =
        (2 * n + 1) ^ (d - 1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin, hcard1]
    have hcb : (symmBox d n).card = (2 * n + 1) ^ d := by
      rw [symmBox_def, Pi.card_Icc, Finset.prod_const, Finset.card_fin, hcard1]
    refine (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans_eq ?_
    rw [hpe, hcb]; push_cast
    rw [← pow_sub_one_mul (Fin.pos l).ne' (2 * (n : ℝ) + 1), mul_div_assoc, div_mul_eq_div_div,
      div_self (pow_ne_zero _ (by positivity)), one_div]
  refine squeeze_zero (fun _ ↦ by positivity) hle ?_
  simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos))).const_mul 2

/-- Symmetric boxes `symmBox d n` form a pointwise averaging sequence on
`(Fin d → ℤ, Measure.count)`. -/
theorem isPointwiseAveragingSetSeq_symmBox (d : ℕ) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n ↦ (symmBox d n : Set (Fin d → ℤ))) :=
  isPointwiseAveragingSetSeq_of_regular_isAddFoelner (symmBox d)
    (a := fun n _ ↦ -(n : ℤ)) (b := fun n _ ↦ (n : ℤ)) (c := 1) (fun n _ ↦ by dsimp; omega)
    (fun m n hmn x hx ↦ by
      simp only [Finset.mem_Icc, Pi.le_def] at hx ⊢
      exact ⟨fun i ↦ by linarith [hx.1 i], fun i ↦ by linarith [hx.2 i]⟩)
    (fun _ ↦ Subset.rfl) (fun _ ↦ by simp [symmBox_def]) (isAddFoelner_symmBox d)

/-- Non-convex L-shaped lattice sets `[- (n + 1), n + 1]^2 \ [1, n + 1]^2` in `Fin 2 → ℤ`. -/
@[expose] def lShapedBox (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Finset.Icc (fun _ ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ) + 1) \
    Finset.Icc (fun _ ↦ (1 : ℤ)) (fun _ ↦ (n : ℤ) + 1)

lemma lShapedBox_def (n : ℕ) :
    lShapedBox n = Finset.Icc (fun _ ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ) + 1) \
      Finset.Icc (fun _ ↦ (1 : ℤ)) (fun _ ↦ (n : ℤ) + 1) := rfl

@[grind =]
lemma mem_lShapedBox_iff {n : ℕ} {v : Fin 2 → ℤ} :
    v ∈ lShapedBox n ↔
      (∀ i : Fin 2, -((n : ℤ) + 1) ≤ v i ∧ v i ≤ (n : ℤ) + 1) ∧
        ¬ (∀ i : Fin 2, (1 : ℤ) ≤ v i ∧ v i ≤ (n : ℤ) + 1) := by
  simp [lShapedBox, Finset.mem_sdiff, Finset.mem_Icc, Pi.le_def, forall_and]

/-- For every `n ≥ 1`, `lShapedBox n` is genuinely non-convex: it is not the integer lattice
restriction of any convex subset of `Fin 2 → ℝ`. -/
theorem lShapedBox_not_convex_latticePoints {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ K : Set (Fin 2 → ℝ), Convex ℝ K ∧
      (lShapedBox n : Set (Fin 2 → ℤ)) = {k | (fun i ↦ (k i : ℝ)) ∈ K} := by
  rintro ⟨K, hconv, hK⟩
  let u : Fin 2 → ℤ := ![2, 0]; let v : Fin 2 → ℤ := ![0, 2]; let w : Fin 2 → ℤ := ![1, 1]
  have hu : u ∈ lShapedBox n := mem_lShapedBox_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [u] <;> omega,
      fun h ↦ by have := (h 1).1; dsimp [u] at this; omega⟩
  have hv : v ∈ lShapedBox n := mem_lShapedBox_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [v] <;> omega,
      fun h ↦ by have := (h 0).1; dsimp [v] at this; omega⟩
  have huK : (fun i ↦ (u i : ℝ)) ∈ K := by
    change u ∈ {k | (fun i ↦ (k i : ℝ)) ∈ K}; rw [← hK]; exact hu
  have hvK : (fun i ↦ (v i : ℝ)) ∈ K := by
    change v ∈ {k | (fun i ↦ (k i : ℝ)) ∈ K}; rw [← hK]; exact hv
  have hwK : (fun i ↦ (w i : ℝ)) ∈ K := by
    convert hconv huK hvK (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1
    ext i; fin_cases i <;> simp [u, v, w]
  have hwL : w ∈ lShapedBox n := by change w ∈ (lShapedBox n : Set (Fin 2 → ℤ)); rw [hK]; exact hwK
  exact (mem_lShapedBox_iff.mp hwL).2 fun i ↦ by fin_cases i <;> dsimp [w] <;> omega

private lemma lShapedBox_card (n : ℕ) : (lShapedBox n).card = 3 * n ^ 2 + 10 * n + 8 := by
  have hQ_sub : Finset.Icc (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ ↦ (n : ℤ) + 1) ⊆
      Finset.Icc (fun _ : Fin 2 ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ) + 1) := fun x hx ↦ by
    simp only [Finset.mem_Icc, Pi.le_def] at hx ⊢; exact ⟨fun i ↦ by linarith [(hx.1 i)], hx.2⟩
  have hB : (Finset.Icc (fun _ : Fin 2 ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ) + 1)).card =
      (2 * n + 3) ^ 2 := by
    rw [Pi.card_Icc, Finset.prod_const, Finset.card_fin, Int.card_Icc]; congr 1; omega
  have hQ : (Finset.Icc (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ ↦ (n : ℤ) + 1)).card = (n + 1) ^ 2 := by
    rw [Pi.card_Icc, Finset.prod_const, Finset.card_fin, Int.card_Icc]; congr 1; omega
  rw [lShapedBox_def, Finset.card_sdiff_of_subset hQ_sub, hB, hQ]; zify
  rw [Int.ofNat_sub (by exact_mod_cast (show (n + 1 : ℤ) ^ 2 ≤ (2 * n + 3 : ℤ) ^ 2 by nlinarith))]
  push_cast; ring

private lemma sdiff_symmDiff_vadd_subset {α : Type*} [AddCommGroup α] [DecidableEq α]
    (e : α) (A B : Finset α) :
    (A \ B) ∆ (e +ᵥ (A \ B)) ⊆ (A ∆ (e +ᵥ A)) ∪ (B ∆ (e +ᵥ B)) := by
  intro x hx
  have hv : ∀ S : Finset α, x ∈ e +ᵥ S ↔ x - e ∈ S := fun S ↦ by
    rw [Finset.mem_vadd_finset]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, vadd_eq_add] using hy,
      fun hxS ↦ ⟨x - e, hxS, add_sub_cancel _ _⟩⟩
  simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, hv] at hx ⊢; tauto

/-- Non-convex L-shaped sets `lShapedBox n` form an additive Følner sequence on
`(Fin 2 → ℤ, Measure.count)`. -/
theorem isAddFoelner_lShapedBox :
    IsAddFoelner (Fin 2 → ℤ) Measure.count atTop (fun n ↦ (lShapedBox n : Set (Fin 2 → ℤ))) := by
  refine isAddFoelner_fin_int_of_tendsto_single_finset lShapedBox
    (Eventually.of_forall fun n ↦ ⟨0, mem_lShapedBox_iff.mpr
      ⟨fun _ ↦ by simp; omega, fun h ↦ by have := (h 0).1; simp at this⟩⟩) fun l ↦ ?_
  let B (n : ℕ) : Finset (Fin 2 → ℤ) := Finset.Icc (fun _ ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ) + 1)
  let Q (n : ℕ) : Finset (Fin 2 → ℤ) := Finset.Icc (fun _ ↦ (1 : ℤ)) (fun _ ↦ (n : ℤ) + 1)
  have hsd_bound (n : ℕ) :
      (lShapedBox n ∆ ((Pi.single l 1 : Fin 2 → ℤ) +ᵥ lShapedBox n)).card ≤ 6 * n + 8 := by
    let e : Fin 2 → ℤ := (Pi.single l 1 : Fin 2 → ℤ)
    have hB_sd : (B n ∆ (e +ᵥ B n)).card ≤ 2 * (2 * n + 3) :=
      (card_Icc_vadd_single_symmDiff_le _ _ l).trans_eq <| by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin,
          pow_one, Int.card_Icc]; congr 1; omega
    have hQ_sd : (Q n ∆ (e +ᵥ Q n)).card ≤ 2 * (n + 1) :=
      (card_Icc_vadd_single_symmDiff_le _ _ l).trans_eq <| by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin,
          pow_one, Int.card_Icc]; congr 1; omega
    calc (lShapedBox n ∆ (e +ᵥ lShapedBox n)).card
        ≤ ((B n ∆ (e +ᵥ B n)) ∪ (Q n ∆ (e +ᵥ Q n))).card :=
          Finset.card_le_card (sdiff_symmDiff_vadd_subset e (B n) (Q n))
      _ ≤ (B n ∆ (e +ᵥ B n)).card + (Q n ∆ (e +ᵥ Q n)).card := Finset.card_union_le _ _
      _ ≤ 2 * (2 * n + 3) + 2 * (n + 1) := add_le_add hB_sd hQ_sd
      _ = 6 * n + 8 := by omega
  have hle (n : ℕ) : ((lShapedBox n ∆ ((Pi.single l 1 : Fin 2 → ℤ) +ᵥ lShapedBox n)).card : ℝ) /
      (lShapedBox n).card ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
    have hnum : ((lShapedBox n ∆ ((Pi.single l 1 : Fin 2 → ℤ) +ᵥ lShapedBox n)).card : ℝ) ≤
        6 * (n : ℝ) + 8 := by exact_mod_cast hsd_bound n
    have hden : ((lShapedBox n).card : ℝ) = 3 * (n : ℝ) ^ 2 + 10 * n + 8 := by
      rw [lShapedBox_card]; push_cast; ring
    refine (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans ?_
    rw [hden, div_le_iff₀ (by positivity)]
    calc (6 * (n : ℝ) + 8) ≤ 2 * (3 * (n : ℝ) ^ 2 + 10 * n + 8) / ((n : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
      _ = 2 * ((n : ℝ) + 1)⁻¹ * (3 * (n : ℝ) ^ 2 + 10 * n + 8) := by ring
  refine squeeze_zero (fun _ ↦ by positivity) hle ?_
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)

/-- Positive witness: non-convex L-shaped sets `lShapedBox n` form a regular pointwise averaging
sequence on `(Fin 2 → ℤ, Measure.count)`. -/
theorem isPointwiseAveragingSetSeq_lShapedBox :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n ↦ (lShapedBox n : Set (Fin 2 → ℤ))) := by
  refine isPointwiseAveragingSetSeq_of_regular_isAddFoelner lShapedBox
    (a := fun n _ ↦ -((n : ℤ) + 1)) (b := fun n _ ↦ (n : ℤ) + 1) (c := 2)
    (fun n _ ↦ by dsimp; omega)
    (fun m n hmn x hx ↦ by
      simp only [Finset.mem_Icc, Pi.le_def] at hx ⊢
      exact ⟨fun i ↦ by linarith [hx.1 i], fun i ↦ by linarith [hx.2 i]⟩)
    (fun _ ↦ Finset.sdiff_subset) (fun n ↦ ?_) isAddFoelner_lShapedBox
  have hB : (Finset.Icc (fun _ : Fin 2 ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ) + 1)).card =
      (2 * n + 3) ^ 2 := by
    rw [Pi.card_Icc, Finset.prod_const, Finset.card_fin, Int.card_Icc]; congr 1; omega
  rw [hB, lShapedBox_card]; push_cast; nlinarith

/-- Alternating parity-chessboard field on `Fin 2 → ℤ`. -/
@[expose] def chessboardField : (Fin 2 → ℤ) → ℝ := fun u ↦ if Even (u 0 + u 1) then 1 else -1

/-- Uniform probability distribution on `{chessboardField, -chessboardField}` in
`(Fin 2 → ℤ) → ℝ`. -/
@[expose] noncomputable def chessboardProb : Measure ((Fin 2 → ℤ) → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac chessboardField + Measure.dirac (-chessboardField))

lemma chessboardProb_def :
    chessboardProb =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac chessboardField + Measure.dirac (-chessboardField)) := rfl

@[expose] instance instIsProbabilityMeasureChessboardProb : IsProbabilityMeasure chessboardProb :=
  ⟨by
    rw [chessboardProb_def, smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma fieldShift_single_chessboardField (l : Fin 2) :
    fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ) chessboardField = -chessboardField := by
  ext u
  have hparity : Even ((u + (Pi.single l 1 : Fin 2 → ℤ)) 0 +
      (u + (Pi.single l 1 : Fin 2 → ℤ)) 1) ↔ ¬ Even (u 0 + u 1) := by
    fin_cases l <;> simp [Pi.add_apply, add_assoc, Int.even_add, ← Int.not_even_iff_odd] <;> tauto
  simp only [fieldShift_apply, chessboardField, Pi.neg_apply, hparity]
  by_cases he : Even (u 0 + u 1) <;> simp [he]

private lemma fieldShift_single_neg_chessboardField (l : Fin 2) :
    fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ) (-chessboardField) = chessboardField := by
  have hneg : ∀ x : (Fin 2 → ℤ) → ℝ, fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ) (-x) =
      -fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ) x := fun x ↦ by ext u; simp [fieldShift_apply]
  rw [hneg, fieldShift_single_chessboardField l, neg_neg]

/-- `chessboardProb` defines a jointly measurable shift-invariant additive action on
`(Fin 2 → ℤ) → ℝ`. -/
theorem isMeasurePreservingAddAction_fieldShift_chessboardProb :
    IsMeasurePreservingAddAction (fieldShift 2) chessboardProb := by
  refine isMeasurePreservingAddAction_fieldShift_of_single fun l ↦
    ⟨measurable_fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ), ?_⟩
  rw [chessboardProb_def,
    Measure.map_smul _ (measurable_fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ)).aemeasurable,
    Measure.map_add _ _ (measurable_fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ)),
    Measure.map_dirac' (measurable_fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ)),
    Measure.map_dirac' (measurable_fieldShift 2 (Pi.single l 1 : Fin 2 → ℤ)),
    fieldShift_single_chessboardField l, fieldShift_single_neg_chessboardField l, add_comm]

/-- `chessboardProb` is strictly ergodic under `strictFieldInvariantSigma 2`. -/
theorem ergodic_strictFieldInvariantSigma_chessboardProb :
    ∀ s : Set ((Fin 2 → ℤ) → ℝ),
      MeasurableSet[strictFieldInvariantSigma 2] s →
        chessboardProb s = 0 ∨ chessboardProb s = 1 := by
  intro s hs
  have hs_meas := (measurableSet_strictFieldInvariantSigma_iff.mp hs).1
  have hinv := (measurableSet_strictFieldInvariantSigma_iff.mp hs).2 0
  have hequiv : chessboardField ∈ s ↔ -chessboardField ∈ s := by
    have h1 : chessboardField ∈ fieldShift 2 (Pi.single 0 1 : Fin 2 → ℤ) ⁻¹' s ↔
        chessboardField ∈ s := by rw [hinv]
    simpa [mem_preimage, fieldShift_single_chessboardField 0] using h1.symm
  by_cases hc : chessboardField ∈ s
  · right; have hnc : -chessboardField ∈ s := hequiv.mp hc
    rw [chessboardProb_def, smul_apply, smul_eq_mul, add_apply,
      Measure.dirac_apply' _ hs_meas, Measure.dirac_apply' _ hs_meas,
      indicator_of_mem hc, indicator_of_mem hnc, Pi.one_apply, Pi.one_apply, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · left; have hnc : -chessboardField ∉ s := fun h ↦ hc (hequiv.mpr h)
    rw [chessboardProb_def, smul_apply, smul_eq_mul, add_apply,
      Measure.dirac_apply' _ hs_meas, Measure.dirac_apply' _ hs_meas,
      indicator_of_notMem hc, indicator_of_notMem hnc, add_zero, mul_zero]

/-- Concrete witness of Krengel's spatial Birkhoff–Khinchin theorem: L-shaped ergodic averages of
`y ↦ y 0` under `chessboardProb` converge almost surely to `0`. -/
theorem ae_tendsto_lShapedBox_chessboardProb :
    ∀ᵐ y ∂chessboardProb,
      Tendsto (fun n ↦ ((lShapedBox n).card : ℝ)⁻¹ * ∑ v ∈ lShapedBox n, fieldShift 2 v y 0)
        atTop (𝓝 (0 : ℝ)) := by
  have hm : StronglyMeasurable (fun y : (Fin 2 → ℤ) → ℝ ↦ y 0) :=
    (measurable_pi_apply 0).stronglyMeasurable
  have hd1 := integrable_dirac' hm eNorm_lt_top (a := chessboardField)
  have hd2 := integrable_dirac' hm eNorm_lt_top (a := -chessboardField)
  have hint : Integrable (fun y : (Fin 2 → ℤ) → ℝ ↦ y 0) chessboardProb := by
    rw [chessboardProb_def]; exact (hd1.add_measure hd2).smul_measure (by simp)
  have hint_eq : ∫ z : (Fin 2 → ℤ) → ℝ, z 0 ∂chessboardProb = 0 := by
    rw [chessboardProb_def, integral_smul_measure, smul_eq_mul,
      integral_add_measure hd1 hd2, integral_dirac' _ _ hm, integral_dirac' _ _ hm]; simp
  have hae := isPointwiseAveragingSetSeq_lShapedBox.ae_tendsto_fieldShift_avg_condExp
    isMeasurePreservingAddAction_fieldShift_chessboardProb hint
  filter_upwards [hae, condExp_strictFieldInvariantSigma_ae_eq_integral chessboardProb
    ergodic_strictFieldInvariantSigma_chessboardProb hint] with y hlim hce
  rwa [hce, hint_eq] at hlim

end Witnesses

end PaperLib.MeasureTheory
