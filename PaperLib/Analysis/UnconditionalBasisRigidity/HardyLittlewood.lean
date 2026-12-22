/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.HardyMaximal
public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicMaximal
public import PaperLib.Analysis.UnconditionalBasisRigidity.SmoothRamp
import Mathlib.MeasureTheory.Function.Floor

/-!
# Shifted Dyadic Maximal Operator and Peetre Maximal Bound

This module develops the finite-level maximal and Peetre machinery needed for the Littlewood–Paley
`$g_\lambda^*$` inequality in `LittlewoodPaley.lean` and the 1D Hilbert-valued wavelet analysis
inequality in `HardyWavelet.lean`:

1. Elementary torus distance continuity and bounded-measurable integrability helpers.
2. Finite-level step dyadic maximal operator `dyadicMaxStep L h` and 1/3-shifted maximal operator
   `shiftedMaxStep L h`, reusing `DyadicMaximal.doob_strong_lp` at `q = 2`, plus the 1/3-shift
   covering lemma for all intervals `[θ - t, θ + t]` with `2^{-L} ≤ t ≤ 1/2`.
3. Poisson kernel decay `P(r, α) ≤ 4 / ((1 - r) * (1 + torusDist α 0 / (1 - r))^2)` and the
   Peetre maximal bound for entire vector-valued functions `F : ℂ → Fin M → ℂ`.
-/

@[expose] public section

open scoped BigOperators Real
open Complex Finset Real MeasureTheory HardyMaximal PolydiscHardy SmoothRamp

namespace HardyLittlewood

/-! ### Section 1: Elementary torus distance and bounded-measurable integrability helpers -/

/-- `torusDist` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_torusDist : Continuous fun p : ℝ × ℝ ↦ torusDist p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, by linarith, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  rw [Real.dist_eq, abs_lt]
  have h1 : torusDist q.1 p.1 ≤ |q.1 - p.1| := by
    simpa using torusDist_le_abs_sub_int q.1 p.1 0
  have h2 : torusDist p.2 q.2 ≤ |p.2 - q.2| := by
    simpa using torusDist_le_abs_sub_int p.2 q.2 0
  have hd1 : |q.1 - p.1| < ε / 2 := by simpa [Real.dist_eq] using hq.1
  have hd2 : |p.2 - q.2| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hq.2
  have hle1 : torusDist q.1 q.2 ≤ torusDist q.1 p.1 + torusDist p.1 p.2 + torusDist p.2 q.2 := by
    linarith [torusDist_triangle q.1 p.1 q.2, torusDist_triangle p.1 p.2 q.2]
  have hle2 : torusDist p.1 p.2 ≤ torusDist p.1 q.1 + torusDist q.1 q.2 + torusDist q.2 p.2 := by
    linarith [torusDist_triangle p.1 q.1 p.2, torusDist_triangle q.1 q.2 p.2]
  rw [torusDist_symm p.1 q.1, torusDist_symm q.2 p.2] at hle2
  constructor <;> linarith

/-- When `|x - y| ≤ 1/2`, `torusDist x y` equals `|x - y|`. -/
theorem torusDist_eq_abs_of_abs_le_half {x y : ℝ} (h : |x - y| ≤ 1 / 2) :
    torusDist x y = |x - y| := by
  refine le_antisymm ?_ ?_
  · simpa using torusDist_le_abs_sub_int x y 0
  · change |x - y| ≤ |x - y - (round (x - y) : ℝ)|
    set k : ℤ := round (x - y)
    have hxy := abs_le.mp h
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have hpos : 0 ≤ x - y - (k : ℝ) := by linarith
      rw [abs_of_nonneg hpos]
      linarith [le_abs_self (x - y), neg_le_abs (x - y), hxy.1, hxy.2]
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
      have hneg : x - y - (k : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith [le_abs_self (x - y), neg_le_abs (x - y), hxy.1, hxy.2]

/-- Any bounded measurable function `ℝ → ℝ` is `IntervalIntegrable` on every interval. -/
theorem intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ θ : ℝ, |g θ| ≤ B) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have hconst : IntegrableOn (fun _ : ℝ ↦ B) (Set.uIoc a b) volume := by
    refine integrableOn_const ?_
    simp [Set.uIoc]
  exact hconst.mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hB θ)

/-- Integral of `Set.indicator (Set.Icc c d) f` over `[a, b]` when `a ≤ c ≤ d ≤ b`. -/
private lemma integral_indicator_Icc_of_subset {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) (f : ℝ → ℝ) :
    ∫ u in a..b, Set.indicator (Set.Icc c d) f u = ∫ u in c..d, f u := by
  rw [intervalIntegral.integral_of_le (hac.trans (hcd.trans hdb)),
    intervalIntegral.integral_of_le hcd]
  have h1 : (fun u ↦ Set.indicator (Set.Icc c d) f u) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun u ↦ Set.indicator (Set.Ioc c d) f u :=
    MeasureTheory.ae_restrict_of_ae
      ((MeasureTheory.Ioc_ae_eq_Icc : Set.Ioc c d =ᵐ[volume] Set.Icc c d).symm.mono fun u hu ↦ by
        simp only [Set.indicator_apply, hu])
  rw [MeasureTheory.integral_congr_ae h1, MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc c d ∩ Set.Ioc a b = Set.Ioc c d :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hac hdb)
  rw [hinter]

/-! ### Section 2: Finite-level dyadic step maximal operator and 1/3-shift covering -/

/-- Cell average of `h : ℝ → ℝ` on the `x`-th level-`L` dyadic interval `[x/2^L, (x+1)/2^L]`. -/
noncomputable def cellAvg (L : ℕ) (h : ℝ → ℝ) (x : Fin (2 ^ L)) : ℝ :=
  (2 ^ L : ℝ) * ∫ ψ in ((x.val : ℝ) / (2 ^ L : ℝ))..(((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), h ψ

@[simp] theorem cellAvg_zero_fn (L : ℕ) (x : Fin (2 ^ L)) : cellAvg L (fun _ ↦ 0) x = 0 := by
  simp [cellAvg]

theorem cellAvg_nonneg {L : ℕ} {h : ℝ → ℝ} (hh : ∀ ψ, 0 ≤ h ψ) (x : Fin (2 ^ L)) :
    0 ≤ cellAvg L h x := by
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ?_ fun ψ _ ↦ hh ψ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ x.val) (by positivity)

/-- Exact average of `cellAvg L h` over any dyadic interval `I` of level `≤ L`. -/
theorem dyadicIntervalAvg_cellAvg {L : ℕ} {h : ℝ → ℝ} (hh : Continuous h) {I : DyadicInterval}
    (hI : I.level ≤ L) :
    dyadicIntervalAvg I (cellAvg L h) =
      I.len⁻¹ * ∫ ψ in ((I.pos.val : ℝ) / (2 ^ I.level : ℝ))..
        (((I.pos.val + 1 : ℕ) : ℝ) / (2 ^ I.level : ℝ)), h ψ := by
  rw [dyadicIntervalAvg_def]
  congr 1
  set s : ℕ := 2 ^ (L - I.level)
  have hs_pos : 0 < s := by positivity
  have hpow : 2 ^ I.level * s = 2 ^ L := by
    dsimp only [s]; rw [← pow_add, Nat.add_sub_of_le hI]
  let toFin : {k : ℕ // k ∈ Finset.Ico (I.pos.val * s) ((I.pos.val + 1) * s)} → Fin (2 ^ L) :=
    fun k ↦ ⟨k.val, by
      have hk := (Finset.mem_Ico.mp k.property).2
      have hbound : (I.pos.val + 1) * s ≤ 2 ^ I.level * s :=
        Nat.mul_le_mul_right s (Nat.succ_le_of_lt I.pos.isLt)
      omega⟩
  have hfilt : (univ.filter fun y : Fin (2 ^ L) ↦ I.memGrid y) =
      (Finset.Ico (I.pos.val * s) ((I.pos.val + 1) * s)).attach.image toFin := by
    ext y
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hy
      rcases hy.2 with ⟨_, hdiv⟩
      have hlo : I.pos.val * s ≤ y.val := by
        rw [← hdiv]; exact Nat.div_mul_le_self y.val s
      have hhi : y.val < (I.pos.val + 1) * s := by
        rw [← hdiv, Nat.add_mul, one_mul]
        have hlt := Nat.lt_div_mul_add hs_pos (a := y.val)
        omega
      exact ⟨⟨y.val, Finset.mem_Ico.mpr ⟨hlo, hhi⟩⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    · rintro ⟨⟨k, hk⟩, _, rfl⟩
      rw [Finset.mem_Ico] at hk
      refine ⟨Finset.mem_univ _, hI, le_antisymm ?_ ((Nat.le_div_iff_mul_le hs_pos).mpr hk.1)⟩
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs_pos).mpr hk.2)
  rw [hfilt, Finset.sum_image (by
    intro a _ b _ hab; exact Subtype.ext (congrArg Fin.val hab)), Finset.mul_sum]
  have hterm : ∑ k ∈ (Finset.Ico (I.pos.val * s) ((I.pos.val + 1) * s)).attach,
        ((2 : ℝ) ^ L)⁻¹ * cellAvg L h (toFin k) =
      ∑ k ∈ Finset.Ico (I.pos.val * s) ((I.pos.val + 1) * s),
        ∫ ψ in ((k : ℝ) / (2 ^ L : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), h ψ := by
    rw [← Finset.sum_attach (Finset.Ico (I.pos.val * s) ((I.pos.val + 1) * s))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [cellAvg, toFin]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hterm]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ ↦ (k : ℝ) / (2 ^ L : ℝ)) (f := h) (μ := volume)
    (m := I.pos.val * s) (n := (I.pos.val + 1) * s)
    (Nat.mul_le_mul_right s (Nat.le_succ I.pos.val))
    (fun _ _ ↦ hh.intervalIntegrable _ _)
  rw [hadj]
  have hpowR : (2 ^ I.level : ℝ) * (s : ℝ) = (2 ^ L : ℝ) := by exact_mod_cast hpow
  have hsR : (s : ℝ) ≠ 0 := by positivity
  congr 1
  · push_cast; rw [← hpowR]; field_simp [hsR]
  · push_cast; rw [← hpowR]; field_simp [hsR]

/-- Cauchy–Schwarz on level-`L` cells: `(2^L)⁻¹ ∑ (cellAvg L h x)^2 ≤ ∫_0^1 (h ψ)^2`. -/
theorem sum_cellAvg_sq_le {L : ℕ} {h : ℝ → ℝ} (hh : Continuous h) :
    ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (cellAvg L h x) ^ 2 ≤
      ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 := by
  have hcell : ∀ k : Fin (2 ^ L),
      ((2 : ℝ) ^ L)⁻¹ * (cellAvg L h k) ^ 2 ≤
        ∫ ψ in ((k.val : ℝ) / (2 ^ L : ℝ))..(((k.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), (h ψ) ^ 2 := by
    intro k
    set a : ℝ := (k.val : ℝ) / (2 ^ L : ℝ)
    set b : ℝ := ((k.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)
    set c : ℝ := cellAvg L h k
    have hab : a ≤ b :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) (by positivity)
    have hba : b - a = ((2 : ℝ) ^ L)⁻¹ := by
      dsimp only [a, b]; push_cast; field_simp; ring
    have hnn : 0 ≤ ∫ ψ in a..b, (h ψ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : ∀ ψ : ℝ, (h ψ - c) ^ 2 = (h ψ) ^ 2 - 2 * c * h ψ + c ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hnn
    have h1 : Continuous fun ψ : ℝ ↦ (h ψ) ^ 2 := hh.pow 2
    have h2 : Continuous fun ψ : ℝ ↦ 2 * c * h ψ := continuous_const.mul hh
    have h12 : Continuous fun ψ : ℝ ↦ (h ψ) ^ 2 - 2 * c * h ψ := h1.sub h2
    rw [intervalIntegral.integral_add (h12.intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_sub (h1.intervalIntegrable a b) (h2.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hba]
      at hnn
    have hc_int : ∫ ψ in a..b, h ψ = ((2 : ℝ) ^ L)⁻¹ * c := by
      dsimp only [c, cellAvg, a, b]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hc_int] at hnn
    linarith
  calc ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (cellAvg L h x) ^ 2
      = ∑ x : Fin (2 ^ L), ((2 : ℝ) ^ L)⁻¹ * (cellAvg L h x) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ x : Fin (2 ^ L),
          ∫ ψ in ((x.val : ℝ) / (2 ^ L : ℝ))..(((x.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), (h ψ) ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ hcell x
    _ = ∑ k ∈ Finset.range (2 ^ L),
          ∫ ψ in ((k : ℝ) / (2 ^ L : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), (h ψ) ^ 2 :=
        Fin.sum_univ_eq_sum_range
          (fun k ↦ ∫ ψ in ((k : ℝ) / (2 ^ L : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), (h ψ) ^ 2)
          (2 ^ L)
    _ = ∫ ψ in ((0 : ℕ) : ℝ) / (2 ^ L : ℝ)..(((2 ^ L : ℕ) : ℝ) / (2 ^ L : ℝ)), (h ψ) ^ 2 :=
        intervalIntegral.sum_integral_adjacent_intervals
          (a := fun k : ℕ ↦ (k : ℝ) / (2 ^ L : ℝ)) (f := fun ψ ↦ (h ψ) ^ 2) (μ := volume)
          (fun _ _ ↦ (hh.pow 2).intervalIntegrable _ _)
    _ = ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 := by simp

/-- Helper converting an integer index to `Fin (2 ^ L)` (measurable from discrete `ℤ`). -/
def gridIdxOfInt (L : ℕ) (n : ℤ) : Fin (2 ^ L) :=
  ⟨n.toNat % 2 ^ L, Nat.mod_lt _ (by positivity)⟩

/-- Level-`L` grid cell index of `θ : ℝ` modulo `1`. -/
noncomputable def gridIdx (L : ℕ) (θ : ℝ) : Fin (2 ^ L) :=
  gridIdxOfInt L ⌊Int.fract θ * (2 ^ L : ℝ)⌋

@[simp] theorem gridIdx_add_one (L : ℕ) (θ : ℝ) : gridIdx L (θ + 1) = gridIdx L θ := by
  simp [gridIdx, Int.fract_add_one]

theorem measurable_gridIdx (L : ℕ) : Measurable (gridIdx L) := by
  unfold gridIdx
  have h1 : Measurable (gridIdxOfInt L) := measurable_of_countable _
  have h2 : Measurable fun θ : ℝ ↦ ⌊Int.fract θ * (2 ^ L : ℝ)⌋ :=
    (measurable_fract.mul_const _).floor
  exact h1.comp h2

theorem gridIdx_eq_of_mem_Ico {L : ℕ} (k : Fin (2 ^ L)) {θ : ℝ}
    (hlo : (k.val : ℝ) / (2 ^ L : ℝ) ≤ θ) (hhi : θ < ((k.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)) :
    gridIdx L θ = k := by
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hlo
  have hθ1 : θ < 1 := lt_of_lt_of_le hhi ((div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.succ_le_of_lt k.isLt))
  have hfr : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθ0, hθ1⟩
  have hlo' : ((k.val : ℤ) : ℝ) ≤ Int.fract θ * (2 ^ L : ℝ) := by
    rw [hfr]; exact_mod_cast (div_le_iff₀ (by positivity)).mp hlo
  have hhi' : Int.fract θ * (2 ^ L : ℝ) < ((k.val : ℤ) + 1 : ℝ) := by
    rw [hfr]
    have h1 := (lt_div_iff₀ (by positivity)).mp hhi
    push_cast at h1 ⊢; exact h1
  have hfl : ⌊Int.fract θ * (2 ^ L : ℝ)⌋ = (k.val : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hlo', hhi'⟩
  ext
  simp [gridIdx, gridIdxOfInt, hfl, Nat.mod_eq_of_lt k.isLt]

theorem memGrid_gridIdx_of_mem_Ico {L : ℕ} {I : DyadicInterval} (hI : I.level ≤ L) (m : ℤ)
    {θ : ℝ} (hlo : (m : ℝ) + (I.pos.val : ℝ) / (2 ^ I.level : ℝ) ≤ θ)
    (hhi : θ < (m : ℝ) + ((I.pos.val + 1 : ℕ) : ℝ) / (2 ^ I.level : ℝ)) :
    I.memGrid (gridIdx L θ) := by
  have hsub0 : 0 ≤ θ - (m : ℝ) := by
    have : 0 ≤ (I.pos.val : ℝ) / (2 ^ I.level : ℝ) := by positivity
    linarith
  have hsub1 : θ - (m : ℝ) < 1 := by
    have : ((I.pos.val + 1 : ℕ) : ℝ) / (2 ^ I.level : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt I.pos.isLt)
    linarith
  have hfr : Int.fract θ = θ - (m : ℝ) :=
    Int.fract_eq_iff.mpr ⟨hsub0, hsub1, ⟨m, by ring⟩⟩
  set s : ℕ := 2 ^ (L - I.level)
  have hs_pos : 0 < s := by positivity
  have hpow : 2 ^ I.level * s = 2 ^ L := by
    dsimp only [s]; rw [← pow_add, Nat.add_sub_of_le hI]
  have hpowR : (2 ^ I.level : ℝ) * (s : ℝ) = (2 ^ L : ℝ) := by exact_mod_cast hpow
  have hlo' : ((I.pos.val * s : ℕ) : ℝ) ≤ Int.fract θ * (2 ^ L : ℝ) := by
    rw [hfr, ← hpowR]; push_cast
    have h1 : (I.pos.val : ℝ) ≤ (θ - (m : ℝ)) * (2 ^ I.level : ℝ) :=
      (div_le_iff₀ (by positivity)).mp (by linarith)
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
  have hhi' : Int.fract θ * (2 ^ L : ℝ) < (((I.pos.val + 1) * s : ℕ) : ℝ) := by
    rw [hfr, ← hpowR]; push_cast
    have h1 : (θ - (m : ℝ)) * (2 ^ I.level : ℝ) < ((I.pos.val + 1 : ℕ) : ℝ) :=
      (lt_div_iff₀ (by positivity)).mp (by linarith)
    push_cast at h1
    nlinarith [show (0 : ℝ) < (s : ℝ) by positivity]
  have hfl_lo : ((I.pos.val * s : ℕ) : ℤ) ≤ ⌊Int.fract θ * (2 ^ L : ℝ)⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hlo')
  have hfl_hi : ⌊Int.fract θ * (2 ^ L : ℝ)⌋ < (((I.pos.val + 1) * s : ℕ) : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hhi')
  have hfl_nn : 0 ≤ ⌊Int.fract θ * (2 ^ L : ℝ)⌋ := le_trans (by positivity) hfl_lo
  have hnat_lo : I.pos.val * s ≤ ⌊Int.fract θ * (2 ^ L : ℝ)⌋.toNat := by omega
  have hnat_hi : ⌊Int.fract θ * (2 ^ L : ℝ)⌋.toNat < (I.pos.val + 1) * s := by omega
  have hfl_lt_pow : ⌊Int.fract θ * (2 ^ L : ℝ)⌋.toNat < 2 ^ L := by
    have hbound : (I.pos.val + 1) * s ≤ 2 ^ I.level * s :=
      Nat.mul_le_mul_right s (Nat.succ_le_of_lt I.pos.isLt)
    omega
  refine ⟨hI, ?_⟩
  change (⌊Int.fract θ * (2 ^ L : ℝ)⌋.toNat % 2 ^ L) / s = I.pos.val
  rw [Nat.mod_eq_of_lt hfl_lt_pow]
  exact le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs_pos).mpr hnat_hi))
    ((Nat.le_div_iff_mul_le hs_pos).mpr hnat_lo)

/-- Exact `[0, 1]` integral of any function pulled back along `gridIdx L`. -/
theorem integral_comp_gridIdx {L : ℕ} (F : Fin (2 ^ L) → ℝ) :
    ∫ θ in (0 : ℝ)..1, F (gridIdx L θ) = ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), F x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ F (gridIdx L θ)) volume a b := fun a b ↦
    intervalIntegrable_of_measurable_bounded
      ((measurable_of_countable F).comp (measurable_gridIdx L))
      (B := ∑ x : Fin (2 ^ L), |F x|)
      (fun θ ↦ Finset.single_le_sum (fun x _ ↦ abs_nonneg (F x)) (mem_univ (gridIdx L θ))) a b
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / (2 ^ L : ℝ)) (f := fun θ ↦ F (gridIdx L θ)) (μ := volume)
    (n := 2 ^ L) (fun k _ ↦ hint _ _)
  have h01 : ∫ θ in (0 : ℝ)..1, F (gridIdx L θ) =
      ∑ k ∈ Finset.range (2 ^ L),
        ∫ θ in ((k : ℝ) / (2 ^ L : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)), F (gridIdx L θ) := by
    rw [hadj]; push_cast; simp
  rw [h01, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set a : ℝ := (k.val : ℝ) / (2 ^ L : ℝ)
  set b : ℝ := ((k.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) (by positivity)
  have hba : b - a = ((2 : ℝ) ^ L)⁻¹ := by
    dsimp only [a, b]; push_cast; field_simp; ring
  have hae : (fun θ ↦ F (gridIdx L θ)) =ᵐ[volume.restrict (Set.Ioc a b)] fun _ ↦ F k := by
    have h1 : (fun θ ↦ F (gridIdx L θ)) =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ F k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [gridIdx_eq_of_mem_Ico k hθ.1.le hθ.2]
    rwa [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc] at h1
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul, hba]

/-- Finite-level dyadic step maximal function on `ℝ`. -/
noncomputable def dyadicMaxStep (L : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  dyadicMax (cellAvg L h) (gridIdx L θ)

@[simp] theorem dyadicMaxStep_add_one (L : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    dyadicMaxStep L h (θ + 1) = dyadicMaxStep L h θ := by
  simp [dyadicMaxStep]

theorem dyadicMaxStep_nonneg {L : ℕ} {h : ℝ → ℝ} (hh : ∀ ψ, 0 ≤ h ψ) (θ : ℝ) :
    0 ≤ dyadicMaxStep L h θ :=
  dyadicMax_nonneg (cellAvg_nonneg hh) (gridIdx L θ)

theorem measurable_dyadicMaxStep (L : ℕ) (h : ℝ → ℝ) : Measurable (dyadicMaxStep L h) :=
  (measurable_of_countable _).comp (measurable_gridIdx L)

/-- Shifted finite-level dyadic step maximal function (standard grid + 1/3-shifted grid). -/
noncomputable def shiftedMaxStep (L : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  dyadicMaxStep L h θ + dyadicMaxStep L (fun ψ ↦ h (ψ + 1 / 3)) (θ - 1 / 3)

@[simp] theorem shiftedMaxStep_add_one (L : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    shiftedMaxStep L h (θ + 1) = shiftedMaxStep L h θ := by
  unfold shiftedMaxStep
  have h1 : θ + 1 - 1 / 3 = (θ - 1 / 3) + 1 := by ring
  rw [dyadicMaxStep_add_one, h1, dyadicMaxStep_add_one]

theorem shiftedMaxStep_nonneg {L : ℕ} {h : ℝ → ℝ} (hh : ∀ ψ, 0 ≤ h ψ) (θ : ℝ) :
    0 ≤ shiftedMaxStep L h θ :=
  add_nonneg (dyadicMaxStep_nonneg hh θ) (dyadicMaxStep_nonneg (fun _ ↦ hh _) _)

theorem measurable_shiftedMaxStep (L : ℕ) (h : ℝ → ℝ) : Measurable (shiftedMaxStep L h) :=
  (measurable_dyadicMaxStep L h).add
    ((measurable_dyadicMaxStep L _).comp (measurable_id.sub_const _))

/-- Uniform `L²` bound on `dyadicMaxStep L h` via `DyadicMaximal.doob_strong_lp` at `q = 2`. -/
theorem integral_dyadicMaxStep_sq_le {L : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (hh_nn : ∀ ψ, 0 ≤ h ψ) :
    ∫ θ in (0 : ℝ)..1, (dyadicMaxStep L h θ) ^ 2 ≤ 64 * ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 := by
  have hdoob := doob_strong_lp (N := L) (q := 2) (by norm_num) (g := cellAvg L h)
    (cellAvg_nonneg hh_nn)
  have hcoef : (2 : ℝ) ^ (2 : ℝ) / (1 - (2 : ℝ) ^ (1 - (2 : ℝ))) = 8 := by
    have h1 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have h2 : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
      have : (1 : ℝ) - 2 = -1 := by norm_num
      rw [this, Real.rpow_neg_one]; norm_num
    rw [h1, h2]; norm_num
  rw [hcoef] at hdoob
  set A : ℝ := ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicMax (cellAvg L h) x) ^ 2
  set B : ℝ := ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (cellAvg L h x) ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdoob' : A ^ (1 / 2 : ℝ) ≤ 8 * B ^ (1 / 2 : ℝ) := by
    simpa only [A, B, Real.rpow_two] using hdoob
  have hsq : A ≤ 64 * B := by
    have h1 : (A ^ (1 / 2 : ℝ)) ^ 2 ≤ (8 * B ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hA_nn _) hdoob' 2
    have hA2 : (A ^ (1 / 2 : ℝ)) ^ 2 = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num
    have hB2 : (B ^ (1 / 2 : ℝ)) ^ 2 = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num
    rw [hA2, mul_pow, hB2] at h1
    linarith
  have hA_eq : ∫ θ in (0 : ℝ)..1, (dyadicMaxStep L h θ) ^ 2 = A :=
    integral_comp_gridIdx (fun x ↦ (dyadicMax (cellAvg L h) x) ^ 2)
  rw [hA_eq]
  exact hsq.trans (mul_le_mul_of_nonneg_left (sum_cellAvg_sq_le hh) (by norm_num))

/-- Uniform `L²` bound on `shiftedMaxStep L h` for continuous 1-periodic `h ≥ 0`. -/
theorem integral_shiftedMaxStep_sq_le {L : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (hh_per : Function.Periodic h 1) (hh_nn : ∀ ψ, 0 ≤ h ψ) :
    ∫ θ in (0 : ℝ)..1, (shiftedMaxStep L h θ) ^ 2 ≤ 256 * ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 := by
  let g₁ : ℝ → ℝ := dyadicMaxStep L h
  let g₂ : ℝ → ℝ := fun θ ↦ dyadicMaxStep L (fun ψ ↦ h (ψ + 1 / 3)) (θ - 1 / 3)
  have hg₁_int : IntervalIntegrable (fun θ ↦ 2 * (g₁ θ) ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bounded
      (measurable_const.mul ((measurable_dyadicMaxStep L h).pow_const 2))
      (B := 2 * ∑ x : Fin (2 ^ L), (dyadicMax (cellAvg L h) x) ^ 2) (fun θ ↦ ?_) 0 1
    rw [abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (mem_univ (gridIdx L θ))) (by norm_num)
  have hg₂_int : IntervalIntegrable (fun θ ↦ 2 * (g₂ θ) ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bounded
      (measurable_const.mul (((measurable_dyadicMaxStep L _).comp
        (measurable_id.sub_const _)).pow_const 2))
      (B := 2 * ∑ x : Fin (2 ^ L),
        (dyadicMax (cellAvg L fun ψ ↦ h (ψ + 1 / 3)) x) ^ 2) (fun θ ↦ ?_) 0 1
    rw [abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (mem_univ (gridIdx L (θ - 1 / 3))))
      (by norm_num)
  have hsh_int : IntervalIntegrable (fun θ ↦ (shiftedMaxStep L h θ) ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_shiftedMaxStep L h).pow_const 2)
      (B := 2 * ∑ x : Fin (2 ^ L), (dyadicMax (cellAvg L h) x) ^ 2 +
        2 * ∑ x : Fin (2 ^ L), (dyadicMax (cellAvg L fun ψ ↦ h (ψ + 1 / 3)) x) ^ 2)
      (fun θ ↦ ?_) 0 1
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : (g₁ θ) ^ 2 ≤ ∑ x : Fin (2 ^ L), (dyadicMax (cellAvg L h) x) ^ 2 :=
      Finset.single_le_sum (f := fun x ↦ (dyadicMax (cellAvg L h) x) ^ 2)
        (fun x _ ↦ sq_nonneg _) (mem_univ (gridIdx L θ))
    have h2 : (g₂ θ) ^ 2 ≤
        ∑ x : Fin (2 ^ L), (dyadicMax (cellAvg L fun ψ ↦ h (ψ + 1 / 3)) x) ^ 2 :=
      Finset.single_le_sum (f := fun x ↦ (dyadicMax (cellAvg L fun ψ ↦ h (ψ + 1 / 3)) x) ^ 2)
        (fun x _ ↦ sq_nonneg _) (mem_univ (gridIdx L (θ - 1 / 3)))
    change (g₁ θ + g₂ θ) ^ 2 ≤ _
    nlinarith [sq_nonneg (g₁ θ - g₂ θ)]
  have hmono : ∫ θ in (0 : ℝ)..1, (shiftedMaxStep L h θ) ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, (2 * (g₁ θ) ^ 2 + 2 * (g₂ θ) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hsh_int (hg₁_int.add hg₂_int) fun θ _ ↦ by
      change (g₁ θ + g₂ θ) ^ 2 ≤ 2 * (g₁ θ) ^ 2 + 2 * (g₂ θ) ^ 2
      nlinarith [sq_nonneg (g₁ θ - g₂ θ)]
  rw [intervalIntegral.integral_add hg₁_int hg₂_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hbound₁ : ∫ θ in (0 : ℝ)..1, (g₁ θ) ^ 2 ≤ 64 * ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 :=
    integral_dyadicMaxStep_sq_le hh hh_nn
  have hbound₂ : ∫ θ in (0 : ℝ)..1, (g₂ θ) ^ 2 ≤ 64 * ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 := by
    have hshift : ∫ θ in (0 : ℝ)..1, (g₂ θ) ^ 2 =
        ∫ u in (0 : ℝ)..1, (dyadicMaxStep L (fun ψ ↦ h (ψ + 1 / 3)) u) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ ↦ (dyadicMaxStep L (fun ψ ↦ h (ψ + 1 / 3)) u) ^ 2)
        (a := (0 : ℝ)) (b := 1) (1 / 3 : ℝ)
      have hper : Function.Periodic
          (fun u : ℝ ↦ (dyadicMaxStep L (fun ψ ↦ h (ψ + 1 / 3)) u) ^ 2) 1 := fun u ↦ by
        simp [dyadicMaxStep_add_one]
      have hpeq := hper.intervalIntegral_add_eq (0 - 1 / 3 : ℝ) 0
      have heq1 : (0 - 1 / 3 : ℝ) + 1 = 1 - 1 / 3 := by ring
      rw [heq1, zero_add] at hpeq
      simpa [g₂] using hsub.trans hpeq
    rw [hshift]
    have hle := integral_dyadicMaxStep_sq_le (L := L) (h := fun ψ ↦ h (ψ + 1 / 3))
      (hh.comp (continuous_id.add continuous_const)) (fun ψ ↦ hh_nn (ψ + 1 / 3))
    have hper2 : ∫ ψ in (0 : ℝ)..1, (h (ψ + 1 / 3)) ^ 2 = ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ ↦ (h u) ^ 2) (a := (0 : ℝ)) (b := 1) (1 / 3 : ℝ)
      have hper : Function.Periodic (fun u : ℝ ↦ (h u) ^ 2) 1 := fun u ↦ by
        dsimp only; rw [hh_per u]
      have hpeq := hper.intervalIntegral_add_eq (1 / 3 : ℝ) 0
      rw [zero_add, add_comm (1 / 3 : ℝ) 1] at hpeq
      rw [zero_add] at hsub
      exact hsub.trans hpeq
    rwa [hper2] at hle
  linarith

private lemma two_pow_mod_three_ne_zero (k : ℕ) : (2 : ℤ) ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [pow_succ, Int.mul_emod]
      omega

/-- **1/3-Shift Covering Lemma**: for all `θ : ℝ` and `t ∈ [2^{-L}, 1/2]`, the centered average
of a continuous 1-periodic nonnegative `h` over `[θ - t, θ + t]` is bounded by
`8 * shiftedMaxStep L h θ`. -/
theorem avg_le_eight_mul_shiftedMaxStep {L : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (hh_per : Function.Periodic h 1) (hh_nn : ∀ ψ, 0 ≤ h ψ) (θ : ℝ) {t : ℝ}
    (ht_lo : ((2 : ℝ) ^ L)⁻¹ ≤ t) (ht_hi : t ≤ 1 / 2) :
    (2 * t)⁻¹ * ∫ ψ in (θ - t)..(θ + t), h ψ ≤ 8 * shiftedMaxStep L h θ := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  -- Case 1: `t ≥ 1 / 8`, use the full-torus average (level 0).
  by_cases hbig : 1 / 8 ≤ t
  · have hsub : ∫ ψ in (θ - t)..(θ + t), h ψ ≤ ∫ ψ in (θ - t)..(θ - t + 1), h ψ := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (f := h) (μ := volume) (a := θ - t) (b := θ + t) (c := θ - t + 1)
        (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
      have htail : 0 ≤ ∫ ψ in (θ + t)..(θ - t + 1), h ψ :=
        intervalIntegral.integral_nonneg (by linarith) fun ψ _ ↦ hh_nn ψ
      linarith
    have hper_int : ∫ ψ in (θ - t)..(θ - t + 1), h ψ = ∫ ψ in (0 : ℝ)..1, h ψ := by
      simpa [zero_add] using hh_per.intervalIntegral_add_eq (θ - t) 0
    have hroot : ∫ ψ in (0 : ℝ)..1, h ψ ≤ dyadicMaxStep L h θ := by
      have havg := dyadicIntervalAvg_cellAvg hh (L := L) (I := DyadicInterval.root)
        (by rw [DyadicInterval.root_level]; exact Nat.zero_le L)
      have hpos0 : DyadicInterval.root.pos.val = 0 := by
        have hlt : DyadicInterval.root.pos.val < 1 :=
          lt_of_lt_of_eq DyadicInterval.root.pos.isLt (by rw [DyadicInterval.root_level, pow_zero])
        omega
      rw [DyadicInterval.len_def, hpos0, DyadicInterval.root_level] at havg
      simp only [pow_zero, inv_one, one_mul, div_one, Nat.cast_zero, zero_add, Nat.cast_one] at havg
      rw [← havg]
      exact dyadicIntervalAvg_le_dyadicMax (DyadicInterval.root_memGrid (gridIdx L θ))
    have hinv : (2 * t)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hnn_int : 0 ≤ ∫ ψ in (θ - t)..(θ + t), h ψ :=
      intervalIntegral.integral_nonneg (by linarith) fun ψ _ ↦ hh_nn ψ
    have hmax_nn : 0 ≤ dyadicMaxStep L h θ := dyadicMaxStep_nonneg hh_nn θ
    have hsh_ge : dyadicMaxStep L h θ ≤ shiftedMaxStep L h θ := by
      unfold shiftedMaxStep
      linarith [dyadicMaxStep_nonneg (L := L) (h := fun ψ ↦ h (ψ + 1 / 3))
        (fun ψ ↦ hh_nn (ψ + 1 / 3)) (θ - 1 / 3)]
    calc (2 * t)⁻¹ * ∫ ψ in (θ - t)..(θ + t), h ψ
        ≤ 4 * ∫ ψ in (θ - t)..(θ + t), h ψ := mul_le_mul_of_nonneg_right hinv hnn_int
      _ ≤ 4 * ∫ ψ in (0 : ℝ)..1, h ψ := by linarith [hsub, hper_int]
      _ ≤ 4 * dyadicMaxStep L h θ := mul_le_mul_of_nonneg_left hroot (by norm_num)
      _ ≤ 8 * shiftedMaxStep L h θ := by linarith
  -- Case 2: `t < 1 / 8`, find the largest dyadic level `k < L` with `8 * t ≤ 2^{-k}`.
  · push Not at hbig
    let S : Finset ℕ := (Finset.range (L + 1)).filter fun k ↦ 8 * t ≤ ((2 : ℝ) ^ k)⁻¹
    have h0S : 0 ∈ S := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ L), ?_⟩
      rw [pow_zero, inv_one]; linarith
    set k : ℕ := S.max' ⟨0, h0S⟩
    have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hk_le : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hkS).1)
    have hk_bound : 8 * t ≤ ((2 : ℝ) ^ k)⁻¹ := (mem_filter.mp hkS).2
    have hk_lt : k < L := by
      rcases hk_le.eq_or_lt with hEq | hlt
      · rw [hEq] at hk_bound; linarith
      · exact hlt
    have hk_tight : ((2 : ℝ) ^ k)⁻¹ < 16 * t := by
      by_contra hnot; push Not at hnot
      have hsucc_mem : k + 1 ∈ S := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        rw [pow_succ, mul_inv]
        linarith
      have hle := Finset.le_max' S (k + 1) hsucc_mem
      omega
    -- Helper: if `[θ - t, θ + t]` fits strictly inside `[n/2^k, (n+1)/2^k)`, bound by `8 * max`.
    have hbranch : ∀ (h' : ℝ → ℝ) (hh' : Continuous h') (hh'_per : Function.Periodic h' 1)
        (hh'_nn : ∀ ψ, 0 ≤ h' ψ) (θ' : ℝ) (n : ℤ),
        (n : ℝ) / (2 ^ k : ℝ) ≤ θ' - t → θ' + t < ((n + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) →
        (2 * t)⁻¹ * ∫ ψ in (θ' - t)..(θ' + t), h' ψ ≤ 8 * dyadicMaxStep L h' θ' := by
      intro h' hh' hh'_per hh'_nn θ' n hlo hhi
      set K : ℤ := (2 : ℤ) ^ k
      have hK_pos : (0 : ℤ) < K := by positivity
      set q : ℤ := n / K
      set r_int : ℤ := n % K
      have hr0 : 0 ≤ r_int := Int.emod_nonneg n hK_pos.ne'
      have hr_lt : r_int < K := Int.emod_lt_of_pos n hK_pos
      have hn_eq : n = q * K + r_int := by
        have := Int.emod_add_mul_ediv n K; dsimp only [q, r_int]; linarith
      set r : ℕ := r_int.toNat
      have hK_eq : K = ((2 ^ k : ℕ) : ℤ) := by dsimp only [K]; push_cast; rfl
      have hr_lt_nat : r < 2 ^ k := by dsimp only [r]; omega
      let I : DyadicInterval := ⟨k, ⟨r, hr_lt_nat⟩⟩
      have hleft_eq : (n : ℝ) / (2 ^ k : ℝ) = (q : ℝ) + (r : ℝ) / (2 ^ k : ℝ) := by
        have hr_cast : (r : ℝ) = (r_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
        have hnR : (n : ℝ) = (q : ℝ) * (2 ^ k : ℝ) + (r : ℝ) := by
          rw [hr_cast]; exact_mod_cast hn_eq
        rw [hnR]; field_simp
      have hright_eq : ((n + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) =
          (q : ℝ) + ((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
        have hr_cast : (r : ℝ) = (r_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
        have hnR : ((n + 1 : ℤ) : ℝ) = (q : ℝ) * (2 ^ k : ℝ) + ((r + 1 : ℕ) : ℝ) := by
          have hn1 : (n + 1 : ℤ) = q * K + (r_int + 1) := by linarith [hn_eq]
          have hn1R : ((n + 1 : ℤ) : ℝ) = (q : ℝ) * (2 ^ k : ℝ) + ((r_int + 1 : ℤ) : ℝ) := by
            exact_mod_cast hn1
          rw [hn1R]; push_cast; rw [hr_cast]
        rw [hnR]; field_simp
      have hgrid : I.memGrid (gridIdx L θ') :=
        memGrid_gridIdx_of_mem_Ico hk_le q (by linarith [hleft_eq]) (by linarith [hright_eq])
      have hint_le : ∫ ψ in (θ' - t)..(θ' + t), h' ψ ≤
          ∫ ψ in ((q : ℝ) + (r : ℝ) / (2 ^ k : ℝ))..
            ((q : ℝ) + ((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), h' ψ := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (f := h') (μ := volume) (a := (q : ℝ) + (r : ℝ) / (2 ^ k : ℝ))
          (b := θ' - t) (c := θ' + t) (hh'.intervalIntegrable _ _) (hh'.intervalIntegrable _ _)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (f := h') (μ := volume) (a := (q : ℝ) + (r : ℝ) / (2 ^ k : ℝ))
          (b := θ' + t) (c := (q : ℝ) + ((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))
          (hh'.intervalIntegrable _ _) (hh'.intervalIntegrable _ _)
        have hnn1 : 0 ≤ ∫ ψ in ((q : ℝ) + (r : ℝ) / (2 ^ k : ℝ))..(θ' - t), h' ψ :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ hh'_nn _
        have hnn2 : 0 ≤ ∫ ψ in (θ' + t)..((q : ℝ) + ((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), h' ψ :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ hh'_nn _
        linarith
      have hshift_q : ∫ ψ in ((q : ℝ) + (r : ℝ) / (2 ^ k : ℝ))..
            ((q : ℝ) + ((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), h' ψ =
          ∫ ψ in ((r : ℝ) / (2 ^ k : ℝ))..(((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), h' ψ := by
        have hcomp := intervalIntegral.integral_comp_add_left (f := h') (q : ℝ)
          (a := (r : ℝ) / (2 ^ k : ℝ)) (b := ((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
        have hqper := hh'_per.int_mul q ψ
        simpa [mul_one, add_comm] using hqper
      have havg := dyadicIntervalAvg_cellAvg hh' (L := L) (I := I) hk_le
      have hmax := dyadicIntervalAvg_le_dyadicMax (g := cellAvg L h') hgrid
      have hint_I : ∫ ψ in ((r : ℝ) / (2 ^ k : ℝ))..(((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), h' ψ ≤
          ((2 : ℝ) ^ k)⁻¹ * dyadicMaxStep L h' θ' := by
        have h1 : I.len * dyadicIntervalAvg I (cellAvg L h') =
            ∫ ψ in ((r : ℝ) / (2 ^ k : ℝ))..(((r + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), h' ψ := by
          rw [havg, ← mul_assoc, mul_inv_cancel₀ I.len_pos.ne', one_mul]
        rw [← h1]
        have hlen : I.len = ((2 : ℝ) ^ k)⁻¹ := by simp [I, DyadicInterval.len_def]
        rw [hlen]
        exact mul_le_mul_of_nonneg_left hmax (by positivity)
      have hcoef : (2 * t)⁻¹ * ((2 : ℝ) ^ k)⁻¹ ≤ 8 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      calc (2 * t)⁻¹ * ∫ ψ in (θ' - t)..(θ' + t), h' ψ
          ≤ (2 * t)⁻¹ * (((2 : ℝ) ^ k)⁻¹ * dyadicMaxStep L h' θ') :=
            mul_le_mul_of_nonneg_left (hint_le.trans (hshift_q ▸ hint_I)) (by positivity)
        _ = ((2 * t)⁻¹ * ((2 : ℝ) ^ k)⁻¹) * dyadicMaxStep L h' θ' := by ring
        _ ≤ 8 * dyadicMaxStep L h' θ' :=
            mul_le_mul_of_nonneg_right hcoef (dyadicMaxStep_nonneg hh'_nn θ')
    -- Check unshifted grid vs 1/3-shifted grid via `3 ∤ 2^k`.
    set n : ℤ := ⌊(θ - t) * (2 ^ k : ℝ)⌋
    have hn_lo : (n : ℝ) / (2 ^ k : ℝ) ≤ θ - t :=
      (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hn_lt : θ - t < ((n + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) :=
      (lt_div_iff₀ (by positivity)).mpr (by push_cast; exact Int.lt_floor_add_one _)
    by_cases hfit1 : θ + t < ((n + 1 : ℤ) : ℝ) / (2 ^ k : ℝ)
    · have h1 := hbranch h hh hh_per hh_nn θ n hn_lo hfit1
      unfold shiftedMaxStep
      linarith [dyadicMaxStep_nonneg (L := L) (h := fun ψ ↦ h (ψ + 1 / 3))
        (fun ψ ↦ hh_nn (ψ + 1 / 3)) (θ - 1 / 3)]
    · push Not at hfit1
      set m : ℤ := ⌊(θ - 1 / 3 - t) * (2 ^ k : ℝ)⌋
      have hm_lo : (m : ℝ) / (2 ^ k : ℝ) ≤ (θ - 1 / 3) - t :=
        (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
      have hm_lt : (θ - 1 / 3) - t < ((m + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) :=
        (lt_div_iff₀ (by positivity)).mpr (by push_cast; exact Int.lt_floor_add_one _)
      have hfit2 : (θ - 1 / 3) + t < ((m + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) := by
        by_contra hnot; push Not at hnot
        -- Both `(n + 1) / 2^k` and `(m + 1) / 2^k + 1/3` lie in `(θ - t, θ + t]`.
        set p : ℝ := ((n + 1 : ℤ) : ℝ) / (2 ^ k : ℝ)
        set q : ℝ := ((m + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) + 1 / 3
        have hpq : |p - q| < 2 * t := by
          dsimp only [p, q]; rw [abs_lt]; constructor <;> linarith
        have hscaled : 3 * (2 ^ k : ℝ) * |p - q| < 3 / 4 := by
          have h1 : 3 * (2 ^ k : ℝ) * |p - q| < 3 * (2 ^ k : ℝ) * (2 * t) :=
            mul_lt_mul_of_pos_left hpq (by positivity)
          have h2 : (2 ^ k : ℝ) * (8 * t) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hk_bound (by positivity : (0 : ℝ) ≤ 2 ^ k)
            rwa [mul_inv_cancel₀ (by positivity)] at this
          linarith
        set D : ℤ := 3 * (n + 1) - 3 * (m + 1) - (2 : ℤ) ^ k
        have hD_real : (D : ℝ) = 3 * (2 ^ k : ℝ) * (p - q) := by
          dsimp only [D, p, q]; push_cast; field_simp; ring
        have hD_abs : |(D : ℝ)| < 1 := by
          rw [hD_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * 2 ^ k)]
          linarith
        have hD_zero : D = 0 := by
          have h1 : (|D| : ℝ) < 1 := by simpa using hD_abs
          have h2 : |D| < 1 := by exact_mod_cast h1
          have h3 := abs_lt.mp h2
          omega
        have hdiv : (2 : ℤ) ^ k = 3 * (n - m) := by dsimp only [D] at hD_zero; omega
        have hmod : (2 : ℤ) ^ k % 3 = 0 := by rw [hdiv]; exact Int.mul_emod_right 3 (n - m)
        exact two_pow_mod_three_ne_zero k hmod
      let h' : ℝ → ℝ := fun ψ ↦ h (ψ + 1 / 3)
      have hh' : Continuous h' := hh.comp (continuous_id.add continuous_const)
      have hh'_per : Function.Periodic h' 1 := fun ψ ↦ by
        dsimp only [h']
        have : ψ + 1 + 1 / 3 = (ψ + 1 / 3) + 1 := by ring
        rw [this, hh_per]
      have h2 := hbranch h' hh' hh'_per (fun ψ ↦ hh_nn _) (θ - 1 / 3) m hm_lo hfit2
      have hshift_int : ∫ ψ in (θ - t)..(θ + t), h ψ =
          ∫ u in ((θ - 1 / 3) - t)..((θ - 1 / 3) + t), h' u := by
        have hcomp := intervalIntegral.integral_comp_add_right (f := h) (1 / 3 : ℝ)
          (a := (θ - 1 / 3) - t) (b := (θ - 1 / 3) + t)
        rw [show (θ - 1 / 3) - t + 1 / 3 = θ - t by ring,
          show (θ - 1 / 3) + t + 1 / 3 = θ + t by ring] at hcomp
        exact hcomp.symm
      rw [hshift_int]
      unfold shiftedMaxStep
      linarith [dyadicMaxStep_nonneg (L := L) hh_nn θ]

/-! ### Section 3: Poisson kernel decay and Peetre maximal bound -/

/-- Exact identity `‖ζ - r‖^2 = (1 - r)^2 + r * ‖ζ - 1‖^2` for `‖ζ‖ = 1` and `r : ℝ`. -/
private lemma norm_sub_real_sq_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (r : ℝ) :
    ‖ζ - (r : ℂ)‖ ^ 2 = (1 - r) ^ 2 + r * ‖ζ - 1‖ ^ 2 := by
  have h1 : ‖ζ - (r : ℂ)‖ ^ 2 = 1 - 2 * r * ζ.re + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      have := congrArg (· ^ 2) hζ
      rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith [hζ2]
  have h2 : ‖ζ - 1‖ ^ 2 = 2 - 2 * ζ.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      have := congrArg (· ^ 2) hζ
      rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith [hζ2]
  rw [h1, h2]; ring

/-- Poisson kernel decay bound for `1 / 2 ≤ r < 1`:
`poissonKernel 0 (r e^{2πiφ}) (e^{2πiψ}) ≤ 4 / ((1 - r) * (1 + torusDist ψ φ / (1 - r))^2)`. -/
theorem poissonKernel_le_decay {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) (φ ψ : ℝ) :
    poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) ≤
      4 / ((1 - r) * (1 + torusDist ψ φ / (1 - r)) ^ 2) := by
  have hδ : 0 < 1 - r := sub_pos.mpr hr1
  have hr_nn : 0 ≤ r := by linarith
  rw [poissonKernel_def, sub_zero, sub_zero, norm_unitCircle, one_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn, norm_unitCircle, mul_one]
  have hrot : ‖unitCircle ψ - (r : ℂ) * unitCircle φ‖ =
      ‖unitCircle (ψ - φ) - (r : ℂ)‖ := by
    have hmul : unitCircle (ψ - φ) - (r : ℂ) =
        unitCircle (-φ) * (unitCircle ψ - (r : ℂ) * unitCircle φ) := by
      rw [mul_sub, ← unitCircle_add, ← mul_assoc, mul_comm (unitCircle (-φ)) (r : ℂ),
        mul_assoc, ← unitCircle_add, neg_add_cancel, unitCircle_zero, mul_one]
      congr 2; ring
    rw [hmul, norm_mul, norm_unitCircle, one_mul]
  rw [hrot, norm_sub_real_sq_of_norm_eq_one (norm_unitCircle (ψ - φ)) r]
  have hsine : 4 * torusDist ψ φ ≤ ‖unitCircle (ψ - φ) - 1‖ := by
    rw [← torusDist_sub_zero ψ φ]
    exact four_mul_torusDist_le_norm_exp_sub_one (ψ - φ)
  have hden : (1 / 2 : ℝ) * ((1 - r) + torusDist ψ φ) ^ 2 ≤
      (1 - r) ^ 2 + r * ‖unitCircle (ψ - φ) - 1‖ ^ 2 := by
    have hsq : 16 * (torusDist ψ φ) ^ 2 ≤ ‖unitCircle (ψ - φ) - 1‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity [torusDist_nonneg ψ φ]) hsine 2
      linarith
    have h1 : 8 * (torusDist ψ φ) ^ 2 ≤ r * ‖unitCircle (ψ - φ) - 1‖ ^ 2 := by
      nlinarith [sq_nonneg (torusDist ψ φ)]
    nlinarith [sq_nonneg ((1 - r) - torusDist ψ φ), sq_nonneg (torusDist ψ φ)]
  have hpos_d : 0 < (1 / 2 : ℝ) * ((1 - r) + torusDist ψ φ) ^ 2 := by
    have : 0 < (1 - r) + torusDist ψ φ := by linarith [torusDist_nonneg ψ φ]
    positivity
  have hnum : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  calc (1 - r ^ 2) / ((1 - r) ^ 2 + r * ‖unitCircle (ψ - φ) - 1‖ ^ 2)
      ≤ (2 * (1 - r)) / ((1 / 2 : ℝ) * ((1 - r) + torusDist ψ φ) ^ 2) :=
        div_le_div₀ (by positivity) hnum hpos_d hden
    _ = 4 / ((1 - r) * (1 + torusDist ψ φ / (1 - r)) ^ 2) := by
        have hrew : (1 - r) + torusDist ψ φ = (1 - r) * (1 + torusDist ψ φ / (1 - r)) := by
          field_simp [hδ.ne']
        rw [hrew, mul_pow]
        field_simp [hδ.ne']
        ring

/-- **Peetre maximal bound** on the Poisson integral of a continuous 1-periodic nonnegative `h`. -/
theorem poisson_integral_le_peetre {L : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (hh_per : Function.Periodic h 1) (hh_nn : ∀ ψ, 0 ≤ h ψ)
    {r : ℝ} (hr0 : 1 / 2 ≤ r) (hrL : r ≤ 1 - ((2 : ℝ) ^ L)⁻¹) (θ φ : ℝ) :
    ∫ ψ in (0 : ℝ)..1, poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) * h ψ ≤
      512 * (1 + torusDist θ φ / (1 - r)) ^ 2 * shiftedMaxStep L h θ := by
  set δ : ℝ := 1 - r
  have hδ_lo : ((2 : ℝ) ^ L)⁻¹ ≤ δ := by dsimp only [δ]; linarith
  have hδ_hi : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hr1 : r < 1 := by linarith
  -- Pointwise Peetre triangle inequality: `(1 + d(ψ,θ)/δ) ≤ (1 + d(ψ,φ)/δ)(1 + d(θ,φ)/δ)`.
  have hpt_K : ∀ ψ : ℝ,
      poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) * h ψ ≤
        4 * (1 + torusDist θ φ / δ) ^ 2 *
          ((δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ) := by
    intro ψ
    have hK := poissonKernel_le_decay hr0 hr1 φ ψ
    have htri : 1 + torusDist ψ θ / δ ≤
        (1 + torusDist ψ φ / δ) * (1 + torusDist θ φ / δ) := by
      have hd1 : 0 ≤ torusDist ψ φ / δ := div_nonneg (torusDist_nonneg _ _) hδ_pos.le
      have hd2 : 0 ≤ torusDist θ φ / δ := div_nonneg (torusDist_nonneg _ _) hδ_pos.le
      have htr : torusDist ψ θ ≤ torusDist ψ φ + torusDist θ φ := by
        rw [torusDist_symm θ φ]; exact torusDist_triangle ψ φ θ
      have hdiv : torusDist ψ θ / δ ≤ torusDist ψ φ / δ + torusDist θ φ / δ := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htr hδ_pos.le
      nlinarith
    have hpos1 : 0 < 1 + torusDist ψ φ / δ := by
      linarith [div_nonneg (torusDist_nonneg ψ φ) hδ_pos.le]
    have hpos2 : 0 < 1 + torusDist θ φ / δ := by
      linarith [div_nonneg (torusDist_nonneg θ φ) hδ_pos.le]
    have hpos3 : 0 < 1 + torusDist ψ θ / δ := by
      linarith [div_nonneg (torusDist_nonneg ψ θ) hδ_pos.le]
    have hsq_tri : (1 + torusDist ψ θ / δ) ^ 2 ≤
        (1 + torusDist ψ φ / δ) ^ 2 * (1 + torusDist θ φ / δ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hpos3.le htri 2
    have hK2 : 4 / (δ * (1 + torusDist ψ φ / δ) ^ 2) ≤
        4 * (1 + torusDist θ φ / δ) ^ 2 * (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 + torusDist θ φ / δ) ^ 2 * (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ *
          (δ * (1 + torusDist ψ φ / δ) ^ 2) =
          ((1 + torusDist ψ φ / δ) ^ 2 * (1 + torusDist θ φ / δ) ^ 2) /
            (1 + torusDist ψ θ / δ) ^ 2 := by
        field_simp [hδ_pos.ne', hpos3.ne']
      have h2 : 1 ≤ ((1 + torusDist ψ φ / δ) ^ 2 * (1 + torusDist θ φ / δ) ^ 2) /
          (1 + torusDist ψ θ / δ) ^ 2 :=
        (one_le_div (sq_pos_of_pos hpos3)).mpr hsq_tri
      linarith [h1, h2]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hK.trans hK2) (hh_nn ψ)
  -- Continuity of both sides for `integral_mono_on`.
  have hcont_L : Continuous fun ψ : ℝ ↦
      poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) * h ψ := by
    have hK_cont : Continuous fun ψ : ℝ ↦
        poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) := by
      simp_rw [poissonKernel_def, sub_zero, norm_unitCircle]
      refine continuous_const.div ((continuous_unitCircle.sub continuous_const).norm.pow 2) ?_
      intro ψ
      have hne : unitCircle ψ - (r : ℂ) * unitCircle φ ≠ 0 := by
        intro h0
        have heq := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_unitCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ r), norm_unitCircle, mul_one] at heq
        linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    exact hK_cont.mul hh
  have hcont_R : Continuous fun ψ : ℝ ↦ (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ := by
    have htd : Continuous fun ψ : ℝ ↦ torusDist ψ θ :=
      continuous_torusDist.comp (continuous_id.prodMk continuous_const)
    have hden : Continuous fun ψ : ℝ ↦ δ * (1 + torusDist ψ θ / δ) ^ 2 :=
      continuous_const.mul ((continuous_const.add (htd.div_const δ)).pow 2)
    refine (hden.inv₀ fun ψ ↦ ?_).mul hh
    have : 0 < 1 + torusDist ψ θ / δ := by
      linarith [div_nonneg (torusDist_nonneg ψ θ) hδ_pos.le]
    positivity
  have hstep1 : ∫ ψ in (0 : ℝ)..1,
        poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) * h ψ ≤
      4 * (1 + torusDist θ φ / δ) ^ 2 *
        ∫ ψ in (0 : ℝ)..1, (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont_L.intervalIntegrable 0 1)
      ((continuous_const.mul hcont_R).intervalIntegrable 0 1) fun ψ _ ↦ hpt_K ψ
  -- Bound `∫_0^1 (δ * (1 + torusDist ψ θ / δ)^2)⁻¹ * h ψ ≤ 128 * shiftedMaxStep L h θ`.
  have hcore : ∫ ψ in (0 : ℝ)..1, (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ ≤
      128 * shiftedMaxStep L h θ := by
    -- Shift `[0, 1]` to `[θ - 1/2, θ + 1/2]` and change variables `ψ = θ + u`.
    have hper_g : Function.Periodic
        (fun ψ : ℝ ↦ (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ) 1 := fun ψ ↦ by
      dsimp only
      have h1 : torusDist (ψ + 1) θ = torusDist ψ θ := by
        simpa using torusDist_add_int_left ψ θ 1
      rw [h1, hh_per ψ]
    have hshift : ∫ ψ in (0 : ℝ)..1, (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ =
        ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (δ * (1 + |u| / δ) ^ 2)⁻¹ * h (θ + u) := by
      have hpeq := hper_g.intervalIntegral_add_eq (θ - 1 / 2) 0
      have hadd : θ - 1 / 2 + 1 = θ + 1 / 2 := by ring
      rw [hadd, zero_add] at hpeq
      rw [← hpeq]
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun ψ : ℝ ↦ (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ) θ
        (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ))
      have hsub : θ + -(1 / 2 : ℝ) = θ - 1 / 2 := by ring
      rw [hsub] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hu
      have habs : |θ + u - θ| ≤ 1 / 2 := by
        rw [add_sub_cancel_left]; exact abs_le.mpr hu
      rw [torusDist_eq_abs_of_abs_le_half habs, add_sub_cancel_left]
    rw [hshift]
    -- Majorize `(1 + |u|/δ)^{-2}` by a finite sum of `L + 1` indicator boxes `[-t_m, t_m]`.
    let tOf : ℕ → ℝ := fun m ↦ min ((2 : ℝ) ^ m * δ) (1 / 2)
    have htOf_lo : ∀ m, ((2 : ℝ) ^ L)⁻¹ ≤ tOf m := fun m ↦
      le_min (hδ_lo.trans (le_mul_of_one_le_left hδ_pos.le
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))) (by linarith)
    have htOf_hi : ∀ m, tOf m ≤ 1 / 2 := fun m ↦ min_le_right _ _
    have htOf_L : tOf L = 1 / 2 := by
      dsimp only [tOf]
      refine min_eq_right ?_
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ L * δ := by
        have := mul_le_mul_of_nonneg_left hδ_lo (by positivity : (0 : ℝ) ≤ 2 ^ L)
        rwa [mul_inv_cancel₀ (by positivity)] at this
      linarith
    let boxFn : ℕ → ℝ → ℝ := fun m u ↦
      Set.indicator (Set.Icc (-tOf m) (tOf m))
        (fun v ↦ 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * h (θ + v)) u
    have hpt_sum : ∀ u ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
        (δ * (1 + |u| / δ) ^ 2)⁻¹ * h (θ + u) ≤ ∑ m ∈ Finset.range (L + 1), boxFn m u := by
      intro u hu
      have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr hu
      have hex : ∃ m ∈ Finset.range (L + 1), |u| ≤ tOf m :=
        ⟨L, mem_range.mpr (Nat.lt_succ_self L), by rw [htOf_L]; exact hu_abs⟩
      let S := (Finset.range (L + 1)).filter fun m ↦ |u| ≤ tOf m
      have hS_ne : S.Nonempty := by
        rcases hex with ⟨m, hm1, hm2⟩; exact ⟨m, mem_filter.mpr ⟨hm1, hm2⟩⟩
      set m := S.min' hS_ne
      have hmS : m ∈ S := Finset.min'_mem S hS_ne
      have hm_rng : m ∈ Finset.range (L + 1) := (mem_filter.mp hmS).1
      have hm_le : |u| ≤ tOf m := (mem_filter.mp hmS).2
      have hker : (1 + |u| / δ) ^ 2 ≥ (4 : ℝ) ^ m / 4 := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0, pow_zero]
          have : 0 ≤ |u| / δ := div_nonneg (abs_nonneg u) hδ_pos.le
          nlinarith
        · have hprev_not : m - 1 ∉ S := fun hmem ↦ by
            have := Finset.min'_le S (m - 1) hmem; omega
          have hprev_rng : m - 1 ∈ Finset.range (L + 1) :=
            mem_range.mpr (by have := mem_range.mp hm_rng; omega)
          have hgt : tOf (m - 1) < |u| := by
            by_contra hle; push Not at hle
            exact hprev_not (mem_filter.mpr ⟨hprev_rng, hle⟩)
          have hgt' : (2 : ℝ) ^ (m - 1) * δ < |u| := by
            dsimp only [tOf] at hgt
            rcases min_cases ((2 : ℝ) ^ (m - 1) * δ) (1 / 2 : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rwa [heq] at hgt
            · rw [heq] at hgt; linarith
          have hdiv : (2 : ℝ) ^ (m - 1) < 1 + |u| / δ := by
            have h1 : (2 : ℝ) ^ (m - 1) < |u| / δ := (lt_div_iff₀ hδ_pos).mpr hgt'
            linarith
          have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 ^ (m - 1)) hdiv.le 2
          have hpow4 : ((2 : ℝ) ^ (m - 1)) ^ 2 = (4 : ℝ) ^ m / 4 := by
            rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
            have hm1 : m = (m - 1) + 1 := by omega
            conv_rhs => rw [hm1, pow_succ]
            field_simp
          linarith
      have hterm_le : (δ * (1 + |u| / δ) ^ 2)⁻¹ * h (θ + u) ≤ boxFn m u := by
        have hmem : u ∈ Set.Icc (-tOf m) (tOf m) := abs_le.mp hm_le
        dsimp only [boxFn]
        rw [Set.indicator_of_mem hmem]
        have hpos_d : 0 < (1 + |u| / δ) ^ 2 := by
          have : 0 < 1 + |u| / δ := by linarith [div_nonneg (abs_nonneg u) hδ_pos.le]
          positivity
        have hinv : ((1 + |u| / δ) ^ 2)⁻¹ ≤ 4 * ((4 : ℝ) ^ m)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hpos_d]
          have h1 : 4 * ((4 : ℝ) ^ m)⁻¹ * ((4 : ℝ) ^ m / 4) = 1 := by field_simp
          have h2 : 4 * ((4 : ℝ) ^ m)⁻¹ * ((4 : ℝ) ^ m / 4) ≤
              4 * ((4 : ℝ) ^ m)⁻¹ * (1 + |u| / δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hker (by positivity)
          linarith
        have hmul_inv : (δ * (1 + |u| / δ) ^ 2)⁻¹ = ((1 + |u| / δ) ^ 2)⁻¹ * δ⁻¹ := by
          rw [mul_inv, mul_comm]
        rw [hmul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hδ_pos.le)) (hh_nn _)
      refine hterm_le.trans (Finset.single_le_sum (f := fun j ↦ boxFn j u) (fun j _ ↦ ?_) hm_rng)
      dsimp only [boxFn]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (hh_nn _)) u
    have hbox_int : ∀ m ∈ Finset.range (L + 1),
        IntervalIntegrable (boxFn m) volume (-(1 / 2) : ℝ) (1 / 2) := fun m _ ↦ by
      have hcont_m : Continuous fun v : ℝ ↦ 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * h (θ + v) :=
        continuous_const.mul (hh.comp (continuous_const.add continuous_id))
      have hcomp : IsCompact (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_m.continuousOn
      have hmeas : Measurable (boxFn m) := hcont_m.measurable.indicator measurableSet_Icc
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hconst : IntegrableOn (fun _ : ℝ ↦ max B 0) (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) volume :=
        integrableOn_const (by simp)
      refine hconst.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      dsimp only [boxFn]
      by_cases hmem : u ∈ Set.Icc (-tOf m) (tOf m)
      · rw [Set.indicator_of_mem hmem]
        exact (hB u (Set.Ioc_subset_Icc_self hu)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact le_max_right _ _
    have hL_cont : Continuous fun u : ℝ ↦ (δ * (1 + |u| / δ) ^ 2)⁻¹ * h (θ + u) := by
      have hden : Continuous fun u : ℝ ↦ δ * (1 + |u| / δ) ^ 2 :=
        continuous_const.mul ((continuous_const.add (continuous_abs.div_const δ)).pow 2)
      refine (hden.inv₀ fun u ↦ ?_).mul (hh.comp (continuous_const.add continuous_id))
      have : 0 < 1 + |u| / δ := by linarith [div_nonneg (abs_nonneg u) hδ_pos.le]
      positivity
    have hmono : ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (δ * (1 + |u| / δ) ^ 2)⁻¹ * h (θ + u) ≤
        ∑ m ∈ Finset.range (L + 1), ∫ u in (-(1 / 2) : ℝ)..(1 / 2), boxFn m u := by
      have hsum_int : IntervalIntegrable (fun u ↦ ∑ m ∈ Finset.range (L + 1), boxFn m u) volume
          (-(1 / 2) : ℝ) (1 / 2) := by
        convert IntervalIntegrable.sum (Finset.range (L + 1)) hbox_int using 1
        ext u; simp
      rw [← intervalIntegral.integral_finsetSum hbox_int]
      exact intervalIntegral.integral_mono_on (by norm_num) (hL_cont.intervalIntegrable _ _)
        hsum_int fun u hu ↦ hpt_sum u hu
    have hbox_bound : ∀ m ∈ Finset.range (L + 1),
        ∫ u in (-(1 / 2) : ℝ)..(1 / 2), boxFn m u ≤
          64 * ((2 : ℝ)⁻¹) ^ m * shiftedMaxStep L h θ := by
      intro m _
      have htm_pos : 0 < tOf m := lt_of_lt_of_le (by positivity) (htOf_lo m)
      have hind := integral_indicator_Icc_of_subset
        (a := -(1 / 2 : ℝ)) (b := 1 / 2) (c := -tOf m) (d := tOf m)
        (by linarith [htOf_hi m]) (by linarith) (htOf_hi m)
        (fun v ↦ 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * h (θ + v))
      change ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        Set.indicator (Set.Icc (-tOf m) (tOf m))
          (fun v ↦ 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * h (θ + v)) u ≤ _
      rw [hind, intervalIntegral.integral_const_mul]
      have hshift_m : ∫ v in (-tOf m)..(tOf m), h (θ + v) =
          ∫ ψ in (θ - tOf m)..(θ + tOf m), h ψ := by
        simp [sub_eq_add_neg]
      rw [hshift_m]
      have hcov := avg_le_eight_mul_shiftedMaxStep hh hh_per hh_nn θ (htOf_lo m) (htOf_hi m)
      have htm_le : tOf m ≤ (2 : ℝ) ^ m * δ := min_le_left _ _
      have hint_m : ∫ ψ in (θ - tOf m)..(θ + tOf m), h ψ ≤
          2 * (2 : ℝ) ^ m * δ * (8 * shiftedMaxStep L h θ) := by
        have h1 : ∫ ψ in (θ - tOf m)..(θ + tOf m), h ψ ≤
            (2 * tOf m) * (8 * shiftedMaxStep L h θ) := by
          rwa [inv_mul_le_iff₀ (by positivity)] at hcov
        refine h1.trans (mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (by norm_num) (shiftedMaxStep_nonneg hh_nn θ)))
      have h4_eq : 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * (2 * (2 : ℝ) ^ m * δ * (8 * shiftedMaxStep L h θ)) =
          64 * ((2 : ℝ)⁻¹) ^ m * shiftedMaxStep L h θ := by
        have h42 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        rw [h42, inv_pow]; field_simp [hδ_pos.ne']; ring
      calc 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * ∫ ψ in (θ - tOf m)..(θ + tOf m), h ψ
          ≤ 4 * ((4 : ℝ) ^ m)⁻¹ * δ⁻¹ * (2 * (2 : ℝ) ^ m * δ * (8 * shiftedMaxStep L h θ)) :=
            mul_le_mul_of_nonneg_left hint_m (by positivity)
        _ = 64 * ((2 : ℝ)⁻¹) ^ m * shiftedMaxStep L h θ := h4_eq
    have hgeom : ∑ m ∈ Finset.range (L + 1), ((2 : ℝ)⁻¹) ^ m ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (L + 1) := by positivity
      have heq : (((2 : ℝ)⁻¹) ^ (L + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
          2 * (1 - ((2 : ℝ)⁻¹) ^ (L + 1)) := by ring
      rw [heq]; linarith
    calc ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (δ * (1 + |u| / δ) ^ 2)⁻¹ * h (θ + u)
        ≤ ∑ m ∈ Finset.range (L + 1), ∫ u in (-(1 / 2) : ℝ)..(1 / 2), boxFn m u := hmono
      _ ≤ ∑ m ∈ Finset.range (L + 1), 64 * ((2 : ℝ)⁻¹) ^ m * shiftedMaxStep L h θ :=
          Finset.sum_le_sum hbox_bound
      _ = 64 * shiftedMaxStep L h θ * ∑ m ∈ Finset.range (L + 1), ((2 : ℝ)⁻¹) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 64 * shiftedMaxStep L h θ * 2 :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) (shiftedMaxStep_nonneg hh_nn θ))
      _ = 128 * shiftedMaxStep L h θ := by ring
  calc ∫ ψ in (0 : ℝ)..1, poissonKernel 0 ((r : ℂ) * unitCircle φ) (unitCircle ψ) * h ψ
      ≤ 4 * (1 + torusDist θ φ / δ) ^ 2 *
          ∫ ψ in (0 : ℝ)..1, (δ * (1 + torusDist ψ θ / δ) ^ 2)⁻¹ * h ψ := hstep1
    _ ≤ 4 * (1 + torusDist θ φ / δ) ^ 2 * (128 * shiftedMaxStep L h θ) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 512 * (1 + torusDist θ φ / δ) ^ 2 * shiftedMaxStep L h θ := by ring

/-- **Peetre maximal bound** for entire `F : ℂ → Fin M → ℂ` and `0 < q ≤ 2`. -/
theorem vecNorm_rpow_le_peetre {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    {L : ℕ} {r : ℝ} (hr0 : 1 / 2 ≤ r) (hrL : r ≤ 1 - ((2 : ℝ) ^ L)⁻¹) (θ φ : ℝ) :
    vecNorm (F ((r : ℂ) * unitCircle φ)) ^ q ≤
      512 * (1 + torusDist θ φ / (1 - r)) ^ 2 *
        shiftedMaxStep L (fun ψ ↦ vecNorm (F (unitCircle ψ)) ^ q) θ := by
  have hr1 : r < 1 := by
    have : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
    linarith
  have hw : ‖(r : ℂ) * unitCircle φ‖ < 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r)]
      using hr1
  have hP := vecNorm_rpow_le_planarPoissonIntegral hF hq0 hq2 hw
  have hh : Continuous fun ψ : ℝ ↦ vecNorm (F (unitCircle ψ)) ^ q :=
    ((continuous_vecNorm fun m ↦ (hF m).continuous).comp continuous_unitCircle).rpow_const
      fun _ ↦ Or.inr hq0.le
  have hh_per : Function.Periodic (fun ψ : ℝ ↦ vecNorm (F (unitCircle ψ)) ^ q) 1 := fun ψ ↦ by
    simp [unitCircle_periodic]
  have hh_nn : ∀ ψ : ℝ, 0 ≤ vecNorm (F (unitCircle ψ)) ^ q := fun _ ↦
    Real.rpow_nonneg (vecNorm_nonneg _) _
  exact hP.trans (poisson_integral_le_peetre hh hh_per hh_nn hr0 hrL θ φ)

end HardyLittlewood
