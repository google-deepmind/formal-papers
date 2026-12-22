module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.MetricSpace.Holder

/-!
# Euclidean Graphs: Besicovitch–Ursell Upper Bounds and Riesz Energy Lower Bounds

This module develops the Hausdorff measure and Hausdorff dimension theory of graphs of functions
`f : ℝ → EuclideanSpace ℝ (Fin m)` embedded canonically into `EuclideanSpace ℝ (Fin (m + 1))` by
prepending the time coordinate via `Fin.cons`:

1. **Canonical Euclidean graph embedding**: `euclideanGraphPt` and `euclideanGraphSet`, coordinate
   evaluations at `0` and `i.succ`, injectivity, joint continuity, exact Euclidean metric and
   `edist` formulas, `1`-Lipschitz first-coordinate projection lower bound
   `dimH S ≤ dimH (euclideanGraphSet f S)`, and bi-Lipschitz dimension preservation
   `dimH (euclideanGraphSet f S) = dimH S` for `LipschitzOnWith` maps.
2. **Besicovitch–Ursell deterministic upper bounds**: for `f : ℝ → EuclideanSpace ℝ (Fin m)`
   satisfying `HolderOnWith C γ f (Set.Icc a b)` with `0 < γ`, `(γ : ℝ) ≤ 1`, and `a ≤ b`, both
   `μH[1 / (γ : ℝ)] (euclideanGraphSet f (Set.Icc a b)) < ⊤` and
   `μH[(m : ℝ) + 1 - (m : ℝ) * (γ : ℝ)] (euclideanGraphSet f (Set.Icc a b)) < ⊤` hold, yielding
   the sharp two-regime upper bound
   `dimH (euclideanGraphSet f (Set.Icc a b)) ≤ ENNReal.ofReal (min (1 / (γ : ℝ)) (m + 1 - m * γ))`.
3. **Deterministic Riesz energy lower bound**: if `a < b`, `0 ≤ s`, `f` is Lebesgue-a.e. measurable
   on `Set.Icc a b`, and the double Riesz `s`-energy integral of the graph over `Set.Icc a b` is
   finite, pushing forward restricted Lebesgue measure onto the Borel graph set yields
   `ENNReal.ofReal s ≤ dimH (euclideanGraphSet f (Set.Icc a b))`.
4. **Sharpness and `[Nontrivial]` witnesses**: exact Hausdorff dimension `1` for any Lipschitz
   graph over `Set.Icc a b` (`a < b`) versus Hausdorff dimension `0` over a singleton `{a}`.

## Main declarations

* `MeasureTheory.euclideanGraphPt`, `MeasureTheory.euclideanGraphPt_def`,
  `MeasureTheory.euclideanGraphPt_zero`, `MeasureTheory.euclideanGraphPt_succ`,
  `MeasureTheory.dist_sq_euclideanGraphPt`, `MeasureTheory.dist_euclideanGraphPt`,
  `MeasureTheory.edist_euclideanGraphPt`, `MeasureTheory.continuous_euclideanGraphPt`.
* `MeasureTheory.euclideanGraphSet`, `MeasureTheory.euclideanGraphSet_def`,
  `MeasureTheory.mem_euclideanGraphSet_iff`, `MeasureTheory.dimH_le_dimH_euclideanGraphSet`,
  `MeasureTheory.one_le_dimH_euclideanGraphSet_Icc`,
  `MeasureTheory.dimH_euclideanGraphSet_eq_of_lipschitzOnWith`,
  `MeasureTheory.dimH_euclideanGraphSet_eq_of_zero`.
* `MeasureTheory.hausdorffMeasure_inv_euclideanGraphSet_lt_top_of_holderOnWith`,
  `MeasureTheory.dimH_euclideanGraphSet_le_inv_of_holderOnWith`,
  `MeasureTheory.hausdorffMeasure_euclideanGraphSet_lt_top_of_holderOnWith`,
  `MeasureTheory.dimH_euclideanGraphSet_le_add_sub_of_holderOnWith`,
  `MeasureTheory.dimH_euclideanGraphSet_le_of_holderOnWith`.
* `MeasureTheory.ofReal_le_dimH_euclideanGraphSet_of_lintegral_lt_top`,
  `MeasureTheory.sum_abs_le_sqrt_mul_dist_euclideanGraphPt`,
  `MeasureTheory.double_lintegral_abs_sub_rpow_lt_top`.
* `MeasureTheory.dimH_euclideanGraphSet_Icc_of_lipschitzOnWith`,
  `MeasureTheory.dimH_euclideanGraphSet_singleton`.

## References

* Benjamin B. Bruce, Malabika Pramanik, *Two-point patterns determined by curves*,
  arXiv:2304.02882 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### 1. Canonical Euclidean Graph Embedding and Projection Geometry -/

section GraphEmbedding

variable {m : ℕ}

/-- Canonical embedding `(t, x) ↦ (t, x_0, …, x_{m-1})` of `ℝ × EuclideanSpace ℝ (Fin m)` into
`EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def euclideanGraphPt (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons t x.ofLp)

/-- Definitional unfolding of `MeasureTheory.euclideanGraphPt`. -/
theorem euclideanGraphPt_def (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanGraphPt t x = WithLp.toLp 2 (Fin.cons t x.ofLp) := rfl

@[simp, grind =]
theorem euclideanGraphPt_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanGraphPt t x 0 = t := rfl

@[simp, grind =]
theorem euclideanGraphPt_succ (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    euclideanGraphPt t x i.succ = x i := rfl

/-- Squared Euclidean distance between two graph points `(t, x)` and `(s, y)`. -/
theorem dist_sq_euclideanGraphPt (t s : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    dist (euclideanGraphPt t x) (euclideanGraphPt s y) ^ 2 = (t - s) ^ 2 + dist x y ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, euclideanGraphPt_zero, euclideanGraphPt_succ, Real.norm_eq_abs, sq_abs]

/-- Exact Euclidean distance formula between `euclideanGraphPt t x` and `euclideanGraphPt s y`. -/
@[simp, grind =]
theorem dist_euclideanGraphPt (t s : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    dist (euclideanGraphPt t x) (euclideanGraphPt s y) =
      Real.sqrt ((t - s) ^ 2 + dist x y ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_euclideanGraphPt]

/-- Extended Euclidean distance formula between `euclideanGraphPt t x` and
`euclideanGraphPt s y`. -/
theorem edist_euclideanGraphPt (t s : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    edist (euclideanGraphPt t x) (euclideanGraphPt s y) =
      ENNReal.ofReal (Real.sqrt ((t - s) ^ 2 + dist x y ^ 2)) := by
  rw [edist_dist, dist_euclideanGraphPt]

/-- Joint continuity of `(t, x) ↦ euclideanGraphPt t x`. -/
theorem continuous_euclideanGraphPt :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ euclideanGraphPt p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact (EuclideanSpace.proj j).continuous.comp continuous_snd

/-- The **Euclidean graph set** `{(t, f t) : t ∈ S} ⊆ EuclideanSpace ℝ (Fin (m + 1))` of a map
`f : ℝ → EuclideanSpace ℝ (Fin m)` over a domain `S : Set ℝ`. -/
noncomputable def euclideanGraphSet (f : ℝ → EuclideanSpace ℝ (Fin m)) (S : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  (fun t ↦ euclideanGraphPt t (f t)) '' S

/-- Definitional unfolding of `MeasureTheory.euclideanGraphSet`. -/
theorem euclideanGraphSet_def (f : ℝ → EuclideanSpace ℝ (Fin m)) (S : Set ℝ) :
    euclideanGraphSet f S = (fun t ↦ euclideanGraphPt t (f t)) '' S := rfl

@[simp, grind =]
theorem mem_euclideanGraphSet_iff {f : ℝ → EuclideanSpace ℝ (Fin m)} {S : Set ℝ}
    {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ euclideanGraphSet f S ↔ ∃ t ∈ S, euclideanGraphPt t (f t) = z := Iff.rfl

@[simp]
theorem euclideanGraphSet_empty (f : ℝ → EuclideanSpace ℝ (Fin m)) :
    euclideanGraphSet f ∅ = ∅ := by
  simp [euclideanGraphSet_def]

@[simp]
theorem euclideanGraphSet_singleton (f : ℝ → EuclideanSpace ℝ (Fin m)) (a : ℝ) :
    euclideanGraphSet f {a} = {euclideanGraphPt a (f a)} := by
  simp [euclideanGraphSet_def]

theorem euclideanGraphSet_mono {f : ℝ → EuclideanSpace ℝ (Fin m)} {S₁ S₂ : Set ℝ}
    (h : S₁ ⊆ S₂) : euclideanGraphSet f S₁ ⊆ euclideanGraphSet f S₂ :=
  image_mono h

/-- First-coordinate projection is `1`-Lipschitz and maps `euclideanGraphSet f S` onto `S`, so
`dimH S ≤ dimH (euclideanGraphSet f S)` for every map `f` and set `S : Set ℝ`. -/
theorem dimH_le_dimH_euclideanGraphSet (f : ℝ → EuclideanSpace ℝ (Fin m)) (S : Set ℝ) :
    dimH S ≤ dimH (euclideanGraphSet f S) := by
  have hproj : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq,
        ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_succ]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have himg : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) '' euclideanGraphSet f S = S := by
    ext t
    simp [euclideanGraphSet_def]
  simpa [himg] using hproj.dimH_image_le (euclideanGraphSet f S)

/-- Over any nondegenerate compact interval `Set.Icc a b` (`a < b`), the graph of an arbitrary
function `f : ℝ → EuclideanSpace ℝ (Fin m)` has Hausdorff dimension at least `1`. -/
theorem one_le_dimH_euclideanGraphSet_Icc (f : ℝ → EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a < b) :
    1 ≤ dimH (euclideanGraphSet f (Icc a b)) := by
  have hne : (interior (Icc a b)).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr hab
  have hdim : dimH (Icc a b) = 1 := by
    simpa [Module.finrank_self] using Real.dimH_of_nonempty_interior hne
  exact hdim ▸ dimH_le_dimH_euclideanGraphSet f (Icc a b)

/-- If `f` is Lipschitz on `S`, then `t ↦ euclideanGraphPt t (f t)` is bi-Lipschitz on `S`, so
`dimH (euclideanGraphSet f S) = dimH S`. -/
theorem dimH_euclideanGraphSet_eq_of_lipschitzOnWith {f : ℝ → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {S : Set ℝ} (hf : LipschitzOnWith K f S) :
    dimH (euclideanGraphSet f S) = dimH S := by
  refine le_antisymm ?_ (dimH_le_dimH_euclideanGraphSet f S)
  have hlip : LipschitzOnWith (Real.sqrt (1 + (K : ℝ) ^ 2)).toNNReal
      (fun t ↦ euclideanGraphPt t (f t)) S := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_euclideanGraphPt]
    have hd : dist (f t) (f s) ≤ (K : ℝ) * dist t s := hf.dist_le_mul t ht s hs
    have hsq : (t - s) ^ 2 + dist (f t) (f s) ^ 2 ≤
        (1 + (K : ℝ) ^ 2) * dist t s ^ 2 := by
      have hdsq : dist (f t) (f s) ^ 2 ≤ ((K : ℝ) * dist t s) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hd 2
      have hts : (t - s) ^ 2 = dist t s ^ 2 := by rw [Real.dist_eq, sq_abs]
      rw [mul_pow] at hdsq
      linarith
    calc Real.sqrt ((t - s) ^ 2 + dist (f t) (f s) ^ 2)
        ≤ Real.sqrt ((1 + (K : ℝ) ^ 2) * dist t s ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 + (K : ℝ) ^ 2) * dist t s := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  exact hlip.dimH_image_le

/-- When the target dimension is `m = 0`, `t ↦ euclideanGraphPt t (f t)` is an isometry for any
function `f`, so `dimH (euclideanGraphSet f S) = dimH S`. -/
theorem dimH_euclideanGraphSet_eq_of_zero (f : ℝ → EuclideanSpace ℝ (Fin 0)) (S : Set ℝ) :
    dimH (euclideanGraphSet f S) = dimH S := by
  have hiso : Isometry (fun t : ℝ ↦ euclideanGraphPt t (f t)) :=
    Isometry.of_dist_eq fun t s ↦ by
      have h0 : dist (f t) (f s) = 0 := by
        rw [dist_eq_zero]
        exact Subsingleton.elim _ _
      rw [dist_euclideanGraphPt, h0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
        Real.dist_eq]
  exact hiso.dimH_image S

end GraphEmbedding

/-! ### 2. Besicovitch–Ursell Deterministic Upper Bounds -/

section BesicovitchUrsell

variable {m : ℕ} {a b : ℝ} {C γ : ℝ≥0} {f : ℝ → EuclideanSpace ℝ (Fin m)}

private lemma exists_holderOnWith_euclideanGraphPt_of_holderOnWith
    (hab : a ≤ b) (hγ₀ : 0 < γ) (hγ₁ : (γ : ℝ) ≤ 1) (hf : HolderOnWith C γ f (Icc a b)) :
    ∃ C' : ℝ≥0, HolderOnWith C' γ (fun t ↦ euclideanGraphPt t (f t)) (Icc a b) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ₀
  refine ⟨((b - a) ^ (1 - (γ : ℝ))).toNNReal + C, HolderOnWith.of_dist_le fun t ht s hs ↦ ?_⟩
  rw [NNReal.coe_add, Real.coe_toNNReal _ (Real.rpow_nonneg hba _), dist_euclideanGraphPt]
  have h_sqrt : Real.sqrt ((t - s) ^ 2 + dist (f t) (f s) ^ 2) ≤
      dist t s + dist (f t) (f s) := by
    rw [← Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)]
    refine Real.sqrt_le_sqrt ?_
    have hts : (t - s) ^ 2 = dist t s ^ 2 := by rw [Real.dist_eq, sq_abs]
    have hnn : 0 ≤ dist t s * dist (f t) (f s) := mul_nonneg dist_nonneg dist_nonneg
    nlinarith
  have hid : dist t s ≤ (b - a) ^ (1 - (γ : ℝ)) * dist t s ^ (γ : ℝ) := by
    rcases eq_or_lt_of_le (dist_nonneg (x := t) (y := s)) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hγ_pos.ne', mul_zero]
    · have hd_le : dist t s ≤ b - a := by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      calc dist t s
          = dist t s ^ (1 - (γ : ℝ)) * dist t s ^ (γ : ℝ) := by
            rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ (b - a) ^ (1 - (γ : ℝ)) * dist t s ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg hd_le (sub_nonneg.mpr hγ₁))
              (Real.rpow_nonneg dist_nonneg _)
  have hf_le : dist (f t) (f s) ≤ (C : ℝ) * dist t s ^ (γ : ℝ) := hf.dist_le ht hs
  linarith

/-- **Hölder graph Hausdorff measure finiteness at `1 / γ`**: if `f` is `γ`-Hölder on `Set.Icc a b`
with `0 < γ` and `(γ : ℝ) ≤ 1`, then `μH[1 / (γ : ℝ)] (euclideanGraphSet f (Set.Icc a b)) < ⊤`. -/
theorem hausdorffMeasure_inv_euclideanGraphSet_lt_top_of_holderOnWith
    (hab : a ≤ b) (hγ₀ : 0 < γ) (hγ₁ : (γ : ℝ) ≤ 1) (hf : HolderOnWith C γ f (Icc a b)) :
    μH[1 / (γ : ℝ)] (euclideanGraphSet f (Icc a b)) < ⊤ := by
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ₀
  have hd_nn : 0 ≤ 1 / (γ : ℝ) := one_div_nonneg.mpr hγ_pos.le
  obtain ⟨C', hg⟩ := exists_holderOnWith_euclideanGraphPt_of_holderOnWith hab hγ₀ hγ₁ hf
  have hle := hg.hausdorffMeasure_image_le hγ₀ hd_nn
  rw [mul_one_div_cancel hγ_pos.ne', hausdorffMeasure_real, Real.volume_Icc,
    ← euclideanGraphSet_def] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hd_nn (ENNReal.coe_ne_top (r := C')))
    ENNReal.ofReal_lt_top)

/-- **First deterministic graph dimension upper bound (`1 / γ`)**: if `f` is `γ`-Hölder on
`Set.Icc a b` with `0 < γ` and `(γ : ℝ) ≤ 1`, then
`dimH (euclideanGraphSet f (Set.Icc a b)) ≤ ENNReal.ofReal (1 / (γ : ℝ))`. -/
theorem dimH_euclideanGraphSet_le_inv_of_holderOnWith
    (hab : a ≤ b) (hγ₀ : 0 < γ) (hγ₁ : (γ : ℝ) ≤ 1) (hf : HolderOnWith C γ f (Icc a b)) :
    dimH (euclideanGraphSet f (Icc a b)) ≤ ENNReal.ofReal (1 / (γ : ℝ)) := by
  have hd : 0 ≤ 1 / (γ : ℝ) := one_div_nonneg.mpr (NNReal.coe_pos.mpr hγ₀).le
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  exact dimH_le_of_hausdorffMeasure_ne_top
    (hausdorffMeasure_inv_euclideanGraphSet_lt_top_of_holderOnWith hab hγ₀ hγ₁ hf).ne

/-- **Besicovitch–Ursell Hausdorff measure finiteness at `m + 1 - m * γ`**: if
`f : ℝ → EuclideanSpace ℝ (Fin m)` satisfies `HolderOnWith C γ f (Set.Icc a b)` with `0 < γ`,
`(γ : ℝ) ≤ 1`, and `a ≤ b`, then
`μH[(m : ℝ) + 1 - (m : ℝ) * (γ : ℝ)] (euclideanGraphSet f (Set.Icc a b)) < ⊤`. -/
theorem hausdorffMeasure_euclideanGraphSet_lt_top_of_holderOnWith
    (hab : a ≤ b) (hγ₀ : 0 < γ) (hγ₁ : (γ : ℝ) ≤ 1) (hf : HolderOnWith C γ f (Icc a b)) :
    μH[(m : ℝ) + 1 - (m : ℝ) * (γ : ℝ)] (euclideanGraphSet f (Icc a b)) < ⊤ := by
  set d : ℝ := (m : ℝ) + 1 - (m : ℝ) * (γ : ℝ)
  have hd_pos : 0 < d := by
    have hm1 : 0 ≤ (m : ℝ) * (1 - (γ : ℝ)) := mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hγ₁)
    linarith
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self, euclideanGraphSet_singleton]
    exact (Measure.hausdorffMeasure_le_one_of_subsingleton subsingleton_singleton
      hd_pos.le).trans_lt ENNReal.one_lt_top
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ₀
  let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos hba (by positivity)
  have hδ_le (n : ℕ) : δ n ≤ b - a :=
    div_le_self hba.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_end (n : ℕ) : a + ((n : ℝ) + 1) * δ n = b := by
    dsimp only [δ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hn1]
    ring
  let R : ℕ → ℝ := fun n ↦ (C : ℝ) * δ n ^ (γ : ℝ)
  have hR_nonneg (n : ℕ) : 0 ≤ R n := by positivity
  let M : ℕ → ℕ := fun n ↦ ⌈2 * R n / δ n⌉₊ + 1
  let ι : ℕ → Type := fun n ↦ Fin (n + 1) × (Fin m → Fin (M n))
  let cell (n : ℕ) (idx : ι n) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {z | z 0 ∈ Icc (a + (idx.1 : ℝ) * δ n) (a + ((idx.1 : ℝ) + 1) * δ n) ∧
      ∀ j : Fin m, z j.succ ∈
        Icc (f (a + (idx.1 : ℝ) * δ n) j - R n + (idx.2 j : ℝ) * δ n)
          (f (a + (idx.1 : ℝ) * δ n) j - R n + ((idx.2 j : ℝ) + 1) * δ n)}
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.sqrt ((m : ℝ) + 1) * δ n)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    have h0 : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [mul_zero] using h0.const_mul (Real.sqrt ((m : ℝ) + 1))
  have hdiam (n : ℕ) (idx : ι n) : Metric.ediam (cell n idx) ≤ r n := by
    refine Metric.ediam_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0_le : |z₁ 0 - z₂ 0| ≤ δ n := by
      rw [abs_le]
      exact ⟨by linarith [hz₁.1.1, hz₂.1.2], by linarith [hz₁.1.2, hz₂.1.1]⟩
    have hj_le (j : Fin m) : |z₁ j.succ - z₂ j.succ| ≤ δ n := by
      rw [abs_le]
      exact ⟨by linarith [(hz₁.2 j).1, (hz₂.2 j).2], by linarith [(hz₁.2 j).2, (hz₂.2 j).1]⟩
    have hsq : dist z₁ z₂ ^ 2 ≤ ((m : ℝ) + 1) * δ n ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      have hs0 : |z₁ 0 - z₂ 0| ^ 2 ≤ δ n ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0_le 2
      have hsj : ∑ j : Fin m, |z₁ j.succ - z₂ j.succ| ^ 2 ≤ (m : ℝ) * δ n ^ 2 := by
        calc ∑ j : Fin m, |z₁ j.succ - z₂ j.succ| ^ 2
            ≤ ∑ _ : Fin m, δ n ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hj_le j) 2
          _ = (m : ℝ) * δ n ^ 2 := by simp
      linarith
    calc dist z₁ z₂
        = Real.sqrt (dist z₁ z₂ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (((m : ℝ) + 1) * δ n ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((m : ℝ) + 1) * δ n := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hδ_pos n).le]
  have hcov (n : ℕ) : euclideanGraphSet f (Icc a b) ⊆ ⋃ idx : ι n, cell n idx := by
    rintro _ ⟨t, ht, rfl⟩
    have hδn := hδ_pos n
    have hk_ex : ∃ k : Fin (n + 1),
        t ∈ Icc (a + (k : ℝ) * δ n) (a + ((k : ℝ) + 1) * δ n) := by
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
        · simp only
          linarith [hδ_end n]
        · simp only
          linarith [hδ_end n]
      · let k₀ : ℕ := ⌊(t - a) / δ n⌋₊
        have hk_lt : k₀ < n + 1 := by
          have hk_real : (k₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            calc (k₀ : ℝ)
                ≤ (t - a) / δ n := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hδn.le)
              _ < (b - a) / δ n := div_lt_div_of_pos_right (sub_lt_sub_right ht_lt a) hδn
              _ = (n : ℝ) + 1 := by
                  dsimp only [δ]
                  field_simp [hba.ne']
          exact Nat.cast_lt.mp hk_real
        refine ⟨⟨k₀, hk_lt⟩, ?_, ?_⟩
        · have hle := (le_div_iff₀ hδn).mp
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hδn.le))
          simp only
          linarith
        · have hlt_succ := (div_lt_iff₀ hδn).mp (Nat.lt_floor_add_one ((t - a) / δ n))
          simp only
          linarith
    obtain ⟨k, hk⟩ := hk_ex
    have htk_mem : a + (k : ℝ) * δ n ∈ Icc a b := by
      refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg k.val) hδn.le], ?_⟩
      have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast k.isLt
      have h1 : ((k : ℝ) + 1) * δ n ≤ ((n : ℝ) + 1) * δ n :=
        mul_le_mul_of_nonneg_right hk_le hδn.le
      linarith [hδ_end n]
    have hdist_tk : dist t (a + (k : ℝ) * δ n) ≤ δ n := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hf_tk : dist (f t) (f (a + (k : ℝ) * δ n)) ≤ R n := by
      calc dist (f t) (f (a + (k : ℝ) * δ n))
          ≤ (C : ℝ) * dist t (a + (k : ℝ) * δ n) ^ (γ : ℝ) := hf.dist_le ht htk_mem
        _ ≤ (C : ℝ) * δ n ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_tk hγ_pos.le)
              C.coe_nonneg
    have hL_ex (j : Fin m) : ∃ l : Fin (M n), f t j ∈
        Icc (f (a + (k : ℝ) * δ n) j - R n + (l : ℝ) * δ n)
          (f (a + (k : ℝ) * δ n) j - R n + ((l : ℝ) + 1) * δ n) := by
      have hcoord : |f t j - f (a + (k : ℝ) * δ n) j| ≤ R n := by
        have h1 : |f t j - f (a + (k : ℝ) * δ n) j| ^ 2 ≤
            dist (f t) (f (a + (k : ℝ) * δ n)) ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
            Finset.single_le_sum (fun i _ ↦ sq_nonneg |f t i - f (a + (k : ℝ) * δ n) i|)
              (Finset.mem_univ j)
        have h2 : |f t j - f (a + (k : ℝ) * δ n) j| ^ 2 ≤ R n ^ 2 :=
          h1.trans (pow_le_pow_left₀ dist_nonneg hf_tk 2)
        have hsqrt := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (hR_nonneg n)] at hsqrt
      rw [abs_le] at hcoord
      set u : ℝ := f t j - (f (a + (k : ℝ) * δ n) j - R n)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith [hcoord.1]
      have hu_le : u ≤ 2 * R n := by dsimp only [u]; linarith [hcoord.2]
      let l₀ : ℕ := ⌊u / δ n⌋₊
      have hl_lt : l₀ < M n := by
        dsimp only [M]
        have h1 : (l₀ : ℝ) ≤ 2 * R n / δ n :=
          (Nat.floor_le (div_nonneg hu0 hδn.le)).trans ((div_le_div_iff_of_pos_right hδn).mpr hu_le)
        have h2 : (l₀ : ℝ) ≤ (⌈2 * R n / δ n⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
        exact Nat.lt_succ_of_le (Nat.cast_le.mp h2)
      refine ⟨⟨l₀, hl_lt⟩, ?_, ?_⟩
      · have hle := (le_div_iff₀ hδn).mp (Nat.floor_le (div_nonneg hu0 hδn.le))
        simp only
        dsimp only [u] at hle; linarith
      · have hlt_succ := (div_lt_iff₀ hδn).mp (Nat.lt_floor_add_one (u / δ n))
        simp only
        dsimp only [u] at hlt_succ; linarith
    choose L hL using hL_ex
    exact mem_iUnion.mpr ⟨(k, L), hk, fun j ↦ hL j⟩
  set K₀ : ℝ := 2 * (C : ℝ) + 2 * (b - a) ^ (1 - (γ : ℝ))
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  set B : ℝ := (b - a) * K₀ ^ m * Real.sqrt ((m : ℝ) + 1) ^ d
  have hsum_le (n : ℕ) :
      (∑ idx : ι n, Metric.ediam (cell n idx) ^ d) ≤ ENNReal.ofReal B := by
    have hδn := hδ_pos n
    have hM_le : (M n : ℝ) ≤ K₀ * δ n ^ ((γ : ℝ) - 1) := by
      have hceil : (⌈2 * R n / δ n⌉₊ : ℝ) ≤ 2 * R n / δ n + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two (hR_nonneg n)) hδn.le)).le
      have hRdiv : 2 * R n / δ n = 2 * (C : ℝ) * δ n ^ ((γ : ℝ) - 1) := by
        dsimp only [R]
        rw [Real.rpow_sub hδn, Real.rpow_one]
        ring
      have hone : 1 ≤ (b - a) ^ (1 - (γ : ℝ)) * δ n ^ ((γ : ℝ) - 1) := by
        have h1 : δ n ^ (1 - (γ : ℝ)) ≤ (b - a) ^ (1 - (γ : ℝ)) :=
          Real.rpow_le_rpow hδn.le (hδ_le n) (sub_nonneg.mpr hγ₁)
        calc (1 : ℝ)
            = δ n ^ (1 - (γ : ℝ)) * δ n ^ ((γ : ℝ) - 1) := by
              rw [← Real.rpow_add hδn, show 1 - (γ : ℝ) + ((γ : ℝ) - 1) = 0 by ring,
                Real.rpow_zero]
          _ ≤ (b - a) ^ (1 - (γ : ℝ)) * δ n ^ ((γ : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδn.le _)
      have hM_cast : (M n : ℝ) = (⌈2 * R n / δ n⌉₊ : ℝ) + 1 := by simp [M]
      calc (M n : ℝ)
          ≤ 2 * R n / δ n + 2 := by linarith
        _ = 2 * (C : ℝ) * δ n ^ ((γ : ℝ) - 1) + 2 * 1 := by rw [hRdiv]; ring
        _ ≤ 2 * (C : ℝ) * δ n ^ ((γ : ℝ) - 1) +
            2 * ((b - a) ^ (1 - (γ : ℝ)) * δ n ^ ((γ : ℝ) - 1)) := by linarith
        _ = K₀ * δ n ^ ((γ : ℝ) - 1) := by dsimp only [K₀]; ring
    have hcard : (Fintype.card (ι n) : ℝ) = ((n : ℝ) + 1) * (M n : ℝ) ^ m := by
      simp [ι]
    have hrpow_eq : r n ^ d = ENNReal.ofReal ((Real.sqrt ((m : ℝ) + 1) * δ n) ^ d) := by
      dsimp only [r]
      exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδn.le) hd_pos.le
    calc ∑ idx : ι n, Metric.ediam (cell n idx) ^ d
        ≤ ∑ _ : ι n, r n ^ d :=
          Finset.sum_le_sum fun idx _ ↦ ENNReal.rpow_le_rpow (hdiam n idx) hd_pos.le
      _ = (Fintype.card (ι n) : ℝ≥0∞) * r n ^ d := by simp
      _ = ENNReal.ofReal ((Fintype.card (ι n) : ℝ) *
            (Real.sqrt ((m : ℝ) + 1) * δ n) ^ d) := by
          rw [hrpow_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal B := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hcard, Real.mul_rpow (Real.sqrt_nonneg _) hδn.le]
          have hpowM : (M n : ℝ) ^ m ≤ (K₀ * δ n ^ ((γ : ℝ) - 1)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le m
          have hNδ : ((n : ℝ) + 1) = (b - a) * δ n ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]; dsimp only [δ]; field_simp [hba.ne']
          calc ((n : ℝ) + 1) * (M n : ℝ) ^ m *
                (Real.sqrt ((m : ℝ) + 1) ^ d * δ n ^ d)
              ≤ ((n : ℝ) + 1) * (K₀ * δ n ^ ((γ : ℝ) - 1)) ^ m *
                (Real.sqrt ((m : ℝ) + 1) ^ d * δ n ^ d) := by gcongr
            _ = (b - a) * K₀ ^ m * Real.sqrt ((m : ℝ) + 1) ^ d *
                (δ n ^ (-1 : ℝ) * (δ n ^ ((γ : ℝ) - 1)) ^ m * δ n ^ d) := by
                rw [hNδ, mul_pow]; ring
            _ = B := by
                rw [← Real.rpow_natCast (δ n ^ ((γ : ℝ) - 1)) m, ← Real.rpow_mul hδn.le,
                  ← Real.rpow_add hδn, ← Real.rpow_add hδn]
                have hexp : (-1 : ℝ) + ((γ : ℝ) - 1) * (m : ℝ) + d = 0 := by
                  dsimp only [d]; ring
                rw [hexp, Real.rpow_zero, mul_one]
  have hlim : μH[d] (euclideanGraphSet f (Icc a b)) ≤
      liminf (fun n ↦ ∑ idx : ι n, Metric.ediam (cell n idx) ^ d) atTop :=
    Measure.hausdorffMeasure_le_liminf_sum d (euclideanGraphSet f (Icc a b)) r hr_tendsto cell
      (.of_forall hdiam) (.of_forall hcov)
  have hliminf_le :
      liminf (fun n ↦ ∑ idx : ι n, Metric.ediam (cell n idx) ^ d) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le' (Eventually.frequently (.of_forall hsum_le))
  exact (hlim.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top

/-- **Besicovitch–Ursell graph dimension upper bound (`m + 1 - m * γ`)**: if `f` is `γ`-Hölder on
`Set.Icc a b` with `0 < γ`, `(γ : ℝ) ≤ 1`, and `a ≤ b`, then
`dimH (euclideanGraphSet f (Set.Icc a b)) ≤ ENNReal.ofReal ((m : ℝ) + 1 - (m : ℝ) * (γ : ℝ))`. -/
theorem dimH_euclideanGraphSet_le_add_sub_of_holderOnWith
    (hab : a ≤ b) (hγ₀ : 0 < γ) (hγ₁ : (γ : ℝ) ≤ 1) (hf : HolderOnWith C γ f (Icc a b)) :
    dimH (euclideanGraphSet f (Icc a b)) ≤
      ENNReal.ofReal ((m : ℝ) + 1 - (m : ℝ) * (γ : ℝ)) := by
  have hd : 0 ≤ (m : ℝ) + 1 - (m : ℝ) * (γ : ℝ) := by
    have hm1 : 0 ≤ (m : ℝ) * (1 - (γ : ℝ)) := mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hγ₁)
    linarith
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  exact dimH_le_of_hausdorffMeasure_ne_top
    (hausdorffMeasure_euclideanGraphSet_lt_top_of_holderOnWith hab hγ₀ hγ₁ hf).ne

/-- **Combined sharp deterministic Hölder graph upper bound**: if
`f : ℝ → EuclideanSpace ℝ (Fin m)` satisfies `HolderOnWith C γ f (Set.Icc a b)` with `0 < γ`,
`(γ : ℝ) ≤ 1`, and `a ≤ b`, then
`dimH (euclideanGraphSet f (Set.Icc a b)) ≤ ENNReal.ofReal (min (1 / (γ : ℝ)) (m + 1 - m * γ))`. -/
theorem dimH_euclideanGraphSet_le_of_holderOnWith
    (hab : a ≤ b) (hγ₀ : 0 < γ) (hγ₁ : (γ : ℝ) ≤ 1) (hf : HolderOnWith C γ f (Icc a b)) :
    dimH (euclideanGraphSet f (Icc a b)) ≤
      ENNReal.ofReal (min (1 / (γ : ℝ)) ((m : ℝ) + 1 - (m : ℝ) * (γ : ℝ))) := by
  rcases le_total (1 / (γ : ℝ)) ((m : ℝ) + 1 - (m : ℝ) * (γ : ℝ)) with hle | hge
  · rw [min_eq_left hle]
    exact dimH_euclideanGraphSet_le_inv_of_holderOnWith hab hγ₀ hγ₁ hf
  · rw [min_eq_right hge]
    exact dimH_euclideanGraphSet_le_add_sub_of_holderOnWith hab hγ₀ hγ₁ hf

end BesicovitchUrsell

/-! ### 3. Deterministic Riesz Energy Lower Bound -/

section RieszEnergyLowerBound

/-- **Riesz `s`-energy lower bound for Euclidean graphs**: if `a < b`, `0 ≤ s`,
`f : ℝ → EuclideanSpace ℝ (Fin m)` is Lebesgue-almost-everywhere measurable on `Set.Icc a b`, and
the double Riesz `s`-energy integral
`∫⁻ t in Set.Icc a b, ∫⁻ u in Set.Icc a b, edist (t, f t) (u, f u) ^ (-s) < ⊤`,
then `ENNReal.ofReal s ≤ dimH (euclideanGraphSet f (Set.Icc a b))`. -/
theorem ofReal_le_dimH_euclideanGraphSet_of_lintegral_lt_top {m : ℕ} {a b s : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} (hab : a < b) (hs : 0 ≤ s)
    (hf : AEMeasurable f (volume.restrict (Icc a b)))
    (hI : ∫⁻ t in Icc a b, ∫⁻ u in Icc a b,
      edist (euclideanGraphPt t (f t)) (euclideanGraphPt u (f u)) ^ (-s) ∂volume ∂volume < ⊤) :
    ENNReal.ofReal s ≤ dimH (euclideanGraphSet f (Icc a b)) := by
  let f₀ : ℝ → EuclideanSpace ℝ (Fin m) := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  have hae : f =ᵐ[volume.restrict (Icc a b)] f₀ := hf.ae_eq_mk
  have hnull : volume {t ∈ Icc a b | f t ≠ f₀ t} = 0 := by
    have h1 : (volume.restrict (Icc a b)) {t | f t ≠ f₀ t} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h1
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let S : Set ℝ := Icc a b \ N
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff hN_meas
  have hS_sub : S ⊆ Icc a b := sdiff_subset
  have hS_eq_on : ∀ t ∈ S, f t = f₀ t := fun t ht ↦ by
    by_contra hne
    exact ht.2 (hN_sub ⟨ht.1, hne⟩)
  have hS_ae_eq : (S : Set ℝ) =ᵐ[volume] Icc a b := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have h1 : S \ Icc a b = ∅ := sdiff_eq_empty.mpr hS_sub
      simp [h1]
    · refine measure_mono_null (fun t ht ↦ ?_) hN_zero
      by_contra htN
      exact ht.2 ⟨ht.1, htN⟩
  have hrest_eq : volume.restrict S = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set hS_ae_eq
  let g₀ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t ↦ euclideanGraphPt t (f₀ t)
  have hg₀_meas : Measurable g₀ :=
    continuous_euclideanGraphPt.measurable.comp (measurable_id.prodMk hf₀_meas)
  have hg₀_inj : Function.Injective g₀ := fun t₁ t₂ h ↦ by
    simpa only [g₀, euclideanGraphPt_zero] using congrArg (fun z ↦ z 0) h
  let G₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := g₀ '' S
  have hG₀_eq_char : G₀ = {z | g₀ (z 0) = z} ∩ (fun z ↦ z 0) ⁻¹' S := by
    ext z
    simp only [G₀, mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨z 0, hz0, hz⟩
  have hG₀_meas : MeasurableSet G₀ := by
    rw [hG₀_eq_char]
    have hp0 : Measurable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) :=
      (EuclideanSpace.proj 0).continuous.measurable
    exact (measurableSet_eq_fun (hg₀_meas.comp hp0) measurable_id).inter (hp0 hS_meas)
  have hG₀_sub : G₀ ⊆ euclideanGraphSet f (Icc a b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, hS_sub ht, by simp only [g₀, hS_eq_on t ht]⟩
  let μ : Measure (EuclideanSpace ℝ (Fin (m + 1))) := (volume.restrict S).map g₀
  have hS_vol : volume S = ENNReal.ofReal (b - a) := by
    rw [measure_congr hS_ae_eq, Real.volume_Icc]
  have hpre_G₀ : g₀ ⁻¹' G₀ = S := preimage_image_eq S hg₀_inj
  have hμ_G₀ : μ G₀ = ENNReal.ofReal (b - a) := by
    rw [Measure.map_apply hg₀_meas hG₀_meas, hpre_G₀, Measure.restrict_apply_self, hS_vol]
  have hμ_pos : μ G₀ ≠ 0 := by
    rw [hμ_G₀]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hμ_top : μ G₀ ≠ ⊤ := by
    rw [hμ_G₀]
    exact ENNReal.ofReal_ne_top
  have hμ_compl : μ G₀ᶜ = 0 := by
    rw [Measure.map_apply hg₀_meas hG₀_meas.compl, preimage_compl, hpre_G₀,
      Measure.restrict_apply hS_meas.compl, compl_inter_self, measure_empty]
  have hμ_rest : μ.restrict G₀ = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_compl)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hg₀_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, hS_vol]
    exact ENNReal.ofReal_lt_top
  have hker_meas :
      Measurable (fun p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        edist p.1 p.2 ^ (-s)) :=
    (ENNReal.continuous_rpow_const (y := -s)).measurable.comp continuous_edist.measurable
  have hinner_meas :
      Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ∫⁻ y, edist x y ^ (-s) ∂μ) :=
    hker_meas.lintegral_prod_right'
  have hI_S : ∫⁻ t in S, ∫⁻ u in S, edist (g₀ t) (g₀ u) ^ (-s) ∂volume ∂volume < ⊤ := by
    have heq_outer :
        (∫⁻ t in S, ∫⁻ u in S, edist (g₀ t) (g₀ u) ^ (-s) ∂volume ∂volume) =
          ∫⁻ t in Icc a b, ∫⁻ u in Icc a b,
            edist (euclideanGraphPt t (f t)) (euclideanGraphPt u (f u)) ^ (-s) ∂volume ∂volume := by
      calc ∫⁻ t in S, ∫⁻ u in S, edist (g₀ t) (g₀ u) ^ (-s) ∂volume ∂volume
          = ∫⁻ t in S, ∫⁻ u in S,
              edist (euclideanGraphPt t (f t)) (euclideanGraphPt u (f u)) ^ (-s) ∂volume ∂volume :=
            setLIntegral_congr_fun hS_meas fun t ht ↦
              setLIntegral_congr_fun hS_meas fun u hu ↦ by
                simp only [g₀, hS_eq_on t ht, hS_eq_on u hu]
        _ = ∫⁻ t in Icc a b, ∫⁻ u in Icc a b,
              edist (euclideanGraphPt t (f t)) (euclideanGraphPt u (f u)) ^ (-s)
                ∂volume ∂volume := by
            simp only [hrest_eq]
    exact heq_outer ▸ hI
  have hI_μ : ∫⁻ x in G₀, ∫⁻ y in G₀, edist x y ^ (-s) ∂μ ∂μ < ⊤ := by
    simp_rw [hμ_rest]
    rw [lintegral_map hinner_meas hg₀_meas]
    have hinner_eq (t : ℝ) :
        (∫⁻ y, edist (g₀ t) y ^ (-s) ∂μ) = ∫⁻ u in S, edist (g₀ t) (g₀ u) ^ (-s) ∂volume := by
      have hy_meas : Measurable (fun y ↦ edist (g₀ t) y ^ (-s)) :=
        ((ENNReal.continuous_rpow_const (y := -s)).comp
          (continuous_const.edist continuous_id)).measurable
      exact lintegral_map hy_meas hg₀_meas
    simpa only [hinner_eq] using hI_S
  exact (ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs hG₀_meas hμ_pos hμ_top hI_μ).trans
    (dimH_mono hG₀_sub)

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (w : Fin n → ℝ) :
    (∑ k : Fin n, w k) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, w k ^ 2 := by
  have h0 : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, (w j ^ 2 + w k ^ 2 - 2 * (w j * w k)) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by
      linarith [sq_nonneg (w j - w k)]
  have hid : (∑ j : Fin n, ∑ k : Fin n, (w j ^ 2 + w k ^ 2 - 2 * (w j * w k))) =
      2 * ((n : ℝ) * ∑ k : Fin n, w k ^ 2 - (∑ k : Fin n, w k) ^ 2) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- `ℓ¹`-to-`ℓ²` lower bound on the Euclidean graph metric:
`|t - u| + ∑ i, |x i - y i| ≤ √(m + 1) * dist (euclideanGraphPt t x) (euclideanGraphPt u y)`. -/
theorem sum_abs_le_sqrt_mul_dist_euclideanGraphPt {m : ℕ} (t u : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    |t - u| + ∑ i : Fin m, |x i - y i| ≤
      Real.sqrt ((m : ℝ) + 1) * dist (euclideanGraphPt t x) (euclideanGraphPt u y) := by
  have hsq : (|t - u| + ∑ i : Fin m, |x i - y i|) ^ 2 ≤
      ((m : ℝ) + 1) * dist (euclideanGraphPt t x) (euclideanGraphPt u y) ^ 2 := by
    let w : Fin (m + 1) → ℝ := Fin.cons |t - u| (fun i ↦ |x i - y i|)
    have hw_sum : ∑ k : Fin (m + 1), w k = |t - u| + ∑ i : Fin m, |x i - y i| :=
      Fin.sum_univ_succ w
    have hw_sq : ∑ k : Fin (m + 1), w k ^ 2 =
        dist (euclideanGraphPt t x) (euclideanGraphPt u y) ^ 2 := by
      rw [dist_sq_euclideanGraphPt, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ, sq_abs, PiLp.sub_apply, Real.norm_eq_abs]
    have hcs := sq_sum_le_card_mul_sum_sq_fin w
    simpa only [Nat.cast_add, Nat.cast_one, hw_sum, hw_sq] using hcs
  have hnn : 0 ≤ |t - u| + ∑ i : Fin m, |x i - y i| :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc |t - u| + ∑ i : Fin m, |x i - y i|
      = Real.sqrt ((|t - u| + ∑ i : Fin m, |x i - y i|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (((m : ℝ) + 1) * dist (euclideanGraphPt t x) (euclideanGraphPt u y) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((m : ℝ) + 1) * dist (euclideanGraphPt t x) (euclideanGraphPt u y) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]

private lemma lintegral_Ioo_rpow_lt_top {R α : ℝ} (hR : 0 < R) (hα : α < 1) :
    ∫⁻ v in Ioo 0 R, ENNReal.ofReal (v ^ (-α)) ∂volume < ⊤ := by
  let hfun : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (v ^ (-α))
  let g : ℝ → ℝ≥0∞ := (Ioo 0 R).indicator hfun
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Icc (R / ((n : ℝ) + 2)) R).indicator hfun
  have hgn_meas (n : ℕ) : Measurable (gn n) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-α))).indicator measurableSet_Icc
  have hgn_mono : Monotone gn := fun m n hmn v ↦ by
    refine indicator_le_indicator_of_subset (Icc_subset_Icc ?_ le_rfl) (fun _ ↦ bot_le) v
    exact div_le_div_of_nonneg_left hR.le (by positivity)
      (by linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn])
  have hle_sup : ∀ᵐ v ∂volume, g v ≤ ⨆ n : ℕ, gn n v := by
    have hae_ne : ∀ᵐ v : ℝ ∂volume, v ≠ R := ae_iff.mpr (by simp)
    refine hae_ne.mono fun v _ ↦ ?_
    by_cases hv : v ∈ Ioo 0 R
    · obtain ⟨n, hn⟩ := exists_nat_gt (R / v)
      have hv_ge : R / ((n : ℝ) + 2) ≤ v := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have h1 : R < (n : ℝ) * v := (div_lt_iff₀ hv.1).mp hn
        nlinarith [hv.1]
      have hv_mem : v ∈ Icc (R / ((n : ℝ) + 2)) R := ⟨hv_ge, hv.2.le⟩
      calc g v = hfun v := indicator_of_mem hv hfun
        _ = gn n v := (indicator_of_mem hv_mem hfun).symm
        _ ≤ ⨆ k : ℕ, gn k v := le_iSup (fun k ↦ gn k v) n
    · simp [g, hv]
  have hbound : ∫⁻ v, g v ∂volume ≤ ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
    refine (lintegral_mono_ae hle_sup).trans ?_
    rw [lintegral_iSup hgn_meas hgn_mono]
    refine iSup_le fun n ↦ ?_
    set ε : ℝ := R / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos hR (by positivity)
    have hε_le : ε ≤ R := div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [lintegral_indicator measurableSet_Icc]
    have hcont_Icc : ContinuousOn (fun v : ℝ ↦ v ^ (-α)) (Icc ε R) :=
      ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl (hε_pos.trans_le hv.1).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hcont_Icc.integrableOn_Icc
      ((ae_restrict_mem measurableSet_Icc).mono fun v hv ↦
        Real.rpow_nonneg (hε_pos.trans_le hv.1).le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε_le]
    let F : ℝ → ℝ := fun v ↦ v ^ (1 - α) / (1 - α)
    have hF_deriv : ∀ v ∈ uIcc ε R, HasDerivAt F (v ^ (-α)) v := by
      intro v hv
      rw [uIcc_of_le hε_le] at hv
      have hv_pos : 0 < v := hε_pos.trans_le hv.1
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 v := hasDerivAt_id v
      refine ((hid.rpow_const (p := 1 - α) (Or.inl hv_pos.ne')).div_const
        (1 - α)).congr_deriv ?_
      rw [show 1 - α - 1 = -α by ring]
      field_simp [(sub_pos.mpr hα).ne']
    have hint_iv : IntervalIntegrable (fun v : ℝ ↦ v ^ (-α)) volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hε_le]
      exact hcont_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_iv]
    have hFε_nn : 0 ≤ F ε := div_nonneg (Real.rpow_nonneg hε_pos.le _) (sub_nonneg.mpr hα.le)
    dsimp only [F]
    linarith
  rw [← lintegral_indicator measurableSet_Ioo]
  exact hbound.trans_lt ENNReal.ofReal_lt_top

/-- Finiteness of the double `1`-dimensional Riesz integral `∫_a^b ∫_a^b |t - u|^{-α} du dt < ⊤`
whenever `a < b` and `α < 1`. -/
theorem double_lintegral_abs_sub_rpow_lt_top {a b α : ℝ} (hab : a < b) (hα : α < 1) :
    ∫⁻ t in Icc a b, ∫⁻ u in Icc a b, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume ∂volume < ⊤ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let ψ : ℝ → ℝ≥0∞ := (Ioo 0 (b - a)).indicator fun v ↦ ENNReal.ofReal (v ^ (-α))
  have hψ_meas : Measurable ψ :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-α))).indicator measurableSet_Ioo
  let I₀ : ℝ≥0∞ := ∫⁻ v, ψ v ∂volume
  have hI₀_lt_top : I₀ < ⊤ := by
    dsimp only [I₀, ψ]
    rw [lintegral_indicator measurableSet_Ioo]
    exact lintegral_Ioo_rpow_lt_top hba hα
  have hinner_le (t : ℝ) (ht : t ∈ Icc a b) :
      (∫⁻ u in Icc a b, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume) ≤ 2 * I₀ := by
    have hae_union : (Icc a b : Set ℝ) =ᵐ[volume] (Ioo a t ∪ Ioo t b) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Icc a b \ (Ioo a t ∪ Ioo t b) ⊆ ({a, t, b} : Set ℝ) := by
          intro u ⟨huI, huU⟩
          simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at huU
          simp only [mem_insert_iff, mem_singleton_iff]
          rcases eq_or_lt_of_le huI.1 with rfl | hau
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le huI.2 with rfl | hub
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl (le_antisymm (huU.2.resolve_right hub.not_ge)
                (huU.1.resolve_left hau.not_ge)))
        exact measure_mono_null hsub ((Set.toFinite ({a, t, b} : Set ℝ)).measure_zero volume)
      · have hsub : (Ioo a t ∪ Ioo t b) \ Icc a b = ∅ := by
          ext u
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false]
          rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hnot⟩
          · exact hnot ⟨h1.le, h2.le.trans ht.2⟩
          · exact hnot ⟨ht.1.trans h1.le, h2.le⟩
        simp [hsub]
    rw [Measure.restrict_congr_set hae_union]
    refine (lintegral_union_le _ (Ioo a t) (Ioo t b)).trans ?_
    have hleft : (∫⁻ u in Ioo a t, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume) ≤ I₀ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have hpw (u : ℝ) :
          (Ioo a t).indicator (fun u ↦ ENNReal.ofReal (|t - u| ^ (-α))) u ≤ ψ (t - u) := by
        by_cases hu : u ∈ Ioo a t
        · have hv : t - u ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr hu.2, by linarith [hu.1, ht.2]⟩
          simp [ψ, hu, hv, abs_of_pos (sub_pos.mpr hu.2)]
        · simp [hu]
      refine (lintegral_mono hpw).trans_eq ?_
      have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).map_eq
      symm
      calc I₀ = ∫⁻ v, ψ v ∂(volume.map (fun u : ℝ ↦ t - u)) := by dsimp only [I₀]; rw [hmp]
        _ = ∫⁻ u, ψ (t - u) ∂volume := lintegral_map hψ_meas (by fun_prop)
    have hright : (∫⁻ u in Ioo t b, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume) ≤ I₀ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have hpw (u : ℝ) :
          (Ioo t b).indicator (fun u ↦ ENNReal.ofReal (|t - u| ^ (-α))) u ≤ ψ (u - t) := by
        by_cases hu : u ∈ Ioo t b
        · have hv : u - t ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr hu.1, by linarith [hu.2, ht.1]⟩
          have habs : |t - u| = u - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hu.1)]
          simp [ψ, hu, hv, habs]
        · simp [hu]
      refine (lintegral_mono hpw).trans_eq ?_
      have hmp := (measurePreserving_sub_right volume t).map_eq
      symm
      calc I₀ = ∫⁻ v, ψ v ∂(volume.map (fun u : ℝ ↦ u - t)) := by dsimp only [I₀]; rw [hmp]
        _ = ∫⁻ u, ψ (u - t) ∂volume := lintegral_map hψ_meas (by fun_prop)
    calc (∫⁻ u in Ioo a t, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume) +
          ∫⁻ u in Ioo t b, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume
        ≤ I₀ + I₀ := add_le_add hleft hright
      _ = 2 * I₀ := (two_mul I₀).symm
  calc ∫⁻ t in Icc a b, ∫⁻ u in Icc a b, ENNReal.ofReal (|t - u| ^ (-α)) ∂volume ∂volume
      ≤ ∫⁻ _ in Icc a b, 2 * I₀ ∂volume := setLIntegral_mono' measurableSet_Icc hinner_le
    _ = 2 * I₀ * volume (Icc a b) := by simp
    _ < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hI₀_lt_top)
          ENNReal.ofReal_lt_top

end RieszEnergyLowerBound

/-! ### 4. Domain-Authentic Positive and Negative Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Lipschitz graph witness (`dimH = 1`)**: for any `a < b` and any map
`f : ℝ → EuclideanSpace ℝ (Fin m)` that is Lipschitz on `Set.Icc a b` (in particular any constant
or affine map on `[0, 1]`), the Euclidean graph `euclideanGraphSet f (Set.Icc a b)` in the
`[Nontrivial]` ambient space `EuclideanSpace ℝ (Fin (m + 1))` has exact Hausdorff dimension `1`. -/
theorem dimH_euclideanGraphSet_Icc_of_lipschitzOnWith {m : ℕ} {a b : ℝ} {K : ℝ≥0}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} (hab : a < b) (hf : LipschitzOnWith K f (Icc a b)) :
    dimH (euclideanGraphSet f (Icc a b)) = 1 := by
  refine le_antisymm ?_ (one_le_dimH_euclideanGraphSet_Icc f hab)
  rw [dimH_euclideanGraphSet_eq_of_lipschitzOnWith hf]
  exact (dimH_mono (subset_univ (Icc a b))).trans_eq Real.dimH_univ

/-- **Degenerate singleton-domain witness (`dimH = 0`)**: at `b = a`, the graph of any map
`f : ℝ → EuclideanSpace ℝ (Fin m)` over `{a}` has Hausdorff dimension `0` (demonstrating sharpness
of the strict nondegeneracy hypothesis `a < b`). -/
theorem dimH_euclideanGraphSet_singleton {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m)) (a : ℝ) :
    dimH (euclideanGraphSet f {a}) = 0 := by
  rw [euclideanGraphSet_singleton, dimH_singleton]

end SharpnessWitnesses

end MeasureTheory
