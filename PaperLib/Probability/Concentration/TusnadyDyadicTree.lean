module

public import PaperLib.Probability.Concentration.TusnadyQuantile
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Dyadic Tree Coupling, Multinomial Law, and Uniform Order Statistics

Builds the finite dyadic Schauder expansion, the recursive binomial-quantile dyadic tree on
`DyadicIdx L → ℝ`, and the exact i.i.d. uniform `[0, 1]` sample coupled to its leaf counts.

## Main declarations

* `dyadicMidResidual`, `dyadicLinInterp`, `schauderWeight`, `dyadicBit`,
  `dyadic_schauder_expansion`: deterministic finite Schauder expansion on `{0, ..., 2^L}`.
* `DyadicIdx`, `dyadicTreeMeasure`, `dyadicTreeCount`, `dyadicLeaves`,
  `dyadicTreeMeasure_leaves_eq_multinomial`: exact multinomial law of the dyadic tree leaves.
* `uniformFin`, `sortedBin`, `permOfFin`, `dyadicBins`, `hasLaw_dyadicBins`,
  `dyadicTreeMeasure_leaf_ge_le`, `dyadicUniforms`, `hasLaw_dyadicUniforms`,
  `dyadicUniforms_empirical_count`: exact i.i.d. uniform `[0, 1]` sample coupled to the tree.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Finite dyadic Schauder expansion -/

section FiniteSchauder

/-- Midpoint Schauder residual of `f : ℕ → ℝ` at level `j` and cell `k` on grid size `2^L`. -/
noncomputable def dyadicMidResidual (L : ℕ) (f : ℕ → ℝ) (j k : ℕ) : ℝ :=
  f ((2 * k + 1) * 2 ^ (L - (j + 1))) -
    (f (k * 2 ^ (L - j)) + f ((k + 1) * 2 ^ (L - j))) / 2

lemma dyadicMidResidual_def (L : ℕ) (f : ℕ → ℝ) (j k : ℕ) :
    dyadicMidResidual L f j k =
      f ((2 * k + 1) * 2 ^ (L - (j + 1))) -
        (f (k * 2 ^ (L - j)) + f ((k + 1) * 2 ^ (L - j))) / 2 := by rfl

/-- Level-`j` piecewise linear interpolation of `f` on grid points of spacing `2^(L - j)`. -/
noncomputable def dyadicLinInterp (L : ℕ) (f : ℕ → ℝ) (j m : ℕ) : ℝ :=
  let step := 2 ^ (L - j)
  let k := m / step
  let r := m % step
  ((step - r : ℕ) : ℝ) / (step : ℝ) * f (k * step) +
    (r : ℝ) / (step : ℝ) * f ((k + 1) * step)

/-- Tent-function Schauder weight at level `j` and grid point `m` on `{0, ..., 2^L}`. -/
noncomputable def schauderWeight (L j m : ℕ) : ℝ :=
  let half := 2 ^ (L - (j + 1))
  let r := m % (2 ^ (L - j))
  if r < half then (r : ℝ) / (half : ℝ) else ((2 * half - r : ℕ) : ℝ) / (half : ℝ)

/-- Binary branching bit (`false` = left child, `true` = right child) at level `j` for `m`. -/
def dyadicBit (L m j : ℕ) : Bool :=
  decide (2 ^ (L - (j + 1)) ≤ m % 2 ^ (L - j))

@[simp]
lemma dyadicMidResidual_const (L : ℕ) (c : ℝ) (j k : ℕ) :
    dyadicMidResidual L (fun _ ↦ c) j k = 0 := by
  simp [dyadicMidResidual]

lemma dyadicMidResidual_sub (L : ℕ) (f g : ℕ → ℝ) (j k : ℕ) :
    dyadicMidResidual L (fun m ↦ f m - g m) j k =
      dyadicMidResidual L f j k - dyadicMidResidual L g j k := by
  simp only [dyadicMidResidual]; ring

lemma dyadicMidResidual_linear (L : ℕ) (a : ℝ) {j : ℕ} (hj : j < L) (k : ℕ) :
    dyadicMidResidual L (fun m ↦ a * (m : ℝ)) j k = 0 := by
  have hpow : 2 ^ (L - j) = 2 * 2 ^ (L - (j + 1)) := by
    rw [show L - j = (L - (j + 1)) + 1 by omega, pow_succ]; ring
  simp only [dyadicMidResidual, hpow]
  push_cast; ring

@[simp]
lemma dyadicLinInterp_self (L : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    dyadicLinInterp L f L m = f m := by
  simp [dyadicLinInterp, Nat.mod_one]

lemma dyadicLinInterp_zero (L : ℕ) (f : ℕ → ℝ) {m : ℕ} (hm : m < 2 ^ L)
    (hf0 : f 0 = 0) (hf1 : f (2 ^ L) = 0) :
    dyadicLinInterp L f 0 m = 0 := by
  simp only [dyadicLinInterp, Nat.sub_zero, Nat.div_eq_of_lt hm, zero_mul, zero_add, one_mul,
    hf0, hf1, mul_zero, add_zero]

lemma schauderWeight_nonneg (L j m : ℕ) : 0 ≤ schauderWeight L j m := by
  dsimp only [schauderWeight]
  split_ifs <;> positivity

lemma schauderWeight_le_one (L : ℕ) {j : ℕ} (hj : j < L) (m : ℕ) :
    schauderWeight L j m ≤ 1 := by
  have hpow : 2 ^ (L - j) = 2 * 2 ^ (L - (j + 1)) := by
    rw [show L - j = (L - (j + 1)) + 1 by omega, pow_succ]; ring
  have hhalf_pos : (0 : ℝ) < (2 ^ (L - (j + 1)) : ℕ) := by positivity
  have hr_lt : m % 2 ^ (L - j) < 2 * 2 ^ (L - (j + 1)) := by
    rw [← hpow]; exact Nat.mod_lt m (by positivity)
  dsimp only [schauderWeight]
  split_ifs with hlt
  · exact (div_le_one hhalf_pos).mpr (Nat.cast_le.mpr hlt.le)
  · exact (div_le_one hhalf_pos).mpr (Nat.cast_le.mpr (by omega))

lemma dyadic_div_succ (L m : ℕ) {j : ℕ} (hj : j < L) :
    m / 2 ^ (L - (j + 1)) =
      if dyadicBit L m j then 2 * (m / 2 ^ (L - j)) + 1 else 2 * (m / 2 ^ (L - j)) := by
  set half := 2 ^ (L - (j + 1))
  have hhalf_pos : 0 < half := by positivity
  have hpow : 2 ^ (L - j) = 2 * half := by
    rw [show L - j = (L - (j + 1)) + 1 by omega, pow_succ]; ring
  have hdivmod : 2 * half * (m / 2 ^ (L - j)) + m % 2 ^ (L - j) = m := by
    rw [← hpow]; exact Nat.div_add_mod m (2 ^ (L - j))
  have hr_lt : m % 2 ^ (L - j) < 2 * half := hpow ▸ Nat.mod_lt m (by positivity)
  by_cases h : half ≤ m % 2 ^ (L - j)
  · have hb : dyadicBit L m j = true := decide_eq_true_eq.mpr h
    simp only [hb, ↓reduceIte]
    have hm_eq : m = half * (2 * (m / 2 ^ (L - j)) + 1) + (m % 2 ^ (L - j) - half) := by
      have h1 : half * (2 * (m / 2 ^ (L - j)) + 1) = 2 * half * (m / 2 ^ (L - j)) + half := by ring
      omega
    have hrem : m % 2 ^ (L - j) - half < half := by omega
    conv_lhs => rw [hm_eq]
    rw [Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt hrem, add_zero]
  · have hb : dyadicBit L m j = false := decide_eq_false_iff_not.mpr h
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hm_eq : m = half * (2 * (m / 2 ^ (L - j))) + m % 2 ^ (L - j) := by
      have h1 : half * (2 * (m / 2 ^ (L - j))) = 2 * half * (m / 2 ^ (L - j)) := by ring
      omega
    have hrem : m % 2 ^ (L - j) < half := by omega
    conv_lhs => rw [hm_eq]
    rw [Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt hrem, add_zero]

lemma dyadicLinInterp_succ_sub (L : ℕ) (f : ℕ → ℝ) {j : ℕ} (hj : j < L) (m : ℕ) :
    dyadicLinInterp L f (j + 1) m - dyadicLinInterp L f j m =
      schauderWeight L j m * dyadicMidResidual L f j (m / 2 ^ (L - j)) := by
  set half := 2 ^ (L - (j + 1))
  set k := m / 2 ^ (L - j)
  set r := m % 2 ^ (L - j)
  have hhalf_pos : 0 < half := by positivity
  have hhalf_rpos : (0 : ℝ) < (half : ℝ) := Nat.cast_pos.mpr hhalf_pos
  have hpow : 2 ^ (L - j) = 2 * half := by
    rw [show L - j = (L - (j + 1)) + 1 by omega, pow_succ]; ring
  have hr_lt : r < 2 * half := hpow ▸ Nat.mod_lt m (by positivity)
  have hdivmod : 2 * half * k + r = m := by rw [← hpow]; exact Nat.div_add_mod m (2 ^ (L - j))
  have hleft_pt : k * 2 ^ (L - j) = (2 * k) * half := by rw [hpow]; ring
  have hright_pt : (k + 1) * 2 ^ (L - j) = (2 * k + 2) * half := by rw [hpow]; ring
  dsimp only [dyadicLinInterp, schauderWeight, dyadicMidResidual]
  rw [hleft_pt, hright_pt]
  change ((half - m % half : ℕ) : ℝ) / (half : ℝ) * f ((m / half) * half) +
      ((m % half : ℕ) : ℝ) / (half : ℝ) * f ((m / half + 1) * half) -
      (((2 ^ (L - j) - r : ℕ) : ℝ) / (2 ^ (L - j) : ℕ) * f ((2 * k) * half) +
        (r : ℝ) / (2 ^ (L - j) : ℕ) * f ((2 * k + 2) * half)) =
    (if r < half then (r : ℝ) / (half : ℝ) else ((2 * half - r : ℕ) : ℝ) / (half : ℝ)) *
      (f ((2 * k + 1) * half) - (f ((2 * k) * half) + f ((2 * k + 2) * half)) / 2)
  rw [hpow]
  split_ifs with hlt
  · have hm_eq : m = half * (2 * k) + r := by
      have : half * (2 * k) = 2 * half * k := by ring
      omega
    have hm_div : m / half = 2 * k := by
      rw [hm_eq, Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt hlt, add_zero]
    have hm_mod : m % half = r := by
      rw [show m = r + half * (2 * k) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hm_div, hm_mod]
    have hcast1 : ((half - r : ℕ) : ℝ) = (half : ℝ) - (r : ℝ) := Nat.cast_sub hlt.le
    have hcast2 : ((2 * half - r : ℕ) : ℝ) = 2 * (half : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub hr_lt.le]; push_cast; ring
    rw [hcast1, hcast2]; push_cast; field_simp [hhalf_rpos.ne']; ring
  · have hm_eq : m = half * (2 * k + 1) + (r - half) := by
      have : half * (2 * k + 1) = 2 * half * k + half := by ring
      omega
    have hm_div : m / half = 2 * k + 1 := by
      rw [hm_eq, Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hm_mod : m % half = r - half := by
      rw [show m = (r - half) + half * (2 * k + 1) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm_div, hm_mod, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    have hcast1 : ((half - (r - half) : ℕ) : ℝ) = 2 * (half : ℝ) - (r : ℝ) := by
      rw [show half - (r - half) = 2 * half - r by omega, Nat.cast_sub hr_lt.le]; push_cast; ring
    have hcast2 : ((r - half : ℕ) : ℝ) = (r : ℝ) - (half : ℝ) := Nat.cast_sub (by omega)
    have hcast3 : ((2 * half - r : ℕ) : ℝ) = 2 * (half : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub hr_lt.le]; push_cast; ring
    rw [hcast1, hcast2, hcast3]; push_cast; field_simp [hhalf_rpos.ne']; ring

/-- **Finite dyadic Schauder expansion**: if `f 0 = 0` and `f (2^L) = 0`, then for every
`m < 2^L`, `f m` is the sum of `schauderWeight L j m * dyadicMidResidual L f j (m / 2^(L - j))`
over `j : Fin L`. -/
theorem dyadic_schauder_expansion (L : ℕ) (f : ℕ → ℝ) {m : ℕ} (hm : m < 2 ^ L)
    (hf0 : f 0 = 0) (hf1 : f (2 ^ L) = 0) :
    f m = ∑ j : Fin L, schauderWeight L j.val m * dyadicMidResidual L f j.val (m / 2 ^ (L -
        j.val)) := by
  have htel :
      ∑ j ∈ Finset.range L, (dyadicLinInterp L f (j + 1) m - dyadicLinInterp L f j m) =
        dyadicLinInterp L f L m - dyadicLinInterp L f 0 m :=
    Finset.sum_range_sub (fun j ↦ dyadicLinInterp L f j m) L
  rw [dyadicLinInterp_self, dyadicLinInterp_zero L f hm hf0 hf1, sub_zero] at htel
  rw [← htel, Fin.sum_univ_eq_sum_range (fun j ↦
    schauderWeight L j m * dyadicMidResidual L f j (m / 2 ^ (L - j)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact dyadicLinInterp_succ_sub L f (Finset.mem_range.mp hj) m

end FiniteSchauder

/-! ### Section 2: Dyadic tree counts, exact multinomial law, and uniform coupling -/

section DyadicTreeLaw

/-- Index set of internal nodes `(j, k)` with `0 ≤ j < L` and `0 ≤ k < 2^j`. -/
abbrev DyadicIdx (L : ℕ) : Type := Σ j : Fin L, Fin (2 ^ j.val)

/-- Product of i.i.d. standard Gaussians indexed by all internal nodes of the depth-`L` tree. -/
noncomputable def dyadicTreeMeasure (L : ℕ) : Measure (DyadicIdx L → ℝ) :=
  Measure.pi fun _ : DyadicIdx L ↦ gaussianReal 0 1

lemma dyadicTreeMeasure_def (L : ℕ) :
    dyadicTreeMeasure L = Measure.pi fun _ : DyadicIdx L ↦ gaussianReal 0 1 := by rfl

instance isProbabilityMeasure_dyadicTreeMeasure (L : ℕ) :
    IsProbabilityMeasure (dyadicTreeMeasure L) := by
  unfold dyadicTreeMeasure; infer_instance

/-- Recursive particle count in cell `(j, k)` generated by applying `dyadicSplit` down the tree. -/
noncomputable def dyadicTreeCount (n : ℕ) {L : ℕ} (z : DyadicIdx L → ℝ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then n else 0
  | j + 1, k =>
    if h : j < L ∧ k / 2 < 2 ^ j then
      let parent := dyadicTreeCount n z j (k / 2)
      let split := dyadicSplit parent (z ⟨⟨j, h.1⟩, ⟨k / 2, h.2⟩⟩)
      if k % 2 = 0 then split else parent - split
    else 0

/-- Leaf-level count vector at depth `L`. -/
noncomputable def dyadicLeaves (n L : ℕ) (z : DyadicIdx L → ℝ) : Fin (2 ^ L) → ℕ :=
  fun r ↦ dyadicTreeCount n z L r.val

@[simp]
lemma dyadicTreeCount_zero_zero (n : ℕ) {L : ℕ} (z : DyadicIdx L → ℝ) :
    dyadicTreeCount n z 0 0 = n := by simp [dyadicTreeCount]

lemma dyadicTreeCount_left (n : ℕ) {L j k : ℕ} (hj : j < L) (hk : k < 2 ^ j)
    (z : DyadicIdx L → ℝ) :
    dyadicTreeCount n z (j + 1) (2 * k) =
      dyadicSplit (dyadicTreeCount n z j k) (z ⟨⟨j, hj⟩, ⟨k, hk⟩⟩) := by
  have hdiv : 2 * k / 2 = k := by omega
  have hmod : 2 * k % 2 = 0 := by omega
  have hcond : j < L ∧ 2 * k / 2 < 2 ^ j := ⟨hj, by omega⟩
  rw [dyadicTreeCount, dite_eq_left hcond]
  simp only [hdiv, hmod, ↓reduceIte]

lemma dyadicTreeCount_right (n : ℕ) {L j k : ℕ} (hj : j < L) (hk : k < 2 ^ j)
    (z : DyadicIdx L → ℝ) :
    dyadicTreeCount n z (j + 1) (2 * k + 1) =
      dyadicTreeCount n z j k - dyadicSplit (dyadicTreeCount n z j k) (z ⟨⟨j, hj⟩, ⟨k, hk⟩⟩) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hcond : j < L ∧ (2 * k + 1) / 2 < 2 ^ j := ⟨hj, by omega⟩
  rw [dyadicTreeCount, dite_eq_left hcond]
  simp only [hdiv, hmod, ↓reduceIte]

lemma dyadicTreeCount_add_children (n : ℕ) {L j k : ℕ} (hj : j < L) (hk : k < 2 ^ j)
    (z : DyadicIdx L → ℝ) :
    dyadicTreeCount n z (j + 1) (2 * k) + dyadicTreeCount n z (j + 1) (2 * k + 1) =
      dyadicTreeCount n z j k := by
  rw [dyadicTreeCount_left n hj hk, dyadicTreeCount_right n hj hk]
  exact Nat.add_sub_of_le (dyadicSplit_le _ _)

lemma dyadicTreeCount_sum_block (n : ℕ) {L : ℕ} (z : DyadicIdx L → ℝ) :
    ∀ d j k, j + d ≤ L → k < 2 ^ j →
      ∑ r ∈ Finset.Ico (k * 2 ^ d) ((k + 1) * 2 ^ d), dyadicTreeCount n z (j + d) r =
        dyadicTreeCount n z j k
  | 0, j, k, _, _ => by
    simp only [Nat.add_zero, pow_zero, mul_one, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | d + 1, j, k, hjd, hk => by
    have hj : j < L := by omega
    have hpow1 : k * 2 ^ (d + 1) = (2 * k) * 2 ^ d := by rw [pow_succ]; ring
    have hpow2 : (k + 1) * 2 ^ (d + 1) = (2 * k + 2) * 2 ^ d := by rw [pow_succ]; ring
    have hle1 : (2 * k) * 2 ^ d ≤ (2 * k + 1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    have hle2 : (2 * k + 1) * 2 ^ d ≤ (2 * k + 2) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    rw [hpow1, hpow2, ← Finset.sum_Ico_consecutive _ hle1 hle2]
    have hshift : j + (d + 1) = (j + 1) + d := by omega
    simp_rw [hshift]
    have h1 := dyadicTreeCount_sum_block n z d (j + 1) (2 * k) (by omega) (by rw [pow_succ]; omega)
    have h2 := dyadicTreeCount_sum_block n z d (j + 1) (2 * k + 1) (by omega)
      (by rw [pow_succ]; omega)
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
    rw [h1, h2]
    exact dyadicTreeCount_add_children n hj hk z

lemma dyadicTreeCount_sum_leaves (n L : ℕ) (z : DyadicIdx L → ℝ) :
    ∑ r : Fin (2 ^ L), dyadicLeaves n L z r = n := by
  simp only [dyadicLeaves]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ dyadicTreeCount n z L r), ← Nat.Ico_zero_eq_range]
  simpa using dyadicTreeCount_sum_block n z L 0 0 (by omega) (by norm_num)

lemma measurable_uncurry_dyadicSplit : Measurable (fun p : ℕ × ℝ ↦ dyadicSplit p.1 p.2) := by
  intro s hs
  have hpre : (fun p : ℕ × ℝ ↦ dyadicSplit p.1 p.2) ⁻¹' s =
      ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ (dyadicSplit m ⁻¹' s) := by
    ext ⟨m, x⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (measurable_dyadicSplit m hs)

lemma measurable_dyadicTreeCount (n L : ℕ) :
    ∀ j k, Measurable (fun z : DyadicIdx L → ℝ ↦ dyadicTreeCount n z j k)
  | 0, k => measurable_const
  | j + 1, k => by
    dsimp only [dyadicTreeCount]
    split_ifs with h hmod
    · exact measurable_uncurry_dyadicSplit.comp
        ((measurable_dyadicTreeCount n L j (k / 2)).prodMk
          (measurable_pi_apply ⟨⟨j, h.1⟩, ⟨k / 2, h.2⟩⟩))
    · let hidx : DyadicIdx L := ⟨⟨j, h.1⟩, ⟨k / 2, h.2⟩⟩
      have hsp : Measurable (fun z : DyadicIdx L → ℝ ↦
          dyadicSplit (dyadicTreeCount n z j (k / 2)) (z hidx)) :=
        measurable_uncurry_dyadicSplit.comp
          ((measurable_dyadicTreeCount n L j (k / 2)).prodMk (measurable_pi_apply hidx))
      exact (measurable_dyadicTreeCount n L j (k / 2)).sub hsp
    · exact measurable_const

lemma measurable_dyadicLeaves (n L : ℕ) : Measurable (dyadicLeaves n L) :=
  Measurable.of_eval fun r ↦ measurable_dyadicTreeCount n L L r.val

private lemma prod_measureReal_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (s : Set α) (t : Set β) :
    (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private def dyadicIdxSplitEquiv (L : ℕ) : DyadicIdx (L + 1) ≃ DyadicIdx L ⊕ Fin (2 ^ L) where
  toFun p :=
    if h : p.1.val < L then Sum.inl ⟨⟨p.1.val, h⟩, p.2⟩
    else Sum.inr (p.2.cast (by rw [show p.1.val = L by omega]))
  invFun
    | Sum.inl q => ⟨q.1.castSucc, q.2⟩
    | Sum.inr k => ⟨Fin.last L, k⟩
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, k⟩
    dsimp only
    by_cases h : j < L
    · simp [h]
    · have hjL : j = L := by omega
      subst hjL
      simp [Fin.last]
  right_inv x := by
    rcases x with ⟨⟨j, hj⟩, k⟩ | k
    · simp [hj]
    · simp [Fin.last]

private lemma dyadicTreeCount_split_agree (n L : ℕ)
    (z_top : DyadicIdx L → ℝ) (z_bot : Fin (2 ^ L) → ℝ) :
    let z : DyadicIdx (L + 1) → ℝ := fun p ↦
      match dyadicIdxSplitEquiv L p with
      | Sum.inl q => z_top q
      | Sum.inr k => z_bot k
    ∀ j k, j ≤ L → dyadicTreeCount n z j k = dyadicTreeCount n z_top j k := by
  intro z j
  induction j with
  | zero => intro k _; rfl
  | succ j ih =>
    intro k hjL
    have hj : j < L := by omega
    have hj1 : j < L + 1 := by omega
    by_cases hk : k / 2 < 2 ^ j
    · have hidx : z ⟨⟨j, hj1⟩, ⟨k / 2, hk⟩⟩ = z_top ⟨⟨j, hj⟩, ⟨k / 2, hk⟩⟩ := by
        simp [z, dyadicIdxSplitEquiv, hj]
      simp only [dyadicTreeCount, hj, hj1, hk, and_self, ↓reduceDIte, hidx, ih (k / 2) hj.le]
    · simp only [dyadicTreeCount, hk, and_false, ↓reduceDIte]

/-- **Exact multinomial law of the dyadic tree leaves**: for every `L, n : ℕ` and every leaf-count
vector `c : Fin (2^L) → ℕ` summing to `n`, the probability that `dyadicLeaves n L z = c` under
`dyadicTreeMeasure L` equals `(n! / ∏ r, (c r)!) * ((1/2)^L)^n`. -/
theorem dyadicTreeMeasure_leaves_eq_multinomial :
    ∀ (L n : ℕ) (c : Fin (2 ^ L) → ℕ), (∑ r : Fin (2 ^ L), c r = n) →
      (dyadicTreeMeasure L).real {z | dyadicLeaves n L z = c} =
        ((n.factorial : ℝ) / ∏ r : Fin (2 ^ L), ((c r).factorial : ℝ)) *
          ((1 / 2 : ℝ) ^ L) ^ n
  | 0, n, c, hsum => by
    have hc0 : c 0 = n := by simpa using hsum
    have huniv : {z : DyadicIdx 0 → ℝ | dyadicLeaves n 0 z = c} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      ext r; fin_cases r; simpa [dyadicLeaves] using hc0.symm
    rw [huniv, probReal_univ, show ((1 / 2 : ℝ) ^ 0) ^ n = 1 by simp, mul_one]
    have hprod : (∏ r : Fin (2 ^ 0), ((c r).factorial : ℝ)) = (n.factorial : ℝ) := by
      simp [hc0]
    rw [hprod, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  | L + 1, n, c, hsum => by
    let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : DyadicIdx L ⊕ Fin (2 ^ L) ↦ ℝ)
      (dyadicIdxSplitEquiv L)).symm
    let e₂ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : DyadicIdx L ⊕ Fin (2 ^ L) ↦ ℝ)).symm
    let e := e₂.trans e₁
    have hmp₁ : MeasurePreserving e₁
        (Measure.pi fun _ : DyadicIdx L ⊕ Fin (2 ^ L) ↦ gaussianReal 0 1)
        (dyadicTreeMeasure (L + 1)) :=
      (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) (dyadicIdxSplitEquiv L)).symm
    have hmp₂ : MeasurePreserving e₂
        ((dyadicTreeMeasure L).prod (Measure.pi fun _ : Fin (2 ^ L) ↦ gaussianReal 0 1))
        (Measure.pi fun _ : DyadicIdx L ⊕ Fin (2 ^ L) ↦ gaussianReal 0 1) :=
      measurePreserving_sumPiEquivProdPi_symm fun _ ↦ gaussianReal 0 1
    have hmp : MeasurePreserving e
        ((dyadicTreeMeasure L).prod (Measure.pi fun _ : Fin (2 ^ L) ↦ gaussianReal 0 1))
        (dyadicTreeMeasure (L + 1)) := hmp₁.comp hmp₂
    let cL : Fin (2 ^ L) → ℕ := fun k ↦ c ⟨2 * k.val, by rw [pow_succ]; omega⟩
    let cR : Fin (2 ^ L) → ℕ := fun k ↦ c ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩
    let p : Fin (2 ^ L) → ℕ := fun k ↦ cL k + cR k
    have hp_sum : ∑ k : Fin (2 ^ L), p k = n := by
      rw [← hsum]
      have hpair : ∑ r : Fin (2 ^ (L + 1)), c r = ∑ k : Fin (2 ^ L), p k := by
        have h1 : ∑ r : Fin (2 ^ (L + 1)), c r =
            ∑ r ∈ Finset.range (2 ^ (L + 1)), if h : r < 2 ^ (L + 1) then c ⟨r, h⟩ else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
        have h2 : ∑ k : Fin (2 ^ L), p k =
            ∑ k ∈ Finset.range (2 ^ L), if h : k < 2 ^ L then p ⟨k, h⟩ else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
        rw [h1, h2]
        have hstep : ∀ m ≤ 2 ^ L,
            ∑ r ∈ Finset.range (2 * m), (if h : r < 2 ^ (L + 1) then c ⟨r, h⟩ else 0) =
              ∑ k ∈ Finset.range m, (if h : k < 2 ^ L then p ⟨k, h⟩ else 0) := by
          intro m hm; induction m with
          | zero => simp
          | succ m ih =>
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
            have hm' : m < 2 ^ L := by omega
            have hm1 : 2 * m < 2 ^ (L + 1) := by rw [pow_succ]; omega
            have hm2 : 2 * m + 1 < 2 ^ (L + 1) := by rw [pow_succ]; omega
            simp only [hm', hm1, hm2, ↓reduceDIte, p, cL, cR]; omega
        have hrange : Finset.range (2 ^ (L + 1)) = Finset.range (2 * 2 ^ L) := by
          rw [pow_succ']
        rw [hrange]
        exact hstep (2 ^ L) le_rfl
      exact hpair.symm
    have he_apply : ∀ pair : (DyadicIdx L → ℝ) × (Fin (2 ^ L) → ℝ), ∀ idx : DyadicIdx (L + 1),
        e pair idx = match dyadicIdxSplitEquiv L idx with
          | Sum.inl q => pair.1 q
          | Sum.inr k => pair.2 k := by
      rintro ⟨z_top, z_bot⟩ idx
      change (Equiv.piCongrLeft (fun _ : DyadicIdx L ⊕ Fin (2 ^ L) ↦ ℝ)
          (dyadicIdxSplitEquiv L)).symm
          ((Equiv.sumPiEquivProdPi (fun _ : DyadicIdx L ⊕ Fin (2 ^ L) ↦ ℝ)).symm (z_top, z_bot))
          idx = _
      rw [Equiv.piCongrLeft_symm_apply]
      cases dyadicIdxSplitEquiv L idx <;> rfl
    have hpre : e ⁻¹' {z | dyadicLeaves n (L + 1) z = c} =
        {z_top | dyadicLeaves n L z_top = p} ×ˢ
          Set.univ.pi (fun k : Fin (2 ^ L) ↦ {x : ℝ | dyadicSplit (p k) x = cL k}) := by
      ext ⟨z_top, z_bot⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        true_implies]
      have hagree : ∀ k : Fin (2 ^ L),
          dyadicTreeCount n (e (z_top, z_bot)) L k.val = dyadicTreeCount n z_top L k.val :=
              fun k ↦ by
        have := dyadicTreeCount_split_agree n L z_top z_bot L k.val le_rfl
        convert this using 2; ext idx; exact he_apply (z_top, z_bot) idx
      have hbot : ∀ k : Fin (2 ^ L),
          e (z_top, z_bot) ⟨⟨L, Nat.lt_succ_self L⟩, k⟩ = z_bot k := fun k ↦ by
        rw [he_apply]; simp [dyadicIdxSplitEquiv]
      constructor
      · intro hleaves
        have htop : dyadicLeaves n L z_top = p := by
          ext k
          have hadd := dyadicTreeCount_add_children n (Nat.lt_succ_self L) k.isLt (e (z_top, z_bot))
          have h1 : dyadicTreeCount n (e (z_top, z_bot)) (L + 1) (2 * k.val) = cL k :=
            congrFun hleaves ⟨2 * k.val, by rw [pow_succ]; omega⟩
          have h2 : dyadicTreeCount n (e (z_top, z_bot)) (L + 1) (2 * k.val + 1) = cR k :=
            congrFun hleaves ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩
          simpa only [dyadicLeaves, hagree k, p, h1, h2] using hadd.symm
        refine ⟨htop, fun k ↦ ?_⟩
        have hl := dyadicTreeCount_left n (Nat.lt_succ_self L) k.isLt (e (z_top, z_bot))
        have h1 : dyadicTreeCount n (e (z_top, z_bot)) (L + 1) (2 * k.val) = cL k :=
          congrFun hleaves ⟨2 * k.val, by rw [pow_succ]; omega⟩
        rw [hagree k, show dyadicTreeCount n z_top L k.val = p k from congrFun htop k,
          hbot k] at hl
        exact hl.symm.trans h1
      · rintro ⟨htop, hsp⟩
        ext ⟨r, hr⟩
        let k : Fin (2 ^ L) := ⟨r / 2, by rw [pow_succ] at hr; omega⟩
        by_cases hpar : r % 2 = 0
        · have hr_eq : r = 2 * k.val := by dsimp only [k]; omega
          have hl := dyadicTreeCount_left n (Nat.lt_succ_self L) k.isLt (e (z_top, z_bot))
          rw [hagree k, show dyadicTreeCount n z_top L k.val = p k from congrFun htop k,
            hbot k, hsp k] at hl
          simpa only [dyadicLeaves, hr_eq] using hl
        · have hr_eq : r = 2 * k.val + 1 := by dsimp only [k]; omega
          have hrr := dyadicTreeCount_right n (Nat.lt_succ_self L) k.isLt (e (z_top, z_bot))
          rw [hagree k, show dyadicTreeCount n z_top L k.val = p k from congrFun htop k,
            hbot k, hsp k] at hrr
          have hsub : p k - cL k = cR k := by dsimp only [p]; omega
          rw [hsub] at hrr
          simpa only [dyadicLeaves, hr_eq] using hrr
    have hmeas_set : MeasurableSet {z : DyadicIdx (L + 1) → ℝ | dyadicLeaves n (L + 1) z = c} :=
      measurableSet_eq_fun (measurable_dyadicLeaves n (L + 1)) measurable_const
    rw [← hmp.measureReal_preimage hmeas_set.nullMeasurableSet, hpre, prod_measureReal_prod,
      measureReal_def (μ := Measure.pi _), Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    rw [dyadicTreeMeasure_leaves_eq_multinomial L n p hp_sum]
    have hterm : ∀ k : Fin (2 ^ L),
        (gaussianReal 0 1).real {x : ℝ | dyadicSplit (p k) x = cL k} =
          ((p k).factorial : ℝ) / (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ)) *
            (1 / 2 : ℝ) ^ (p k) := fun k ↦ by
      rw [(hasLaw_dyadicSplit (p k)).measureReal_eq (p := fun m : ℕ ↦ m = cL k) .of_discrete,
        show {m : ℕ | m = cL k} = {cL k} by ext m; simp, binomial_half_real_singleton]
      have hle : cL k ≤ p k := Nat.le_add_right _ _
      have hchoose := Nat.choose_mul_factorial_mul_factorial hle
      have hsub : p k - cL k = cR k := by dsimp only [p]; omega
      rw [hsub] at hchoose
      have hne : (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ)) ≠ 0 := by
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hch_r : ((p k).choose (cL k) : ℝ) =
          ((p k).factorial : ℝ) / (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ)) := by
        rw [eq_div_iff hne, ← mul_assoc]
        exact_mod_cast hchoose
      rw [hch_r]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    have hpow_prod : (∏ k : Fin (2 ^ L), (1 / 2 : ℝ) ^ (p k)) = (1 / 2 : ℝ) ^ n := by
      rw [Finset.prod_pow_eq_pow_sum, hp_sum]
    have hfact_prod :
        (∏ k : Fin (2 ^ L), (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ))) =
          ∏ r : Fin (2 ^ (L + 1)), ((c r).factorial : ℝ) := by
      have h1 : (∏ r : Fin (2 ^ (L + 1)), ((c r).factorial : ℝ)) =
          ∏ r ∈ Finset.range (2 ^ (L + 1)),
            if h : r < 2 ^ (L + 1) then ((c ⟨r, h⟩).factorial : ℝ) else 1 := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun r _ ↦ by simp [r.isLt]
      have h2 : (∏ k : Fin (2 ^ L), (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ))) =
          ∏ k ∈ Finset.range (2 ^ L), if h : k < 2 ^ L then
            ((cL ⟨k, h⟩).factorial : ℝ) * ((cR ⟨k, h⟩).factorial : ℝ) else 1 := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun k _ ↦ by simp [k.isLt]
      rw [h1, h2]
      have hstep : ∀ m ≤ 2 ^ L,
          (∏ k ∈ Finset.range m, if h : k < 2 ^ L then
              ((cL ⟨k, h⟩).factorial : ℝ) * ((cR ⟨k, h⟩).factorial : ℝ) else 1) =
            ∏ r ∈ Finset.range (2 * m),
              if h : r < 2 ^ (L + 1) then ((c ⟨r, h⟩).factorial : ℝ) else 1 := by
        intro m hm; induction m with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_succ, ← ih (by omega)]
          have hm' : m < 2 ^ L := by omega
          have hm1 : 2 * m < 2 ^ (L + 1) := by rw [pow_succ]; omega
          have hm2 : 2 * m + 1 < 2 ^ (L + 1) := by rw [pow_succ]; omega
          simp only [hm', hm1, hm2, ↓reduceDIte, cL, cR]; ring
      have hrange : Finset.range (2 ^ (L + 1)) = Finset.range (2 * 2 ^ L) := by rw [pow_succ']
      rw [hrange]
      exact hstep (2 ^ L) le_rfl
    have hp_ne : (∏ k : Fin (2 ^ L), ((p k).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow_comb : ((1 / 2 : ℝ) ^ L) ^ n * (1 / 2 : ℝ) ^ n = ((1 / 2 : ℝ) ^ (L + 1)) ^ n := by
      rw [← mul_pow, pow_succ]
    -- Combine final algebra cleanly
    calc
      ((n.factorial : ℝ) / ∏ k : Fin (2 ^ L), ((p k).factorial : ℝ)) * ((1 / 2 : ℝ) ^ L) ^ n *
          ((∏ k : Fin (2 ^ L), ((p k).factorial : ℝ)) /
              (∏ k : Fin (2 ^ L), (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ))) *
            ∏ k : Fin (2 ^ L), (1 / 2 : ℝ) ^ p k)
        = ((n.factorial : ℝ) /
              (∏ k : Fin (2 ^ L), (((cL k).factorial : ℝ) * ((cR k).factorial : ℝ)))) *
            (((1 / 2 : ℝ) ^ L) ^ n * ∏ k : Fin (2 ^ L), (1 / 2 : ℝ) ^ p k) := by
            field_simp [hp_ne]
      _ = ((n.factorial : ℝ) / ∏ r : Fin (2 ^ (L + 1)), ((c r).factorial : ℝ)) *
            ((1 / 2 : ℝ) ^ (L + 1)) ^ n := by
            rw [hfact_prod, hpow_prod, hpow_comb]

/-- Uniform probability measure on `Fin M`. -/
noncomputable def uniformFin (M : ℕ) : Measure (Fin M) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin M))

instance isProbabilityMeasure_uniformFin (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformFin M) := by
  refine ⟨?_⟩
  rw [uniformFin, Measure.uniformOfFinset_apply]
  have hM : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp [ENNReal.div_self hM (ENNReal.natCast_ne_top M)]

/-- Sorted bin assignment placing `c k` indices into bin `k : Fin M`. -/
def sortedBin (M : ℕ) [NeZero M] (c : Fin M → ℕ) (i : ℕ) : Fin M :=
  let F := (Finset.univ : Finset (Fin M)).filter (fun k ↦ ∑ r ∈ Finset.Iic k, c r ≤ i)
  if h : F.card < M then ⟨F.card, h⟩ else 0

lemma sortedBin_le_iff {M n : ℕ} [NeZero M] {c : Fin M → ℕ} (hsum : ∑ r : Fin M, c r = n)
    {i : ℕ} (hi : i < n) (k : Fin M) :
    sortedBin M c i ≤ k ↔ i < ∑ r ∈ Finset.Iic k, c r := by
  let S : Fin M → ℕ := fun u ↦ ∑ r ∈ Finset.Iic u, c r
  have hS_mono : Monotone S := fun a b hab ↦
    Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hab)
  let F := (Finset.univ : Finset (Fin M)).filter (fun u ↦ S u ≤ i)
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let top : Fin M := ⟨M - 1, by omega⟩
  have htop_not : top ∉ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S]
    have hIic : Finset.Iic top = Finset.univ := by
      ext u; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val, top]
      omega
    rw [hIic, hsum]; exact hi
  have hcard_lt : F.card < M := by
    have hlt : F.card < (Finset.univ : Finset (Fin M)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ htop_not (heq ▸ Finset.mem_univ top)⟩)
    simpa using hlt
  have hsb : sortedBin M c i = ⟨F.card, hcard_lt⟩ := by
    simp [sortedBin, F, S, hcard_lt]
  rw [hsb, Fin.le_iff_val_le_val]
  dsimp only [Fin.val_mk]
  constructor
  · intro hle
    by_contra hnot
    have hSk : S k ≤ i := not_lt.mp hnot
    have hsub : Finset.Iic k ⊆ F := fun u hu ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hS_mono (Finset.mem_Iic.mp hu)).trans hSk
    have hcard_Iic : (Finset.Iic k).card = k.val + 1 := by rw [Fin.card_Iic]
    have := Finset.card_le_card hsub
    omega
  · intro hlt
    have hsub : F ⊆ Finset.Iio k := fun u hu ↦ by
      simp only [Finset.mem_Iio]
      by_contra hnot
      have hku : k ≤ u := not_lt.mp hnot
      have hSu : S u ≤ i := (Finset.mem_filter.mp hu).2
      have hSki : S k ≤ i := (hS_mono hku).trans hSu
      dsimp only [S] at hSki
      omega
    have hcard_Iio : (Finset.Iio k).card = k.val := by rw [Fin.card_Iio]
    have := Finset.card_le_card hsub
    omega

lemma card_sortedBin_eq {M n : ℕ} [NeZero M] {c : Fin M → ℕ} (hsum : ∑ r : Fin M, c r = n)
    (k : Fin M) :
    ((Finset.univ : Finset (Fin n)).filter (fun i ↦ sortedBin M c i.val = k)).card = c k := by
  let S : Fin M → ℕ := fun u ↦ ∑ r ∈ Finset.Iic u, c r
  let T : Fin M → ℕ := fun u ↦ ∑ r ∈ Finset.Iio u, c r
  have hST : T k + c k = S k := by
    have hdisj : Disjoint (Finset.Iio k) {k} := by simp
    have hunion : Finset.Iio k ∪ {k} = Finset.Iic k := by
      ext u; simp [le_iff_lt_or_eq]
    dsimp only [T, S]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hSk_le : S k ≤ n := by
    rw [← hsum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hiff : ∀ i : Fin n, sortedBin M c i.val = k ↔ T k ≤ i.val ∧ i.val < S k := fun i ↦ by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · have hk_zero : k = 0 := Fin.ext hk0
      subst hk_zero
      have hT0 : T 0 = 0 := by simp [T]
      have hle0 : sortedBin M c i.val = 0 ↔ sortedBin M c i.val ≤ 0 :=
        ⟨le_of_eq, fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h)⟩
      rw [hT0, hle0, sortedBin_le_iff hsum i.isLt 0]
      simp only [Nat.zero_le, true_and, S]
    · let k' : Fin M := ⟨k.val - 1, by omega⟩
      have hIic' : Finset.Iic k' = Finset.Iio k := by
        ext u; simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_iff_val_le_val, Fin.lt_def, k']
        omega
      have hTk : T k = S k' := by simp only [T, S, hIic']
      have hle_eq : sortedBin M c i.val = k ↔
          sortedBin M c i.val ≤ k ∧ ¬ sortedBin M c i.val ≤ k' := by
        simp only [Fin.ext_iff, Fin.le_iff_val_le_val, k']; omega
      rw [hle_eq, sortedBin_le_iff hsum i.isLt k, sortedBin_le_iff hsum i.isLt k', hTk, not_lt,
          and_comm]
  have hbij :
      ((Finset.univ : Finset (Fin n)).filter (fun i ↦ sortedBin M c i.val = k)).card =
        (Finset.Ico (T k) (S k)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hi
      exact Finset.mem_Ico.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]; exact ⟨hj1, hj2⟩
  rw [hbij, Nat.card_Ico]; omega

/-- Canonical enumeration `Fin (n!) ≃ Equiv.Perm (Fin n)` using the discrete Borel structure on
`Fin (n!)`. -/
noncomputable def permOfFin (n : ℕ) : Fin (n.factorial) ≃ Equiv.Perm (Fin n) :=
  (Fintype.equivFinOfCardEq (Fintype.card_perm.trans (by simp))).symm

/-- Randomly permuted bin assignments `Fin n → Fin (2^L)` built from the dyadic tree and a random
permutation index `p : Fin (n!)`. -/
noncomputable def dyadicBins (n L : ℕ) (pair : (DyadicIdx L → ℝ) × Fin (n.factorial)) :
    Fin n → Fin (2 ^ L) :=
  fun i ↦ sortedBin (2 ^ L) (dyadicLeaves n L pair.1) (permOfFin n pair.2 i).val

private lemma card_perm_comp_eq {M n : ℕ} (f g : Fin n → Fin M)
    (hcard : ∀ k : Fin M,
      ((Finset.univ : Finset (Fin n)).filter (fun i ↦ f i = k)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun i ↦ g i = k)).card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ ∀ i, f (π i) = g i)).card =
      ∏ k : Fin M, (((Finset.univ : Finset (Fin n)).filter (fun i ↦ g i = k)).card).factorial := by
  let Fib (h : Fin n → Fin M) (k : Fin M) := {i : Fin n // h i = k}
  have hfib_card : ∀ (h : Fin n → Fin M) (k : Fin M),
      Fintype.card (Fib h k) = ((Finset.univ : Finset (Fin n)).filter (fun i ↦ h i = k)).card :=
    fun h k ↦ Fintype.card_subtype _
  let S := {π : Equiv.Perm (Fin n) // ∀ i, f (π i) = g i}
  let T := ∀ k : Fin M, Fib g k ≃ Fib f k
  let e : S ≃ T :=
    { toFun := fun ⟨π, hπ⟩ k ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨π i, (hπ i).trans hi⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨π.symm j, by rw [← hπ (π.symm j), Equiv.apply_symm_apply, hj]⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (π.apply_symm_apply j) }
      invFun := fun ψ ↦
        ⟨{ toFun := fun i ↦ (ψ (g i) ⟨i, rfl⟩).val
           invFun := fun j ↦ ((ψ (f j)).symm ⟨j, rfl⟩).val
           left_inv := fun i ↦ by
             have haux : ∀ (k₁ k₂ : Fin M) (h1 : f (ψ (g i) ⟨i, rfl⟩).val = k₁)
                 (h2 : g i = k₂) (hk : k₂ = k₁),
                 ψ k₂ ⟨i, h2⟩ = ⟨(ψ (g i) ⟨i, rfl⟩).val, hk ▸ h1⟩ →
                   ((ψ k₁).symm ⟨(ψ (g i) ⟨i, rfl⟩).val, h1⟩).val = i := by
               rintro k _ h1 h2 rfl hv; rw [← hv, Equiv.symm_apply_apply]
             exact haux _ _ rfl rfl (ψ (g i) ⟨i, rfl⟩).property.symm (Subtype.ext rfl)
           right_inv := fun j ↦ by
             have haux : ∀ (k₁ k₂ : Fin M) (h1 : g ((ψ (f j)).symm ⟨j, rfl⟩).val = k₁)
                 (h2 : f j = k₂) (hk : k₂ = k₁),
                 (ψ k₂).symm ⟨j, h2⟩ = ⟨((ψ (f j)).symm ⟨j, rfl⟩).val, hk ▸ h1⟩ →
                   (ψ k₁ ⟨((ψ (f j)).symm ⟨j, rfl⟩).val, h1⟩).val = j := by
               rintro k _ h1 h2 rfl hv; rw [← hv, Equiv.apply_symm_apply]
             exact haux _ _ rfl rfl ((ψ (f j)).symm ⟨j, rfl⟩).property.symm (Subtype.ext rfl) },
          fun i ↦ (ψ (g i) ⟨i, rfl⟩).property⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun ψ ↦ funext fun k ↦ Equiv.ext fun ⟨i, hi⟩ ↦ by
        subst hi; rfl }
  have hLHS : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun π ↦ ∀ i, f (π i) = g i)).card = Fintype.card S := (Fintype.card_subtype _).symm
  rw [hLHS, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have heq : Fintype.card (Fib g k) = Fintype.card (Fib f k) := by
    rw [hfib_card, hfib_card, hcard k]
  obtain ⟨e₀⟩ := Fintype.card_eq.mp heq
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e₀.symm), Fintype.card_perm, hfib_card]

lemma measurable_dyadicBins (n L : ℕ) : Measurable (dyadicBins n L) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hcomp : (fun p : (DyadicIdx L → ℝ) × Fin (n.factorial) ↦ dyadicBins n L p i) =
      (fun q : (Fin (2 ^ L) → ℕ) × Fin (n.factorial) ↦
        sortedBin (2 ^ L) q.1 (permOfFin n q.2 i).val) ∘
      (fun p ↦ (dyadicLeaves n L p.1, p.2)) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp
    (((measurable_dyadicLeaves n L).comp measurable_fst).prodMk measurable_snd)

/-- **Exact i.i.d. uniform bin law**: under `(dyadicTreeMeasure L).prod (uniformFin n!)`,
`dyadicBins n L` has exact law `Measure.pi (fun _ : Fin n ↦ uniformFin (2^L))`. -/
theorem hasLaw_dyadicBins (n L : ℕ) :
    HasLaw (dyadicBins n L) (Measure.pi fun _ : Fin n ↦ uniformFin (2 ^ L))
      ((dyadicTreeMeasure L).prod (uniformFin n.factorial)) := by
  have _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  have _ : NeZero (2 ^ L) := ⟨by positivity⟩
  refine ⟨(measurable_dyadicBins n L).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun g ↦ ?_
  rw [Measure.map_apply (measurable_dyadicBins n L) (measurableSet_singleton g)]
  let c : Fin (2 ^ L) → ℕ :=
    fun k ↦ ((Finset.univ : Finset (Fin n)).filter (fun i ↦ g i = k)).card
  have hc_sum : ∑ k : Fin (2 ^ L), c k = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin (2 ^ L)))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [c] using this.symm
  have hpre : dyadicBins n L ⁻¹' {g} =
      {z | dyadicLeaves n L z = c} ×ˢ
        {p : Fin (n.factorial) | ∀ i : Fin n, sortedBin (2 ^ L) c (permOfFin n p i).val = g i} := by
    ext ⟨z, p⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro hbin
      have hleaves : dyadicLeaves n L z = c := by
        ext k
        have hfib : ((Finset.univ : Finset (Fin n)).filter (fun i ↦ g i = k)).card =
            ((Finset.univ : Finset (Fin n)).filter
              (fun i ↦ sortedBin (2 ^ L) (dyadicLeaves n L z) i.val = k)).card := by
          refine Finset.card_bij (fun i _ ↦ permOfFin n p i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simpa only [← hbin, dyadicBins] using hi
          · intro i₁ _ i₂ _ h; exact (permOfFin n p).injective h
          · intro j hj
            refine ⟨(permOfFin n p).symm j, ?_, (permOfFin n p).apply_symm_apply j⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa only [← hbin, dyadicBins, Equiv.apply_symm_apply] using hj
        rw [card_sortedBin_eq (dyadicTreeCount_sum_leaves n L z) k] at hfib
        exact hfib.symm
      refine ⟨hleaves, fun i ↦ ?_⟩
      simpa only [dyadicBins, hleaves] using congrFun hbin i
    · rintro ⟨hleaves, hperm⟩
      ext i; simp only [dyadicBins, hleaves, hperm i]
  -- Compare via `measureReal` since both sides are finite probability measures
  suffices hreal :
      (((dyadicTreeMeasure L).prod (uniformFin n.factorial)).real (dyadicBins n L ⁻¹' {g})) =
        (Measure.pi fun _ : Fin n ↦ uniformFin (2 ^ L)).real {g} by
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  rw [hpre, prod_measureReal_prod, dyadicTreeMeasure_leaves_eq_multinomial L n c hc_sum]
  have hperm_real :
      (uniformFin n.factorial).real
          {p : Fin (n.factorial) | ∀ i : Fin n, sortedBin (2 ^ L) c (permOfFin n p i).val = g i} =
        (∏ k : Fin (2 ^ L), ((c k).factorial : ℝ)) / (n.factorial : ℝ) := by
    rw [measureReal_def, uniformFin, Measure.uniformOfFinset_apply]
    have hcard_eq :
        ((Finset.univ : Finset (Fin (n.factorial))).filter
            (fun p ↦ ∀ i : Fin n, sortedBin (2 ^ L) c (permOfFin n p i).val = g i)).card =
          ∏ k : Fin (2 ^ L), (c k).factorial := by
      have h1 :
          ((Finset.univ : Finset (Fin (n.factorial))).filter
              (fun p ↦ ∀ i : Fin n, sortedBin (2 ^ L) c (permOfFin n p i).val = g i)).card =
            ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π ↦ ∀ i : Fin n, sortedBin (2 ^ L) c (π i).val = g i)).card := by
        refine Finset.card_bij (fun p _ ↦ permOfFin n p) ?_ ?_ ?_
        · intro p hp; simpa using hp
        · intro p₁ _ p₂ _ h; exact (permOfFin n).injective h
        · intro π hπ
          exact ⟨(permOfFin n).symm π, by simpa using hπ, (permOfFin n).apply_symm_apply π⟩
      rw [h1]
      exact card_perm_comp_eq (fun i : Fin n ↦ sortedBin (2 ^ L) c i.val) g
        (fun k ↦ card_sortedBin_eq hc_sum k)
    rw [Finset.card_univ, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    congr 1
    rw [← Nat.cast_prod]
    congr 1
    convert hcard_eq using 2
    ext x; simp
  rw [hperm_real]
  have hpi_real :
      (Measure.pi fun _ : Fin n ↦ uniformFin (2 ^ L)).real {g} = ((1 / 2 : ℝ) ^ L) ^ n := by
    rw [measureReal_def, show ({g} : Set (Fin n → Fin (2 ^ L))) = Set.univ.pi (fun i ↦ {g i}) by
        ext h; simp [funext_iff],
      Measure.pi_pi, ENNReal.toReal_prod]
    have hsing : ∀ i : Fin n, ((uniformFin (2 ^ L)) {g i}).toReal = (1 / 2 : ℝ) ^ L := fun i ↦ by
      rw [uniformFin, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    simp_rw [hsing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi_real]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc_ne : (∏ k : Fin (2 ^ L), ((c k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn_ne, hc_ne]

/-- Direct MGF tail bound for a single leaf bin count `dyadicTreeCount n z L k`: whenever `n ≤ 2^L`,
`P(dyadicTreeCount n z L k ≥ a) ≤ exp (2 - a)`. -/
theorem dyadicTreeMeasure_leaf_ge_le {n L : ℕ} (hnL : n ≤ 2 ^ L) (k : Fin (2 ^ L)) (a : ℝ) :
    (dyadicTreeMeasure L).real {z | a ≤ (dyadicTreeCount n z L k.val : ℝ)} ≤
      Real.exp (2 - a) := by
  have _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  have _ : NeZero (2 ^ L) := ⟨by positivity⟩
  have hM_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  -- Relate leaf count to bin count of `dyadicBins n L`
  have hcount_eq : ∀ z : DyadicIdx L → ℝ, ∀ p : Fin (n.factorial),
      dyadicTreeCount n z L k.val =
        ((Finset.univ : Finset (Fin n)).filter (fun i ↦ dyadicBins n L (z, p) i = k)).card := by
    intro z p
    have hfib :
        ((Finset.univ : Finset (Fin n)).filter (fun i ↦ dyadicBins n L (z, p) i = k)).card =
          ((Finset.univ : Finset (Fin n)).filter
            (fun i ↦ sortedBin (2 ^ L) (dyadicLeaves n L z) i.val = k)).card := by
      refine Finset.card_bij (fun i _ ↦ permOfFin n p i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact (permOfFin n p).injective h
      · intro j hj
        refine ⟨(permOfFin n p).symm j, ?_, (permOfFin n p).apply_symm_apply j⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [dyadicBins, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2
    rw [hfib, card_sortedBin_eq (dyadicTreeCount_sum_leaves n L z) k]; rfl
  let μ_bins : Measure (Fin n → Fin (2 ^ L)) := Measure.pi fun _ : Fin n ↦ uniformFin (2 ^ L)
  let N_bin : (Fin n → Fin (2 ^ L)) → ℕ :=
    fun g ↦ ((Finset.univ : Finset (Fin n)).filter (fun i ↦ g i = k)).card
  have hlaw_N :
      (dyadicTreeMeasure L).real {z | a ≤ (dyadicTreeCount n z L k.val : ℝ)} =
        μ_bins.real {g | a ≤ (N_bin g : ℝ)} := by
    have hprod :
        (dyadicTreeMeasure L).real {z | a ≤ (dyadicTreeCount n z L k.val : ℝ)} =
          ((dyadicTreeMeasure L).prod (uniformFin n.factorial)).real
            {pair | a ≤ (N_bin (dyadicBins n L pair) : ℝ)} := by
      have hset : {pair : (DyadicIdx L → ℝ) × Fin (n.factorial) |
            a ≤ (N_bin (dyadicBins n L pair) : ℝ)} =
          {z | a ≤ (dyadicTreeCount n z L k.val : ℝ)} ×ˢ Set.univ := by
        ext ⟨z, p⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, N_bin,
          ← hcount_eq z p]
      rw [hset, prod_measureReal_prod, probReal_univ, mul_one]
    rw [hprod, (hasLaw_dyadicBins n L).measureReal_eq (p := fun g ↦ a ≤ (N_bin g : ℝ)) .of_discrete]
  rw [hlaw_N]
  -- Compute exact `∫⁻ g, ofReal (exp (N_bin g)) ∂μ_bins` by induction on `n`
  have hmgf : ∀ m : ℕ,
      ∫⁻ g : Fin m → Fin (2 ^ L),
          ENNReal.ofReal
            (Real.exp (((Finset.univ : Finset (Fin m)).filter (fun i ↦ g i = k)).card : ℝ))
          ∂(Measure.pi fun _ : Fin m ↦ uniformFin (2 ^ L)) =
        ENNReal.ofReal ((1 + (Real.exp 1 - 1) / (2 ^ L : ℝ)) ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin (2 ^ L)) 0
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ uniformFin (2 ^ L)) 0
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hsplit : ∀ pair : Fin (2 ^ L) × (Fin m → Fin (2 ^ L)),
          ENNReal.ofReal
              (Real.exp (((Finset.univ : Finset (Fin (m + 1))).filter
                (fun i ↦ e.symm pair i = k)).card : ℝ)) =
            ENNReal.ofReal (Real.exp (if pair.1 = k then (1 : ℝ) else 0)) *
              ENNReal.ofReal (Real.exp (((Finset.univ : Finset (Fin m)).filter
                (fun i ↦ pair.2 i = k)).card : ℝ)) := by
        rintro ⟨x, g⟩
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        have hcard :
            ((Finset.univ : Finset (Fin (m + 1))).filter (fun i ↦ e.symm (x, g) i = k)).card =
              (if x = k then 1 else 0) +
                ((Finset.univ : Finset (Fin m)).filter (fun i ↦ g i = k)).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          have h0 : e.symm (x, g) 0 = x := by simp [e]
          have hs : ∀ i : Fin m, e.symm (x, g) i.succ = g i := fun i ↦ by simp [e]
          simp only [h0, hs]
        rw [hcard, Nat.cast_add]
        split_ifs <;> simp
      trans ∫⁻ pair : Fin (2 ^ L) × (Fin m → Fin (2 ^ L)),
          ENNReal.ofReal (Real.exp (if pair.1 = k then (1 : ℝ) else 0)) *
            ENNReal.ofReal (Real.exp (((Finset.univ : Finset (Fin m)).filter
              (fun i ↦ pair.2 i = k)).card : ℝ))
          ∂((uniformFin (2 ^ L)).prod (Measure.pi fun _ : Fin m ↦ uniformFin (2 ^ L)))
      · exact lintegral_congr fun pair ↦ hsplit pair
      rw [lintegral_prod_mul
        (f := fun x : Fin (2 ^ L) ↦ ENNReal.ofReal (Real.exp (if x = k then (1 : ℝ) else 0)))
        (g := fun g : Fin m → Fin (2 ^ L) ↦ ENNReal.ofReal
          (Real.exp (((Finset.univ : Finset (Fin m)).filter (fun i ↦ g i = k)).card : ℝ)))
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable, ih]
      have h1d :
          ∫⁻ x : Fin (2 ^ L), ENNReal.ofReal (Real.exp (if x = k then (1 : ℝ) else 0))
              ∂(uniformFin (2 ^ L)) =
            ENNReal.ofReal (1 + (Real.exp 1 - 1) / (2 ^ L : ℝ)) := by
        rw [uniformFin, Measure.uniformOfFinset, lintegral_finsetSum_measure]
        simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, Finset.card_univ,
          Fintype.card_fin]
        rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest :
            ∑ x ∈ (Finset.univ : Finset (Fin (2 ^ L))).erase k,
                ENNReal.ofReal (Real.exp (if x = k then (1 : ℝ) else 0)) =
              ((2 ^ L - 1 : ℕ) : ℝ≥0∞) := by
          have hcongr :
              ∑ x ∈ (Finset.univ : Finset (Fin (2 ^ L))).erase k,
                  ENNReal.ofReal (Real.exp (if x = k then (1 : ℝ) else 0)) =
                ∑ _ ∈ (Finset.univ : Finset (Fin (2 ^ L))).erase k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hne : x ≠ k := (Finset.mem_erase.mp hx).1
              simp [hne]
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp only [↓reduceIte]
        rw [hrest, ← ENNReal.ofReal_natCast (2 ^ L - 1),
          ← ENNReal.ofReal_add (Real.exp_pos _).le (Nat.cast_nonneg _),
          ← ENNReal.ofReal_natCast (2 ^ L),
          ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by positivity : 0 < 2 ^ L)),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsub : ((2 ^ L - 1 : ℕ) : ℝ) = (2 ^ L : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
        rw [hsub]; push_cast; field_simp [hM_pos.ne']; ring
      rw [h1d, ← ENNReal.ofReal_mul (by
          have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          positivity), pow_succ']
  have hexp_le : (1 + (Real.exp 1 - 1) / (2 ^ L : ℝ)) ^ n ≤ Real.exp 2 := by
    have h1 := pow_le_pow_left₀ (by
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        positivity)
      (Real.add_one_le_exp ((Real.exp 1 - 1) / (2 ^ L : ℝ))) n
    rw [add_comm, ← Real.exp_natCast_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hdiv : (n : ℝ) / (2 ^ L : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hnL)
    have hmul : (n : ℝ) * ((Real.exp 1 - 1) / (2 ^ L : ℝ)) =
        ((n : ℝ) / (2 ^ L : ℝ)) * (Real.exp 1 - 1) := by ring
    rw [hmul]
    nlinarith [Real.one_le_exp zero_le_one]
  -- Markov inequality
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ_bins)
    (f := fun g : Fin n → Fin (2 ^ L) ↦ ENNReal.ofReal (Real.exp (N_bin g : ℝ)))
    (measurable_of_countable _).aemeasurable (ENNReal.ofReal (Real.exp a))
  have hset_sub : {g : Fin n → Fin (2 ^ L) | a ≤ (N_bin g : ℝ)} ⊆
      {g | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (N_bin g : ℝ))} :=
    fun g hg ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hg)
  have hmul_le : ENNReal.ofReal (Real.exp a) * μ_bins {g | a ≤ (N_bin g : ℝ)} ≤
      ENNReal.ofReal (Real.exp 2) :=
    (mul_le_mul' le_rfl (measure_mono hset_sub)).trans
      (hmarkov.trans ((hmgf n).le.trans (ENNReal.ofReal_le_ofReal hexp_le)))
  have hreal_mul : Real.exp a * μ_bins.real {g | a ≤ (N_bin g : ℝ)} ≤ Real.exp 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos a).le,
      ENNReal.toReal_ofReal (Real.exp_pos 2).le, ← measureReal_def] at this
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos a)).mpr (by linarith)

/-- Combine a discrete bin index `k : Fin M` and an independent `[0, 1]` jitter `v` into
`(k + v) / M`. -/
noncomputable def combineBin (M : ℕ) (p : Fin M × ℝ) : ℝ :=
  ((p.1.val : ℝ) + p.2) / (M : ℝ)

lemma measurable_combineBin (M : ℕ) : Measurable (combineBin M) :=
  (((measurable_of_countable (fun k : Fin M ↦ (k.val : ℝ))).comp measurable_fst).add
    measurable_snd).div_const (M : ℝ)

/-- **1D bin + uniform jitter law**: under `(uniformFin M).prod (volume.restrict (Icc 0 1))`,
`combineBin M` has exact law `volume.restrict (Icc 0 1)`. -/
theorem hasLaw_combineBin (M : ℕ) [NeZero M] :
    HasLaw (combineBin M) (volume.restrict (Icc (0 : ℝ) 1))
      ((uniformFin M).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have _ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine ⟨(measurable_combineBin M).aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_combineBin M) hs,
    Measure.prod_apply ((measurable_combineBin M) hs)]
  rw [uniformFin, Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ k : Fin M,
      ((M : ℝ≥0∞)⁻¹ *
          (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk k ⁻¹' (combineBin M ⁻¹' s))) =
        volume (s ∩ Ioc ((k.val : ℝ) / (M : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (M : ℝ))) := fun k ↦ by
    have hpre_meas : MeasurableSet (Prod.mk k ⁻¹' (combineBin M ⁻¹' s)) :=
      ((measurable_combineBin M).comp (measurable_const.prodMk measurable_id)) hs
    rw [Measure.restrict_apply hpre_meas]
    have hIcc_Ioc : volume ((Prod.mk k ⁻¹' (combineBin M ⁻¹' s)) ∩ Icc (0 : ℝ) 1) =
        volume ((Prod.mk k ⁻¹' (combineBin M ⁻¹' s)) ∩ Ioc (0 : ℝ) 1) := by
      refine measure_congr ?_
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      have hx0 : x ≠ 0 := hx
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, lt_of_le_of_ne h2 hx0.symm, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.le, h3⟩
    rw [hIcc_Ioc]
    have haff : (Prod.mk k ⁻¹' (combineBin M ⁻¹' s)) ∩ Ioc (0 : ℝ) 1 =
        (fun v : ℝ ↦ ((M : ℝ)⁻¹) * ((k.val : ℝ) + v)) ⁻¹'
          (s ∩ Ioc ((k.val : ℝ) / (M : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (M : ℝ))) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, combineBin, Set.mem_Ioc, div_eq_inv_mul]
      constructor
      · rintro ⟨h1, hv0, hv1⟩
        refine ⟨h1, ?_, ?_⟩
        · exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hM_rpos)
        · exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (inv_pos.mpr hM_rpos).le
      · rintro ⟨h1, hv0, hv1⟩
        refine ⟨h1, ?_, ?_⟩
        · have := lt_of_mul_lt_mul_left hv0 (inv_pos.mpr hM_rpos).le; linarith
        · have := le_of_mul_le_mul_left hv1 (inv_pos.mpr hM_rpos); push_cast at this; linarith
    have hadd_meas : MeasurableSet
        ((fun x : ℝ ↦ (M : ℝ)⁻¹ * x) ⁻¹'
          (s ∩ Ioc ((k.val : ℝ) / (M : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)))) :=
      (measurable_const_mul _) (hs.inter measurableSet_Ioc)
    rw [haff, show (fun v : ℝ ↦ (M : ℝ)⁻¹ * ((k.val : ℝ) + v)) =
        (fun x : ℝ ↦ (M : ℝ)⁻¹ * x) ∘ (fun v : ℝ ↦ (k.val : ℝ) + v) from rfl,
      Set.preimage_comp,
      (measurePreserving_add_left volume (k.val : ℝ)).measure_preimage hadd_meas.nullMeasurableSet,
      Real.volume_preimage_mul_left (inv_ne_zero hM_rpos.ne'), inv_inv,
      abs_of_pos hM_rpos, ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM_pos.ne') (ENNReal.natCast_ne_top M), one_mul]
  simp_rw [hterm]
  have hdisj : Pairwise fun k₁ k₂ : Fin M ↦
      Disjoint (s ∩ Ioc ((k₁.val : ℝ) / (M : ℝ)) (((k₁.val + 1 : ℕ) : ℝ) / (M : ℝ)))
        (s ∩ Ioc ((k₂.val : ℝ) / (M : ℝ)) (((k₂.val + 1 : ℕ) : ℝ) / (M : ℝ))) := by
    intro k₁ k₂ hne
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have hle : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_le.mpr (by omega)
        have hdiv : ((k₁.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (k₂.val : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hle hM_rpos.le
        linarith [hx1.2, hx2.1]
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have hle : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_le.mpr (by omega)
        have hdiv : ((k₂.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (k₁.val : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hle hM_rpos.le
        linarith [hx2.2, hx1.1]
  rw [← measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj hne)
      (fun k _ ↦ hs.inter measurableSet_Ioc)]
  have hunion :
      (⋃ k ∈ (Finset.univ : Finset (Fin M)),
          s ∩ Ioc ((k.val : ℝ) / (M : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (M : ℝ))) =
        s ∩ Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨k, hx, h1, h2⟩
      refine ⟨hx, lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
      exact (div_le_one hM_rpos).mpr (Nat.cast_le.mpr (by omega))
    · rintro ⟨hx, hx0, hx1⟩
      let j := ⌈x * (M : ℝ)⌉₊ - 1
      have hxm_pos : 0 < x * (M : ℝ) := mul_pos hx0 hM_rpos
      have hceil_pos : 1 ≤ ⌈x * (M : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr hxm_pos).ne'
      have hceil_le : ⌈x * (M : ℝ)⌉₊ ≤ M := Nat.ceil_le.mpr (by nlinarith)
      refine ⟨⟨j, by omega⟩, hx, ?_, ?_⟩
      · rw [div_lt_iff₀ hM_rpos]
        have hlt : (j : ℝ) < x * (M : ℝ) := by
          have := Nat.lt_ceil.mp (show j < ⌈x * (M : ℝ)⌉₊ by omega)
          exact this
        exact hlt
      · rw [le_div_iff₀ hM_rpos]
        dsimp only [Fin.val_mk]
        rw [show j + 1 = ⌈x * (M : ℝ)⌉₊ by omega]
        exact Nat.le_ceil _
  rw [hunion, Measure.restrict_apply hs]
  refine measure_congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
  have hx0 : x ≠ 0 := hx
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.le, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, lt_of_le_of_ne h2 hx0.symm, h3⟩

/-- Coupled i.i.d. uniform `[0, 1]` sample of size `n` constructed from the depth-`L` Gaussian tree,
a random permutation `p : Fin (n!)`, and independent uniform `[0, 1]` jitters `v : Fin n → ℝ`. -/
noncomputable def dyadicUniforms (n L : ℕ)
    (q : ((DyadicIdx L → ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ combineBin (2 ^ L) (dyadicBins n L q.1 i, q.2 i)

lemma measurable_dyadicUniforms (n L : ℕ) : Measurable (dyadicUniforms n L) :=
  Measurable.of_eval fun i ↦
    (measurable_combineBin (2 ^ L)).comp
      (((measurable_pi_apply i).comp ((measurable_dyadicBins n L).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

/-- **Exact i.i.d. `Uniform([0, 1])^n` law** of `dyadicUniforms n L`. -/
theorem hasLaw_dyadicUniforms (n L : ℕ) :
    HasLaw (dyadicUniforms n L) (Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1))
      (((dyadicTreeMeasure L).prod (uniformFin n.factorial)).prod
        (Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1))) := by
  have _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  have _ : NeZero (2 ^ L) := ⟨by positivity⟩
  have _ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ_bins : Measure (Fin n → Fin (2 ^ L)) := Measure.pi fun _ : Fin n ↦ uniformFin (2 ^ L)
  let μ_pair : Measure ((DyadicIdx L → ℝ) × Fin (n.factorial)) :=
    (dyadicTreeMeasure L).prod (uniformFin n.factorial)
  let f₁ : ((DyadicIdx L → ℝ) × Fin (n.factorial)) × (Fin n → ℝ) →
      (Fin n → Fin (2 ^ L)) × (Fin n → ℝ) := Prod.map (dyadicBins n L) id
  let e := (MeasurableEquiv.arrowProdEquivProdArrow (Fin (2 ^ L)) ℝ (Fin n)).symm
  let f₃ : (Fin n → Fin (2 ^ L) × ℝ) → (Fin n → ℝ) := fun h i ↦ combineBin (2 ^ L) (h i)
  have hf₁ : Measurable f₁ := (measurable_dyadicBins n L).prodMap measurable_id
  have hf₃ : Measurable f₃ :=
    Measurable.of_eval fun i ↦ (measurable_combineBin (2 ^ L)).comp (measurable_pi_apply i)
  have hcomp : dyadicUniforms n L = f₃ ∘ e ∘ f₁ := rfl
  refine ⟨(measurable_dyadicUniforms n L).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map hf₃ (e.measurable.comp hf₁), ← Measure.map_map e.measurable hf₁]
  have hmap₁ : (μ_pair.prod (Measure.pi fun _ : Fin n ↦ ν)).map f₁ =
      μ_bins.prod (Measure.pi fun _ : Fin n ↦ ν) := by
    dsimp only [f₁, μ_pair, μ_bins]
    rw [← Measure.map_prod_map _ _ (measurable_dyadicBins n L) measurable_id,
      (hasLaw_dyadicBins n L).map_eq, Measure.map_id]
  rw [hmap₁]
  have hmap₂ : (μ_bins.prod (Measure.pi fun _ : Fin n ↦ ν)).map e =
      Measure.pi fun _ : Fin n ↦ (uniformFin (2 ^ L)).prod ν :=
    (measurePreserving_arrowProdEquivProdArrow (Fin (2 ^ L)) ℝ (Fin n)
      (fun _ ↦ uniformFin (2 ^ L)) (fun _ ↦ ν)).symm.map_eq
  rw [hmap₂]
  have hmap₃ : (Measure.pi fun _ : Fin n ↦ (uniformFin (2 ^ L)).prod ν).map f₃ =
      Measure.pi fun _ : Fin n ↦ ν := by
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_combineBin (2 ^ L)).aemeasurable)]
    congr 1; funext _; exact (hasLaw_combineBin (2 ^ L)).map_eq
  exact hmap₃

/-- Pointwise empirical count identity at every dyadic grid point `m / 2^L` (`m ≤ 2^L`) whenever
all jitters `v i` lie in `(0, 1)`. -/
lemma dyadicUniforms_empirical_count (n L : ℕ)
    (z : DyadicIdx L → ℝ) (p : Fin (n.factorial)) {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i ∈ Ioo (0 : ℝ) 1) {m : ℕ} (hm : m ≤ 2 ^ L) :
    ∑ i : Fin n,
        (Iic ((m : ℝ) / (2 ^ L : ℝ))).indicator (fun _ ↦ (1 : ℝ))
          (dyadicUniforms n L ((z, p), v) i) =
      ∑ r ∈ Finset.range m, (dyadicTreeCount n z L r : ℝ) := by
  have hM_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hiff : ∀ i : Fin n,
      dyadicUniforms n L ((z, p), v) i ≤ (m : ℝ) / (2 ^ L : ℝ) ↔
        (dyadicBins n L (z, p) i).val < m := fun i ↦ by
    simp only [dyadicUniforms, combineBin, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_le_div_iff_of_pos_right hM_pos]
    obtain ⟨hv0, hv1⟩ := hv i
    constructor
    · intro hle
      have hlt : ((dyadicBins n L (z, p) i).val : ℝ) < (m : ℝ) := by linarith
      exact Nat.cast_lt.mp hlt
    · intro hlt
      have hle_nat : (dyadicBins n L (z, p) i).val + 1 ≤ m := hlt
      have hle_r : ((dyadicBins n L (z, p) i).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle_nat
      linarith
  have hsum_ind :
      ∑ i : Fin n,
          (Iic ((m : ℝ) / (2 ^ L : ℝ))).indicator (fun _ ↦ (1 : ℝ))
            (dyadicUniforms n L ((z, p), v) i) =
        (((Finset.univ : Finset (Fin n)).filter
          (fun i ↦ (dyadicBins n L (z, p) i).val < m)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Set.indicator, Set.mem_Iic, hiff i]
    split_ifs <;> simp
  rw [hsum_ind]
  have hcard :
      ((Finset.univ : Finset (Fin n)).filter (fun i ↦ (dyadicBins n L (z, p) i).val < m)).card =
        ∑ r ∈ Finset.range m, dyadicTreeCount n z L r := by
    have hperm :
        ((Finset.univ : Finset (Fin n)).filter (fun i ↦ (dyadicBins n L (z, p) i).val < m)).card =
          ((Finset.univ : Finset (Fin n)).filter
            (fun i ↦ (sortedBin (2 ^ L) (dyadicLeaves n L z) i.val).val < m)).card := by
      refine Finset.card_bij (fun i _ ↦ permOfFin n p i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact (permOfFin n p).injective h
      · intro j hj
        refine ⟨(permOfFin n p).symm j, ?_, (permOfFin n p).apply_symm_apply j⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [dyadicBins, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2
    rw [hperm]
    let f : Fin n → Fin (2 ^ L) := fun i ↦ sortedBin (2 ^ L) (dyadicLeaves n L z) i.val
    let T : Finset (Fin (2 ^ L)) := Finset.univ.filter (fun r : Fin (2 ^ L) ↦ r.val < m)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := (Finset.univ : Finset (Fin n)).filter (fun i ↦ (f i).val < m)) (t := T)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    rw [hfib]
    have hcongr :
        ∑ r ∈ T, ((Finset.univ.filter (fun i : Fin n ↦ (f i).val < m)).filter
            (fun i ↦ f i = r)).card =
          ∑ r ∈ T, dyadicTreeCount n z L r.val := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r.val < m := (Finset.mem_filter.mp hr).2
      have hfilt : (Finset.univ.filter (fun i : Fin n ↦ (f i).val < m)).filter (fun i ↦ f i = r) =
          Finset.univ.filter (fun i : Fin n ↦ f i = r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hrm, h⟩⟩
      rw [hfilt]
      exact card_sortedBin_eq (dyadicTreeCount_sum_leaves n L z) r
    rw [hcongr]
    refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro r hr
      have hrm := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
    · intro _ _; rfl
  rw [hcard, Nat.cast_sum]

end DyadicTreeLaw

end ProbabilityTheory
