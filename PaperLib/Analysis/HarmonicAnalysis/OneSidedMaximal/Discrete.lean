module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Discrete Lattice One-Sided Maximal Operators and Weighted Counting Norms

Foundational theory for the discrete forward one-sided Hardy–Littlewood maximal operator
`MeasureTheory.discreteOneSidedMaximal` on the integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`),
the discrete two-weight one-sided Muckenhoupt characteristic
`MeasureTheory.discreteOneSidedMuckenhouptConst` ($[w, v]_{A_{p,\mathbb{Z}^d}^+}$), the weak
operator norm `MeasureTheory.discreteOneSidedMaximalWeakOpNorm`, and weighted counting-measure
$L^p$ and weak-$L^p$ evaluation identities.

## Main declarations

* **Lattice cubes and forward boxes**: `MeasureTheory.latticeCubeNeg`,
  `MeasureTheory.latticeCubePos`, `MeasureTheory.latticeForwardBox`,
  `MeasureTheory.mem_latticeCubeNeg`, `MeasureTheory.mem_latticeCubePos`,
  `MeasureTheory.mem_latticeForwardBox`, `MeasureTheory.latticeForwardBox_eq_latticeCubePos`,
  `MeasureTheory.card_latticeCubeNeg`, `MeasureTheory.card_latticeCubePos`,
  `MeasureTheory.card_latticeForwardBox`, `MeasureTheory.latticeCubePos_subset_latticeForwardBox`.
* **Discrete one-sided maximal operator and weights**: `MeasureTheory.discreteOneSidedMaximal`,
  `MeasureTheory.finsetAverage_le_discreteOneSidedMaximal`,
  `MeasureTheory.discreteOneSidedMaximal_const`, `MeasureTheory.discreteOneSidedMaximal_zero`,
  `MeasureTheory.discreteOneSidedMuckenhouptConst`,
  `MeasureTheory.discreteOneSidedMuckenhouptConst_le_iff`,
  `MeasureTheory.discreteOneSidedMuckenhouptConst_const_one`,
  `MeasureTheory.discreteOneSidedMaximalWeakOpNorm`,
  `MeasureTheory.discreteOneSidedMaximalWeakOpNorm_le_iff`,
  `MeasureTheory.discreteOneSidedMaximalWeakOpNorm_eq_top_iff`.
* **Weighted counting-measure norms**: `MeasureTheory.count_withDensity_apply`,
  `MeasureTheory.count_withDensity_finset`, `MeasureTheory.eLpNorm_count_withDensity_eq`,
  `MeasureTheory.eLpNorm_count_withDensity_finset`,
  `MeasureTheory.eLorentzNorm_count_withDensity_eq`,
  `MeasureTheory.eLorentzNorm_count_withDensity_finset`.

## References

* Dinghuai Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher
  Dimensions*, arXiv:2609.08975 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

section LatticeCubes

/-- The backward lattice cube `∏ j, [a j - r + 1, a j] ∩ ℤ^d` anchored at upper-right corner
`a : Fin d → ℤ` with side length `r : ℕ`. -/
def latticeCubeNeg {d : ℕ} (a : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (a j - (r : ℤ) + 1) (a j)

/-- The forward lattice cube `∏ j, [a j, a j + r - 1] ∩ ℤ^d` anchored at lower-left corner
`a : Fin d → ℤ` with side length `r : ℕ`. -/
def latticeCubePos {d : ℕ} (a : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (a j) (a j + (r : ℤ) - 1)

/-- The forward lattice box `∏ j, [n j, n j + r - 1] ∩ ℤ^d` based at `n : Fin d → ℤ` with side
length `r : ℕ` (alias for `MeasureTheory.latticeCubePos`). -/
def latticeForwardBox {d : ℕ} (n : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  latticeCubePos n r

/-- Definitional unfolding of `MeasureTheory.latticeCubeNeg`. -/
theorem latticeCubeNeg_def {d : ℕ} (a : Fin d → ℤ) (r : ℕ) :
    latticeCubeNeg a r = Fintype.piFinset fun j ↦ Finset.Icc (a j - (r : ℤ) + 1) (a j) :=
  by rfl

/-- Definitional unfolding of `MeasureTheory.latticeCubePos`. -/
theorem latticeCubePos_def {d : ℕ} (a : Fin d → ℤ) (r : ℕ) :
    latticeCubePos a r = Fintype.piFinset fun j ↦ Finset.Icc (a j) (a j + (r : ℤ) - 1) :=
  by rfl

/-- Definitional unfolding of `MeasureTheory.latticeForwardBox`. -/
theorem latticeForwardBox_def {d : ℕ} (n : Fin d → ℤ) (r : ℕ) :
    latticeForwardBox n r = Fintype.piFinset fun j ↦ Finset.Icc (n j) (n j + (r : ℤ) - 1) :=
  by rfl

@[simp, grind =]
theorem mem_latticeCubeNeg {d : ℕ} {a x : Fin d → ℤ} {r : ℕ} :
    x ∈ latticeCubeNeg a r ↔ ∀ j, a j - (r : ℤ) + 1 ≤ x j ∧ x j ≤ a j := by
  simp [latticeCubeNeg]

@[simp, grind =]
theorem mem_latticeCubePos {d : ℕ} {a x : Fin d → ℤ} {r : ℕ} :
    x ∈ latticeCubePos a r ↔ ∀ j, a j ≤ x j ∧ x j ≤ a j + (r : ℤ) - 1 := by
  simp [latticeCubePos]

@[simp, grind =]
theorem mem_latticeForwardBox {d : ℕ} {n x : Fin d → ℤ} {r : ℕ} :
    x ∈ latticeForwardBox n r ↔ ∀ j, n j ≤ x j ∧ x j ≤ n j + (r : ℤ) - 1 := by
  simp [latticeForwardBox]

/-- `latticeForwardBox n r` coincides definitionally with `latticeCubePos n r`. -/
theorem latticeForwardBox_eq_latticeCubePos {d : ℕ} (n : Fin d → ℤ) (r : ℕ) :
    latticeForwardBox n r = latticeCubePos n r :=
  by rfl

/-- Cardinality of the backward lattice cube `latticeCubeNeg a r` for `1 ≤ r`. -/
theorem card_latticeCubeNeg {d : ℕ} (a : Fin d → ℤ) {r : ℕ} (_hr : 1 ≤ r) :
    (latticeCubeNeg a r).card = r ^ d := by
  rw [latticeCubeNeg, Fintype.card_piFinset]
  simp [Int.card_Icc]

/-- Cardinality of the forward lattice cube `latticeCubePos a r` for `1 ≤ r`. -/
theorem card_latticeCubePos {d : ℕ} (a : Fin d → ℤ) {r : ℕ} (_hr : 1 ≤ r) :
    (latticeCubePos a r).card = r ^ d := by
  rw [latticeCubePos, Fintype.card_piFinset]
  simp [Int.card_Icc]

/-- Cardinality of the forward lattice box `latticeForwardBox n r` for `1 ≤ r`. -/
theorem card_latticeForwardBox {d : ℕ} (n : Fin d → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (latticeForwardBox n r).card = r ^ d :=
  card_latticeCubePos n hr

/-- For every `n ∈ latticeCubeNeg a r` with `1 ≤ r`, the forward cube `latticeCubePos a r` is
contained in the forward box `latticeForwardBox n (2 * r - 1)`. -/
theorem latticeCubePos_subset_latticeForwardBox {d : ℕ} {a n : Fin d → ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hn : n ∈ latticeCubeNeg a r) :
    latticeCubePos a r ⊆ latticeForwardBox n (2 * r - 1) := by
  intro m hm
  rw [mem_latticeCubeNeg] at hn
  rw [mem_latticeCubePos] at hm
  rw [mem_latticeForwardBox]
  intro j
  have hnj := hn j
  have hmj := hm j
  have hr2 : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by omega
  omega

end LatticeCubes

section MaximalAndWeights

/-- The discrete forward one-sided Hardy–Littlewood maximal operator on `Fin d → ℤ` acting on
functions into an extended-normed type `F`. -/
noncomputable def discreteOneSidedMaximal (d : ℕ) {F : Type*} [ENorm F]
    (f : (Fin d → ℤ) → F) (n : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (_ : 1 ≤ r), ((r : ℝ≥0∞) ^ d)⁻¹ * ∑ m ∈ latticeForwardBox n r, ‖f m‖ₑ

/-- Definitional unfolding of `MeasureTheory.discreteOneSidedMaximal`. -/
theorem discreteOneSidedMaximal_def (d : ℕ) {F : Type*} [ENorm F]
    (f : (Fin d → ℤ) → F) (n : Fin d → ℤ) :
    discreteOneSidedMaximal d f n =
      ⨆ (r : ℕ) (_ : 1 ≤ r), ((r : ℝ≥0∞) ^ d)⁻¹ * ∑ m ∈ latticeForwardBox n r, ‖f m‖ₑ :=
  by rfl

/-- Every forward box average of scale `r ≥ 1` is bounded above by `discreteOneSidedMaximal`. -/
theorem finsetAverage_le_discreteOneSidedMaximal {d : ℕ} {F : Type*} [ENorm F]
    (f : (Fin d → ℤ) → F) (n : Fin d → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℝ≥0∞) ^ d)⁻¹ * ∑ m ∈ latticeForwardBox n r, ‖f m‖ₑ ≤
      discreteOneSidedMaximal d f n :=
  le_iSup₂_of_le r hr le_rfl

/-- On any constant function `fun _ ↦ c` in dimension `d ≥ 1`, `discreteOneSidedMaximal` evaluates
identically to `‖c‖ₑ`. -/
theorem discreteOneSidedMaximal_const {d : ℕ} (_hd : 1 ≤ d) {F : Type*} [ENorm F]
    (c : F) (n : Fin d → ℤ) :
    discreteOneSidedMaximal d (fun _ ↦ c) n = ‖c‖ₑ := by
  have hterm : ∀ r : ℕ, 1 ≤ r →
      ((r : ℝ≥0∞) ^ d)⁻¹ * ∑ _m ∈ latticeForwardBox n r, ‖c‖ₑ = ‖c‖ₑ := by
    intro r hr
    rw [Finset.sum_const, card_latticeForwardBox n hr, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
      ENNReal.inv_mul_cancel, one_mul]
    · exact pow_ne_zero d (Nat.cast_ne_zero.2 (by omega))
    · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top r)
  rw [discreteOneSidedMaximal_def]
  exact le_antisymm (iSup₂_le fun r hr ↦ (hterm r hr).le)
    (le_iSup₂_of_le 1 le_rfl (hterm 1 le_rfl).ge)

@[simp]
theorem discreteOneSidedMaximal_zero (d : ℕ) {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] :
    discreteOneSidedMaximal d (0 : (Fin d → ℤ) → F) = 0 := by
  ext n
  simp [discreteOneSidedMaximal_def]

/-- The discrete two-weight one-sided Muckenhoupt characteristic
`[w, v]_{A_{p,ℤ^d}^+} : ℝ≥0∞` for weights `w, v : (Fin d → ℤ) → ℝ≥0∞` and exponent `p : ℝ`. -/
noncomputable def discreteOneSidedMuckenhouptConst (d : ℕ) (p : ℝ)
    (w v : (Fin d → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℤ) (r : ℕ) (_ : 1 ≤ r),
    ((∑ n ∈ latticeCubeNeg a r, w n) *
      (∑ n ∈ latticeCubePos a r, (v n) ^ (-(1 / (p - 1)))) ^ (p - 1)) /
        ((r : ℝ≥0∞) ^ (d * p : ℝ))

/-- Definitional unfolding of `MeasureTheory.discreteOneSidedMuckenhouptConst`. -/
theorem discreteOneSidedMuckenhouptConst_def (d : ℕ) (p : ℝ)
    (w v : (Fin d → ℤ) → ℝ≥0∞) :
    discreteOneSidedMuckenhouptConst d p w v =
      ⨆ (a : Fin d → ℤ) (r : ℕ) (_ : 1 ≤ r),
        ((∑ n ∈ latticeCubeNeg a r, w n) *
          (∑ n ∈ latticeCubePos a r, (v n) ^ (-(1 / (p - 1)))) ^ (p - 1)) /
            ((r : ℝ≥0∞) ^ (d * p : ℝ)) :=
  by rfl

/-- Characterization of `discreteOneSidedMuckenhouptConst d p w v ≤ K` as a uniform bound over all
lattice anchor points `a : Fin d → ℤ` and scales `r ≥ 1`. -/
theorem discreteOneSidedMuckenhouptConst_le_iff (d : ℕ) (p : ℝ)
    (w v : (Fin d → ℤ) → ℝ≥0∞) (K : ℝ≥0∞) :
    discreteOneSidedMuckenhouptConst d p w v ≤ K ↔
      ∀ (a : Fin d → ℤ) (r : ℕ), 1 ≤ r →
        ((∑ n ∈ latticeCubeNeg a r, w n) *
          (∑ n ∈ latticeCubePos a r, (v n) ^ (-(1 / (p - 1)))) ^ (p - 1)) /
            ((r : ℝ≥0∞) ^ (d * p : ℝ)) ≤ K := by
  simp only [discreteOneSidedMuckenhouptConst_def, iSup_le_iff]

/-- For `1 ≤ d` and `1 < p`, the unweighted pair `(1, 1)` has discrete one-sided Muckenhoupt
characteristic equal to `1`. -/
theorem discreteOneSidedMuckenhouptConst_const_one {d : ℕ} (_hd : 1 ≤ d) {p : ℝ} (hp : 1 < p) :
    discreteOneSidedMuckenhouptConst d p (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hterm : ∀ (a : Fin d → ℤ) (r : ℕ), 1 ≤ r →
      ((∑ _n ∈ latticeCubeNeg a r, (1 : ℝ≥0∞)) *
        (∑ _n ∈ latticeCubePos a r, (1 : ℝ≥0∞) ^ (-(1 / (p - 1)))) ^ (p - 1)) /
          ((r : ℝ≥0∞) ^ (d * p : ℝ)) = 1 := by
    intro a r hr
    have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hrtop : (r : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top r
    simp only [ENNReal.one_rpow, Finset.sum_const, card_latticeCubeNeg a hr,
      card_latticeCubePos a hr, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [← ENNReal.rpow_natCast (r : ℝ≥0∞) d, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hr0 hrtop]
    have hexp : (d : ℝ) + (d : ℝ) * (p - 1) = (d : ℝ) * p := by ring
    rw [hexp]
    exact ENNReal.div_self (ENNReal.rpow_pos (Nat.cast_pos.2 hr) hrtop).ne'
      (ENNReal.rpow_ne_top_of_nonneg (y := (d : ℝ) * p) (by positivity) hrtop)
  refine le_antisymm ((discreteOneSidedMuckenhouptConst_le_iff d p _ _ 1).2 fun a r hr ↦
    (hterm a r hr).le) ?_
  rw [discreteOneSidedMuckenhouptConst_def]
  exact le_iSup₂_of_le (0 : Fin d → ℤ) 1 (le_iSup_of_le le_rfl (hterm 0 1 le_rfl).ge)

/-- The weak-type `(p, p)` operator norm of `discreteOneSidedMaximal d` from weighted `L^p(v)` to
weighted `L^{p,∞}(w)` on `Fin d → ℤ`. -/
noncomputable def discreteOneSidedMaximalWeakOpNorm (d : ℕ) (p : ℝ)
    (w v : (Fin d → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : (Fin d → ℤ) → ℝ) (_ : MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v))
    (_ : eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) ≠ 0),
    eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
      (Measure.count.withDensity w) /
      eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v)

/-- Definitional unfolding of `MeasureTheory.discreteOneSidedMaximalWeakOpNorm`. -/
theorem discreteOneSidedMaximalWeakOpNorm_def (d : ℕ) (p : ℝ) (w v : (Fin d → ℤ) → ℝ≥0∞) :
    discreteOneSidedMaximalWeakOpNorm d p w v =
      ⨆ (f : (Fin d → ℤ) → ℝ) (_ : MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v))
        (_ : eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) ≠ 0),
        eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
          (Measure.count.withDensity w) /
          eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) :=
  by rfl

/-- Characterization of `discreteOneSidedMaximalWeakOpNorm d p w v ≤ K` in terms of weak-`L^p(w)`
to `L^p(v)` inequalities for non-null `MemLp` functions. -/
theorem discreteOneSidedMaximalWeakOpNorm_le_iff (d : ℕ) (p : ℝ)
    (w v : (Fin d → ℤ) → ℝ≥0∞) (K : ℝ≥0∞) :
    discreteOneSidedMaximalWeakOpNorm d p w v ≤ K ↔
      ∀ (f : (Fin d → ℤ) → ℝ),
        MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v) →
        eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) ≠ 0 →
        eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
          (Measure.count.withDensity w) ≤
          K * eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) := by
  simp only [discreteOneSidedMaximalWeakOpNorm_def, iSup_le_iff]
  refine forall_congr' fun f ↦ forall_congr' fun hf ↦ forall_congr' fun hb0 ↦ ?_
  exact ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hf.eLpNorm_lt_top.ne)

/-- Characterization of `discreteOneSidedMaximalWeakOpNorm d p w v = ∞` as unboundedness of the
weak-type `(p, p)` ratio over non-null `MemLp` functions. -/
theorem discreteOneSidedMaximalWeakOpNorm_eq_top_iff (d : ℕ) (p : ℝ)
    (w v : (Fin d → ℤ) → ℝ≥0∞) :
    discreteOneSidedMaximalWeakOpNorm d p w v = ∞ ↔
      ∀ C : ℝ≥0, ∃ f : (Fin d → ℤ) → ℝ,
        MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v) ∧
        eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) ≠ 0 ∧
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) <
          eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
            (Measure.count.withDensity w) := by
  have htop : discreteOneSidedMaximalWeakOpNorm d p w v = ∞ ↔
      ¬ ∃ C : ℝ≥0, discreteOneSidedMaximalWeakOpNorm d p w v ≤ C := by
    constructor
    · rintro h ⟨C, hC⟩
      exact absurd (h ▸ hC) ENNReal.coe_lt_top.not_ge
    · intro h
      by_contra hne
      exact h ⟨_, (ENNReal.coe_toNNReal hne).ge⟩
  rw [htop]
  simp only [discreteOneSidedMaximalWeakOpNorm_le_iff]
  push Not
  rfl

end MaximalAndWeights

section CountWithDensityNorms

/-- Measure of a set `S` under weighted counting measure `Measure.count.withDensity v` on a
countable discrete measurable space `α`. -/
theorem count_withDensity_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (v : α → ℝ≥0∞) (S : Set α) :
    (Measure.count.withDensity v) S = ∑' x, S.indicator v x := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  rw [count_withDensity v, Measure.sum_apply _ hS]
  refine tsum_congr fun x ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Measure of a `Finset u` under weighted counting measure `Measure.count.withDensity v` on a
countable discrete measurable space `α`. -/
theorem count_withDensity_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (v : α → ℝ≥0∞) (u : Finset α) :
    (Measure.count.withDensity v) (u : Set α) = ∑ x ∈ u, v x := by
  rw [count_withDensity_apply, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [hx]
  · intro x hx
    simp [hx]

/-- Series representation of `eLpNorm f p (Measure.count.withDensity v)` for a countable
measurable space `α` and `0 < p < ∞`. -/
theorem eLpNorm_count_withDensity_eq {α F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [TopologicalSpace F] [ContinuousENorm F]
    (v : α → ℝ≥0∞) (f : α → F) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm f p (Measure.count.withDensity v) =
      (∑' x, v x * ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop .of_discrete]
  congr 1
  rw [count_withDensity v, lintegral_sum_measure]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Finite-sum representation of `eLpNorm f p (Measure.count.withDensity v)` when `f` vanishes
outside a finite set `s : Finset α`. -/
theorem eLpNorm_count_withDensity_finset {α F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [TopologicalSpace F] [ESeminormedAddMonoid F]
    (v : α → ℝ≥0∞) (f : α → F) (s : Finset α) (hs : ∀ x ∉ s, f x = 0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm f p (Measure.count.withDensity v) =
      (∑ x ∈ s, v x * ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_count_withDensity_eq v f hp0 hptop]
  congr 1
  refine tsum_eq_sum fun x hx ↦ ?_
  rw [hs x hx, eNorm_zero, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hptop), mul_zero]

/-- Distribution-series formula for `eLorentzNorm f p ∞ (Measure.count.withDensity v)` on a
countable measurable space `α` for `0 < p < ∞`. -/
theorem eLorentzNorm_count_withDensity_eq {α F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [ENorm F]
    (v : α → ℝ≥0∞) (f : α → F) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm f p ∞ (Measure.count.withDensity v) =
      ⨆ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal t *
          (∑' x, {x | ENNReal.ofReal t < ‖f x‖ₑ}.indicator v x) ^ (p⁻¹).toReal := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop]
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  rw [count_withDensity_apply]

/-- Finite-sum distribution formula for `eLorentzNorm f p ∞ (Measure.count.withDensity v)` when `f`
vanishes outside a finite set `s : Finset α`. -/
theorem eLorentzNorm_count_withDensity_finset {α F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [TopologicalSpace F] [ESeminormedAddMonoid F]
    (v : α → ℝ≥0∞) (f : α → F) (s : Finset α) (hs : ∀ x ∉ s, f x = 0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm f p ∞ (Measure.count.withDensity v) =
      ⨆ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal t * (∑ x ∈ s with ENNReal.ofReal t < ‖f x‖ₑ, v x) ^ (p⁻¹).toReal := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop]
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  have hset : {x | ENNReal.ofReal t < ‖f x‖ₑ} =
      ((s.filter fun x ↦ ENNReal.ofReal t < ‖f x‖ₑ : Finset α) : Set α) := by
    ext x
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun hlt ↦ ⟨by_contra fun hx ↦ not_lt_zero (by rwa [hs x hx, eNorm_zero] at hlt), hlt⟩,
      fun h ↦ h.2⟩
  rw [hset, count_withDensity_finset]

end CountWithDensityNorms

end MeasureTheory
