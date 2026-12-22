module

public import PaperLib.Analysis.Fourier.Vilenkin.System

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Dyadic Partition Intervals, Vilenkin Atoms, and the Atomic Hardy Space $H_1(G_m)$

This module develops dyadic subintervals of `{0, ..., M - 1}`, Vilenkin intervals on
`Vilenkin.Group m`, Vilenkin $(1, \infty)$-atoms `IsAtom`, atomic decompositions
`IsHardyDecomp`, membership `MemHardyOne`, the extended atomic Hardy norm `eHardyOneNorm`,
the complex Banach space `HardyOne m hm`, boundedness of radix-scale Fourier partial sums
`S_{M_k}` on `HardyOne m hm`, and non-vacuity witnesses.

## Main declarations

- `Vilenkin.IsDyadicSubinterval`, `Vilenkin.iterateHalf`,
  `Vilenkin.iterate_half_dyadicSubinterval`, `Vilenkin.exists_dyadicSubinterval_prefix_len`:
  inductive dyadic partition intervals of `{0, ..., M - 1}` and prefix-bisection bounds.
- `Vilenkin.IsVilenkinInterval`, `Vilenkin.isVilenkinInterval_cylinder`,
  `Vilenkin.isVilenkinInterval_zeroCylinder`, `Vilenkin.isVilenkinInterval_cylinder_dichotomy`:
  Vilenkin intervals `I_n(x, [a, b))`, measurability, positive finite Haar measure, and the
  cylinder dichotomy at smaller and larger scales.
- `Vilenkin.IsAtom`, `Vilenkin.IsAtom.eLpNorm_one_le`, `Vilenkin.IsAtom.integral_norm_le_one`,
  `Vilenkin.isAtom_rademacher_mul_dirichletKernel_radix`, `Vilenkin.IsAtom.partialSum_radix`:
  Vilenkin atoms (`a ≡ 1` or mean-zero `L^∞`-normalized interval atoms), uniform `L¹` bounds,
  elementary Rademacher–Dirichlet atoms, and atom preservation under `S_{M_k}`.
- `Vilenkin.IsHardyDecomp`, `Vilenkin.MemHardyOne`, `Vilenkin.eHardyOneNorm`,
  `Vilenkin.eLpNorm_one_le_eHardyOneNorm`, `Vilenkin.memHardyOne_tsum_of_summable`,
  `Vilenkin.partialSum_radix_memHardyOne`, `Vilenkin.eHardyOneNorm_partialSum_radix_le`:
  complex countable atomic decompositions, `L¹` embedding, series completeness, and radix
  partial-sum contraction.
- `Vilenkin.HardyOne`, `Vilenkin.HardyOne.toLpCLM`, `Vilenkin.HardyOne.partialSumRadix`,
  `Vilenkin.HardyOne.tsum_of_summable`, `Vilenkin.HardyOne.constOne`,
  `Vilenkin.HardyOne.rademacherZero`: the complex Banach space `H_1(G_m)` with `CompleteSpace`,
  continuous `S_{M_k}` operators, and unit-norm witnesses.

## References

* G. Tutberidze, *A note on the strong convergence of partial sums with respect to Vilenkin
  system*, arXiv:1802.00341 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Dyadic partition intervals and Vilenkin intervals -/

/-- Dyadic subintervals `[a, b)` of `{0, ..., M - 1}`, generated inductively from `[0, M)` by
recursive midpoint bisection when `a + 1 < b`. -/
inductive IsDyadicSubinterval (M : ℕ) : ℕ → ℕ → Prop
  | root (hM : 0 < M) : IsDyadicSubinterval M 0 M
  | left {a b : ℕ} (h : IsDyadicSubinterval M a b) (hab : a + 1 < b) :
      IsDyadicSubinterval M a ((a + b) / 2)
  | right {a b : ℕ} (h : IsDyadicSubinterval M a b) (hab : a + 1 < b) :
      IsDyadicSubinterval M ((a + b) / 2) b

/-- Every dyadic subinterval `[a, b)` satisfies `a < b`. -/
theorem IsDyadicSubinterval.lt {M a b : ℕ} (h : IsDyadicSubinterval M a b) : a < b := by
  induction h with
  | root hM => exact hM
  | left _ hab _ => omega
  | right _ hab _ => omega

/-- Every dyadic subinterval `[a, b)` of `{0, ..., M - 1}` satisfies `b ≤ M`. -/
theorem IsDyadicSubinterval.le {M a b : ℕ} (h : IsDyadicSubinterval M a b) : b ≤ M := by
  induction h with
  | root _ => exact le_rfl
  | left _ hab ih => omega
  | right _ _ ih => exact ih

/-- Every dyadic subinterval `[a, b)` is nonempty as `Finset.Ico a b`. -/
theorem IsDyadicSubinterval.nonempty_Ico {M a b : ℕ} (h : IsDyadicSubinterval M a b) :
    (Finset.Ico a b).Nonempty :=
  Finset.nonempty_Ico.2 h.lt

/-- Every element of `Finset.Ico a b` for a dyadic subinterval of `{0, ..., M - 1}` lies strictly
below `M`. -/
theorem IsDyadicSubinterval.mem_range {M a b : ℕ} (h : IsDyadicSubinterval M a b) :
    ∀ u ∈ Finset.Ico a b, u < M := fun _ hu ↦
  lt_of_lt_of_le (Finset.mem_Ico.1 hu).2 h.le

/-- Repeated floor-halving `b_0 = M`, `b_{d + 1} = b_d / 2`. -/
def iterateHalf (M : ℕ) : ℕ → ℕ
  | 0 => M
  | d + 1 => iterateHalf M d / 2

/-- Base case `iterateHalf M 0 = M`. -/
@[simp, grind =] theorem iterateHalf_zero (M : ℕ) : iterateHalf M 0 = M := rfl

/-- Recursive step `iterateHalf M (d + 1) = iterateHalf M d / 2`. -/
@[simp, grind =] theorem iterateHalf_succ (M d : ℕ) :
    iterateHalf M (d + 1) = iterateHalf M d / 2 := rfl

private lemma iterateHalf_le (M d : ℕ) : iterateHalf M d = 0 ∨ iterateHalf M d ≤ M - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases ih with h0 | hle
    · left; simp [h0]
    · by_cases hd0 : iterateHalf M d = 0
      · left; simp [hd0]
      · right; rw [iterateHalf_succ]; omega

/-- Whenever `2 ≤ iterateHalf M d`, `[0, iterateHalf M d)`, `[0, iterateHalf M (d + 1))`, and
`[iterateHalf M (d + 1), iterateHalf M d)` are all dyadic subintervals of `{0, ..., M - 1}`. -/
theorem iterate_half_dyadicSubinterval {M d : ℕ} (hd : 2 ≤ iterateHalf M d) :
    IsDyadicSubinterval M 0 (iterateHalf M d) ∧
      IsDyadicSubinterval M 0 (iterateHalf M (d + 1)) ∧
      IsDyadicSubinterval M (iterateHalf M (d + 1)) (iterateHalf M d) := by
  have h0 : ∀ k, 2 ≤ iterateHalf M k → IsDyadicSubinterval M 0 (iterateHalf M k) := by
    intro k hk
    induction k with
    | zero => exact IsDyadicSubinterval.root (by rw [iterateHalf_zero] at hk; omega)
    | succ k ih =>
      have hk' : 2 ≤ iterateHalf M k := by rw [iterateHalf_succ] at hk; omega
      have hsub := ih hk'
      have hleft := hsub.left (by omega : 0 + 1 < iterateHalf M k)
      simpa [iterateHalf_succ] using hleft
  have hmain := h0 d hd
  have hleft : IsDyadicSubinterval M 0 (iterateHalf M (d + 1)) := by
    simpa [iterateHalf_succ] using hmain.left (by omega)
  have hright : IsDyadicSubinterval M (iterateHalf M (d + 1)) (iterateHalf M d) := by
    simpa [iterateHalf_succ] using hmain.right (by omega)
  exact ⟨hmain, hleft, hright⟩

/-- For `2 ≤ M` and `1 ≤ t`, repeated left bisection produces a dyadic prefix `[0, b)` with
`2 ≤ b`, dyadic halves `[0, b / 2)` and `[b / 2, b)`, and either `b ≤ 3` or
`M / (4 * t) ≤ b / 2 ≤ M / (2 * t)`. -/
theorem exists_dyadicSubinterval_prefix_len {M t : ℕ} (hM : 2 ≤ M) (ht : 1 ≤ t) :
    ∃ b : ℕ, 2 ≤ b ∧ IsDyadicSubinterval M 0 b ∧ IsDyadicSubinterval M 0 (b / 2) ∧
      IsDyadicSubinterval M (b / 2) b ∧
      (b ≤ 3 ∨ (M / (4 * t) ≤ b / 2 ∧ b / 2 ≤ M / (2 * t))) := by
  classical
  let P : ℕ → Prop := fun d ↦ iterateHalf M d ≤ 3 ∨ iterateHalf M d / 2 ≤ M / (2 * t)
  have hex : ∃ d, P d := ⟨M, Or.inl (by
    rcases iterateHalf_le M M with h0 | hle <;> omega)⟩
  let d := Nat.find hex
  have hd_spec : P d := Nat.find_spec hex
  have h2 : 2 ≤ iterateHalf M d := by
    rcases hd : d with _ | k
    · simpa using hM
    · have hk : ¬ P k := Nat.find_min hex (by omega)
      have hk3 : 3 < iterateHalf M k := by
        by_contra hle
        exact hk (Or.inl (not_lt.1 hle))
      rw [iterateHalf_succ]; omega
  obtain ⟨h0, h1, h1'⟩ := iterate_half_dyadicSubinterval h2
  refine ⟨iterateHalf M d, h2, h0, h1, h1', ?_⟩
  rcases hd_spec with hle3 | hle_div
  · exact Or.inl hle3
  · by_cases hle3 : iterateHalf M d ≤ 3
    · exact Or.inl hle3
    · right
      refine ⟨?_, hle_div⟩
      rcases hd : d with _ | k
      · rw [iterateHalf_zero]
        exact Nat.div_le_div_left (by omega) (by norm_num)
      · have hk : ¬ P k := Nat.find_min hex (by omega)
        have hgt : M / (2 * t) < iterateHalf M (k + 1) := by
          rw [iterateHalf_succ]
          by_contra hle'
          exact hk (Or.inr (not_lt.1 hle'))
        by_contra hlt_low
        have hlt' : iterateHalf M (k + 1) / 2 < M / (4 * t) := not_le.1 hlt_low
        have hstep1 : iterateHalf M (k + 1) + 1 ≤ 2 * (iterateHalf M (k + 1) / 2 + 1) := by omega
        have hstep2 : 2 * (iterateHalf M (k + 1) / 2 + 1) ≤ 2 * (M / (4 * t)) :=
          Nat.mul_le_mul_left 2 hlt'
        have hstep3 : 2 * (M / (4 * t)) ≤ M / (2 * t) := by
          rw [show 4 * t = (2 * t) * 2 by ring, ← Nat.div_div_eq_div_mul]
          exact Nat.mul_div_le (M / (2 * t)) 2
        omega

/-- A subset `I ⊆ Group m` is a Vilenkin interval if it has the form
`interval m n x (Finset.Ico a b)` for some `n`, `x`, and dyadic subinterval `[a, b)` of
`{0, ..., m n - 1}`. -/
def IsVilenkinInterval (m : ℕ → ℕ) (I : Set (Group m)) : Prop :=
  ∃ (n : ℕ) (x : Group m) (a b : ℕ), IsDyadicSubinterval (m n) a b ∧
    I = interval m n x (Finset.Ico a b)

/-- Definitional unfolding of `Vilenkin.IsVilenkinInterval`. -/
theorem isVilenkinInterval_def (m : ℕ → ℕ) (I : Set (Group m)) :
    IsVilenkinInterval m I = (∃ (n : ℕ) (x : Group m) (a b : ℕ), IsDyadicSubinterval (m n) a b ∧
      I = interval m n x (Finset.Ico a b)) := rfl

/-- Characterization of `Vilenkin.IsVilenkinInterval`. -/
@[simp, grind =] theorem isVilenkinInterval_iff {m : ℕ → ℕ} {I : Set (Group m)} :
    IsVilenkinInterval m I ↔ ∃ (n : ℕ) (x : Group m) (a b : ℕ), IsDyadicSubinterval (m n) a b ∧
      I = interval m n x (Finset.Ico a b) := Iff.rfl

/-- Every cylinder `cylinder m n x` is a Vilenkin interval when `∀ k, 2 ≤ m k`. -/
theorem isVilenkinInterval_cylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    IsVilenkinInterval m (cylinder m n x) := by
  refine ⟨n, x, 0, m n, IsDyadicSubinterval.root (lt_of_lt_of_le (by omega) (hm n)), ?_⟩
  ext y
  simp only [mem_cylinder_iff, mem_interval_iff, Finset.mem_Ico, zero_le, true_and]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  let _ : NeZero (m n) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm n))⟩
  exact ZMod.val_lt (y n)

/-- Every zero-centered cylinder `zeroCylinder m n` is a Vilenkin interval when `∀ k, 2 ≤ m k`. -/
theorem isVilenkinInterval_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    IsVilenkinInterval m (zeroCylinder m n) := by
  rw [zeroCylinder_def]
  exact isVilenkinInterval_cylinder hm n 0

/-- Every Vilenkin interval is measurable. -/
@[measurability]
theorem measurableSet_of_isVilenkinInterval {m : ℕ → ℕ} {I : Set (Group m)}
    (hI : IsVilenkinInterval m I) : MeasurableSet I := by
  obtain ⟨n, x, a, b, _, rfl⟩ := hI
  exact measurableSet_interval m n x (Finset.Ico a b)

/-- Every Vilenkin interval has strictly positive Haar measure. -/
theorem haarMeasure_pos_of_isVilenkinInterval {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {I : Set (Group m)}
    (hI : IsVilenkinInterval m I) : 0 < haarMeasure m hm I := by
  obtain ⟨n, x, a, b, hab, rfl⟩ := hI
  rw [haarMeasure_interval hm n x hab.mem_range]
  exact ENNReal.div_pos
    (Nat.cast_ne_zero.2 hab.nonempty_Ico.card_pos.ne')
    (ENNReal.natCast_ne_top _)

/-- Every Vilenkin interval has Haar measure at most `1`. -/
theorem haarMeasure_le_one_of_isVilenkinInterval {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {I : Set (Group m)} (_ : IsVilenkinInterval m I) : haarMeasure m hm I ≤ 1 :=
  (measure_mono (Set.subset_univ I)).trans_eq measure_univ

/-- Every Vilenkin interval has finite Haar measure (`< ∞`). -/
theorem haarMeasure_lt_top_of_isVilenkinInterval {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {I : Set (Group m)} (hI : IsVilenkinInterval m I) : haarMeasure m hm I < ∞ :=
  (haarMeasure_le_one_of_isVilenkinInterval hm hI).trans_lt ENNReal.one_lt_top

/-- Cylinder dichotomy for a Vilenkin interval `I = interval m n x (Finset.Ico a b)`:
- at level `k ≤ n`, `I ⊆ cylinder m k x`;
- at level `n < k`, every cylinder `cylinder m k y` is either contained in `I` or disjoint
  from `I`. -/
theorem isVilenkinInterval_cylinder_dichotomy (m : ℕ → ℕ) (n : ℕ) (x : Group m) (a b : ℕ) :
    (∀ k ≤ n, interval m n x (Finset.Ico a b) ⊆ cylinder m k x) ∧
      (∀ k, n < k → ∀ y : Group m,
        cylinder m k y ⊆ interval m n x (Finset.Ico a b) ∨
          Disjoint (cylinder m k y) (interval m n x (Finset.Ico a b))) := by
  refine ⟨fun k hk z hz j hj ↦ (mem_interval_iff.1 hz).1 j (lt_of_lt_of_le hj hk),
    fun k hk y ↦ ?_⟩
  by_cases hy : y ∈ interval m n x (Finset.Ico a b)
  · left
    intro z hz
    rw [mem_interval_iff] at hy ⊢
    refine ⟨fun j hj ↦ (mem_cylinder_iff.1 hz j (lt_trans hj hk)).trans (hy.1 j hj), ?_⟩
    rw [mem_cylinder_iff.1 hz n hk]
    exact hy.2
  · right
    refine Set.disjoint_left.2 fun z hzy hzI ↦ hy ?_
    rw [mem_interval_iff] at hzI ⊢
    refine ⟨fun j hj ↦ (mem_cylinder_iff.1 hzy j (lt_trans hj hk)).symm.trans (hzI.1 j hj), ?_⟩
    rw [← mem_cylinder_iff.1 hzy n hk]
    exact hzI.2

/-! ### Section 2: Vilenkin `(1, ∞)`-atoms (`def:vilenkin-hardy`) -/

/-- A function `a : Group m → ℂ` is a Vilenkin atom if it is `haarMeasure m hm`-integrable and
either identically `1` or supported on a Vilenkin interval `I` with zero integral over `I` and
`eLpNorm a ∞ (haarMeasure m hm) ≤ (haarMeasure m hm I)⁻¹`. -/
def IsAtom (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (a : Group m → ℂ) : Prop :=
  Integrable a (haarMeasure m hm) ∧
    ((∀ x, a x = 1) ∨
      ∃ I, IsVilenkinInterval m I ∧ (∀ x ∉ I, a x = 0) ∧
        (∫ x in I, a x ∂haarMeasure m hm = 0) ∧
        eLpNorm a ∞ (haarMeasure m hm) ≤ (haarMeasure m hm I)⁻¹)

/-- Definitional unfolding of `Vilenkin.IsAtom`. -/
theorem isAtom_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (a : Group m → ℂ) :
    IsAtom m hm a = (Integrable a (haarMeasure m hm) ∧
      ((∀ x, a x = 1) ∨
        ∃ I, IsVilenkinInterval m I ∧ (∀ x ∉ I, a x = 0) ∧
          (∫ x in I, a x ∂haarMeasure m hm = 0) ∧
          eLpNorm a ∞ (haarMeasure m hm) ≤ (haarMeasure m hm I)⁻¹)) := rfl

/-- Characterization of `Vilenkin.IsAtom`. -/
@[simp, grind =] theorem isAtom_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ} :
    IsAtom m hm a ↔ Integrable a (haarMeasure m hm) ∧
      ((∀ x, a x = 1) ∨
        ∃ I, IsVilenkinInterval m I ∧ (∀ x ∉ I, a x = 0) ∧
          (∫ x in I, a x ∂haarMeasure m hm = 0) ∧
          eLpNorm a ∞ (haarMeasure m hm) ≤ (haarMeasure m hm I)⁻¹) := Iff.rfl

/-- Every Vilenkin atom is `haarMeasure m hm`-integrable. -/
theorem IsAtom.integrable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ}
    (ha : IsAtom m hm a) : Integrable a (haarMeasure m hm) := ha.1

/-- The constant function `1` is a Vilenkin atom. -/
theorem IsAtom.const_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : IsAtom m hm (fun _ ↦ 1) :=
  ⟨integrable_const (1 : ℂ), Or.inl fun _ ↦ rfl⟩

/-- The zero function `0` is a Vilenkin atom. -/
theorem IsAtom.zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : IsAtom m hm (0 : Group m → ℂ) :=
  ⟨integrable_zero _ _ _, Or.inr ⟨cylinder m 0 0, isVilenkinInterval_cylinder hm 0 0,
    fun _ _ ↦ rfl, by simp, by simp⟩⟩

/-- Scaling a zero-mean atom by a unit-modulus complex scalar preserves atomicity. -/
theorem IsAtom.smul_of_norm_eq_one_of_integral_eq_zero {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {a : Group m → ℂ} (ha : IsAtom m hm a) (hmean : ∫ x, a x ∂haarMeasure m hm = 0)
    {u : ℂ} (hu : ‖u‖ = 1) : IsAtom m hm (u • a) := by
  rcases ha with ⟨ha_int, h1 | ⟨I, hI, hsupp, hset, hnorm⟩⟩
  · exfalso
    have heq : a = fun _ ↦ 1 := funext h1
    rw [heq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hmean
    exact one_ne_zero hmean
  · refine ⟨ha_int.smul u, Or.inr ⟨I, hI, fun x hx ↦ by simp [hsupp x hx], ?_, ?_⟩⟩
    · simp only [Pi.smul_def, smul_eq_mul, integral_const_mul, hset, mul_zero]
    · rw [eLpNorm_const_smul, ← ofReal_norm, hu, ENNReal.ofReal_one, one_mul]
      exact hnorm

/-- Negating a zero-mean atom yields a Vilenkin atom. -/
theorem IsAtom.neg_of_integral_eq_zero {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {a : Group m → ℂ} (ha : IsAtom m hm a) (hmean : ∫ x, a x ∂haarMeasure m hm = 0) :
    IsAtom m hm (-a) := by
  simpa using ha.smul_of_norm_eq_one_of_integral_eq_zero hmean (u := -1) (by simp)

private lemma eLpNorm_one_le_eLpNorm_top_mul_of_supp {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {a : Group m → ℂ} {I : Set (Group m)} (ha_meas : AEStronglyMeasurable a (haarMeasure m hm))
    (hsupp : ∀ x ∉ I, a x = 0) :
    eLpNorm a 1 (haarMeasure m hm) ≤ eLpNorm a ∞ (haarMeasure m hm) * haarMeasure m hm I := by
  let μ := haarMeasure m hm
  have hsub : Function.support a ⊆ I := fun x hx ↦ by by_contra hxI; exact hx (hsupp x hxI)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ.restrict I)
    (f := a) (p := 1) (q := ∞) le_top zero_lt_one
  rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset (p := ∞) ha_meas hsub,
    eLpNorm_restrict_eq_of_support_subset (p := 1) ha_meas hsub] at hcmp
  simpa only [ENNReal.toReal_one, ENNReal.toReal_top, div_self one_ne_zero, div_zero, sub_zero,
    ENNReal.rpow_one] using hcmp

/-- Every Vilenkin atom satisfies `eLpNorm a 1 (haarMeasure m hm) ≤ 1`. -/
theorem IsAtom.eLpNorm_one_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ}
    (ha : IsAtom m hm a) : eLpNorm a 1 (haarMeasure m hm) ≤ 1 := by
  let μ := haarMeasure m hm
  rcases ha with ⟨ha_int, h1 | ⟨I, hI, hsupp, _, hnorm⟩⟩
  · have heq : a = fun _ ↦ 1 := funext h1
    rw [heq, eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp
  · calc eLpNorm a 1 μ ≤ eLpNorm a ∞ μ * μ I :=
        eLpNorm_one_le_eLpNorm_top_mul_of_supp ha_int.1 hsupp
      _ ≤ (μ I)⁻¹ * μ I := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (haarMeasure_pos_of_isVilenkinInterval hm hI).ne'
          (haarMeasure_lt_top_of_isVilenkinInterval hm hI).ne

/-- Every Vilenkin atom has `L¹` integral norm at most `1`: `∫ x, ‖a x‖ ∂haarMeasure m hm ≤ 1`. -/
theorem IsAtom.integral_norm_le_one {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ}
    (ha : IsAtom m hm a) : ∫ x, ‖a x‖ ∂haarMeasure m hm ≤ 1 := by
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_norm_eq_lintegral_eNorm ha.integrable,
    ← eLpNorm_one_eq_lintegral_eNorm ha.integrable.1]
  exact ha.eLpNorm_one_le

/-- The product `r_k * D_{M_k}` is a Vilenkin atom supported on `zeroCylinder m k`. -/
theorem isAtom_rademacher_mul_dirichletKernel_radix (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    IsAtom m hm (fun x ↦ rademacher m k x * dirichletKernel m (radix m k) x) := by
  let μ := haarMeasure m hm
  let f : Group m → ℂ := fun x ↦ rademacher m k x * dirichletKernel m (radix m k) x
  have hf_int : Integrable f μ := by
    refine (integrable_dirichletKernel m hm (radix m k)).mono
      ((measurable_rademacher m k).aestronglyMeasurable.mul
        (integrable_dirichletKernel m hm (radix m k)).1)
      (ae_of_all _ fun x ↦ ?_)
    simp [f, norm_rademacher]
  have hf_supp : ∀ x ∉ zeroCylinder m k, f x = 0 := fun x hx ↦ by
    simp [f, dirichletKernel_radix_of_notMem hm hx]
  have hf_setInt : ∫ x in zeroCylinder m k, f x ∂μ = 0 := by
    have hind : (zeroCylinder m k).indicator f = f := Set.indicator_eq_self.2 fun x hx ↦ by
      by_contra hnot
      exact hx (hf_supp x hnot)
    rw [← integral_indicator (measurableSet_zeroCylinder m k), hind]
    have hcoeff0 : fourierCoeff m hm f 0 = 0 := by
      rw [fourierCoeff_rademacher_mul_dirichletKernel_radix hm k 0]
      have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
      have hpos : 0 < radix m k := radix_pos hmpos k
      simp [hpos.not_ge]
    simpa [fourierCoeff_def, vilenkinFun_zero] using hcoeff0
  have hf_top : eLpNorm f ∞ μ ≤ (μ (zeroCylinder m k))⁻¹ := by
    rw [haarMeasure_zeroCylinder hm k, inv_inv]
    refine (eLpNorm_exponent_top hf_int.1).symm ▸ essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ zeroCylinder m k
    · have hfx : ‖f x‖ = (radix m k : ℝ) := by
        simp [f, dirichletKernel_radix_of_mem hm hx, norm_rademacher]
      rw [← ofReal_norm, hfx, ENNReal.ofReal_natCast]
    · simp [hf_supp x hx]
  exact ⟨hf_int, Or.inr ⟨zeroCylinder m k, isVilenkinInterval_zeroCylinder hm k,
    hf_supp, hf_setInt, hf_top⟩⟩

private lemma integral_partialSum_of_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ} (hN : 0 < N)
    {f : Group m → ℂ} :
    ∫ x, partialSum m hm N f x ∂haarMeasure m hm = ∫ x, f x ∂haarMeasure m hm := by
  have hint : ∀ k ∈ Finset.range N,
      Integrable (fun x ↦ fourierCoeff m hm f k * vilenkinFun m k x) (haarMeasure m hm) :=
    fun k _ ↦ ((memLp_vilenkinFun hm k 1).integrable le_rfl).const_mul _
  have hsum_eq :
      (fun x ↦ partialSum m hm N f x) =
        fun x ↦ ∑ k ∈ Finset.range N, fourierCoeff m hm f k * vilenkinFun m k x :=
    funext fun x ↦ partialSum_def m hm N f x
  rw [hsum_eq, integral_finsetSum _ hint]
  have hterm : ∀ k ∈ Finset.range N,
      ∫ x, fourierCoeff m hm f k * vilenkinFun m k x ∂haarMeasure m hm =
        if k = 0 then fourierCoeff m hm f 0 else 0 := by
    intro k _
    rw [integral_const_mul]
    have horth := integral_vilenkinFun_mul_conj hm k 0
    simp only [vilenkinFun_zero, star_one, mul_one] at horth
    rw [horth]
    split_ifs with hk0
    · subst hk0; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hN)]
  simp [fourierCoeff_def, vilenkinFun_zero]

/-- Every radix-scale partial sum `S_{M_k} a` of a Vilenkin atom `a` is again a Vilenkin atom. -/
theorem IsAtom.partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) {a : Group m → ℂ}
    (ha : IsAtom m hm a) : IsAtom m hm (partialSum m hm (radix m k) a) := by
  let μ := haarMeasure m hm
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  have hMk_pos : 0 < radix m k := radix_pos hmpos k
  rcases ha with ⟨ha_int, h1 | ⟨I, hI, hsupp, hset, hnorm⟩⟩
  · have ha_eq : a = fun _ ↦ 1 := funext h1
    have hps : partialSum m hm (radix m k) a = fun _ ↦ 1 := by
      ext y
      rw [partialSum_def, ha_eq]
      have hcoeff : ∀ j, fourierCoeff m hm (fun _ ↦ 1) j = if 0 = j then 1 else 0 := fun j ↦ by
        have horth := integral_vilenkinFun_mul_conj hm 0 j
        simpa [fourierCoeff_def, vilenkinFun_zero] using horth
      simp_rw [hcoeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_range.2 hMk_pos, ite_true, vilenkinFun_zero]
    rw [hps]
    exact IsAtom.const_one m hm
  · have hI_meas : MeasurableSet I := measurableSet_of_isVilenkinInterval hI
    have hmean_a : ∫ x, a x ∂μ = 0 := by
      have hind : I.indicator a = a := Set.indicator_eq_self.2 fun x hx ↦ by
        by_contra hnot
        exact hx (hsupp x hnot)
      rw [← hind, integral_indicator hI_meas, hset]
    obtain ⟨n, x0, c, d, hcd, rfl⟩ := hI
    have hdich := isVilenkinInterval_cylinder_dichotomy m n x0 c d
    by_cases hkn : k ≤ n
    · have hsub : interval m n x0 (Finset.Ico c d) ⊆ cylinder m k x0 := hdich.1 k hkn
      have hps0 : partialSum m hm (radix m k) a = 0 := by
        ext z
        refine partialSum_eq_zero_of_forall_fourierCoeff_eq_zero hm (fun j hj ↦ ?_) z
        exact fourierCoeff_eq_zero_of_subset_cylinder hm
          (fun y hy ↦ hsupp y (fun hyI ↦ hy (hsub hyI))) hmean_a hj
      rw [hps0]
      exact IsAtom.zero m hm
    · have hnk : n < k := Nat.lt_of_not_ge hkn
      have hps_int : Integrable (partialSum m hm (radix m k) a) μ :=
        integrable_partialSum m hm (radix m k) a
      have hps_supp : ∀ z ∉ interval m n x0 (Finset.Ico c d),
          partialSum m hm (radix m k) a z = 0 := by
        intro z hz
        rcases hdich.2 k hnk z with hsub | hdisj
        · exfalso; exact hz (hsub (mem_cylinder_self m k z))
        · rw [partialSum_radix_eq_setAverage hm k ha_int z]
          have hzero : ∫ w in cylinder m k z, a w ∂μ = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦
              hsupp w (Set.disjoint_left.1 hdisj hw)
          rw [hzero, mul_zero]
      have hps_setInt : ∫ z in interval m n x0 (Finset.Ico c d),
          partialSum m hm (radix m k) a z ∂μ = 0 := by
        have hind : (interval m n x0 (Finset.Ico c d)).indicator
            (partialSum m hm (radix m k) a) = partialSum m hm (radix m k) a :=
          Set.indicator_eq_self.2 fun z hz ↦ by
            by_contra hnot
            exact hz (hps_supp z hnot)
        rw [← integral_indicator hI_meas, hind, integral_partialSum_of_pos hm hMk_pos, hmean_a]
      have hps_top : eLpNorm (partialSum m hm (radix m k) a) ∞ μ ≤
          (μ (interval m n x0 (Finset.Ico c d)))⁻¹ := by
        have hI0 : 0 < μ (interval m n x0 (Finset.Ico c d)) :=
          haarMeasure_pos_of_isVilenkinInterval hm ⟨n, x0, c, d, hcd, rfl⟩
        let C : ℝ := (μ (interval m n x0 (Finset.Ico c d)))⁻¹.toReal
        have hC_eq : ENNReal.ofReal C = (μ (interval m n x0 (Finset.Ico c d)))⁻¹ :=
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hI0.ne')
        have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
        have ha_ae_le : ∀ᵐ w ∂μ, ‖a w‖ ≤ C := by
          filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ)] with w hw
          have hw' : ‖a w‖ₑ ≤ ENNReal.ofReal C := by
            rw [hC_eq]
            exact hw.trans (eLpNormEssSup_le_eLpNorm_top.trans hnorm)
          rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC_nn] at hw'
        have hpt_le : ∀ z : Group m, ‖partialSum m hm (radix m k) a z‖ ≤ C := fun z ↦ by
          rw [partialSum_radix_eq_setAverage hm k ha_int z, norm_mul, Complex.norm_natCast]
          have hint_cyl : IntegrableOn a (cylinder m k z) μ := ha_int.integrableOn
          have hint_C : IntegrableOn (fun _ : Group m ↦ C) (cylinder m k z) μ :=
            integrableOn_const
          calc (radix m k : ℝ) * ‖∫ w in cylinder m k z, a w ∂μ‖
              ≤ (radix m k : ℝ) * ∫ w in cylinder m k z, ‖a w‖ ∂μ :=
                mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
            _ ≤ (radix m k : ℝ) * ∫ _w in cylinder m k z, C ∂μ :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_ae_restrict hint_cyl.norm hint_C
                    (ae_restrict_of_ae ha_ae_le))
                  (Nat.cast_nonneg _)
            _ = (radix m k : ℝ) * (μ.real (cylinder m k z) * C) := by
                rw [setIntegral_const, smul_eq_mul]
            _ = C := by
                rw [haarMeasure_real_cylinder hm k z, ← mul_assoc,
                  mul_inv_cancel₀ (Nat.cast_ne_zero.2 hMk_pos.ne'), one_mul]
        refine (eLpNorm_exponent_top hps_int.1).symm ▸ essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [← hC_eq, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpt_le z)
      exact ⟨hps_int, Or.inr ⟨interval m n x0 (Finset.Ico c d),
        ⟨n, x0, c, d, hcd, rfl⟩, hps_supp, hps_setInt, hps_top⟩⟩

/-! ### Section 3: Complex atomic decompositions, `MemHardyOne`, and `eHardyOneNorm` -/

private lemma tsum_enorm_ne_top_of_summable_norm {lam : ℕ → ℂ} (h : Summable fun k ↦ ‖lam k‖) :
    ∑' k, ‖lam k‖ₑ ≠ ∞ := by
  have hnn : Summable fun k ↦ ‖lam k‖₊ :=
    NNReal.summable_coe.1 (by simpa only [coe_nnNorm] using h)
  simpa only [eNorm_eq_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable.2 hnn

private lemma summable_norm_of_tsum_enorm_ne_top {lam : ℕ → ℂ} (h : ∑' k, ‖lam k‖ₑ ≠ ∞) :
    Summable fun k ↦ ‖lam k‖ := by
  have hnn : Summable fun k ↦ ‖lam k‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using h)
  simpa only [coe_nnNorm] using NNReal.summable_coe.2 hnn

/-- A pair `(lam, a)` is a complex atomic Hardy decomposition of `f : Group m → ℂ` if
`lam ∈ ℓ¹(ℕ; ℂ)`, every `a k` is a Vilenkin atom, and
`f =ᵐ[haarMeasure m hm] fun x ↦ ∑' k, lam k * a k x`. -/
def IsHardyDecomp (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ)
    (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ) : Prop :=
  Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsAtom m hm (a k)) ∧
    (f =ᵐ[haarMeasure m hm] fun x ↦ ∑' k, lam k * a k x)

/-- Definitional unfolding of `Vilenkin.IsHardyDecomp`. -/
theorem isHardyDecomp_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ)
    (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ) :
    IsHardyDecomp m hm f lam a = (Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsAtom m hm (a k)) ∧
      (f =ᵐ[haarMeasure m hm] fun x ↦ ∑' k, lam k * a k x)) := rfl

/-- Characterization of `Vilenkin.IsHardyDecomp`. -/
@[simp, grind =] theorem isHardyDecomp_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} :
    IsHardyDecomp m hm f lam a ↔ Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsAtom m hm (a k)) ∧
      (f =ᵐ[haarMeasure m hm] fun x ↦ ∑' k, lam k * a k x) := Iff.rfl

/-- Membership in the Vilenkin atomic Hardy space `H_1(G_m)`. -/
def MemHardyOne (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) : Prop :=
  ∃ (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ), IsHardyDecomp m hm f lam a

/-- Definitional unfolding of `Vilenkin.MemHardyOne`. -/
theorem memHardyOne_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) :
    MemHardyOne m hm f = ∃ lam a, IsHardyDecomp m hm f lam a := rfl

/-- Characterization of `Vilenkin.MemHardyOne`. -/
@[simp, grind =] theorem memHardyOne_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ} :
    MemHardyOne m hm f ↔ ∃ lam a, IsHardyDecomp m hm f lam a := Iff.rfl

/-- Extended atomic Hardy norm in `[0, ∞]`, defined as the infimum of `∑' k, ‖lam k‖ₑ` over
all complex atomic Hardy decompositions of `f` (`∞` when none exist). -/
noncomputable def eHardyOneNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) : ℝ≥0∞ :=
  sInf {S : ℝ≥0∞ | ∃ (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ),
    IsHardyDecomp m hm f lam a ∧ S = ∑' k, ‖lam k‖ₑ}

/-- Definitional unfolding of `Vilenkin.eHardyOneNorm`. -/
theorem eHardyOneNorm_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) :
    eHardyOneNorm m hm f = sInf {S : ℝ≥0∞ | ∃ (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ),
      IsHardyDecomp m hm f lam a ∧ S = ∑' k, ‖lam k‖ₑ} := rfl

/-- Any complex atomic Hardy decomposition bounds `eHardyOneNorm` by its `ℓ¹` sum. -/
theorem IsHardyDecomp.eHardyOneNorm_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) :
    eHardyOneNorm m hm f ≤ ∑' k, ‖lam k‖ₑ := sInf_le ⟨lam, a, h, rfl⟩

/-- `eHardyOneNorm m hm f < ∞` holds if and only if `MemHardyOne m hm f`. -/
theorem eHardyOneNorm_lt_top_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ} :
    eHardyOneNorm m hm f < ∞ ↔ MemHardyOne m hm f := by
  rw [eHardyOneNorm_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨lam, a, h, _⟩, _⟩ ↦ ⟨lam, a, h⟩, fun ⟨lam, a, h⟩ ↦
    ⟨∑' k, ‖lam k‖ₑ, ⟨lam, a, h, rfl⟩, (tsum_enorm_ne_top_of_summable_norm h.1).lt_top⟩⟩

/-- `eHardyOneNorm m hm f = ∞` holds if and only if `¬ MemHardyOne m hm f`. -/
theorem eHardyOneNorm_eq_top_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ} :
    eHardyOneNorm m hm f = ∞ ↔ ¬ MemHardyOne m hm f := by
  rw [← eHardyOneNorm_lt_top_iff, not_lt, top_le_iff]

private lemma isHardyDecomp_single {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ}
    (ha : IsAtom m hm a) :
    IsHardyDecomp m hm a (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ a) :=
  ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [show k ≠ 0 by simpa using hk],
    fun _ ↦ ha, Filter.EventuallyEq.of_eq (funext fun _ ↦ by
      rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp)⟩

/-- Every Vilenkin atom belongs to `MemHardyOne` via a single-term decomposition. -/
theorem IsAtom.memHardyOne {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ}
    (ha : IsAtom m hm a) : MemHardyOne m hm a := ⟨_, _, isHardyDecomp_single ha⟩

/-- Every Vilenkin atom has extended atomic Hardy norm at most `1`. -/
theorem IsAtom.eHardyOneNorm_le_one {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {a : Group m → ℂ}
    (ha : IsAtom m hm a) : eHardyOneNorm m hm a ≤ 1 :=
  (isHardyDecomp_single ha).eHardyOneNorm_le.trans_eq
    (by rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp)

private lemma IsHardyDecomp.tsum_eLpNorm_one_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {f : Group m → ℂ} {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ}
    (h : IsHardyDecomp m hm f lam a) :
    ∑' k, eLpNorm (fun x ↦ lam k * a k x) 1 (haarMeasure m hm) ≤ ∑' k, ‖lam k‖ₑ :=
  _root_.tsum_le_tsum fun k ↦ by
    rw [show (fun x ↦ lam k * a k x) = lam k • a k from rfl, eLpNorm_const_smul]
    exact mul_le_of_le_one_right zero_le (h.2.1 k).eLpNorm_one_le

private lemma IsHardyDecomp.tsum_eLpNorm_one_ne_top {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {f : Group m → ℂ} {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ}
    (h : IsHardyDecomp m hm f lam a) :
    ∑' k, eLpNorm (fun x ↦ lam k * a k x) 1 (haarMeasure m hm) ≠ ∞ :=
  ne_top_of_le_ne_top (tsum_enorm_ne_top_of_summable_norm h.1) h.tsum_eLpNorm_one_le

/-- Almost-everywhere unconditional summability of a complex atomic Hardy decomposition. -/
theorem IsHardyDecomp.summable_ae {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) :
    ∀ᵐ x ∂haarMeasure m hm, Summable (fun k ↦ lam k * a k x) := by
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl h.tsum_eLpNorm_one_ne_top]
    with x hx using hx.of_norm

/-- Almost-everywhere `HasSum` convergence of a complex atomic Hardy decomposition to `f`. -/
theorem IsHardyDecomp.hasSum_ae {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) :
    ∀ᵐ x ∂haarMeasure m hm, HasSum (fun k ↦ lam k * a k x) (f x) := by
  filter_upwards [h.summable_ae, h.2.2] with x hsx hfx using hfx ▸ hsx.hasSum

private lemma IsHardyDecomp.exists_lp_sum {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) :
    ∃ L : ℕ → Lp ℂ 1 (haarMeasure m hm), Summable L ∧
      (∀ k, ‖L k‖ₑ = eLpNorm (fun x ↦ lam k * a k x) 1 (haarMeasure m hm)) ∧
      (∀ᵐ x ∂haarMeasure m hm, ∀ k, (L k) x = lam k * a k x) ∧
      (⇑(∑' k, L k) =ᵐ[haarMeasure m hm] f) := by
  let μ := haarMeasure m hm
  have hg : ∀ k, Integrable (fun x ↦ lam k * a k x) μ := fun k ↦
    (h.2.1 k).integrable.const_mul (lam k)
  let L : ℕ → Lp ℂ 1 μ := fun k ↦ (memLp_one_iff_integrable.2 (hg k)).toLp _
  have hLn : ∀ k, ‖L k‖ₑ = eLpNorm (fun x ↦ lam k * a k x) 1 μ := fun k ↦
    MeasureTheory.Lp.eNorm_toLp (memLp_one_iff_integrable.2 (hg k))
  have hL_norm : ∑' k, ‖L k‖ₑ ≠ ∞ := by simpa only [hLn] using h.tsum_eLpNorm_one_ne_top
  have hLk : ∀ᵐ x ∂μ, ∀ k, (L k) x = lam k * a k x :=
    ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hg k))
  refine ⟨L, Summable.of_eNorm hL_norm, hLn, hLk, ?_⟩
  filter_upwards [Lp.coeFn_tsum hL_norm, hLk, h.2.2] with x hx hxk hfx
  rw [hx, hfx]; exact tsum_congr hxk

/-- Bochner integrability of a function admitting a complex atomic Hardy decomposition. -/
theorem IsHardyDecomp.integrable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) :
    Integrable f (haarMeasure m hm) := by
  obtain ⟨L, _, _, _, hcoe_tsum⟩ := h.exists_lp_sum
  exact (memLp_one_iff_integrable.1 (Lp.memLp (∑' k, L k))).congr hcoe_tsum

/-- `L¹` norm bound `eLpNorm f 1 μ ≤ ∑' k, ‖lam k‖ₑ` for complex atomic decompositions. -/
theorem IsHardyDecomp.eLpNorm_one_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) :
    eLpNorm f 1 (haarMeasure m hm) ≤ ∑' k, ‖lam k‖ₑ := by
  obtain ⟨L, _, hLn, _, hcoe_tsum⟩ := h.exists_lp_sum
  rw [← eLpNorm_congr_ae hcoe_tsum, ← MeasureTheory.Lp.eNorm_def]
  exact eNorm_tsum_le_tsum_eNorm.trans (by simpa only [hLn] using h.tsum_eLpNorm_one_le)

/-- Every function in `MemHardyOne m hm` is `haarMeasure m hm`-integrable. -/
theorem MemHardyOne.integrable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    (hf : MemHardyOne m hm f) : Integrable f (haarMeasure m hm) :=
  let ⟨_, _, h⟩ := hf; h.integrable

/-- Unconditional `L¹` embedding inequality `eLpNorm f 1 μ ≤ eHardyOneNorm m hm f`. -/
theorem eLpNorm_one_le_eHardyOneNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) :
    eLpNorm f 1 (haarMeasure m hm) ≤ eHardyOneNorm m hm f :=
  le_sInf fun _ ⟨_, _, h, hS⟩ ↦ hS ▸ h.eLpNorm_one_le

/-- Almost-everywhere congruence of `IsHardyDecomp`. -/
theorem IsHardyDecomp.congr_ae {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a)
    (hfg : f =ᵐ[haarMeasure m hm] g) : IsHardyDecomp m hm g lam a :=
  ⟨h.1, h.2.1, hfg.symm.trans h.2.2⟩

/-- Almost-everywhere congruence of `MemHardyOne`. -/
theorem MemHardyOne.congr_ae {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m → ℂ}
    (hf : MemHardyOne m hm f) (hfg : f =ᵐ[haarMeasure m hm] g) : MemHardyOne m hm g :=
  let ⟨lam, a, h⟩ := hf; ⟨lam, a, h.congr_ae hfg⟩

/-- Almost-everywhere invariance of `eHardyOneNorm`. -/
theorem eHardyOneNorm_congr_ae {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m → ℂ}
    (hfg : f =ᵐ[haarMeasure m hm] g) : eHardyOneNorm m hm f = eHardyOneNorm m hm g :=
  le_antisymm (sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.congr_ae hfg.symm, hS⟩)
    (sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.congr_ae hfg, hS⟩)

/-- Complex scalar multiplication of an atomic Hardy decomposition by `c : ℂ`. -/
theorem IsHardyDecomp.const_smul {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ} (h : IsHardyDecomp m hm f lam a) (c : ℂ) :
    IsHardyDecomp m hm (c • f) (fun k ↦ c * lam k) a := by
  refine ⟨by simpa only [norm_mul] using h.1.mul_left ‖c‖, h.2.1, ?_⟩
  filter_upwards [h.2.2, h.summable_ae] with x hx hsx
  simp only [Pi.smul_apply, smul_eq_mul, hx, mul_assoc]
  exact (hsx.tsum_mul_left c).symm

/-- Closure of `MemHardyOne` under complex scalar multiplication. -/
theorem MemHardyOne.const_smul {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    (hf : MemHardyOne m hm f) (c : ℂ) : MemHardyOne m hm (c • f) :=
  let ⟨lam, a, h⟩ := hf; ⟨fun k ↦ c * lam k, a, h.const_smul c⟩

/-- Closure of `MemHardyOne` under negation. -/
theorem MemHardyOne.neg {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    (hf : MemHardyOne m hm f) : MemHardyOne m hm (-f) := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℂ)

/-- The zero function belongs to `MemHardyOne m hm`. -/
theorem memHardyOne_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    MemHardyOne m hm (0 : Group m → ℂ) :=
  ⟨0, fun _ ↦ 0, by simp, fun _ ↦ IsAtom.zero m hm,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩

/-- `eHardyOneNorm m hm 0 = 0`. -/
@[simp]
theorem eHardyOneNorm_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    eHardyOneNorm m hm (0 : Group m → ℂ) = 0 :=
  le_antisymm (sInf_le ⟨0, fun _ ↦ 0, ⟨by simp, fun _ ↦ IsAtom.zero m hm,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩, by simp⟩) zero_le

private lemma eHardyOneNorm_const_smul_le_of_ne_zero {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {c : ℂ}
    (hc : c ≠ 0) (f : Group m → ℂ) :
    eHardyOneNorm m hm (c • f) ≤ ‖c‖ₑ * eHardyOneNorm m hm f := by
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top)]
  refine le_sInf fun S ⟨lam, a, hdecomp, hS⟩ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top), mul_comm, hS,
    ← ENNReal.tsum_mul_left]
  exact sInf_le ⟨fun k ↦ c * lam k, a, hdecomp.const_smul c, by simp_rw [eNorm_mul]⟩

/-- Symmetry under negation: `eHardyOneNorm m hm (-f) = eHardyOneNorm m hm f`. -/
@[simp]
theorem eHardyOneNorm_neg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) :
    eHardyOneNorm m hm (-f) = eHardyOneNorm m hm f := by
  refine le_antisymm ?_ ?_
  · rw [show (-f) = (-1 : ℂ) • f from (neg_one_smul ℂ f).symm]
    simpa using eHardyOneNorm_const_smul_le_of_ne_zero (c := (-1 : ℂ)) (by norm_num) f
  · conv_lhs => rw [show f = (-1 : ℂ) • (-f) by simp]
    simpa using eHardyOneNorm_const_smul_le_of_ne_zero (c := (-1 : ℂ)) (by norm_num) (-f)

/-- Complex scalar homogeneity: `eHardyOneNorm m hm (c • f) = ‖c‖ₑ * eHardyOneNorm m hm f`. -/
@[simp]
theorem eHardyOneNorm_const_smul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (c : ℂ) (f : Group m → ℂ) :
    eHardyOneNorm m hm (c • f) = ‖c‖ₑ * eHardyOneNorm m hm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (eHardyOneNorm_const_smul_le_of_ne_zero hc f) ?_
    have hinv := eHardyOneNorm_const_smul_le_of_ne_zero (m := m) (hm := hm)
      (inv_ne_zero hc) (c • f)
    rwa [inv_smul_smul₀ hc, eNorm_inv hc, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl (eNorm_ne_zero.2 hc)) (.inl eNorm_ne_top), mul_comm] at hinv

/-- Subadditivity (triangle inequality) of `eHardyOneNorm`. -/
theorem eHardyOneNorm_add_le (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f g : Group m → ℂ) :
    eHardyOneNorm m hm (f + g) ≤ eHardyOneNorm m hm f + eHardyOneNorm m hm g := by
  rw [eHardyOneNorm_def, eHardyOneNorm_def, eHardyOneNorm_def, ENNReal.sInf_add]
  refine le_iInf₂ fun S₁ ⟨lam₁, a₁, hf, hS₁⟩ ↦ ?_
  rw [ENNReal.add_sInf]; refine le_iInf₂ fun S₂ ⟨lam₂, a₂, hg, hS₂⟩ ↦ ?_
  let lam : ℕ → ℂ := fun n ↦ if n % 2 = 0 then lam₁ (n / 2) else lam₂ (n / 2)
  let a : ℕ → Group m → ℂ := fun n ↦ if n % 2 = 0 then a₁ (n / 2) else a₂ (n / 2)
  have hlam_even (k : ℕ) : lam (2 * k) = lam₁ k := by
    simp [lam, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have hlam_odd (k : ℕ) : lam (2 * k + 1) = lam₂ k := by
    simp [lam, show (2 * k + 1) / 2 = k by omega]
  have ha_even (k : ℕ) : a (2 * k) = a₁ k := by
    simp [a, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have ha_odd (k : ℕ) : a (2 * k + 1) = a₂ k := by simp [a, show (2 * k + 1) / 2 = k by omega]
  have hsum_lam : Summable (fun n ↦ ‖lam n‖) :=
    Summable.even_add_odd (by simpa only [hlam_even] using hf.1)
      (by simpa only [hlam_odd] using hg.1)
  have hatom : ∀ n, IsAtom m hm (a n) := fun n ↦ by
    dsimp [a]; split_ifs <;> [exact hf.2.1 _; exact hg.2.1 _]
  have hae : f + g =ᵐ[haarMeasure m hm] fun x ↦ ∑' n, lam n * a n x := by
    filter_upwards [hf.2.2, hg.2.2, hf.summable_ae, hg.summable_ae] with x hfx hgx hs₁ hs₂
    simp only [Pi.add_apply, hfx, hgx]
    rw [← tsum_even_add_odd (f := fun n ↦ lam n * a n x)
      (by simpa only [hlam_even, ha_even] using hs₁) (by simpa only [hlam_odd, ha_odd] using hs₂)]
    simp_rw [hlam_even, ha_even, hlam_odd, ha_odd]
  refine sInf_le ⟨lam, a, ⟨hsum_lam, hatom, hae⟩, ?_⟩
  rw [hS₁, hS₂, ← tsum_even_add_odd (f := fun n ↦ ‖lam n‖ₑ)
    CompleteLattice.summable CompleteLattice.summable]
  simp_rw [hlam_even, hlam_odd]

/-- Closure of `MemHardyOne` under addition. -/
theorem MemHardyOne.add {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m → ℂ}
    (hf : MemHardyOne m hm f) (hg : MemHardyOne m hm g) : MemHardyOne m hm (f + g) := by
  rw [← eHardyOneNorm_lt_top_iff] at hf hg ⊢
  exact (eHardyOneNorm_add_le m hm f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)

/-- Closure of `MemHardyOne` under subtraction. -/
theorem MemHardyOne.sub {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f g : Group m → ℂ}
    (hf : MemHardyOne m hm f) (hg : MemHardyOne m hm g) : MemHardyOne m hm (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma exists_decomp_tsum_le_add {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {f : Group m → ℂ}
    (hf : eHardyOneNorm m hm f < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ), IsHardyDecomp m hm f lam a ∧
      ∑' k, ‖lam k‖ₑ ≤ eHardyOneNorm m hm f + ε := by
  have hlt : eHardyOneNorm m hm f < eHardyOneNorm m hm f + ε :=
    ENNReal.lt_add_right hf.ne hε.ne'
  rw [eHardyOneNorm_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨lam, a, hdec, rfl⟩, hle⟩ := hlt
  exact ⟨lam, a, hdec, hle.le⟩

private lemma ennreal_le_of_forall_pos_add {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → a ≤ b + ε) : a ≤ b := by
  by_contra hgt
  rw [not_le] at hgt
  rcases eq_or_ne a ∞ with rfl | ha
  · exact (ENNReal.add_lt_top.2 ⟨hb.lt_top, ENNReal.one_lt_top⟩).not_ge
      (h 1 one_pos ENNReal.one_ne_top)
  · have hpos : 0 < a - b := tsub_pos_of_lt hgt
    have hlt_sub : (a - b) / 2 < a - b :=
      ENNReal.half_lt_self hpos.ne' (tsub_le_self.trans_lt ha.lt_top).ne
    have hε0 : 0 < (a - b) / 2 := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
    have hεtop : (a - b) / 2 ≠ ∞ :=
      ((hlt_sub.le.trans tsub_le_self).trans_lt ha.lt_top).ne
    have hle := h ((a - b) / 2) hε0 hεtop
    have hlt' : b + (a - b) / 2 < a := by
      calc b + (a - b) / 2 < b + (a - b) := ENNReal.add_lt_add_left hb hlt_sub
        _ = a := add_tsub_cancel_of_le hgt.le
    exact hlt'.not_ge hle

/-- Countable `ℓ¹`-series completeness of `MemHardyOne`: if `∑' n, eHardyOneNorm m hm (f n) < ∞`
and `g =ᵐ[haarMeasure m hm] fun x ↦ ∑' n, f n x`, then `MemHardyOne m hm g` and
`eHardyOneNorm m hm g ≤ ∑' n, eHardyOneNorm m hm (f n)`. -/
theorem memHardyOne_tsum_of_summable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {f : ℕ → Group m → ℂ} {g : Group m → ℂ}
    (hsum : ∑' n, eHardyOneNorm m hm (f n) < ∞)
    (hg : g =ᵐ[haarMeasure m hm] fun x ↦ ∑' n, f n x) :
    MemHardyOne m hm g ∧ eHardyOneNorm m hm g ≤ ∑' n, eHardyOneNorm m hm (f n) := by
  let μ := haarMeasure m hm
  have hfn_lt : ∀ n, eHardyOneNorm m hm (f n) < ∞ := fun n ↦
    (le_tsum (fun k ↦ eHardyOneNorm m hm (f k)) n).trans_lt hsum
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      MemHardyOne m hm g ∧
        eHardyOneNorm m hm g ≤ (∑' n, eHardyOneNorm m hm (f n)) + ε := by
    intro ε hε hε_top
    have hεn_pos : ∀ n : ℕ, 0 < ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦
      ENNReal.mul_pos hε.ne' (ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) _)
    have hchoice : ∀ n, ∃ (lam : ℕ → ℂ) (a : ℕ → Group m → ℂ),
        IsHardyDecomp m hm (f n) lam a ∧
          ∑' k, ‖lam k‖ₑ ≤ eHardyOneNorm m hm (f n) + ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      fun n ↦ exists_decomp_tsum_le_add (hfn_lt n) (hεn_pos n)
    choose lam a hdec hcost using hchoice
    let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
    let lam' : ℕ → ℂ := fun p ↦ lam (e.symm p).1 (e.symm p).2
    let a' : ℕ → Group m → ℂ := fun p ↦ a (e.symm p).1 (e.symm p).2
    have htsum_eq : ∑' p, ‖lam' p‖ₑ = ∑' n, ∑' k, ‖lam n k‖ₑ := by
      rw [← e.tsum_eq (fun p ↦ ‖lam' p‖ₑ)]
      simpa only [lam', e.symm_apply_apply] using tsum_prod (f := fun n k ↦ ‖lam n k‖ₑ)
    have htsum_le : ∑' p, ‖lam' p‖ₑ ≤ (∑' n, eHardyOneNorm m hm (f n)) + ε := by
      rw [htsum_eq]
      calc ∑' n, ∑' k, ‖lam n k‖ₑ
          ≤ ∑' n, (eHardyOneNorm m hm (f n) + ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :=
            _root_.tsum_le_tsum hcost
        _ = (∑' n, eHardyOneNorm m hm (f n)) + ∑' n, ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
            tsum_add
        _ = (∑' n, eHardyOneNorm m hm (f n)) + ε := by
            congr 1
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
              ENNReal.one_sub_inv_two, inv_inv,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    have htsum_ne_top : ∑' p, ‖lam' p‖ₑ ≠ ∞ :=
      (htsum_le.trans_lt (ENNReal.add_lt_top.2 ⟨hsum, hε_top.lt_top⟩)).ne
    have hlam'_sum : Summable fun p ↦ ‖lam' p‖ := summable_norm_of_tsum_enorm_ne_top htsum_ne_top
    have ha'_atom : ∀ p, IsAtom m hm (a' p) := fun p ↦ (hdec _).2.1 _
    have htsum_eLp_ne_top : ∑' p, eLpNorm (fun x ↦ lam' p * a' p x) 1 μ ≠ ∞ := by
      refine ne_top_of_le_ne_top htsum_ne_top (_root_.tsum_le_tsum fun p ↦ ?_)
      rw [show (fun x ↦ lam' p * a' p x) = lam' p • a' p from rfl, eLpNorm_const_smul]
      exact mul_le_of_le_one_right zero_le (ha'_atom p).eLpNorm_one_le
    have hae_sum_p : ∀ᵐ x ∂μ, Summable fun p ↦ lam' p * a' p x := by
      filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl htsum_eLp_ne_top]
        with x hx using hx.of_norm
    have hae_all_f : ∀ᵐ x ∂μ, ∀ n, f n x = ∑' k, lam n k * a n k x :=
      ae_all_iff.2 fun n ↦ (hdec n).2.2
    have hae_all_sum : ∀ᵐ x ∂μ, ∀ n, Summable fun k ↦ lam n k * a n k x :=
      ae_all_iff.2 fun n ↦ (hdec n).summable_ae
    have hae_g : g =ᵐ[μ] fun x ↦ ∑' p, lam' p * a' p x := by
      filter_upwards [hg, hae_sum_p, hae_all_f, hae_all_sum] with x hgx hsm hf_eq hsk
      rw [hgx, ← e.tsum_eq (fun p ↦ lam' p * a' p x)]
      have hprod_sum : Summable (fun q : ℕ × ℕ ↦ lam q.1 q.2 * a q.1 q.2 x) := by
        simpa only [Function.comp_def, lam', a', e.symm_apply_apply] using
          (e.summable_iff (f := fun p ↦ lam' p * a' p x)).2 hsm
      have hprod_eq : (∑' q : ℕ × ℕ, lam q.1 q.2 * a q.1 q.2 x) =
          ∑' n, ∑' k, lam n k * a n k x := hprod_sum.tsum_prod' hsk
      simp only [lam', a', e.symm_apply_apply]
      rw [hprod_eq]
      exact tsum_congr hf_eq
    have hdec_g : IsHardyDecomp m hm g lam' a' := ⟨hlam'_sum, ha'_atom, hae_g⟩
    exact ⟨⟨lam', a', hdec_g⟩, hdec_g.eHardyOneNorm_le.trans htsum_le⟩
  exact ⟨(hbound 1 one_pos ENNReal.one_ne_top).1,
    ennreal_le_of_forall_pos_add hsum.ne fun ε hε hε_top ↦ (hbound ε hε hε_top).2⟩

/-- Radix-scale partial sum `S_{M_k}` preserves complex atomic decompositions termwise. -/
theorem IsHardyDecomp.partialSum_radix {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ)
    {f : Group m → ℂ} {lam : ℕ → ℂ} {a : ℕ → Group m → ℂ}
    (h : IsHardyDecomp m hm f lam a) :
    IsHardyDecomp m hm (partialSum m hm (radix m k) f) lam
      (fun j ↦ partialSum m hm (radix m k) (a j)) := by
  let μ := haarMeasure m hm
  have hg_int : ∀ j, Integrable (fun x ↦ lam j * a j x) μ :=
    fun j ↦ (h.2.1 j).integrable.const_mul (lam j)
  have hg_sum : Summable fun j ↦ ∫ x, ‖lam j * a j x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) h.1
    simp only [norm_mul, integral_const_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.2.1 j).integral_norm_le_one
  have hcoeff : ∀ r, fourierCoeff m hm f r = ∑' j, lam j * fourierCoeff m hm (a j) r := by
    intro r
    rw [fourierCoeff_congr_ae hm h.2.2 r, fourierCoeff_tsum hm hg_int hg_sum r]
    exact tsum_congr fun j ↦ fourierCoeff_smul m hm (lam j) (a j) r
  have hcoeff_sum : ∀ r, Summable fun j ↦ lam j * fourierCoeff m hm (a j) r := by
    intro r
    refine Summable.of_norm_bounded h.1 fun j ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((norm_fourierCoeff_le m hm (a j) r).trans (h.2.1 j).integral_norm_le_one)
  refine ⟨h.1, fun j ↦ (h.2.1 j).partialSum_radix hm k,
    Filter.EventuallyEq.of_eq (funext fun x ↦ ?_)⟩
  rw [partialSum_def]
  have hterm : ∀ r ∈ Finset.range (radix m k),
      fourierCoeff m hm f r * vilenkinFun m r x =
        ∑' j, (lam j * fourierCoeff m hm (a j) r) * vilenkinFun m r x := fun r _ ↦ by
    rw [hcoeff r, (hcoeff_sum r).tsum_mul_right]
  have hsum_r : ∀ r ∈ Finset.range (radix m k),
      Summable fun j ↦ (lam j * fourierCoeff m hm (a j) r) * vilenkinFun m r x :=
    fun r _ ↦ (hcoeff_sum r).mul_right (vilenkinFun m r x)
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum hsum_r]
  refine tsum_congr fun j ↦ ?_
  dsimp only
  rw [partialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Every radix-scale partial sum `S_{M_k} f` of `f ∈ MemHardyOne m hm` lies in
`MemHardyOne m hm`. -/
theorem partialSum_radix_memHardyOne {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ) {f : Group m → ℂ}
    (hf : MemHardyOne m hm f) :
    MemHardyOne m hm (partialSum m hm (radix m k) f) :=
  let ⟨lam, a, h⟩ := hf
  ⟨lam, fun j ↦ partialSum m hm (radix m k) (a j), h.partialSum_radix k⟩

/-- Unconditional contraction `eHardyOneNorm m hm (S_{M_k} f) ≤ eHardyOneNorm m hm f`. -/
theorem eHardyOneNorm_partialSum_radix_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ)
    (f : Group m → ℂ) :
    eHardyOneNorm m hm (partialSum m hm (radix m k) f) ≤ eHardyOneNorm m hm f :=
  le_sInf fun _ ⟨_, _, hdec, hS⟩ ↦ hS ▸ (hdec.partialSum_radix k).eHardyOneNorm_le

/-! ### Section 4: The complex Banach space `HardyOne m hm` (`def:vilenkin-hardy-space`,
`thm:vilenkin-hardy-props`) -/

/-- The Vilenkin atomic Hardy Banach space `H_1(G_m)`, realized as the subspace of
`Lp ℂ 1 (haarMeasure m hm)` consisting of `L¹` equivalence classes whose representatives belong to
`MemHardyOne m hm`, equipped with the atomic norm `‖f‖ = (eHardyOneNorm m hm f.toLp).toReal`. -/
structure HardyOne (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) where
  /-- The underlying `L¹` equivalence class. -/
  toLp : Lp ℂ 1 (haarMeasure m hm)
  /-- Membership of the `L¹` representative in `MemHardyOne m hm`. -/
  mem : MemHardyOne m hm (toLp : Group m → ℂ)

namespace HardyOne
variable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}

/-- Extensionality for `HardyOne m hm` via the underlying `L¹` element. -/
@[ext] theorem ext {f g : HardyOne m hm} (h : f.toLp = g.toLp) : f = g := by cases f; cases g; congr

/-- Construct an element of `HardyOne m hm` from a function satisfying `MemHardyOne m hm`. -/
noncomputable def ofMem {f : Group m → ℂ} (hf : MemHardyOne m hm f) : HardyOne m hm :=
  ⟨(memLp_one_iff_integrable.2 hf.integrable).toLp f,
    hf.congr_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hf.integrable)).symm⟩

/-- Almost-everywhere equality between `(ofMem hf).toLp` and `f`. -/
theorem coeFn_ofMem {f : Group m → ℂ} (hf : MemHardyOne m hm f) :
    ((ofMem hf).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm] f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hf.integrable)

/-- Construct an element of `HardyOne m hm` from a Vilenkin atom. -/
noncomputable def ofAtom {a : Group m → ℂ} (ha : IsAtom m hm a) : HardyOne m hm :=
  ofMem ha.memHardyOne

/-- Almost-everywhere equality between `(ofAtom ha).toLp` and `a`. -/
theorem coeFn_ofAtom {a : Group m → ℂ} (ha : IsAtom m hm a) :
    ((ofAtom ha).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm] a := coeFn_ofMem ha.memHardyOne

noncomputable instance : Zero (HardyOne m hm) :=
  ⟨⟨0, (memHardyOne_zero m hm).congr_ae (Lp.coeFn_zero ℂ 1 (haarMeasure m hm)).symm⟩⟩

noncomputable instance : Add (HardyOne m hm) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, (f.mem.add g.mem).congr_ae (Lp.coeFn_add f.toLp g.toLp).symm⟩⟩

noncomputable instance : Neg (HardyOne m hm) :=
  ⟨fun f ↦ ⟨-f.toLp, f.mem.neg.congr_ae (Lp.coeFn_neg f.toLp).symm⟩⟩

noncomputable instance : Sub (HardyOne m hm) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, (f.mem.sub g.mem).congr_ae (Lp.coeFn_sub f.toLp g.toLp).symm⟩⟩

noncomputable instance : SMul ℂ (HardyOne m hm) :=
  ⟨fun c f ↦ ⟨c • f.toLp, (f.mem.const_smul c).congr_ae (Lp.coeFn_smul c f.toLp).symm⟩⟩

noncomputable instance : SMul ℝ (HardyOne m hm) := ⟨fun c f ↦ (c : ℂ) • f⟩

@[simp] theorem toLp_zero : (0 : HardyOne m hm).toLp = 0 := rfl

@[simp] theorem toLp_add (f g : HardyOne m hm) : (f + g).toLp = f.toLp + g.toLp := rfl

@[simp] theorem toLp_neg (f : HardyOne m hm) : (-f).toLp = -f.toLp := rfl

@[simp] theorem toLp_sub (f g : HardyOne m hm) : (f - g).toLp = f.toLp - g.toLp := rfl

@[simp] theorem toLp_smul (c : ℂ) (f : HardyOne m hm) : (c • f).toLp = c • f.toLp := rfl

@[simp] theorem toLp_real_smul (c : ℝ) (f : HardyOne m hm) : (c • f).toLp = c • f.toLp := by
  change ((c : ℂ) • f).toLp = c • f.toLp
  rw [toLp_smul, ← smul_one_smul ℂ c f.toLp, Complex.real_smul, mul_one]

noncomputable instance : IsScalarTower ℝ ℂ (HardyOne m hm) where
  smul_assoc r c f := by
    refine HardyOne.ext ?_
    simp only [toLp_real_smul, toLp_smul, smul_assoc]

noncomputable instance : AddCommGroup (HardyOne m hm) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

noncomputable instance : Module ℂ (HardyOne m hm) where
  one_smul _ := ext (one_smul ℂ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℂ _)

noncomputable instance : Norm (HardyOne m hm) :=
  ⟨fun f ↦ (eHardyOneNorm m hm (f.toLp : Group m → ℂ)).toReal⟩

/-- Definitional formula for the atomic Hardy norm on `HardyOne m hm`. -/
theorem norm_def (f : HardyOne m hm) :
    ‖f‖ = (eHardyOneNorm m hm (f.toLp : Group m → ℂ)).toReal := rfl

/-- Extended-nonnegative-real equality `ENNReal.ofReal ‖f‖ = eHardyOneNorm m hm f.toLp`. -/
theorem ofReal_norm_eq (f : HardyOne m hm) :
    ENNReal.ofReal ‖f‖ = eHardyOneNorm m hm (f.toLp : Group m → ℂ) :=
  ENNReal.ofReal_toReal (eHardyOneNorm_lt_top_iff.2 f.mem).ne

/-- Norm evaluation of `HardyOne.ofMem hf`. -/
theorem norm_ofMem {f : Group m → ℂ} (hf : MemHardyOne m hm f) :
    ‖ofMem hf‖ = (eHardyOneNorm m hm f).toReal := by
  rw [norm_def, eHardyOneNorm_congr_ae (coeFn_ofMem hf)]

/-- Every Vilenkin atom has `HardyOne` norm at most `1`. -/
theorem norm_ofAtom_le {a : Group m → ℂ} (ha : IsAtom m hm a) : ‖ofAtom ha‖ ≤ 1 := by
  rw [ofAtom, norm_ofMem]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top ha.eHardyOneNorm_le_one).trans_eq ENNReal.toReal_one

/-- `L¹` norm bound `‖f.toLp‖ ≤ ‖f‖` for `f : HardyOne m hm`. -/
theorem norm_toLp_le (f : HardyOne m hm) : ‖f.toLp‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, norm_def]
  exact ENNReal.toReal_mono (eHardyOneNorm_lt_top_iff.2 f.mem).ne
    (eLpNorm_one_le_eHardyOneNorm m hm _)

private lemma norm_add_le_aux (f g : HardyOne m hm) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, toLp_add,
    eHardyOneNorm_congr_ae (Lp.coeFn_add f.toLp g.toLp)]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(eHardyOneNorm_lt_top_iff.2 f.mem).ne,
      (eHardyOneNorm_lt_top_iff.2 g.mem).ne⟩)
    (eHardyOneNorm_add_le m hm _ _)).trans_eq
    (ENNReal.toReal_add (eHardyOneNorm_lt_top_iff.2 f.mem).ne
      (eHardyOneNorm_lt_top_iff.2 g.mem).ne)

noncomputable instance : NormedAddCommGroup (HardyOne m hm) where
  dist f g := ‖f - g‖
  dist_self f := by
    rw [sub_self, norm_def, toLp_zero,
      eHardyOneNorm_congr_ae (Lp.coeFn_zero ℂ 1 (haarMeasure m hm)),
      eHardyOneNorm_zero, ENNReal.toReal_zero]
  dist_comm f g := by
    have h : g - f = -(f - g) := (neg_sub f g).symm
    rw [h, norm_def, norm_def, toLp_neg, eHardyOneNorm_congr_ae (Lp.coeFn_neg _),
      eHardyOneNorm_neg]
  dist_triangle f g h := by
    have heq : f - h = (f - g) + (g - h) := by abel
    rw [heq]; exact norm_add_le_aux _ _
  dist_eq x y := by
    have h : -x + y = -(x - y) := by abel
    rw [h, norm_def, norm_def, toLp_neg, eHardyOneNorm_congr_ae (Lp.coeFn_neg _),
      eHardyOneNorm_neg]
  eq_of_dist_eq_zero := fun {f g} h0 ↦ by
    have hlp : ‖(f - g).toLp‖ ≤ 0 := h0 ▸ norm_toLp_le (f - g)
    have hz : (f - g).toLp = 0 := norm_eq_zero.1 (le_antisymm hlp (norm_nonneg _))
    rw [toLp_sub, sub_eq_zero] at hz
    exact ext hz

noncomputable instance : NormedSpace ℂ (HardyOne m hm) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toLp_smul, eHardyOneNorm_congr_ae (Lp.coeFn_smul c f.toLp),
      eHardyOneNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg c)]

section Operators

/-- Continuous linear inclusion `HardyOne m hm →L[ℂ] Lp ℂ 1 (haarMeasure m hm)` of operator norm
at most `1`. -/
noncomputable def toLpCLM (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    HardyOne m hm →L[ℂ] Lp ℂ 1 (haarMeasure m hm) :=
  LinearMap.mkContinuous
    { toFun := HardyOne.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using norm_toLp_le f)

@[simp]
theorem toLpCLM_apply {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (f : HardyOne m hm) :
    toLpCLM m hm f = f.toLp := rfl

omit m hm in
private lemma completeSpace_hardyOne_aux (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    CompleteSpace (HardyOne m hm) := by
  let μ := haarMeasure m hm
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun f hf ↦ ?_
  have hsum_en : (∑' n, eHardyOneNorm m hm ((f n).toLp : Group m → ℂ)) < ∞ := by
    have heq : (fun n ↦ eHardyOneNorm m hm ((f n).toLp : Group m → ℂ)) =
        fun n ↦ ENNReal.ofReal ‖f n‖ := funext fun n ↦ (ofReal_norm_eq (f n)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg (f n)) hf]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hg_mem, _⟩ := memHardyOne_tsum_of_summable hsum_en EventuallyEq.rfl
  let S : HardyOne m hm := ofMem hg_mem
  refine ⟨S, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N ↦ ∑' n, ‖f (n + N)‖) atTop (𝓝 0) := by
    have h1 := hf.hasSum.tendsto_sum_nat.const_sub (∑' n, ‖f n‖)
    rw [sub_self] at h1
    refine h1.congr fun N ↦ ?_
    linarith [hf.sum_add_tsum_nat_add N]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have htsum_ae : ∀ᵐ x ∂μ, Summable (fun n ↦ (f n).toLp x) :=
    (summable_norm_of_tsum_eLpNorm_ne_top le_rfl (ne_top_of_le_ne_top hsum_en.ne
      (_root_.tsum_le_tsum fun n ↦ eLpNorm_one_le_eHardyOneNorm m hm _))).mono
      fun _ hx ↦ hx.of_norm
  have hfin_ae : ∀ k, ((∑ i ∈ Finset.range k, f i).toLp : Group m → ℂ) =ᵐ[μ]
      ∑ i ∈ Finset.range k, ((f i).toLp : Group m → ℂ) := by
    intro k; induction k with
    | zero => simpa using Lp.coeFn_zero ℂ 1 μ
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, toLp_add]
      filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range k, f i).toLp (f k).toLp, ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply]
  have hsub_ae : ((S - ∑ i ∈ Finset.range N, f i).toLp : Group m → ℂ) =ᵐ[μ]
      fun x ↦ ∑' n, (f (n + N)).toLp x := by
    filter_upwards [Lp.coeFn_sub S.toLp (∑ i ∈ Finset.range N, f i).toLp, coeFn_ofMem hg_mem,
      hfin_ae N, htsum_ae] with x hsub hS hsum hsm
    change (S.toLp - (∑ i ∈ Finset.range N, f i).toLp : Lp ℂ 1 μ) x = _
    rw [hsub, Pi.sub_apply, hS, hsum, Finset.sum_apply, ← hsm.sum_add_tsum_nat_add N]
    abel
  have htail_en : (∑' n, eHardyOneNorm m hm ((f (n + N)).toLp : Group m → ℂ)) < ∞ := by
    have heq : (fun n ↦ eHardyOneNorm m hm ((f (n + N)).toLp : Group m → ℂ)) =
        fun n ↦ ENNReal.ofReal ‖f (n + N)‖ := funext fun n ↦ (ofReal_norm_eq (f (n + N))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _)
      ((summable_nat_add_iff N).2 hf)]
    exact ENNReal.ofReal_lt_top
  have hnorm_le : ‖S - ∑ i ∈ Finset.range N, f i‖ ≤ ∑' n, ‖f (n + N)‖ := by
    rw [norm_def, eHardyOneNorm_congr_ae hsub_ae]
    have hle := (memHardyOne_tsum_of_summable htail_en EventuallyEq.rfl).2
    have heq : (∑' n, eHardyOneNorm m hm ((f (n + N)).toLp : Group m → ℂ)) =
        ENNReal.ofReal (∑' n, ‖f (n + N)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) ((summable_nat_add_iff N).2 hf)]
      exact tsum_congr fun n ↦ (ofReal_norm_eq (f (n + N))).symm
    rw [heq] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ norm_nonneg _))
  rw [dist_comm, dist_eq_norm]
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ norm_nonneg _)] at hlt
  exact hnorm_le.trans_lt hlt

end Operators

/-- Completeness of `HardyOne m hm` (complex Banach space structure). -/
theorem completeSpace_hardyOne (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    CompleteSpace (HardyOne m hm) :=
  completeSpace_hardyOne_aux m hm

noncomputable instance : CompleteSpace (HardyOne m hm) :=
  completeSpace_hardyOne m hm

/-- Series completeness on `HardyOne m hm`: any norm-summable sequence `(f_n)` sums in
`HardyOne m hm` and in `L¹(G_m)` to `∑' n, f n` with `‖∑' n, f n‖ ≤ ∑' n, ‖f n‖`. -/
theorem tsum_of_summable {f : ℕ → HardyOne m hm} (hf : Summable fun n ↦ ‖f n‖) :
    HasSum f (∑' n, f n) ∧ HasSum (fun n ↦ (f n).toLp) (∑' n, f n).toLp ∧
      ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := by
  have hf_sum : Summable f := Summable.of_norm hf
  refine ⟨hf_sum.hasSum, (toLpCLM m hm).hasSum hf_sum.hasSum, norm_tsum_le_tsum_norm hf⟩

end HardyOne

namespace HardyOne

/-- Continuous linear radix-scale partial-sum operator `S_{M_k} : HardyOne m hm →L[ℂ] HardyOne m hm`
of operator norm at most `1`. -/
noncomputable def partialSumRadix (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    HardyOne m hm →L[ℂ] HardyOne m hm :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ofMem (partialSum_radix_memHardyOne k f.mem)
       map_add' := fun f g ↦ by
         refine HardyOne.ext (Lp.ext ?_)
         have h1 := coeFn_ofMem (partialSum_radix_memHardyOne k (f + g).mem)
         have h2 := coeFn_ofMem (partialSum_radix_memHardyOne k f.mem)
         have h3 := coeFn_ofMem (partialSum_radix_memHardyOne k g.mem)
         have hadd := Lp.coeFn_add (ofMem (partialSum_radix_memHardyOne k f.mem)).toLp
           (ofMem (partialSum_radix_memHardyOne k g.mem)).toLp
         have hfg : ((f + g).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm]
             fun y ↦ (f.toLp : Group m → ℂ) y + (g.toLp : Group m → ℂ) y :=
           Lp.coeFn_add f.toLp g.toLp
         filter_upwards [h1, h2, h3, hadd] with x hx1 hx2 hx3 hxadd
         change ((ofMem (partialSum_radix_memHardyOne k (f + g).mem)).toLp : Group m → ℂ) x =
           ((ofMem (partialSum_radix_memHardyOne k f.mem)).toLp +
             (ofMem (partialSum_radix_memHardyOne k g.mem)).toLp : Lp ℂ 1 (haarMeasure m hm)) x
         rw [hx1, hxadd, Pi.add_apply, hx2, hx3,
           partialSum_congr_ae hm (radix m k) hfg x]
         exact partialSum_add hm (radix m k)
           (L1.integrable_coeFn f.toLp) (L1.integrable_coeFn g.toLp) x
       map_smul' := fun c f ↦ by
         refine HardyOne.ext (Lp.ext ?_)
         have h1 := coeFn_ofMem (partialSum_radix_memHardyOne k (c • f).mem)
         have h2 := coeFn_ofMem (partialSum_radix_memHardyOne k f.mem)
         have hsmul := Lp.coeFn_smul c (ofMem (partialSum_radix_memHardyOne k f.mem)).toLp
         have hcf : ((c • f).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm]
             c • (f.toLp : Group m → ℂ) := Lp.coeFn_smul c f.toLp
         filter_upwards [h1, h2, hsmul] with x hx1 hx2 hxsmul
         simp only [RingHom.id_apply]
         change ((ofMem (partialSum_radix_memHardyOne k (c • f).mem)).toLp : Group m → ℂ) x =
           (c • (ofMem (partialSum_radix_memHardyOne k f.mem)).toLp :
             Lp ℂ 1 (haarMeasure m hm)) x
         rw [hx1, hxsmul, Pi.smul_apply, smul_eq_mul, hx2,
           partialSum_congr_ae hm (radix m k) hcf x]
         exact partialSum_smul m hm (radix m k) c f.toLp x } :
      HardyOne m hm →ₗ[ℂ] HardyOne m hm)
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_ofMem (partialSum_radix_memHardyOne k f.mem), norm_def]
      exact ENNReal.toReal_mono (eHardyOneNorm_lt_top_iff.2 f.mem).ne
        (eHardyOneNorm_partialSum_radix_le k _)

/-- Application formula for `HardyOne.partialSumRadix`. -/
@[simp]
theorem partialSumRadix_apply {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ) (f : HardyOne m hm) :
    partialSumRadix m hm k f = ofMem (partialSum_radix_memHardyOne k f.mem) := rfl

/-- Almost-everywhere evaluation of `HardyOne.partialSumRadix`. -/
theorem coeFn_partialSumRadix {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ) (f : HardyOne m hm) :
    ((partialSumRadix m hm k f).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm]
      partialSum m hm (radix m k) (f.toLp : Group m → ℂ) := by
  rw [partialSumRadix_apply]
  exact coeFn_ofMem (partialSum_radix_memHardyOne k f.mem)

/-- Contraction bound `‖partialSumRadix m hm k f‖ ≤ ‖f‖`. -/
theorem norm_partialSumRadix_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ) (f : HardyOne m hm) :
    ‖partialSumRadix m hm k f‖ ≤ ‖f‖ := by
  rw [partialSumRadix_apply, norm_ofMem (partialSum_radix_memHardyOne k f.mem), norm_def]
  exact ENNReal.toReal_mono (eHardyOneNorm_lt_top_iff.2 f.mem).ne
    (eHardyOneNorm_partialSum_radix_le k _)

/-- Operator norm bound `‖partialSumRadix m hm k‖ ≤ 1`. -/
theorem opNorm_partialSumRadix_le (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    ‖partialSumRadix m hm k‖ ≤ 1 :=
  (partialSumRadix m hm k).opNorm_le_bound zero_le_one fun f ↦
    (norm_partialSumRadix_le k f).trans_eq (one_mul _).symm

/-- `L¹` contraction bound `‖(partialSumRadix m hm k f).toLp‖ ≤ ‖f‖`. -/
theorem norm_toLp_partialSumRadix_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (k : ℕ)
    (f : HardyOne m hm) : ‖(partialSumRadix m hm k f).toLp‖ ≤ ‖f‖ :=
  (norm_toLp_le _).trans (norm_partialSumRadix_le k f)

/-! ### Section 5: Non-vacuity witnesses in `HardyOne m hm` -/

private lemma norm_toLp_eq_one_of_ae_norm_eq_one {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    (f : HardyOne m hm) (hae : ∀ᵐ x ∂haarMeasure m hm, ‖(f.toLp : Group m → ℂ) x‖ = 1) :
    ‖f.toLp‖ = 1 := by
  rw [L1.norm_eq_integral_norm, integral_congr_ae hae, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- The constant function `1` as an element of `HardyOne m hm`. -/
noncomputable def constOne (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : HardyOne m hm :=
  ofAtom (IsAtom.const_one m hm)

/-- Almost-everywhere evaluation of `HardyOne.constOne`. -/
theorem coeFn_constOne (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    ((constOne m hm).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm] fun _ ↦ 1 :=
  coeFn_ofAtom (IsAtom.const_one m hm)

/-- Exact Hardy norm `‖HardyOne.constOne m hm‖ = 1`. -/
theorem norm_constOne (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : ‖constOne m hm‖ = 1 := by
  refine le_antisymm (norm_ofAtom_le (IsAtom.const_one m hm)) ?_
  have h1 : ‖(constOne m hm).toLp‖ = 1 :=
    norm_toLp_eq_one_of_ae_norm_eq_one _ ((coeFn_constOne m hm).mono fun _ hx ↦ by simp [hx])
  exact h1 ▸ norm_toLp_le (constOne m hm)

/-- The `0`-th generalized Rademacher character `r_0 = r_0 * D_{M_0}` as a nonzero unit-norm
element of `HardyOne m hm`. -/
noncomputable def rademacherZero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : HardyOne m hm :=
  ofAtom (isAtom_rademacher_mul_dirichletKernel_radix m hm 0)

/-- Almost-everywhere evaluation of `HardyOne.rademacherZero` as `rademacher m 0`. -/
theorem coeFn_rademacherZero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    ((rademacherZero m hm).toLp : Group m → ℂ) =ᵐ[haarMeasure m hm] rademacher m 0 := by
  have heq : (fun x ↦ rademacher m 0 x * dirichletKernel m (radix m 0) x) = rademacher m 0 := by
    ext x; simp
  exact heq ▸ coeFn_ofAtom (isAtom_rademacher_mul_dirichletKernel_radix m hm 0)

/-- Non-triviality of `HardyOne.rademacherZero`: `rademacherZero m hm ≠ 0`. -/
theorem rademacherZero_ne_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : rademacherZero m hm ≠ 0 := by
  intro h0
  have hnorm : ‖(rademacherZero m hm).toLp‖ = 1 :=
    norm_toLp_eq_one_of_ae_norm_eq_one _
      ((coeFn_rademacherZero m hm).mono fun _ hx ↦ by rw [hx, norm_rademacher])
  rw [h0, toLp_zero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Exact Hardy norm `‖HardyOne.rademacherZero m hm‖ = 1`. -/
theorem norm_rademacherZero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : ‖rademacherZero m hm‖ = 1 := by
  refine le_antisymm (norm_ofAtom_le (isAtom_rademacher_mul_dirichletKernel_radix m hm 0)) ?_
  have h1 : ‖(rademacherZero m hm).toLp‖ = 1 :=
    norm_toLp_eq_one_of_ae_norm_eq_one _
      ((coeFn_rademacherZero m hm).mono fun _ hx ↦ by rw [hx, norm_rademacher])
  exact h1 ▸ norm_toLp_le (rademacherZero m hm)

end HardyOne

end Vilenkin
