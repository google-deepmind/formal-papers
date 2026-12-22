module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compact-Interval Stieltjes Generalized Right-Inverses and Revuz–Yor Time-Change Formulas

Compact-interval Revuz–Yor time-change theory (Revuz–Yor, Ch. 0, Lemma 4.8 and Prop. 4.9) for any
monotone function $A : \mathbb{R} \to \mathbb{R}$ on $[0, a]$ ($0 < a$, $0 < b$) with $A(0) = 0$,
$A(a) = b$, and right-continuity on $(0, a)$.

## Main declarations

- `MeasureTheory.IsCompactStieltjesOn`, `isCompactStieltjesOn_def`, `isCompactStieltjesOn_iff`:
  compact-interval Stieltjes predicate allowing endpoint jumps at $0$ and $a$.
- `MeasureTheory.clampedRightLim`, `MeasureTheory.clampedLeftLim`,
  `IsCompactStieltjesOn.toStieltjesFunction`, `IsCompactStieltjesOn.measure`,
  `IsCompactStieltjesOn.measure_Icc_compl_eq_zero`: clamped one-sided limits and canonical Stieltjes
  measure supported on $[0, a]$.
- `MeasureTheory.rightInvIcc`, `IsCompactStieltjesOn.continuousWithinAt_rightInvIcc_Ici_of_mem_Ioo`,
  `IsCompactStieltjesOn.continuousOn_rightInvIcc_Icc_iff_strictMonoOn`,
  `IsCompactStieltjesOn.le_clampedRightLim_rightInvIcc`,
  `IsCompactStieltjesOn.le_rightInvIcc_iff_clampedLeftLim_le`,
  `IsCompactStieltjesOn.le_apply_rightInvIcc_of_rightContinuous_zero_or_pos`,
  `IsCompactStieltjesOn.apply_rightInvIcc_eq_of_continuousWithinAt`,
  `IsCompactStieltjesOn.apply_eq_sInf_rightInvIcc_of_mem_Ioo`: generalized right-continuous inverse,
  continuity characterization, Galois bounds, and dual inversion.
- `IsCompactStieltjesOn.map_rightInvIcc_volume_Ioo`, `setLIntegral_rightInvIcc_eq`,
  `integrableOn_comp_rightInvIcc_iff`, `setIntegral_Icc_rightInvIcc_eq`,
  `setIntegral_Icc_subinterval_rightInvIcc_eq`, `setIntegral_Ioc_subinterval_rightInvIcc_eq`,
  `setIntegral_Ioo_subinterval_rightInvIcc_eq`, `setIntegral_Icc_rightInvIcc_of_endpoint_eq`:
  Lebesgue–Stieltjes pushforward and Revuz–Yor time-change formulas.
- `MeasureTheory.exists_isCompactStieltjesOn`, `exists_not_isCompactStieltjesOn`,
  `exists_isCompactStieltjesOn_apply_rightInvIcc_lt`,
  `exists_isCompactStieltjesOn_subinterval_integral_ne`: non-vacuity and sharpness witnesses.

## References

* Giovanni Fusco, Monica Motta, Richard Vinter, *Optimal impulsive control for time delay
  systems*, arXiv:2402.11591 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Compact-interval Stieltjes predicate and clamped one-sided limits -/

/-- `A : ℝ → ℝ` is a compact-interval Stieltjes function on `[0, a]` with increment `b` if
`0 < a`, `0 < b`, `A` is monotone on `[0, a]`, `A 0 = 0`, `A a = b`, and `A` is right-continuous
on `(0, a)`. Endpoint jumps at `0` and `a` are permitted. -/
def IsCompactStieltjesOn (A : ℝ → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ MonotoneOn A (Icc 0 a) ∧ A 0 = 0 ∧ A a = b ∧
    ∀ s ∈ Ioo 0 a, ContinuousWithinAt A (Ici s) s

theorem isCompactStieltjesOn_def (A : ℝ → ℝ) (a b : ℝ) :
    IsCompactStieltjesOn A a b = (0 < a ∧ 0 < b ∧ MonotoneOn A (Icc 0 a) ∧ A 0 = 0 ∧ A a = b ∧
      ∀ s ∈ Ioo 0 a, ContinuousWithinAt A (Ici s) s) := rfl

@[simp] theorem isCompactStieltjesOn_iff (A : ℝ → ℝ) (a b : ℝ) :
    IsCompactStieltjesOn A a b ↔ 0 < a ∧ 0 < b ∧ MonotoneOn A (Icc 0 a) ∧ A 0 = 0 ∧ A a = b ∧
      ∀ s ∈ Ioo 0 a, ContinuousWithinAt A (Ici s) s := Iff.rfl

/-- Clamped right-limit extension of `A` from `[0, a]` to `ℝ`: `0` on `(-∞, 0)`,
`Function.rightLim A t` on `[0, a)`, and `b` on `[a, ∞)`. -/
noncomputable def clampedRightLim (A : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < a then Function.rightLim A t else b

theorem clampedRightLim_def (A : ℝ → ℝ) (a b t : ℝ) :
    clampedRightLim A a b t =
      if t < 0 then 0 else if t < a then Function.rightLim A t else b := rfl

@[simp] theorem clampedRightLim_of_neg (A : ℝ → ℝ) (a b : ℝ) {t : ℝ} (ht : t < 0) :
    clampedRightLim A a b t = 0 := by simp [clampedRightLim_def, ht]

@[simp] theorem clampedRightLim_of_mem_Ico (A : ℝ → ℝ) (a b : ℝ) {t : ℝ} (ht : t ∈ Ico 0 a) :
    clampedRightLim A a b t = Function.rightLim A t := by
  simp [clampedRightLim_def, not_lt.mpr ht.1, ht.2]

@[simp] theorem clampedRightLim_of_ge (A : ℝ → ℝ) {a b t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    clampedRightLim A a b t = b := by
  simp [clampedRightLim_def, not_lt.mpr (ha.trans ht), not_lt.mpr ht]

/-- Clamped left-limit extension of `A` from `[0, a]` to `ℝ`: `0` on `(-∞, 0]`,
`Function.leftLim A t` on `(0, a]`, and `b` on `(a, ∞)`. -/
noncomputable def clampedLeftLim (A : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ a then Function.leftLim A t else b

theorem clampedLeftLim_def (A : ℝ → ℝ) (a b t : ℝ) :
    clampedLeftLim A a b t =
      if t ≤ 0 then 0 else if t ≤ a then Function.leftLim A t else b := rfl

@[simp] theorem clampedLeftLim_of_nonpos (A : ℝ → ℝ) (a b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    clampedLeftLim A a b t = 0 := by simp [clampedLeftLim_def, ht]

@[simp] theorem clampedLeftLim_of_mem_Ioc (A : ℝ → ℝ) (a b : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 a) :
    clampedLeftLim A a b t = Function.leftLim A t := by
  simp [clampedLeftLim_def, not_le.mpr ht.1, ht.2]

@[simp] theorem clampedLeftLim_of_gt (A : ℝ → ℝ) {a b t : ℝ} (ha : 0 ≤ a) (ht : a < t) :
    clampedLeftLim A a b t = b := by
  simp [clampedLeftLim_def, not_le.mpr (ha.trans_lt ht), not_le.mpr ht]

/-! ### Canonical Stieltjes function and Borel measure on `[0, a]` -/

section MeasureConstruction

variable {A : ℝ → ℝ} {a b : ℝ}

private noncomputable def clampExtension (A : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t < 0 then 0 else if t ≤ a then A t else b

private lemma clampExtension_of_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 a) :
    clampExtension A a b t = A t := by simp [clampExtension, not_lt.mpr ht.1, ht.2]

private lemma monotone_clampExtension (hA : IsCompactStieltjesOn A a b) :
    Monotone (clampExtension A a b) := by
  rcases hA with ⟨ha, hb, hmono, h0, hba, -⟩
  intro x y hxy; unfold clampExtension
  split_ifs with hx0 hy0 hya hxa hy0' hya'
  all_goals try first | exact le_rfl | exact hb.le | linarith
  · exact h0 ▸ hmono ⟨le_rfl, ha.le⟩ ⟨not_lt.mp hy0, hya⟩ (not_lt.mp hy0)
  · exact hmono ⟨not_lt.mp hx0, hxa⟩ ⟨not_lt.mp hy0', hya'⟩ hxy
  · exact hba ▸ hmono ⟨not_lt.mp hx0, hxa⟩ ⟨ha.le, le_rfl⟩ hxa

private lemma clampedRightLim_eq_rightLim_clampExtension (hA : IsCompactStieltjesOn A a b) (t : ℝ) :
    clampedRightLim A a b t = Function.rightLim (clampExtension A a b) t := by
  by_cases ht0 : t < 0
  · rw [clampedRightLim_of_neg _ _ _ ht0]
    exact (rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ht0] with u hu; simp [clampExtension, hu.2]))).symm
  · push Not at ht0
    by_cases hta : t < a
    · rw [clampedRightLim_of_mem_Ico _ _ _ ⟨ht0, hta⟩]
      have htend := (monotone_clampExtension hA).tendsto_rightLim t
      rw [rightLim_eq_of_tendsto htend, rightLim_eq_of_tendsto ((tendsto_congr' (by
        filter_upwards [Ioo_mem_nhdsGT hta] with u hu
        exact clampExtension_of_mem_Icc ⟨ht0.trans hu.1.le, hu.2.le⟩)).mp htend)]
    · push Not at hta; rw [clampedRightLim_of_ge _ hA.1.le hta]
      refine (rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
      simp [clampExtension, not_lt.mpr (hA.1.le.trans (hta.trans hu.le)),
        not_le.mpr (hta.trans_lt hu)]

private lemma clampedLeftLim_eq_leftLim_clampExtension (hA : IsCompactStieltjesOn A a b) (t : ℝ) :
    clampedLeftLim A a b t = Function.leftLim (clampExtension A a b) t := by
  by_cases ht0 : t ≤ 0
  · rw [clampedLeftLim_of_nonpos _ _ _ ht0]
    exact (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
      simp [clampExtension, hu.trans_le ht0]))).symm
  · push Not at ht0
    by_cases hta : t ≤ a
    · rw [clampedLeftLim_of_mem_Ioc _ _ _ ⟨ht0, hta⟩]
      have htend := (monotone_clampExtension hA).tendsto_leftLim t
      rw [leftLim_eq_of_tendsto htend, leftLim_eq_of_tendsto ((tendsto_congr' (by
        filter_upwards [Ioo_mem_nhdsLT ht0] with u hu
        exact clampExtension_of_mem_Icc ⟨hu.1.le, hu.2.le.trans hta⟩)).mp htend)]
    · push Not at hta; rw [clampedLeftLim_of_gt _ hA.1.le hta]
      refine (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [Ioo_mem_nhdsLT hta] with u hu
      simp [clampExtension, not_lt.mpr (hA.1.le.trans hu.1.le), not_le.mpr hu.1]

namespace IsCompactStieltjesOn

lemma pos_left (hA : IsCompactStieltjesOn A a b) : 0 < a := hA.1

lemma pos_right (hA : IsCompactStieltjesOn A a b) : 0 < b := hA.2.1

lemma monotoneOn (hA : IsCompactStieltjesOn A a b) : MonotoneOn A (Icc 0 a) := hA.2.2.1

lemma apply_zero (hA : IsCompactStieltjesOn A a b) : A 0 = 0 := hA.2.2.2.1

lemma apply_right (hA : IsCompactStieltjesOn A a b) : A a = b := hA.2.2.2.2.1

lemma continuousWithinAt_Ici (hA : IsCompactStieltjesOn A a b) {s : ℝ} (hs : s ∈ Ioo 0 a) :
    ContinuousWithinAt A (Ici s) s := hA.2.2.2.2.2 s hs

lemma apply_mem_Icc (hA : IsCompactStieltjesOn A a b) {s : ℝ} (hs : s ∈ Icc 0 a) :
    A s ∈ Icc 0 b :=
  ⟨hA.apply_zero ▸ hA.monotoneOn ⟨le_rfl, hA.pos_left.le⟩ hs hs.1,
    hA.apply_right ▸ hA.monotoneOn hs ⟨hA.pos_left.le, le_rfl⟩ hs.2⟩

/-- On `(0, a)`, `clampedRightLim A a b` coincides with `A`. -/
lemma clampedRightLim_eq_apply_of_mem_Ioo (hA : IsCompactStieltjesOn A a b) {s : ℝ}
    (hs : s ∈ Ioo 0 a) : clampedRightLim A a b s = A s := by
  rw [clampedRightLim_of_mem_Ico _ _ _ ⟨hs.1.le, hs.2⟩]
  exact (hA.continuousWithinAt_Ici hs).rightLim_eq

lemma monotone_clampedRightLim (hA : IsCompactStieltjesOn A a b) :
    Monotone (clampedRightLim A a b) := fun _ _ hxy ↦ by
  simp_rw [clampedRightLim_eq_rightLim_clampExtension hA]
  exact (monotone_clampExtension hA).rightLim hxy

lemma monotone_clampedLeftLim (hA : IsCompactStieltjesOn A a b) :
    Monotone (clampedLeftLim A a b) := fun _ _ hxy ↦ by
  simp_rw [clampedLeftLim_eq_leftLim_clampExtension hA]
  exact (monotone_clampExtension hA).leftLim hxy

lemma clampedRightLim_mem_Icc (hA : IsCompactStieltjesOn A a b) (t : ℝ) :
    clampedRightLim A a b t ∈ Icc 0 b :=
  ⟨(clampedRightLim_of_neg A a b (by linarith [min_le_right t (-1)] : min t (-1) < 0)).symm.trans_le
      (hA.monotone_clampedRightLim (min_le_left t (-1))),
    (hA.monotone_clampedRightLim (le_max_left t a)).trans_eq
      (clampedRightLim_of_ge _ hA.pos_left.le (le_max_right t a))⟩

lemma clampedLeftLim_mem_Icc (hA : IsCompactStieltjesOn A a b) (t : ℝ) :
    clampedLeftLim A a b t ∈ Icc 0 b :=
  ⟨(clampedLeftLim_of_nonpos A a b (min_le_right t 0)).symm.trans_le
      (hA.monotone_clampedLeftLim (min_le_left t 0)),
    (hA.monotone_clampedLeftLim (le_max_left t (a + 1))).trans_eq
      (clampedLeftLim_of_gt _ hA.pos_left.le (lt_of_lt_of_le (lt_add_one a) (le_max_right _ _)))⟩

/-- Canonical `StieltjesFunction ℝ` associated to `A` on `[0, a]`, given by `clampedRightLim`. -/
noncomputable def toStieltjesFunction (hA : IsCompactStieltjesOn A a b) : StieltjesFunction ℝ where
  toFun := clampedRightLim A a b
  mono' := hA.monotone_clampedRightLim
  right_continuous' t := by
    rw [show clampedRightLim A a b = Function.rightLim (clampExtension A a b) from
      funext (clampedRightLim_eq_rightLim_clampExtension hA)]
    exact continuousWithinAt_rightLim_Ici ((monotone_clampExtension hA).tendsto_rightLim t)

@[simp] theorem toStieltjesFunction_apply (hA : IsCompactStieltjesOn A a b) (t : ℝ) :
    hA.toStieltjesFunction t = clampedRightLim A a b t := rfl

lemma leftLim_toStieltjesFunction (hA : IsCompactStieltjesOn A a b) (t : ℝ) :
    Function.leftLim hA.toStieltjesFunction t = clampedLeftLim A a b t := by
  rw [show (hA.toStieltjesFunction : ℝ → ℝ) = Function.rightLim (clampExtension A a b) from
    funext (clampedRightLim_eq_rightLim_clampExtension hA),
    clampedLeftLim_eq_leftLim_clampExtension hA]
  exact leftLim_rightLim ((monotone_clampExtension hA).tendsto_leftLim t)

lemma tendsto_toStieltjesFunction_atBot (hA : IsCompactStieltjesOn A a b) :
    Tendsto hA.toStieltjesFunction atBot (𝓝 0) := tendsto_const_nhds.congr' <| by
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with t ht; exact (clampedRightLim_of_neg _ _ _ ht).symm

lemma tendsto_toStieltjesFunction_atTop (hA : IsCompactStieltjesOn A a b) :
    Tendsto hA.toStieltjesFunction atTop (𝓝 b) := tendsto_const_nhds.congr' <| by
  filter_upwards [Ici_mem_atTop a] with t ht; exact (clampedRightLim_of_ge _ hA.pos_left.le ht).symm

/-- Canonical finite Borel Stieltjes measure on `ℝ` associated to `A` on `[0, a]`, supported
on `[0, a]` with total mass `ENNReal.ofReal b`. -/
noncomputable def measure (hA : IsCompactStieltjesOn A a b) : Measure ℝ :=
  hA.toStieltjesFunction.measure

theorem measure_def (hA : IsCompactStieltjesOn A a b) :
    hA.measure = hA.toStieltjesFunction.measure := rfl

lemma isFiniteMeasure (hA : IsCompactStieltjesOn A a b) : IsFiniteMeasure hA.measure :=
  hA.toStieltjesFunction.isFiniteMeasure hA.tendsto_toStieltjesFunction_atBot
    hA.tendsto_toStieltjesFunction_atTop

@[simp] theorem measure_Icc (hA : IsCompactStieltjesOn A a b) (s₁ s₂ : ℝ) :
    hA.measure (Icc s₁ s₂) =
      ENNReal.ofReal (clampedRightLim A a b s₂ - clampedLeftLim A a b s₁) := by
  rw [measure_def, StieltjesFunction.measure_Icc, toStieltjesFunction_apply,
    leftLim_toStieltjesFunction]

@[simp] theorem measure_Ioc (hA : IsCompactStieltjesOn A a b) (s₁ s₂ : ℝ) :
    hA.measure (Ioc s₁ s₂) =
      ENNReal.ofReal (clampedRightLim A a b s₂ - clampedRightLim A a b s₁) := by
  rw [measure_def, StieltjesFunction.measure_Ioc, toStieltjesFunction_apply,
    toStieltjesFunction_apply]

@[simp] theorem measure_Ioo (hA : IsCompactStieltjesOn A a b) (s₁ s₂ : ℝ) :
    hA.measure (Ioo s₁ s₂) =
      ENNReal.ofReal (clampedLeftLim A a b s₂ - clampedRightLim A a b s₁) := by
  rw [measure_def, StieltjesFunction.measure_Ioo, leftLim_toStieltjesFunction,
    toStieltjesFunction_apply]

@[simp] theorem measure_Iic (hA : IsCompactStieltjesOn A a b) (s : ℝ) :
    hA.measure (Iic s) = ENNReal.ofReal (clampedRightLim A a b s) := by
  rw [measure_def, hA.toStieltjesFunction.measure_Iic hA.tendsto_toStieltjesFunction_atBot,
    toStieltjesFunction_apply, sub_zero]

@[simp] theorem measure_Iio (hA : IsCompactStieltjesOn A a b) (s : ℝ) :
    hA.measure (Iio s) = ENNReal.ofReal (clampedLeftLim A a b s) := by
  rw [measure_def, hA.toStieltjesFunction.measure_Iio hA.tendsto_toStieltjesFunction_atBot,
    leftLim_toStieltjesFunction, sub_zero]

@[simp] theorem measure_singleton (hA : IsCompactStieltjesOn A a b) (s : ℝ) :
    hA.measure {s} = ENNReal.ofReal (clampedRightLim A a b s - clampedLeftLim A a b s) := by
  rw [measure_def, StieltjesFunction.measure_singleton, toStieltjesFunction_apply,
    leftLim_toStieltjesFunction]

/-- The point mass at `0` equals the right-hand jump `Function.rightLim A 0`. -/
theorem measure_singleton_zero (hA : IsCompactStieltjesOn A a b) :
    hA.measure {0} = ENNReal.ofReal (Function.rightLim A 0) := by
  rw [hA.measure_singleton, clampedRightLim_of_mem_Ico _ _ _ ⟨le_rfl, hA.pos_left⟩,
    clampedLeftLim_of_nonpos _ _ _ le_rfl, sub_zero]

/-- The point mass at `a` equals the left-hand jump `b - Function.leftLim A a`. -/
theorem measure_singleton_right (hA : IsCompactStieltjesOn A a b) :
    hA.measure {a} = ENNReal.ofReal (b - Function.leftLim A a) := by
  rw [hA.measure_singleton, clampedRightLim_of_ge _ hA.pos_left.le le_rfl,
    clampedLeftLim_of_mem_Ioc _ _ _ ⟨hA.pos_left, le_rfl⟩]

/-- The total mass on `[0, a]` equals `ENNReal.ofReal b`. -/
theorem measure_Icc_full (hA : IsCompactStieltjesOn A a b) :
    hA.measure (Icc 0 a) = ENNReal.ofReal b := by
  rw [hA.measure_Icc, clampedRightLim_of_ge _ hA.pos_left.le le_rfl,
    clampedLeftLim_of_nonpos _ _ _ le_rfl, sub_zero]

@[simp] theorem measure_univ (hA : IsCompactStieltjesOn A a b) :
    hA.measure univ = ENNReal.ofReal b := by
  rw [measure_def, hA.toStieltjesFunction.measure_univ hA.tendsto_toStieltjesFunction_atBot
    hA.tendsto_toStieltjesFunction_atTop, sub_zero]

/-- The Stieltjes measure of `hA` vanishes identically outside `[0, a]`. -/
@[simp] theorem measure_Icc_compl_eq_zero (hA : IsCompactStieltjesOn A a b) :
    hA.measure (Icc 0 a)ᶜ = 0 := by
  have hcompl : (Icc 0 a)ᶜ = Iio 0 ∪ Ioi a := by
    ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]; grind
  rw [hcompl, measure_union_null_iff]
  refine ⟨by rw [hA.measure_Iio, clampedLeftLim_of_nonpos _ _ _ le_rfl, ENNReal.ofReal_zero], ?_⟩
  rw [measure_def, hA.toStieltjesFunction.measure_Ioi hA.tendsto_toStieltjesFunction_atTop,
    toStieltjesFunction_apply, clampedRightLim_of_ge _ hA.pos_left.le le_rfl, sub_self,
    ENNReal.ofReal_zero]

theorem measure_restrict_Icc (hA : IsCompactStieltjesOn A a b) :
    hA.measure.restrict (Icc 0 a) = hA.measure :=
  Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hA.measure_Icc_compl_eq_zero)

end IsCompactStieltjesOn

end MeasureConstruction

/-! ### Generalized right-continuous inverse `rightInvIcc` -/

/-- The generalized right-continuous inverse of `A` on `[0, a]` with range `[0, b]`: `0` for
`r ≤ 0`, `sInf {s ∈ Icc 0 a | r < A s}` for `r ∈ Ioo 0 b`, and `a` for `b ≤ r`. -/
noncomputable def rightInvIcc (A : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r < b then sInf {s ∈ Icc 0 a | r < A s} else a

theorem rightInvIcc_def (A : ℝ → ℝ) (a b r : ℝ) :
    rightInvIcc A a b r =
      if r ≤ 0 then 0 else if r < b then sInf {s ∈ Icc 0 a | r < A s} else a := rfl

@[simp] theorem rightInvIcc_of_nonpos (A : ℝ → ℝ) (a b : ℝ) {r : ℝ} (hr : r ≤ 0) :
    rightInvIcc A a b r = 0 := by simp [rightInvIcc_def, hr]

@[simp] theorem rightInvIcc_of_mem_Ioo (A : ℝ → ℝ) (a b : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 b) :
    rightInvIcc A a b r = sInf {s ∈ Icc 0 a | r < A s} := by
  simp [rightInvIcc_def, not_le.mpr hr.1, hr.2]

@[simp] theorem rightInvIcc_of_ge (A : ℝ → ℝ) {a b r : ℝ} (hb : 0 < b) (hr : b ≤ r) :
    rightInvIcc A a b r = a := by
  simp [rightInvIcc_def, not_le.mpr (hb.trans_le hr), not_lt.mpr hr]

namespace IsCompactStieltjesOn

variable {A : ℝ → ℝ} {a b : ℝ}

private lemma nonempty_setOf_lt_apply (hA : IsCompactStieltjesOn A a b) {r : ℝ} (hr : r < b) :
    {s ∈ Icc 0 a | r < A s}.Nonempty := ⟨a, ⟨hA.pos_left.le, le_rfl⟩, hA.apply_right.symm ▸ hr⟩

private lemma bddBelow_setOf_lt_apply (A : ℝ → ℝ) (a r : ℝ) :
    BddBelow {s ∈ Icc 0 a | r < A s} := ⟨0, fun _ hs ↦ hs.1.1⟩

private lemma rightInvIcc_le_of_lt_apply {r s : ℝ} (hr : r ∈ Ioo 0 b) (hs : s ∈ Icc 0 a)
    (h : r < A s) : rightInvIcc A a b r ≤ s := by
  rw [rightInvIcc_of_mem_Ioo _ _ _ hr]; exact csInf_le (bddBelow_setOf_lt_apply A a r) ⟨hs, h⟩

private lemma le_rightInvIcc_of_apply_le (hA : IsCompactStieltjesOn A a b) {r s : ℝ}
    (hr : r ∈ Ioo 0 b) (hs : s ∈ Icc 0 a) (h : A s ≤ r) : s ≤ rightInvIcc A a b r := by
  rw [rightInvIcc_of_mem_Ioo _ _ _ hr]
  refine le_csInf (hA.nonempty_setOf_lt_apply hr.2) fun u hu ↦ ?_
  by_contra hus; push Not at hus
  exact (hu.2.trans_le ((hA.monotoneOn hu.1 hs hus.le).trans h)).false

private lemma nhdsWithin_Ioo_neBot_left {u v : ℝ} (h : u < v) : (𝓝[Ioo u v] u).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo h.ne]; exact left_mem_Icc.mpr h.le)

private lemma nhdsWithin_Ioo_neBot_right {u v : ℝ} (h : u < v) : (𝓝[Ioo u v] v).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo h.ne]; exact right_mem_Icc.mpr h.le)

/-- Every value of `rightInvIcc A a b` lies in `[0, a]`. -/
theorem rightInvIcc_mem_Icc (hA : IsCompactStieltjesOn A a b) (r : ℝ) :
    rightInvIcc A a b r ∈ Icc 0 a := by
  by_cases hr0 : r ≤ 0
  · rw [rightInvIcc_of_nonpos _ _ _ hr0]; exact ⟨le_rfl, hA.pos_left.le⟩
  · push Not at hr0
    by_cases hrb : r < b
    · rw [rightInvIcc_of_mem_Ioo _ _ _ ⟨hr0, hrb⟩]
      exact ⟨le_csInf (hA.nonempty_setOf_lt_apply hrb) fun _ hs ↦ hs.1.1,
        csInf_le (bddBelow_setOf_lt_apply A a r)
          ⟨⟨hA.pos_left.le, le_rfl⟩, hA.apply_right.symm ▸ hrb⟩⟩
    · push Not at hrb; rw [rightInvIcc_of_ge _ hA.pos_right hrb]; exact ⟨hA.pos_left.le, le_rfl⟩

/-- `rightInvIcc A a b` is globally monotone on `ℝ`. -/
theorem monotone_rightInvIcc (hA : IsCompactStieltjesOn A a b) :
    Monotone (rightInvIcc A a b) := by
  intro r₁ r₂ h₁₂
  by_cases h1 : r₁ ≤ 0
  · rw [rightInvIcc_of_nonpos _ _ _ h1]; exact (hA.rightInvIcc_mem_Icc r₂).1
  · push Not at h1
    by_cases h2 : b ≤ r₂
    · rw [rightInvIcc_of_ge _ hA.pos_right h2]; exact (hA.rightInvIcc_mem_Icc r₁).2
    · push Not at h2
      rw [rightInvIcc_of_mem_Ioo _ _ _ ⟨h1, h₁₂.trans_lt h2⟩,
        rightInvIcc_of_mem_Ioo _ _ _ ⟨h1.trans_le h₁₂, h2⟩]
      exact csInf_le_csInf (bddBelow_setOf_lt_apply A a r₁)
        (hA.nonempty_setOf_lt_apply h2) fun s hs ↦ ⟨hs.1, h₁₂.trans_lt hs.2⟩

theorem monotoneOn_rightInvIcc (hA : IsCompactStieltjesOn A a b) :
    MonotoneOn (rightInvIcc A a b) (Icc 0 b) := hA.monotone_rightInvIcc.monotoneOn _

@[fun_prop] theorem measurable_rightInvIcc (hA : IsCompactStieltjesOn A a b) :
    Measurable (rightInvIcc A a b) := hA.monotone_rightInvIcc.measurable

/-- `rightInvIcc A a b` is right-continuous at every interior level `r ∈ (0, b)`. -/
theorem continuousWithinAt_rightInvIcc_Ici_of_mem_Ioo (hA : IsCompactStieltjesOn A a b) {r : ℝ}
    (hr : r ∈ Ioo 0 b) : ContinuousWithinAt (rightInvIcc A a b) (Ici r) r := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : r < t)
    exact hu.trans_le (hA.monotone_rightInvIcc ht.le)
  · rw [rightInvIcc_of_mem_Ioo _ _ _ hr] at hv
    obtain ⟨s, ⟨hsIcc, hrs⟩, hsv⟩ := exists_lt_of_csInf_lt (hA.nonempty_setOf_lt_apply hr.2) hv
    filter_upwards [Ioo_mem_nhdsGT (lt_min hrs hr.2)] with t ht
    exact (rightInvIcc_le_of_lt_apply ⟨hr.1.trans ht.1, ht.2.trans_le (min_le_right _ _)⟩
      hsIcc (ht.2.trans_le (min_le_left _ _))).trans_lt hsv

/-- Unconditional upper bound: `r ≤ clampedRightLim A a b (rightInvIcc A a b r)` on `[0, b]`. -/
theorem le_clampedRightLim_rightInvIcc (hA : IsCompactStieltjesOn A a b) {r : ℝ}
    (hr : r ∈ Icc 0 b) : r ≤ clampedRightLim A a b (rightInvIcc A a b r) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0; · exact (hA.clampedRightLim_mem_Icc _).1
  rcases eq_or_lt_of_le hr.2 with rfl | hrb
  · rw [rightInvIcc_of_ge _ hA.pos_right le_rfl, clampedRightLim_of_ge _ hA.pos_left.le le_rfl]
  set s := rightInvIcc A a b r
  have hsIcc : s ∈ Icc 0 a := hA.rightInvIcc_mem_Icc r
  rcases eq_or_lt_of_le hsIcc.2 with hsa | hsa
  · rw [hsa, clampedRightLim_of_ge _ hA.pos_left.le le_rfl]; exact hr.2
  · rw [clampedRightLim_eq_rightLim_clampExtension hA]
    refine ge_of_tendsto ((monotone_clampExtension hA).tendsto_rightLim s) ?_
    filter_upwards [Ioo_mem_nhdsGT hsa] with u hu
    have hsu : sInf {x ∈ Icc 0 a | r < A x} < u := by
      simpa only [s, rightInvIcc_of_mem_Ioo _ _ _ ⟨hr0, hrb⟩] using hu.1
    obtain ⟨x, ⟨hxIcc, hrx⟩, hxu⟩ := exists_lt_of_csInf_lt (hA.nonempty_setOf_lt_apply hrb) hsu
    have huIcc : u ∈ Icc 0 a := ⟨hsIcc.1.trans hu.1.le, hu.2.le⟩
    rw [clampExtension_of_mem_Icc huIcc]
    exact (hrx.trans_le (hA.monotoneOn hxIcc huIcc hxu.le)).le

/-- Strict right-limit upper bound: for `r ∈ (0, b)`, `r < clampedRightLim A a b s` implies
`rightInvIcc A a b r ≤ s`. -/
theorem rightInvIcc_le_of_lt_clampedRightLim (hA : IsCompactStieltjesOn A a b) {r s : ℝ}
    (hr : r ∈ Ioo 0 b) (h : r < clampedRightLim A a b s) : rightInvIcc A a b r ≤ s := by
  by_cases hs0 : s < 0
  · rw [clampedRightLim_of_neg _ _ _ hs0] at h; exact absurd h (not_lt.mpr hr.1.le)
  · push Not at hs0
    by_cases hsa : s < a
    · rw [clampedRightLim_eq_rightLim_clampExtension hA] at h
      have hgt := ((monotone_clampExtension hA).tendsto_rightLim s).eventually
        (eventually_gt_nhds h)
      refine le_of_forall_gt_imp_ge_of_dense fun v hsv ↦ ?_
      obtain ⟨u, hru, huIoo⟩ := (hgt.and (Ioo_mem_nhdsGT (lt_min hsv hsa))).exists
      have huIcc : u ∈ Icc 0 a := ⟨hs0.trans huIoo.1.le, huIoo.2.le.trans (min_le_right _ _)⟩
      rw [clampExtension_of_mem_Icc huIcc] at hru
      exact (rightInvIcc_le_of_lt_apply hr huIcc hru).trans (huIoo.2.le.trans (min_le_left _ _))
    · push Not at hsa; exact (hA.rightInvIcc_mem_Icc r).2.trans hsa

/-- Galois characterization of `rightInvIcc` via the clamped left limit: for `r ∈ (0, b)` and any
`s : ℝ`, `s ≤ rightInvIcc A a b r ↔ clampedLeftLim A a b s ≤ r`. -/
theorem le_rightInvIcc_iff_clampedLeftLim_le (hA : IsCompactStieltjesOn A a b) {r s : ℝ}
    (hr : r ∈ Ioo 0 b) : s ≤ rightInvIcc A a b r ↔ clampedLeftLim A a b s ≤ r := by
  constructor
  · intro hs
    by_cases hs0 : s ≤ 0
    · rw [clampedLeftLim_of_nonpos _ _ _ hs0]; exact hr.1.le
    · push Not at hs0
      by_cases hsa : s ≤ a
      · rw [clampedLeftLim_eq_leftLim_clampExtension hA]
        refine le_of_tendsto ((monotone_clampExtension hA).tendsto_leftLim s) ?_
        filter_upwards [Ioo_mem_nhdsLT hs0] with u hu
        have huIcc : u ∈ Icc 0 a := ⟨hu.1.le, hu.2.le.trans hsa⟩
        rw [clampExtension_of_mem_Icc huIcc]
        by_contra hru; push Not at hru
        exact (hs.trans (rightInvIcc_le_of_lt_apply hr huIcc hru)).not_gt hu.2
      · push Not at hsa; exact absurd (hs.trans (hA.rightInvIcc_mem_Icc r).2) (not_le.mpr hsa)
  · intro hL
    by_cases hs0 : s ≤ 0
    · exact hs0.trans (hA.rightInvIcc_mem_Icc r).1
    · push Not at hs0
      by_cases hsa : s ≤ a
      · rw [rightInvIcc_of_mem_Ioo _ _ _ hr]
        refine le_csInf (hA.nonempty_setOf_lt_apply hr.2) fun u hu ↦ ?_
        by_contra hus; push Not at hus
        have huL : A u ≤ clampedLeftLim A a b s := by
          rw [clampedLeftLim_eq_leftLim_clampExtension hA,
            ← clampExtension_of_mem_Icc (A := A) (b := b) hu.1]
          exact (monotone_clampExtension hA).le_leftLim hus
        exact (hu.2.trans_le (huL.trans hL)).false
      · push Not at hsa
        rw [clampedLeftLim_of_gt _ hA.pos_left.le hsa] at hL; exact absurd hr.2 (not_lt.mpr hL)

theorem rightInvIcc_lt_iff_lt_clampedLeftLim (hA : IsCompactStieltjesOn A a b) {r s : ℝ}
    (hr : r ∈ Ioo 0 b) : rightInvIcc A a b r < s ↔ r < clampedLeftLim A a b s := by
  simpa only [not_le] using (hA.le_rightInvIcc_iff_clampedLeftLim_le (s := s) hr).not

/-- Sharp conditional evaluation bound: if `A` is right-continuous at `0` or
`0 < rightInvIcc A a b r`, then `r ≤ A (rightInvIcc A a b r)`. -/
theorem le_apply_rightInvIcc_of_rightContinuous_zero_or_pos (hA : IsCompactStieltjesOn A a b)
    {r : ℝ} (hr : r ∈ Icc 0 b)
    (h : ContinuousWithinAt A (Ici 0) 0 ∨ 0 < rightInvIcc A a b r) :
    r ≤ A (rightInvIcc A a b r) := by
  have hle := hA.le_clampedRightLim_rightInvIcc hr
  set s := rightInvIcc A a b r
  have hsIcc : s ∈ Icc 0 a := hA.rightInvIcc_mem_Icc r
  rcases eq_or_lt_of_le hsIcc.2 with hsa | hsa
  · rw [hsa, clampedRightLim_of_ge _ hA.pos_left.le le_rfl] at hle; rwa [hsa, hA.apply_right]
  rcases eq_or_lt_of_le hsIcc.1 with hs0 | hs0
  · rcases h with hc0 | hpos
    · rw [← hs0, clampedRightLim_of_mem_Ico _ _ _ ⟨le_rfl, hA.pos_left⟩, hc0.rightLim_eq] at hle
      rwa [← hs0]
    · exact absurd hpos (by rw [← hs0]; exact lt_irrefl 0)
  · rwa [hA.clampedRightLim_eq_apply_of_mem_Ioo ⟨hs0, hsa⟩] at hle

/-- At any level `r ∈ [0, b]` where `A` is continuous within `[0, a]` at `rightInvIcc A a b r`,
`A (rightInvIcc A a b r) = r`. -/
theorem apply_rightInvIcc_eq_of_continuousWithinAt (hA : IsCompactStieltjesOn A a b) {r : ℝ}
    (hr : r ∈ Icc 0 b) (hc : ContinuousWithinAt A (Icc 0 a) (rightInvIcc A a b r)) :
    A (rightInvIcc A a b r) = r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [rightInvIcc_of_nonpos _ _ _ le_rfl, hA.apply_zero]
  rcases eq_or_lt_of_le hr.2 with rfl | hrb
  · rw [rightInvIcc_of_ge _ hA.pos_right le_rfl, hA.apply_right]
  set s := rightInvIcc A a b r
  have hsIcc : s ∈ Icc 0 a := hA.rightInvIcc_mem_Icc r
  have hge : r ≤ A s := hA.le_apply_rightInvIcc_of_rightContinuous_zero_or_pos hr <|
    (eq_or_lt_of_le hsIcc.1).imp (fun hs0 ↦
      (show ContinuousWithinAt A (Icc 0 a) 0 by rwa [← hs0] at hc).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio a, isOpen_Iio, hA.pos_left, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)) id
  have hs_pos : 0 < s := hsIcc.1.lt_of_ne' fun hs0 ↦ hr0.not_ge (by rwa [hs0, hA.apply_zero] at hge)
  have hsub : Ioo 0 s ⊆ Icc 0 a := fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hsIcc.2⟩
  have : (𝓝[Ioo 0 s] s).NeBot := nhdsWithin_Ioo_neBot_right hs_pos
  have hle : A s ≤ r := le_of_tendsto (hc.mono hsub) <| by
    filter_upwards [self_mem_nhdsWithin] with x hx
    by_contra hrx; push Not at hrx
    exact (rightInvIcc_le_of_lt_apply ⟨hr0, hrb⟩ (hsub hx) hrx).not_gt hx.2
  exact le_antisymm hle hge

/-- Dual inversion: for `s ∈ (0, a)`, `A s = sInf {r ∈ Icc 0 b | s < rightInvIcc A a b r}`. -/
theorem apply_eq_sInf_rightInvIcc_of_mem_Ioo (hA : IsCompactStieltjesOn A a b) {s : ℝ}
    (hs : s ∈ Ioo 0 a) : A s = sInf {r ∈ Icc 0 b | s < rightInvIcc A a b r} := by
  have hsIcc : s ∈ Icc 0 a := ⟨hs.1.le, hs.2.le⟩
  have hb_mem : b ∈ {r ∈ Icc 0 b | s < rightInvIcc A a b r} :=
    ⟨⟨hA.pos_right.le, le_rfl⟩, by rw [rightInvIcc_of_ge _ hA.pos_right le_rfl]; exact hs.2⟩
  have hbdd : BddBelow {r ∈ Icc 0 b | s < rightInvIcc A a b r} := ⟨0, fun _ hr ↦ hr.1.1⟩
  refine le_antisymm (le_csInf ⟨b, hb_mem⟩ fun r hr ↦ ?_) ?_
  · rcases eq_or_lt_of_le hr.1.1 with rfl | hr0
    · have hlt : s < rightInvIcc A a b 0 := hr.2
      rw [rightInvIcc_of_nonpos _ _ _ le_rfl] at hlt; exact absurd hlt (not_lt.mpr hs.1.le)
    rcases eq_or_lt_of_le hr.1.2 with rfl | hrb; · exact (hA.apply_mem_Icc hsIcc).2
    by_contra hlt; push Not at hlt
    exact (rightInvIcc_le_of_lt_apply ⟨hr0, hrb⟩ hsIcc hlt).not_gt hr.2
  · rcases eq_or_lt_of_le (hA.apply_mem_Icc hsIcc).2 with hEq | _
    · rw [hEq]; exact csInf_le hbdd hb_mem
    · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
      by_cases hrb : b ≤ r
      · exact (csInf_le hbdd hb_mem).trans hrb
      · push Not at hrb
        have hr0 : 0 < r := (hA.apply_mem_Icc hsIcc).1.trans_lt hr
        have hlt_ev := ((hA.continuousWithinAt_Ici hs).mono Ioi_subset_Ici_self).eventually
          (eventually_lt_nhds hr)
        obtain ⟨s', hAs', hs'Ioo⟩ := (hlt_ev.and (Ioo_mem_nhdsGT hs.2)).exists
        exact csInf_le hbdd ⟨⟨hr0.le, hrb.le⟩,
          hs'Ioo.1.trans_le (hA.le_rightInvIcc_of_apply_le ⟨hr0, hrb⟩
            ⟨hs.1.le.trans hs'Ioo.1.le, hs'Ioo.2.le⟩ hAs'.le)⟩

/-- Exact continuity characterization: `rightInvIcc A a b` is continuous on `[0, b]` if and only
if `A` is strictly increasing on `[0, a]`. -/
theorem continuousOn_rightInvIcc_Icc_iff_strictMonoOn (hA : IsCompactStieltjesOn A a b) :
    ContinuousOn (rightInvIcc A a b) (Icc 0 b) ↔ StrictMonoOn A (Icc 0 a) := by
  constructor
  · intro hcont s₁ hs₁ s₂ hs₂ h₁₂
    by_contra hnot; push Not at hnot
    have heq : A s₁ = A s₂ := le_antisymm (hA.monotoneOn hs₁ hs₂ h₁₂.le) hnot
    set r₀ := A s₁
    have hr₀Icc : r₀ ∈ Icc 0 b := hA.apply_mem_Icc hs₁
    rcases eq_or_lt_of_le hr₀Icc.1 with hr0 | hr0
    · have : (𝓝[Ioo 0 b] (0 : ℝ)).NeBot := nhdsWithin_Ioo_neBot_left hA.pos_right
      have hle0 := ge_of_tendsto ((hcont 0 ⟨le_rfl, hA.pos_right.le⟩).mono Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall fun t ht ↦
          hA.le_rightInvIcc_of_apply_le ht hs₂ (by rw [← heq, ← hr0]; exact ht.1.le))
      rw [rightInvIcc_of_nonpos _ _ _ le_rfl] at hle0; linarith [hs₁.1]
    rcases eq_or_lt_of_le hr₀Icc.2 with hrb | hrb
    · have : (𝓝[Ioo 0 b] b).NeBot := nhdsWithin_Ioo_neBot_right hA.pos_right
      have hlea := le_of_tendsto ((hcont b ⟨hA.pos_right.le, le_rfl⟩).mono Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall fun t ht ↦
          rightInvIcc_le_of_lt_apply ht hs₁ (by change t < r₀; rw [hrb]; exact ht.2))
      rw [rightInvIcc_of_ge _ hA.pos_right le_rfl] at hlea; linarith [hs₂.2]
    · have : (𝓝[Ioo 0 r₀] r₀).NeBot := nhdsWithin_Ioo_neBot_right hr0
      have : (𝓝[Ioo r₀ b] r₀).NeBot := nhdsWithin_Ioo_neBot_left hrb
      have h1 := le_of_tendsto ((hcont r₀ hr₀Icc).mono (s := Ioo 0 r₀) fun _ ht ↦
          ⟨ht.1.le, (ht.2.trans hrb).le⟩) (eventually_nhdsWithin_of_forall fun _ ht ↦
          rightInvIcc_le_of_lt_apply ⟨ht.1, ht.2.trans hrb⟩ hs₁ ht.2)
      have h2 := ge_of_tendsto ((hcont r₀ hr₀Icc).mono (s := Ioo r₀ b) fun _ ht ↦
          ⟨(hr0.trans ht.1).le, ht.2.le⟩) (eventually_nhdsWithin_of_forall fun _ ht ↦
          hA.le_rightInvIcc_of_apply_le ⟨hr0.trans ht.1, ht.2⟩ hs₂ (heq ▸ ht.1.le))
      linarith
  · intro hstrict r hr
    refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rcases eq_or_lt_of_le (hA.rightInvIcc_mem_Icc r).1 with hgr0 | hgr0
      · rw [← hgr0] at hu
        exact Eventually.of_forall fun t ↦ hu.trans_le (hA.rightInvIcc_mem_Icc t).1
      · have hr0 : 0 < r := hr.1.lt_of_ne' fun h0 ↦
          hgr0.ne' (by rw [h0, rightInvIcc_of_nonpos _ _ _ le_rfl])
        obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hgr0 hu)
        obtain ⟨s', hs'1, hs'2⟩ := exists_between hs2
        have hs0 : 0 < s := (le_max_left 0 u).trans_lt hs1
        have hgr_le := (hA.rightInvIcc_mem_Icc r).2
        have hsIcc : s ∈ Icc 0 a := ⟨hs0.le, (hs'1.trans hs'2).le.trans hgr_le⟩
        have hs'Icc : s' ∈ Icc 0 a := ⟨(hs0.trans hs'1).le, hs'2.le.trans hgr_le⟩
        have hAs'_le : A s' ≤ r := by
          rcases eq_or_lt_of_le hr.2 with rfl | hrb; · exact (hA.apply_mem_Icc hs'Icc).2
          by_contra hlt; push Not at hlt
          exact (rightInvIcc_le_of_lt_apply ⟨hr0, hrb⟩ hs'Icc hlt).not_gt hs'2
        have hAs_lt : A s < r := (hstrict hsIcc hs'Icc hs'1).trans_le hAs'_le
        have hAs_pos : 0 < A s := hA.apply_zero ▸ hstrict ⟨le_rfl, hA.pos_left.le⟩ hsIcc hs0
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hAs_lt), self_mem_nhdsWithin]
          with t ht htIcc
        refine ((le_max_right 0 u).trans_lt hs1).trans_le ?_
        rcases eq_or_lt_of_le htIcc.2 with rfl | htb
        · rw [rightInvIcc_of_ge _ hA.pos_right le_rfl]; exact hsIcc.2
        · exact hA.le_rightInvIcc_of_apply_le ⟨hAs_pos.trans ht, htb⟩ hsIcc ht.le
    · rcases eq_or_lt_of_le hr.2 with rfl | hrb
      · rw [rightInvIcc_of_ge _ hA.pos_right le_rfl] at hv
        exact Eventually.of_forall fun t ↦ (hA.rightInvIcc_mem_Icc t).2.trans_lt hv
      · obtain ⟨s, hsIcc, hrs, hsv⟩ : ∃ s ∈ Icc 0 a, r < A s ∧ s < v := by
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · rw [rightInvIcc_of_nonpos _ _ _ le_rfl] at hv
            obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hA.pos_left hv)
            have hsIcc : s ∈ Icc 0 a := ⟨hs1.le, hs2.le.trans (min_le_left _ _)⟩
            exact ⟨s, hsIcc, hA.apply_zero ▸ hstrict ⟨le_rfl, hA.pos_left.le⟩ hsIcc hs1,
              hs2.trans_le (min_le_right _ _)⟩
          · rw [rightInvIcc_of_mem_Ioo _ _ _ ⟨hr0, hrb⟩] at hv
            obtain ⟨s, ⟨hsIcc, hrs⟩, hsv⟩ :=
              exists_lt_of_csInf_lt (hA.nonempty_setOf_lt_apply hrb) hv
            exact ⟨s, hsIcc, hrs, hsv⟩
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrs), self_mem_nhdsWithin] with t ht htIcc
        rcases eq_or_lt_of_le htIcc.1 with rfl | ht0
        · rw [rightInvIcc_of_nonpos _ _ _ le_rfl]; exact hsIcc.1.trans_lt hsv
        · exact (rightInvIcc_le_of_lt_apply
            ⟨ht0, ht.trans_le (hA.apply_mem_Icc hsIcc).2⟩ hsIcc ht).trans_lt hsv

/-! ### Measure pushforward and Revuz–Yor time-change formulas -/

/-- **Core Revuz–Yor pushforward theorem.** `rightInvIcc A a b` pushes Lebesgue measure on
`(0, b)` forward to `hA.measure.restrict (Icc 0 a)`. -/
theorem map_rightInvIcc_volume_Ioo (hA : IsCompactStieltjesOn A a b) :
    Measure.map (rightInvIcc A a b) (volume.restrict (Ioo 0 b)) =
      hA.measure.restrict (Icc 0 a) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) b)) := ⟨by simp [Real.volume_Ioo]⟩
  have : IsFiniteMeasure (Measure.map (rightInvIcc A a b) (volume.restrict (Ioo 0 b))) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure hA.measure := hA.isFiniteMeasure
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [Measure.map_apply hA.measurable_rightInvIcc measurableSet_Iic,
    Measure.restrict_apply (hA.measurable_rightInvIcc measurableSet_Iic),
    hA.measure_restrict_Icc, hA.measure_Iic]
  have hsub₁ : Ioo 0 (clampedRightLim A a b s) ⊆ rightInvIcc A a b ⁻¹' Iic s ∩ Ioo 0 b := fun r hr ↦
    have hrb := hr.2.trans_le (hA.clampedRightLim_mem_Icc s).2
    ⟨hA.rightInvIcc_le_of_lt_clampedRightLim ⟨hr.1, hrb⟩ hr.2, hr.1, hrb⟩
  have hsub₂ : rightInvIcc A a b ⁻¹' Iic s ∩ Ioo 0 b ⊆ Ioc 0 (clampedRightLim A a b s) :=
    fun _ ⟨hrs, hr0, hrb⟩ ↦ ⟨hr0, (hA.le_clampedRightLim_rightInvIcc ⟨hr0.le, hrb.le⟩).trans
      (hA.monotone_clampedRightLim hrs)⟩
  exact le_antisymm ((measure_mono hsub₂).trans_eq (by simp [Real.volume_Ioc]))
    ((by simp [Real.volume_Ioo] : ENNReal.ofReal (clampedRightLim A a b s) =
      volume (Ioo 0 (clampedRightLim A a b s))).trans_le (measure_mono hsub₁))

theorem map_rightInvIcc_volume_Icc (hA : IsCompactStieltjesOn A a b) :
    Measure.map (rightInvIcc A a b) (volume.restrict (Icc 0 b)) =
      hA.measure.restrict (Icc 0 a) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, hA.map_rightInvIcc_volume_Ioo]

/-- Global extended-nonnegative Lebesgue time-change formula on `[0, a]`. -/
theorem setLIntegral_rightInvIcc_eq (hA : IsCompactStieltjesOn A a b) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (hA.measure.restrict (Icc 0 a))) :
    ∫⁻ r in Icc 0 b, f (rightInvIcc A a b r) = ∫⁻ s in Icc 0 a, f s ∂hA.measure := by
  rw [← hA.map_rightInvIcc_volume_Icc] at hf ⊢
  exact (lintegral_map' hf hA.measurable_rightInvIcc.aemeasurable).symm

/-- Equivalence of Bochner integrability under the Revuz–Yor time change. -/
theorem integrableOn_comp_rightInvIcc_iff (hA : IsCompactStieltjesOn A a b)
    {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : AEStronglyMeasurable F (hA.measure.restrict (Icc 0 a))) :
    IntegrableOn (fun r ↦ F (rightInvIcc A a b r)) (Icc 0 b) volume ↔
      IntegrableOn F (Icc 0 a) hA.measure := by
  change Integrable (F ∘ rightInvIcc A a b) (volume.restrict (Icc 0 b)) ↔
    Integrable F (hA.measure.restrict (Icc 0 a))
  rw [← hA.map_rightInvIcc_volume_Icc] at hF ⊢
  exact (integrable_map_measure hF hA.measurable_rightInvIcc.aemeasurable).symm

/-- Global Bochner time-change formula in any normed space over `ℝ`. -/
theorem setIntegral_Icc_rightInvIcc_eq (hA : IsCompactStieltjesOn A a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (hF : AEStronglyMeasurable F (hA.measure.restrict (Icc 0 a))) :
    ∫ r in Icc 0 b, F (rightInvIcc A a b r) = ∫ s in Icc 0 a, F s ∂hA.measure := by
  rw [← hA.map_rightInvIcc_volume_Icc] at hF ⊢
  exact (integral_map hA.measurable_rightInvIcc.aemeasurable hF).symm

/-! ### Exact subinterval pushforwards and time-change formulas -/

private lemma lt_rightInvIcc_of_clampedRightLim_lt (hA : IsCompactStieltjesOn A a b) {r s : ℝ}
    (hr : r ∈ Ioo 0 b) (h : clampedRightLim A a b s < r) : s < rightInvIcc A a b r := by
  by_contra hnot; push Not at hnot
  exact ((hA.le_clampedRightLim_rightInvIcc ⟨hr.1.le, hr.2.le⟩).trans
    (hA.monotone_clampedRightLim hnot)).not_gt h

private lemma clampedRightLim_le_of_lt_rightInvIcc (hA : IsCompactStieltjesOn A a b) {r s : ℝ}
    (hr : r ∈ Ioo 0 b) (h : s < rightInvIcc A a b r) : clampedRightLim A a b s ≤ r := by
  by_contra hnot; push Not at hnot
  exact (hA.rightInvIcc_le_of_lt_clampedRightLim hr hnot).not_gt h

private lemma ae_eq_Icc_of_Ioo_subset {S : Set ℝ} {u v : ℝ}
    (h1 : Ioo u v ⊆ S) (h2 : S ⊆ Icc u v) : S =ᵐ[volume] Icc u v :=
  ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr h2, measure_empty],
    measure_mono_null (sdiff_subset_sdiff_right h1) (ae_eq_set.mp Ioo_ae_eq_Icc).2⟩

private lemma map_rightInvIcc_volume_of_preimage_ae_eq (hA : IsCompactStieltjesOn A a b)
    {S T : Set ℝ} (hS : MeasurableSet S) (hSsub : S ⊆ Icc 0 a)
    (hae : rightInvIcc A a b ⁻¹' S ∩ Ioo 0 b =ᵐ[volume] T) :
    Measure.map (rightInvIcc A a b) (volume.restrict T) = hA.measure.restrict S := by
  ext B hB
  rw [Measure.map_apply hA.measurable_rightInvIcc hB,
    Measure.restrict_apply (hA.measurable_rightInvIcc hB), Measure.restrict_apply hB]
  have h1 : hA.measure (B ∩ S) = hA.measure.restrict (Icc 0 a) (B ∩ S) := by
    rw [Measure.restrict_apply (hB.inter hS), inter_eq_left.mpr (inter_subset_right.trans hSsub)]
  rw [h1, ← hA.map_rightInvIcc_volume_Ioo,
    Measure.map_apply hA.measurable_rightInvIcc (hB.inter hS),
    Measure.restrict_apply (hA.measurable_rightInvIcc (hB.inter hS)), preimage_inter, inter_assoc]
  exact measure_congr (ae_eq_set_inter (Filter.Eventually.of_forall fun _ ↦ Iff.rfl) hae.symm)

/-- Exact closed-subinterval pushforward: for `0 ≤ s₁` and `s₂ ≤ a`, `rightInvIcc A a b` pushes
Lebesgue measure on `[A⁻(s₁), A⁺(s₂)]` forward to `hA.measure.restrict [s₁, s₂]`. -/
theorem map_rightInvIcc_volume_Icc_subinterval (hA : IsCompactStieltjesOn A a b)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ a) :
    Measure.map (rightInvIcc A a b)
      (volume.restrict (Icc (clampedLeftLim A a b s₁) (clampedRightLim A a b s₂))) =
      hA.measure.restrict (Icc s₁ s₂) := by
  refine hA.map_rightInvIcc_volume_of_preimage_ae_eq measurableSet_Icc (Icc_subset_Icc hs₁ hs₂)
    (ae_eq_Icc_of_Ioo_subset (fun r hr ↦ ?_) (fun _ hr ↦ ?_))
  · have hrIoo : r ∈ Ioo 0 b := ⟨(hA.clampedLeftLim_mem_Icc s₁).1.trans_lt hr.1,
      hr.2.trans_le (hA.clampedRightLim_mem_Icc s₂).2⟩
    exact ⟨⟨(hA.le_rightInvIcc_iff_clampedLeftLim_le hrIoo).mpr hr.1.le,
      hA.rightInvIcc_le_of_lt_clampedRightLim hrIoo hr.2⟩, hrIoo⟩
  · exact ⟨(hA.le_rightInvIcc_iff_clampedLeftLim_le hr.2).mp hr.1.1,
      (hA.le_clampedRightLim_rightInvIcc ⟨hr.2.1.le, hr.2.2.le⟩).trans
        (hA.monotone_clampedRightLim hr.1.2)⟩

/-- Exact half-open-subinterval pushforward: for `0 ≤ s₁` and `s₂ ≤ a`, `rightInvIcc A a b` pushes
Lebesgue measure on `(A⁺(s₁), A⁺(s₂)]` forward to `hA.measure.restrict (s₁, s₂]`. -/
theorem map_rightInvIcc_volume_Ioc_subinterval (hA : IsCompactStieltjesOn A a b)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ a) :
    Measure.map (rightInvIcc A a b)
      (volume.restrict (Ioc (clampedRightLim A a b s₁) (clampedRightLim A a b s₂))) =
      hA.measure.restrict (Ioc s₁ s₂) := by
  refine hA.map_rightInvIcc_volume_of_preimage_ae_eq measurableSet_Ioc
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs₁ hs₂))
    ((ae_eq_Icc_of_Ioo_subset (fun r hr ↦ ?_) (fun _ hr ↦ ?_)).trans Ioc_ae_eq_Icc.symm)
  · have hrIoo : r ∈ Ioo 0 b := ⟨(hA.clampedRightLim_mem_Icc s₁).1.trans_lt hr.1,
      hr.2.trans_le (hA.clampedRightLim_mem_Icc s₂).2⟩
    exact ⟨⟨hA.lt_rightInvIcc_of_clampedRightLim_lt hrIoo hr.1,
      hA.rightInvIcc_le_of_lt_clampedRightLim hrIoo hr.2⟩, hrIoo⟩
  · exact ⟨hA.clampedRightLim_le_of_lt_rightInvIcc hr.2 hr.1.1,
      (hA.le_clampedRightLim_rightInvIcc ⟨hr.2.1.le, hr.2.2.le⟩).trans
        (hA.monotone_clampedRightLim hr.1.2)⟩

/-- Exact open-subinterval pushforward: for `0 ≤ s₁` and `s₂ ≤ a`, `rightInvIcc A a b` pushes
Lebesgue measure on `(A⁺(s₁), A⁻(s₂))` forward to `hA.measure.restrict (s₁, s₂)`. -/
theorem map_rightInvIcc_volume_Ioo_subinterval (hA : IsCompactStieltjesOn A a b)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ a) :
    Measure.map (rightInvIcc A a b)
      (volume.restrict (Ioo (clampedRightLim A a b s₁) (clampedLeftLim A a b s₂))) =
      hA.measure.restrict (Ioo s₁ s₂) := by
  refine hA.map_rightInvIcc_volume_of_preimage_ae_eq measurableSet_Ioo
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₁ hs₂))
    ((ae_eq_Icc_of_Ioo_subset (fun r hr ↦ ?_) (fun _ hr ↦ ?_)).trans Ioo_ae_eq_Icc.symm)
  · have hrIoo : r ∈ Ioo 0 b := ⟨(hA.clampedRightLim_mem_Icc s₁).1.trans_lt hr.1,
      hr.2.trans_le (hA.clampedLeftLim_mem_Icc s₂).2⟩
    exact ⟨⟨hA.lt_rightInvIcc_of_clampedRightLim_lt hrIoo hr.1,
      (hA.rightInvIcc_lt_iff_lt_clampedLeftLim hrIoo).mpr hr.2⟩, hrIoo⟩
  · exact ⟨hA.clampedRightLim_le_of_lt_rightInvIcc hr.2 hr.1.1,
      ((hA.rightInvIcc_lt_iff_lt_clampedLeftLim hr.2).mp hr.1.2).le⟩

/-- Exact closed-subinterval Revuz–Yor Bochner time-change formula. -/
theorem setIntegral_Icc_subinterval_rightInvIcc_eq (hA : IsCompactStieltjesOn A a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ a)
    (hF : AEStronglyMeasurable F (hA.measure.restrict (Icc s₁ s₂))) :
    ∫ s in Icc s₁ s₂, F s ∂hA.measure =
      ∫ r in Icc (clampedLeftLim A a b s₁) (clampedRightLim A a b s₂),
        F (rightInvIcc A a b r) := by
  rw [← hA.map_rightInvIcc_volume_Icc_subinterval hs₁ hs₂] at hF ⊢
  exact integral_map hA.measurable_rightInvIcc.aemeasurable hF

/-- Exact half-open-subinterval Revuz–Yor Bochner time-change formula. -/
theorem setIntegral_Ioc_subinterval_rightInvIcc_eq (hA : IsCompactStieltjesOn A a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ a)
    (hF : AEStronglyMeasurable F (hA.measure.restrict (Ioc s₁ s₂))) :
    ∫ s in Ioc s₁ s₂, F s ∂hA.measure =
      ∫ r in Ioc (clampedRightLim A a b s₁) (clampedRightLim A a b s₂),
        F (rightInvIcc A a b r) := by
  rw [← hA.map_rightInvIcc_volume_Ioc_subinterval hs₁ hs₂] at hF ⊢
  exact integral_map hA.measurable_rightInvIcc.aemeasurable hF

/-- Exact open-subinterval Revuz–Yor Bochner time-change formula. -/
theorem setIntegral_Ioo_subinterval_rightInvIcc_eq (hA : IsCompactStieltjesOn A a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ a)
    (hF : AEStronglyMeasurable F (hA.measure.restrict (Ioo s₁ s₂))) :
    ∫ s in Ioo s₁ s₂, F s ∂hA.measure =
      ∫ r in Ioo (clampedRightLim A a b s₁) (clampedLeftLim A a b s₂),
        F (rightInvIcc A a b r) := by
  rw [← hA.map_rightInvIcc_volume_Ioo_subinterval hs₁ hs₂] at hF ⊢
  exact integral_map hA.measurable_rightInvIcc.aemeasurable hF

/-- Atom-guarded subinterval Revuz–Yor time-change formula: if `r₁` equals `0` or the left limit at
`rightInvIcc A a b r₁` and `r₂` equals `b` or the right limit at `rightInvIcc A a b r₂`, then
integrating `F` over `[rightInvIcc A a b r₁, rightInvIcc A a b r₂]` against `hA.measure` equals
integrating `F ∘ rightInvIcc A a b` over `[r₁, r₂]` against Lebesgue measure. -/
theorem setIntegral_Icc_rightInvIcc_of_endpoint_eq (hA : IsCompactStieltjesOn A a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E} {r₁ r₂ : ℝ}
    (h₁ : r₁ = 0 ∨ clampedLeftLim A a b (rightInvIcc A a b r₁) = r₁)
    (h₂ : r₂ = b ∨ clampedRightLim A a b (rightInvIcc A a b r₂) = r₂)
    (hF : AEStronglyMeasurable F
      (hA.measure.restrict (Icc (rightInvIcc A a b r₁) (rightInvIcc A a b r₂)))) :
    ∫ s in Icc (rightInvIcc A a b r₁) (rightInvIcc A a b r₂), F s ∂hA.measure =
      ∫ r in Icc r₁ r₂, F (rightInvIcc A a b r) := by
  have hL : clampedLeftLim A a b (rightInvIcc A a b r₁) = r₁ :=
    h₁.elim (fun h ↦ by rw [h, rightInvIcc_of_nonpos _ _ _ le_rfl,
      clampedLeftLim_of_nonpos _ _ _ le_rfl]) id
  have hR : clampedRightLim A a b (rightInvIcc A a b r₂) = r₂ :=
    h₂.elim (fun h ↦ by rw [h, rightInvIcc_of_ge _ hA.pos_right le_rfl,
      clampedRightLim_of_ge _ hA.pos_left.le le_rfl]) id
  rw [hA.setIntegral_Icc_subinterval_rightInvIcc_eq (hA.rightInvIcc_mem_Icc r₁).1
    (hA.rightInvIcc_mem_Icc r₂).2 hF, hL, hR]

end IsCompactStieltjesOn

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: the identity function satisfies `IsCompactStieltjesOn id 1 1`. -/
theorem exists_isCompactStieltjesOn : ∃ A a b, IsCompactStieltjesOn A a b :=
  ⟨id, 1, 1, zero_lt_one, zero_lt_one, monotoneOn_id, rfl, rfl, fun _ _ ↦ continuousWithinAt_id⟩

/-- Negative witness: the identically zero function fails `IsCompactStieltjesOn _ 1 1`. -/
theorem exists_not_isCompactStieltjesOn : ∃ A a b, ¬ IsCompactStieltjesOn A a b :=
  ⟨fun _ ↦ 0, 1, 1, fun h ↦ zero_ne_one h.apply_right⟩

/-- Sharpness witness for the jump at `0`: for `A(s) = 0` (`s ≤ 0`) and `A(s) = 1` (`0 < s`) on
`[0, 1]`, `A` satisfies `IsCompactStieltjesOn A 1 1`, puts mass `1` at `{0}`, and at `r = 1/2`
satisfies `A (rightInvIcc A 1 1 (1/2)) = 0 < 1/2` while `clampedRightLim` reaches `1`. -/
theorem exists_isCompactStieltjesOn_apply_rightInvIcc_lt :
    ∃ A a b, IsCompactStieltjesOn A a b ∧
      ∃ r ∈ Ioo 0 b, A (rightInvIcc A a b r) < r ∧
        r ≤ clampedRightLim A a b (rightInvIcc A a b r) := by
  let A : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else 1
  have hA : IsCompactStieltjesOn A 1 1 := by
    refine ⟨zero_lt_one, zero_lt_one, fun x _ y _ hxy ↦ ?_, by simp [A], by simp [A],
      fun s hs ↦ ?_⟩
    · dsimp [A]; split_ifs <;> linarith
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [A, not_le.mpr hs.1])
      filter_upwards [self_mem_nhdsWithin] with u (hu : s ≤ u)
      simp [A, not_le.mpr (hs.1.trans_le hu)]
  have hinv : rightInvIcc A 1 1 (1 / 2 : ℝ) = 0 := by
    rw [rightInvIcc_of_mem_Ioo _ _ _ ⟨by norm_num, by norm_num⟩]
    have hset : {s ∈ Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < A s} = Ioc 0 1 := by
      ext s; simp only [mem_ofPred_eq, mem_Icc, mem_Ioc, A]
      split_ifs <;> constructor <;> intro h <;> grind
    rw [hset, csInf_Ioc zero_lt_one]
  refine ⟨A, 1, 1, hA, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_,
    hA.le_clampedRightLim_rightInvIcc ⟨by norm_num, by norm_num⟩⟩
  rw [hinv]; norm_num [A]

/-- Sharpness witness for subinterval atom discrepancy: for `A(s) = s + 1_{[1/2, 1]}(s)` on `[0, 1]`
(with `b = 2`), at `r₁ = 0` and `r₂ = 1` the endpoint guard fails at `r₂ = 1` and
`∫ s in [C_0, C_1], 1 ∂hA.measure = 3/2 ≠ 1 = ∫ r in [0, 1], 1`. -/
theorem exists_isCompactStieltjesOn_subinterval_integral_ne :
    ∃ (A : ℝ → ℝ) (a b : ℝ) (hA : IsCompactStieltjesOn A a b) (r₁ r₂ : ℝ),
      0 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ ≤ b ∧
        (∫ _ in Icc (rightInvIcc A a b r₁) (rightInvIcc A a b r₂), (1 : ℝ) ∂hA.measure) ≠
          ∫ _ in Icc r₁ r₂, (1 : ℝ) := by
  let A : ℝ → ℝ := fun s ↦ s + if (1 / 2 : ℝ) ≤ s then 1 else 0
  have hA : IsCompactStieltjesOn A 1 2 := by
    refine ⟨zero_lt_one, by norm_num, fun x _ y _ hxy ↦ ?_, by norm_num [A], by norm_num [A],
      fun s _ ↦ ?_⟩
    · dsimp [A]; split_ifs <;> linarith
    · by_cases hs : (1 / 2 : ℝ) ≤ s
      · have hcont : ContinuousWithinAt (fun u : ℝ ↦ u + 1) (Ici s) s :=
          continuousWithinAt_id.add continuousWithinAt_const
        refine hcont.congr_of_eventuallyEq ?_ (by simp only [A, hs, ↓reduceIte])
        filter_upwards [self_mem_nhdsWithin] with u (hu : s ≤ u)
        simp only [A, hs.trans hu, ↓reduceIte]
      · push Not at hs
        refine continuousWithinAt_id.congr_of_eventuallyEq ?_
          (by simp only [A, not_le.mpr hs, ↓reduceIte, add_zero, id_eq])
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with u (hu : u < 1 / 2)
        simp only [A, not_le.mpr hu, ↓reduceIte, add_zero, id_eq]
  have hinv1 : rightInvIcc A 1 2 1 = 1 / 2 := by
    rw [rightInvIcc_of_mem_Ioo _ _ _ ⟨zero_lt_one, by norm_num⟩]
    have hset : {s ∈ Icc (0 : ℝ) 1 | (1 : ℝ) < A s} = Icc (1 / 2) 1 := by
      ext s; simp only [mem_ofPred_eq, mem_Icc, A]
      split_ifs <;> constructor <;> intro h <;> grind
    rw [hset, csInf_Icc (by norm_num)]
  have hR : clampedRightLim A 1 2 (1 / 2) = 3 / 2 := by
    rw [hA.clampedRightLim_eq_apply_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; norm_num [A]
  refine ⟨A, 1, 2, hA, 0, 1, le_rfl, zero_le_one, by norm_num, ?_⟩
  rw [rightInvIcc_of_nonpos _ _ _ le_rfl, hinv1, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, Measure.real, hA.measure_Icc, hR,
    clampedLeftLim_of_nonpos _ _ _ le_rfl, sub_zero, ENNReal.toReal_ofReal (by norm_num),
    Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  norm_num

end MeasureTheory
