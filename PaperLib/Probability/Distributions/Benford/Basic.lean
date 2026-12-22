module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.IdentDistrib

import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier

/-!
# Foundations of Benford's Law: Mantissa, Measure, Weyl and Fourier Criteria

Foundational deterministic and probabilistic theory of Benford's law in an arbitrary base
$b > 1$, built directly on `CircleMethod.stdExp`, `PaperLib.NumberTheory.Equidistribution`,
`TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier`,
`Mathlib.MeasureTheory.Measure.Prokhorov`, and `Mathlib.Analysis.Fourier.RiemannLebesgueLemma`:

- **Mantissa** (`PaperLib.Real.mantissa`): base-$b$ mantissa $b^{\{\log_b x\}}$, uniqueness of
  $x = m b^k$, shift/inversion formulas, measurability, and `CircleMethod.stdExp` invariance.
- **Benford measure** (`PaperLib.ProbabilityTheory.benfordMeasure`): pushforward of Lebesgue
  measure on $[0, 1)$ by $t \mapsto b^t$, probability measure instance, interval measure formula
  $\mu_b([1, a)) = \log_b a$, absence of atoms, density $(t \log b)^{-1} \mathbf{1}_{[1, b)}$,
  vanishing Fourier moments, and pushforward to `AddCircle.haarAddCircle`.
- **Deterministic Benford sequences** (`PaperLib.Real.IsBenfordSeqInIco`,
  `PaperLib.Real.IsBenfordSeq`): equivalence with
  `Real.IsEquidistributedModOne (fun n ↦ Real.logb b (u n))`, `Finset.range` indexing, shift
  invariance, Weyl's criterion, and Kronecker–Weyl for $c^n$.
- **Random Benford predicates and torus Fourier criteria**
  (`PaperLib.ProbabilityTheory.IsBenfordMeasure`, `PaperLib.ProbabilityTheory.IsBenfordRV`,
  `PaperLib.ProbabilityTheory.IsAEBenfordSeq`, `PaperLib.ProbabilityTheory.TendsToBenford`):
  a.s. Weyl criterion, `PaperLib.ProbabilityTheory.stdExpLogbMax`, torus Fourier uniqueness on
  $[1, b]$ (automatically killing boundary atoms at $1, b$), and Prokhorov weak convergence
  criterion.
- **Identically distributed remark, powers $X^n$, and separation witnesses**: characterizations
  for identically distributed and power sequences (with AC sufficient conditions via
  Riemann–Lebesgue), plus concrete `[Nontrivial]` and separation witnesses.

## Main declarations

- `PaperLib.CircleMethod.stdExp_int_mul_eq_fourier`
- `PaperLib.Real.mantissa`, `PaperLib.Real.existsUnique_mantissa_mul_zpow`,
  `PaperLib.Real.stdExp_logb_mantissa`, `PaperLib.Real.measurable_mantissa`
- `PaperLib.ProbabilityTheory.benfordMeasure`,
  `PaperLib.ProbabilityTheory.benfordMeasure_apply_Ico`,
  `PaperLib.ProbabilityTheory.benfordMeasure_eq_withDensity`,
  `PaperLib.ProbabilityTheory.map_logb_benfordMeasure_eq_haarAddCircle`
- `PaperLib.Real.IsBenfordSeqInIco`, `PaperLib.Real.IsBenfordSeq`,
  `PaperLib.Real.isBenfordSeq_iff_isEquidistributedModOne_logb`,
  `PaperLib.Real.isBenfordSeq_iff_weyl`, `PaperLib.Real.isBenfordSeq_pow_iff`
- `PaperLib.ProbabilityTheory.IsBenfordMeasure`, `PaperLib.ProbabilityTheory.IsBenfordRV`,
  `PaperLib.ProbabilityTheory.IsAEBenfordSeq`, `PaperLib.ProbabilityTheory.TendsToBenford`,
  `PaperLib.ProbabilityTheory.stdExpLogbMax`,
  `PaperLib.ProbabilityTheory.isAEBenfordSeq_iff_weyl`,
  `PaperLib.ProbabilityTheory.eq_benfordMeasure_of_forall_integral_stdExp_logb_eq_zero`,
  `PaperLib.ProbabilityTheory.isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero`,
  `PaperLib.ProbabilityTheory.tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero`
- `PaperLib.ProbabilityTheory.tendsToBenford_iff_isBenfordRV_of_identDistrib`,
  `PaperLib.ProbabilityTheory.isBenfordRV_of_isAEBenfordSeq_of_identDistrib`,
  `PaperLib.ProbabilityTheory.isAEBenfordSeq_pow_iff_measure_rat_rpow_eq_zero`,
  `PaperLib.ProbabilityTheory.tendsToBenford_pow_iff_forall_tendsto_integral_stdExp_mul_logb_zero`,
  `PaperLib.ProbabilityTheory.isAEBenfordSeq_pow_of_ac`,
  `PaperLib.ProbabilityTheory.tendsToBenford_pow_of_ac`
- `PaperLib.ProbabilityTheory.isAEBenfordSeq_const_of_isBenfordSeq`,
  `PaperLib.ProbabilityTheory.not_tendsto_const_of_isBenfordSeq`,
  `PaperLib.ProbabilityTheory.tendsToBenford_const_of_isBenfordRV`,
  `PaperLib.ProbabilityTheory.not_isAEBenfordSeq_const_of_pos`
-/

public section

open MeasureTheory Filter Topology

/-! ### Additive character bridge to `UnitAddCircle` -/

namespace PaperLib.CircleMethod

/-- Bridge relating `CircleMethod.stdExp` to Mathlib's `fourier` on `UnitAddCircle`. -/
theorem stdExp_int_mul_eq_fourier (h : ℤ) (x : ℝ) :
    _root_.CircleMethod.stdExp ((h : ℝ) * x) = AddCircle.fourier (T :=
        (1 : ℝ)) h (x : UnitAddCircle) := by
  rw [AddCircle.fourier_coe_apply, _root_.CircleMethod.stdExp_def]; congr 1; push_cast; ring

end PaperLib.CircleMethod

/-! ### Mantissa in base `b` -/

namespace PaperLib.Real

/-- The base-$b$ mantissa (significand) of $x \in \mathbb{R}$, defined as $b^{\{\log_b x\}}$.
For $b > 1$ and $x > 0$, this is the unique $m \in [1, b)$ with $x = m b^k$ ($k \in \mathbb{Z}$). -/
noncomputable def mantissa (b x : ℝ) : ℝ :=
  b ^ Int.fract (Real.logb b x)

theorem mantissa_def (b x : ℝ) : mantissa b x = b ^ Int.fract (Real.logb b x) := by rfl

/-- For every $b \ge 1$ and $x \in \mathbb{R}$, `1 ≤ PaperLib.Real.mantissa b x`. -/
theorem one_le_mantissa {b : ℝ} (hb : 1 ≤ b) (x : ℝ) : 1 ≤ mantissa b x :=
  Real.one_le_rpow hb (Int.fract_nonneg _)

/-- For every $b > 1$ and $x \in \mathbb{R}$, `PaperLib.Real.mantissa b x < b`. -/
theorem mantissa_lt_base {b : ℝ} (hb : 1 < b) (x : ℝ) : mantissa b x < b := by
  rw [mantissa_def]
  simpa only [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_lt hb (Int.fract_lt_one (Real.logb b x))

/-- For every $b > 0$ and $x \in \mathbb{R}$, `0 < PaperLib.Real.mantissa b x`. -/
theorem mantissa_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < mantissa b x :=
  Real.rpow_pos_of_pos hb _

/-- For every $b > 1$ and $x \in \mathbb{R}$, `PaperLib.Real.mantissa b x ∈ Set.Ico 1 b`. -/
theorem mantissa_mem_Ico {b : ℝ} (hb : 1 < b) (x : ℝ) : mantissa b x ∈ Set.Ico 1 b :=
  ⟨one_le_mantissa hb.le x, mantissa_lt_base hb x⟩

@[simp, grind =]
theorem logb_mantissa {b : ℝ} (hb : 1 < b) (x : ℝ) :
    Real.logb b (mantissa b x) = Int.fract (Real.logb b x) :=
  Real.logb_rpow (zero_lt_one.trans hb) hb.ne'

/-- For $b > 1$, $h \in \mathbb{Z}$, and $x \in \mathbb{R}$, $e(h \log_b (\cdot))$ agrees on
`mantissa b x` and $x$. -/
theorem stdExp_logb_mantissa {b : ℝ} (hb : 1 < b) (h : ℤ) (x : ℝ) :
    CircleMethod.stdExp ((h : ℝ) * Real.logb b (mantissa b x)) =
      CircleMethod.stdExp ((h : ℝ) * Real.logb b x) := by
  rw [logb_mantissa hb, CircleMethod.stdExp_int_mul, CircleMethod.stdExp_fract,
    ← CircleMethod.stdExp_int_mul]

/-- Scientific notation factorization: for $b > 1$ and $x > 0$,
`mantissa b x * b ^ ⌊Real.logb b x⌋ = x`. -/
theorem mantissa_mul_zpow_floor_logb {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    mantissa b x * b ^ ⌊Real.logb b x⌋ = x := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [mantissa_def, ← Real.rpow_intCast b ⌊Real.logb b x⌋, ← Real.rpow_add hb0,
    Int.fract_add_floor, Real.rpow_logb hb0 hb.ne' hx]

/-- Existence and uniqueness of the scientific notation factorization: for $b > 1$ and $x > 0$,
there is a unique pair $(m, k) \in [1, b) \times \mathbb{Z}$ with $x = m b^k$. -/
theorem existsUnique_mantissa_mul_zpow {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    ∃! p : ℝ × ℤ, p.1 ∈ Set.Ico 1 b ∧ x = p.1 * b ^ p.2 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  refine ⟨(mantissa b x, ⌊Real.logb b x⌋),
    ⟨mantissa_mem_Ico hb x, (mantissa_mul_zpow_floor_logb hb hx).symm⟩, ?_⟩
  rintro ⟨m, k⟩ ⟨⟨hm1, hmb⟩, hxeq⟩
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have hlog : Real.logb b x = Real.logb b m + k := by
    rw [hxeq, Real.logb_mul hm0.ne' (zpow_ne_zero k hb0.ne'),
      ← Real.rpow_intCast b k, Real.logb_rpow hb0 hb.ne']
  have hlt : Real.logb b m < 1 := (Real.logb_lt_logb hb hm0 hmb).trans_eq (Real.logb_self_eq_one hb)
  have hk : ⌊Real.logb b x⌋ = k := by
    rw [Int.floor_eq_iff, hlog]; exact ⟨by linarith [Real.logb_nonneg hb hm1], by linarith⟩
  have hm : m = mantissa b x := by
    rw [mantissa_def, Int.fract, hk, hlog, add_sub_cancel_right, Real.rpow_logb hb0 hb.ne' hm0]
  exact Prod.ext hm hk.symm

@[simp, grind =]
theorem mantissa_mul_zpow {b : ℝ} (hb : 1 < b) (x : ℝ) (k : ℤ) :
    mantissa b (x * b ^ k) = mantissa b x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hb0 : 0 < b := zero_lt_one.trans hb
    rw [mantissa_def, mantissa_def, Real.logb_mul hx (zpow_ne_zero k hb0.ne'),
      ← Real.rpow_intCast b k, Real.logb_rpow hb0 hb.ne', Int.fract_add_intCast]

@[simp, grind =]
theorem mantissa_one (b : ℝ) : mantissa b 1 = 1 := by simp [mantissa_def]

@[simp, grind =]
theorem mantissa_zpow {b : ℝ} (hb : 1 < b) (k : ℤ) : mantissa b (b ^ k) = 1 := by
  simpa only [one_mul, mantissa_one] using mantissa_mul_zpow hb 1 k

/-- Every element of $[1, b)$ is its own base-$b$ mantissa. -/
theorem mantissa_of_mem_Ico {b x : ℝ} (hb : 1 < b) (hx : x ∈ Set.Ico 1 b) :
    mantissa b x = x := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hx0 : 0 < x := zero_lt_one.trans_le hx.1
  have hlt : Real.logb b x < 1 :=
    (Real.logb_lt_logb hb hx0 hx.2).trans_eq (Real.logb_self_eq_one hb)
  rw [mantissa_def, Int.fract_eq_self.mpr ⟨Real.logb_nonneg hb hx.1, hlt⟩,
    Real.rpow_logb hb0 hb.ne' hx0]

@[simp, grind =]
theorem mantissa_mantissa {b : ℝ} (hb : 1 < b) (x : ℝ) :
    mantissa b (mantissa b x) = mantissa b x :=
  mantissa_of_mem_Ico hb (mantissa_mem_Ico hb x)

theorem mantissa_eq_one_iff_fract {b : ℝ} (hb : 1 < b) (x : ℝ) :
    mantissa b x = 1 ↔ Int.fract (Real.logb b x) = 0 :=
  ⟨fun h ↦ by simpa only [logb_mantissa hb, Real.logb_one] using congrArg (Real.logb b) h,
    fun h ↦ by rw [mantissa_def, h, Real.rpow_zero]⟩

/-- For $b > 1$ and $x > 0$, `mantissa b x = 1` iff $x$ is an integer power of $b$. -/
theorem mantissa_eq_one_iff {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    mantissa b x = 1 ↔ ∃ k : ℤ, x = b ^ k :=
  ⟨fun h ↦ ⟨⌊Real.logb b x⌋, by
      have := mantissa_mul_zpow_floor_logb hb hx; rwa [h, one_mul, eq_comm] at this⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ mantissa_zpow hb k⟩

/-- Measurability of `PaperLib.Real.mantissa b` for every real parameter $b$. -/
@[fun_prop]
theorem measurable_mantissa (b : ℝ) : Measurable (mantissa b) := by
  unfold mantissa
  exact measurable_const.pow (measurable_fract.comp (Real.measurable_log.div_const _))

/-- Inversion formula for the base-$b$ mantissa ($b > 1$). -/
theorem mantissa_inv {b : ℝ} (hb : 1 < b) (x : ℝ) :
    mantissa b x⁻¹ = if mantissa b x = 1 then 1 else b / mantissa b x := by
  rw [mantissa_def, Real.logb_inv]
  by_cases h : Int.fract (Real.logb b x) = 0
  · have hneg : Int.fract (-Real.logb b x) = 0 := Int.fract_neg_eq_zero.mpr h
    simp [hneg, (mantissa_eq_one_iff_fract hb x).mpr h]
  · have hm : mantissa b x ≠ 1 := fun hm1 ↦ h ((mantissa_eq_one_iff_fract hb x).mp hm1)
    rw [Int.fract_neg h, ite_eq_right hm, Real.rpow_sub (zero_lt_one.trans hb), Real.rpow_one,
      mantissa_def]

/-- Division-by-base formula for the base-$b$ mantissa ($b > 1$). -/
theorem mantissa_div_self_base {b : ℝ} (hb : 1 < b) (x : ℝ) :
    mantissa b (b / x) = if mantissa b x = 1 then 1 else b / mantissa b x := by
  rw [show b / x = x⁻¹ * b ^ (1 : ℤ) by rw [zpow_one, div_eq_inv_mul],
    mantissa_mul_zpow hb, mantissa_inv hb]

end PaperLib.Real

/-! ### Benford probability measure -/

namespace PaperLib.ProbabilityTheory

/-- The Benford probability measure $\mu_b$ in base $b$, defined as the pushforward of Lebesgue
measure restricted to $[0, 1)$ under $t \mapsto b^t$. For $b > 1$, $\mu_b([1, a)) = \log_b a$. -/
noncomputable def benfordMeasure (b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun t : ℝ ↦ b ^ t)

theorem benfordMeasure_def (b : ℝ) :
    benfordMeasure b = (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun t : ℝ ↦ b ^ t) := by rfl

private theorem isProbabilityMeasure_volume_restrict_Ico_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Ico]

/-- `benfordMeasure b` is a probability measure for every real parameter $b$. -/
@[instance]
theorem isProbabilityMeasure_benfordMeasure (b : ℝ) :
    IsProbabilityMeasure (benfordMeasure b) := by
  have _ := isProbabilityMeasure_volume_restrict_Ico_zero_one
  rw [benfordMeasure_def]
  infer_instance

private lemma haarAddCircle_eq_volume_unit :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simp only [ENNReal.ofReal_one, one_smul] at h
  exact h.symm

/-- For $b > 1$ and $1 \le a \le b$, `benfordMeasure b (Set.Ico 1 a)` equals
`ENNReal.ofReal (Real.logb b a)`. -/
theorem benfordMeasure_apply_Ico {b a : ℝ} (hb : 1 < b) (ha1 : 1 ≤ a) (hab : a ≤ b) :
    benfordMeasure b (Set.Ico 1 a) = ENNReal.ofReal (Real.logb b a) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hmeas : Measurable (fun t : ℝ ↦ b ^ t) := measurable_const.pow measurable_id
  rw [benfordMeasure_def, Measure.map_apply hmeas measurableSet_Ico,
    Measure.restrict_apply (hmeas measurableSet_Ico)]
  have hlog_le : Real.logb b a ≤ 1 :=
    (Real.logb_le_logb_of_le hb ha0 hab).trans_eq (Real.logb_self_eq_one hb)
  have hset : ((fun t : ℝ ↦ b ^ t) ⁻¹' Set.Ico 1 a) ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico 0 (Real.logb b a) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨⟨_, ht2⟩, ht0, _⟩ ↦ ⟨ht0, (Real.lt_logb_iff_rpow_lt hb ha0).mpr ht2⟩,
      fun ⟨ht0, htl⟩ ↦ ⟨⟨Real.one_le_rpow hb.le ht0, (Real.lt_logb_iff_rpow_lt hb ha0).mp htl⟩,
        ht0, htl.trans_le hlog_le⟩⟩
  rw [hset, Real.volume_Ico, sub_zero]

/-- For $b > 1$ and $1 \le a \le b$, `(benfordMeasure b).real (Set.Ico 1 a) = Real.logb b a`. -/
theorem benfordMeasure_real_apply_Ico {b a : ℝ} (hb : 1 < b) (ha1 : 1 ≤ a) (hab : a ≤ b) :
    (benfordMeasure b).real (Set.Ico 1 a) = Real.logb b a := by
  rw [Measure.real, benfordMeasure_apply_Ico hb ha1 hab,
    ENNReal.toReal_ofReal (Real.logb_nonneg hb ha1)]

/-- For $b > 1$, `benfordMeasure b` is concentrated on $[1, b)$. -/
theorem benfordMeasure_compl_Ico {b : ℝ} (hb : 1 < b) :
    benfordMeasure b (Set.Ico 1 b)ᶜ = 0 := by
  have hmeas : Measurable (fun t : ℝ ↦ b ^ t) := measurable_const.pow measurable_id
  rw [benfordMeasure_def, Measure.map_apply hmeas measurableSet_Ico.compl,
    Measure.restrict_apply (hmeas measurableSet_Ico.compl)]
  have hempty : ((fun t : ℝ ↦ b ^ t) ⁻¹' (Set.Ico 1 b)ᶜ) ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro t ⟨ht, h0, h1⟩
    exact ht ⟨Real.one_le_rpow hb.le h0,
      by simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hb h1⟩
  rw [hempty, measure_empty]

/-- Almost every point under `benfordMeasure b` ($b > 1$) lies in $[1, b)$. -/
theorem ae_mem_Ico_benfordMeasure {b : ℝ} (hb : 1 < b) :
    ∀ᵐ x ∂(benfordMeasure b), x ∈ Set.Ico 1 b :=
  measure_mono_null (fun _ hx ↦ hx) (benfordMeasure_compl_Ico hb)

/-- For $b > 1$, `benfordMeasure b` is atomless: every singleton has measure zero. -/
theorem benfordMeasure_singleton {b : ℝ} (hb : 1 < b) (x : ℝ) :
    benfordMeasure b {x} = 0 := by
  have hmeas : Measurable (fun t : ℝ ↦ b ^ t) := measurable_const.pow measurable_id
  rw [benfordMeasure_def, Measure.map_apply hmeas (measurableSet_singleton x),
    Measure.restrict_apply (hmeas (measurableSet_singleton x))]
  have hsub : Set.Subsingleton (((fun t : ℝ ↦ b ^ t) ⁻¹' {x}) ∩ Set.Ico (0 : ℝ) 1) :=
    fun _ ht₁ _ ht₂ ↦ (Real.strictMono_rpow_of_base_gt_one hb).injective (ht₁.1.trans ht₂.1.symm)
  exact hsub.countable.measure_zero volume

/-- Integral change-of-variables formula for `benfordMeasure b`. -/
theorem integral_benfordMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) {f : ℝ → E} (hf : AEStronglyMeasurable f (benfordMeasure b)) :
    ∫ x, f x ∂(benfordMeasure b) = ∫ t in Set.Ico (0 : ℝ) 1, f (b ^ t) := by
  rw [benfordMeasure_def]; exact integral_map (measurable_const.pow measurable_id).aemeasurable hf

/-- Density representation of `benfordMeasure b` ($b > 1$): it is absolutely continuous with
respect to Lebesgue measure with density $(t \log b)^{-1} \mathbf{1}_{[1, b)}(t)$. -/
theorem benfordMeasure_eq_withDensity {b : ℝ} (hb : 1 < b) :
    benfordMeasure b = volume.withDensity
      (fun x ↦ ENNReal.ofReal ((Set.Ico 1 b).indicator (fun t ↦ (t * Real.log b)⁻¹) x)) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  let f : ℝ → ℝ := fun t ↦ (t * Real.log b)⁻¹
  let g : ℝ → ENNReal := fun x ↦ ENNReal.ofReal ((Set.Ico 1 b).indicator f x)
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [withDensity_apply g measurableSet_Iic]
  by_cases ha1 : a < 1
  · have hl : benfordMeasure b (Set.Iic a) = 0 :=
      measure_mono_null (show Set.Iic a ⊆ (Set.Ico 1 b)ᶜ from
        fun x hx hmem ↦ by linarith [Set.mem_Iic.mp hx, hmem.1]) (benfordMeasure_compl_Ico hb)
    have hr : ∫⁻ x in Set.Iic a, g x = 0 := setLIntegral_eq_zero measurableSet_Iic
      fun x hx ↦ by
        have hnot : x ∉ Set.Ico 1 b := fun h ↦ by linarith [Set.mem_Iic.mp hx, h.1]
        simp [g, Set.indicator_of_notMem hnot]
    rw [hl, hr]
  · push Not at ha1
    set c : ℝ := min a b
    have hc1 : 1 ≤ c := le_min ha1 hb.le
    have hbenf : benfordMeasure b (Set.Iic a) = ENNReal.ofReal (Real.logb b c) := by
      rw [← benfordMeasure_apply_Ico hb hc1 (min_le_right a b)]
      refine measure_congr ?_
      filter_upwards [ae_mem_Ico_benfordMeasure hb,
        compl_mem_ae_iff.mpr (benfordMeasure_singleton hb a)] with x hx hxa
      simp only [Set.mem_Iic, Set.mem_Ico, c, lt_min_iff]
      exact ⟨fun h ↦ ⟨hx.1, lt_of_le_of_ne h hxa, hx.2⟩, fun ⟨_, h, _⟩ ↦ h.le⟩
    have hlint : ∫⁻ x in Set.Iic a, g x = ∫⁻ x in Set.Ioc 1 c, ENNReal.ofReal (f x) := by
      have hind : ∀ x, g x = (Set.Ico 1 b).indicator (fun t ↦ ENNReal.ofReal (f t)) x := fun x ↦ by
        by_cases hx : x ∈ Set.Ico 1 b <;> simp [g, hx]
      simp_rw [hind]
      rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      refine setLIntegral_congr ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) 1),
        compl_mem_ae_iff.mpr (measure_singleton (μ := volume) b)] with x hx1 hxb
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_Ioc, c,
        le_min_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hx1), h3, h2.le⟩,
        fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1.le, lt_of_le_of_ne h2 hxb⟩, h3⟩⟩
    have hcont : ContinuousOn f (Set.Icc 1 c) := fun x hx ↦
      ((continuousAt_id.mul continuousAt_const).inv₀
        (mul_ne_zero (zero_lt_one.trans_le hx.1).ne' hlogb_pos.ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.uIcc 1 c, HasDerivAt (Real.logb b) (f x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le hc1] at hx
      exact ((Real.hasDerivAt_log (zero_lt_one.trans_le hx.1).ne').div_const
        (Real.log b)).congr_deriv (by simp [f, div_eq_mul_inv, mul_comm])
    have hint : ∫ x in (1 : ℝ)..c, f x = Real.logb b c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Set.uIcc_of_le hc1 ▸ hcont).intervalIntegrable), Real.logb_one, sub_zero]
    rw [hbenf, hlint, ← hint, intervalIntegral.integral_of_le hc1,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
          inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans hx.1).le hlogb_pos.le))]

/-- Pushforward of `benfordMeasure b` ($b > 1$) under `x ↦ (Real.logb b x : UnitAddCircle)` is
Haar probability measure `AddCircle.haarAddCircle` on `UnitAddCircle`. -/
theorem map_logb_benfordMeasure_eq_haarAddCircle {b : ℝ} (hb : 1 < b) :
    (benfordMeasure b).map (fun x : ℝ ↦ (Real.logb b x : UnitAddCircle)) =
      AddCircle.haarAddCircle := by
  have hφ : Measurable (fun x : ℝ ↦ (Real.logb b x : UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp (Real.measurable_log.div_const _)
  have hpow : Measurable (fun t : ℝ ↦ b ^ t) := measurable_const.pow measurable_id
  rw [benfordMeasure_def, Measure.map_map hφ hpow]
  have hcomp : (fun x : ℝ ↦ (Real.logb b x : UnitAddCircle)) ∘ (fun t : ℝ ↦ b ^ t) =
      ((↑) : ℝ → UnitAddCircle) :=
    funext fun t ↦ by simp only [Function.comp_apply, Real.logb_rpow (zero_lt_one.trans hb) hb.ne']
  rw [hcomp, Measure.restrict_congr_set Ico_ae_eq_Ioc, haarAddCircle_eq_volume_unit]
  simpa only [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq

/-- Nonzero integer Fourier moments of `benfordMeasure b` ($b > 1$) vanish identically. -/
theorem integral_stdExp_logb_benfordMeasure {b : ℝ} (hb : 1 < b) {h : ℤ} (hh : h ≠ 0) :
    ∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x) ∂(benfordMeasure b) = 0 := by
  have hφ : Measurable (fun x : ℝ ↦ (Real.logb b x : UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp (Real.measurable_log.div_const _)
  calc ∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x) ∂(benfordMeasure b)
    _ = ∫ x, AddCircle.fourier (T :=
        (1 : ℝ)) h (Real.logb b x : UnitAddCircle) ∂(benfordMeasure b) := by
      simp_rw [CircleMethod.stdExp_int_mul_eq_fourier]
    _ = ∫ t : UnitAddCircle, AddCircle.fourier (T := (1 : ℝ)) h t
          ∂((benfordMeasure b).map (fun x : ℝ ↦ (Real.logb b x : UnitAddCircle))) :=
      (integral_map hφ.aemeasurable
        (AddCircle.fourier (T := (1 : ℝ)) h).continuous.aestronglyMeasurable).symm
    _ = ∫ t : UnitAddCircle, AddCircle.fourier (T := (1 : ℝ)) h t ∂AddCircle.haarAddCircle := by
      rw [map_logb_benfordMeasure_eq_haarAddCircle hb]
    _ = 0 := by
      simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, neg_eq_zero, hh] using
        congr_fun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) 0) (-h)

end PaperLib.ProbabilityTheory

/-! ### Deterministic Benford sequences and Weyl's criterion -/

namespace PaperLib.Real

/-- A sequence $v : \mathbb{N} \to \mathbb{R}$ is Benford in $[1, b)$ if for every $a \in [1, b)$,
the empirical proportion of indices $n \in \{1, \dots, N\}$ with $v_n \in [1, a)$ converges to
$\log_b a$ as $N \to \infty$. -/
def IsBenfordSeqInIco (b : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ a, 1 ≤ a → a < b →
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (v n))
      Filter.atTop (nhds (Real.logb b a))

theorem isBenfordSeqInIco_def (b : ℝ) (v : ℕ → ℝ) :
    IsBenfordSeqInIco b v =
      (∀ a, 1 ≤ a → a < b → Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (v n))
        Filter.atTop (nhds (Real.logb b a))) := by rfl

@[grind =]
theorem isBenfordSeqInIco_iff (b : ℝ) (v : ℕ → ℝ) :
    IsBenfordSeqInIco b v ↔
      ∀ a, 1 ≤ a → a < b → Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (v n))
        Filter.atTop (nhds (Real.logb b a)) := Iff.rfl

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is Benford in base $b$ if its sequence of base-$b$
mantissae `fun n ↦ PaperLib.Real.mantissa b (u n)` is Benford in $[1, b)$. -/
def IsBenfordSeq (b : ℝ) (u : ℕ → ℝ) : Prop :=
  IsBenfordSeqInIco b (fun n ↦ mantissa b (u n))

theorem isBenfordSeq_def (b : ℝ) (u : ℕ → ℝ) :
    IsBenfordSeq b u = IsBenfordSeqInIco b (fun n ↦ mantissa b (u n)) := by rfl

theorem isBenfordSeq_iff_isBenfordSeqInIco (b : ℝ) (u : ℕ → ℝ) :
    IsBenfordSeq b u ↔ IsBenfordSeqInIco b (fun n ↦ mantissa b (u n)) := Iff.rfl

@[grind =]
theorem isBenfordSeq_iff (b : ℝ) (u : ℕ → ℝ) :
    IsBenfordSeq b u ↔
      ∀ a, 1 ≤ a → a < b → Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (mantissa b (u n)))
        Filter.atTop (nhds (Real.logb b a)) := Iff.rfl

private lemma indicator_mantissa_Ico_eq_card {b a : ℝ} (hb : 1 < b) (ha1 : 1 ≤ a)
    (u : ℕ → ℝ) (N : ℕ) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (mantissa b (u n)) =
      (((Finset.Icc 1 N).filter fun n ↦
        Int.fract (Real.logb b (u n)) < Real.logb b a).card : ℝ) / (N : ℝ) := by
  classical
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  rw [div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmem : mantissa b (u n) ∈ Set.Ico 1 a ↔ Int.fract (Real.logb b (u n)) < Real.logb b a := by
    rw [Set.mem_Ico, and_iff_right (one_le_mantissa hb.le _), mantissa_def]
    exact (Real.lt_logb_iff_rpow_lt hb ha0).symm
  by_cases hn : Int.fract (Real.logb b (u n)) < Real.logb b a
  · simp [Set.indicator_of_mem (hmem.mpr hn), hn]
  · simp [Set.indicator_of_notMem (mt hmem.mp hn), hn]

private lemma tendsto_card_filter_lt_of_isBenfordSeq {b : ℝ} (hb : 1 < b) {u : ℕ → ℝ}
    (hu : IsBenfordSeq b u) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
        Int.fract (Real.logb b (u n)) < c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds c) := by
  rcases hc1.eq_or_lt with rfl | hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hfilt : (Finset.Icc 1 N).filter (fun n ↦ Int.fract (Real.logb b (u n)) < 1) =
        Finset.Icc 1 N := Finset.filter_eq_self.mpr fun _ _ ↦ Int.fract_lt_one _
    rw [hfilt]; simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  · set a : ℝ := b ^ c
    have ha1 : 1 ≤ a := Real.one_le_rpow hb.le hc0
    have hab : a < b := by simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hb hlt
    have hlog : Real.logb b a = c := Real.logb_rpow (zero_lt_one.trans hb) hb.ne'
    have h := hu a ha1 hab
    simp_rw [indicator_mantissa_Ico_eq_card hb ha1 u, hlog] at h
    exact h

private lemma card_sdiff_filter_div_le {s : Finset ℕ} {p q r : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ n ∈ s, p n → q n) (h : ∀ n ∈ s, q n → ¬ p n → r n) (N : ℕ) :
    ((s.filter q).card : ℝ) / N - ((s.filter p).card : ℝ) / N ≤
      ((s.filter r).card : ℝ) / N := by
  have hsub : s.filter p ⊆ s.filter q := fun n hn ↦ by
    rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hpq n hn.1 hn.2⟩
  have hcard : (s.filter q \ s.filter p).card ≤ (s.filter r).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hn
    rw [Finset.mem_filter]
    exact ⟨hn.1.1, h n hn.1.1 hn.1.2 fun hp ↦ hn.2 ⟨hn.1.1, hp⟩⟩
  rw [Finset.card_sdiff_of_subset hsub] at hcard
  rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hle := Nat.cast_le (α := ℝ).mpr hcard
  rwa [Nat.cast_sub (Finset.card_le_card hsub)] at hle

private lemma card_filter_div_le_sdiff {s : Finset ℕ} {p q r : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ n ∈ s, p n → q n) (h : ∀ n ∈ s, r n → q n ∧ ¬ p n) (N : ℕ) :
    ((s.filter r).card : ℝ) / N ≤
      ((s.filter q).card : ℝ) / N - ((s.filter p).card : ℝ) / N := by
  have hsub : s.filter p ⊆ s.filter q := fun n hn ↦ by
    rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hpq n hn.1 hn.2⟩
  have hcard : (s.filter r).card ≤ (s.filter q \ s.filter p).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hn.1, (h n hn.1 hn.2).1⟩, fun hp ↦ (h n hn.1 hn.2).2 hp.2⟩
  rw [Finset.card_sdiff_of_subset hsub] at hcard
  rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hle := Nat.cast_le (α := ℝ).mpr hcard
  rwa [Nat.cast_sub (Finset.card_le_card hsub)] at hle

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is Benford in base $b > 1$ if and only if
$n \mapsto \log_b (u_n)$ is equidistributed modulo $1$. -/
theorem isBenfordSeq_iff_isEquidistributedModOne_logb {b : ℝ} (hb : 1 < b) (u : ℕ → ℝ) :
    IsBenfordSeq b u ↔ _root_.Real.IsEquidistributedModOne (fun n ↦ Real.logb b (u n)) := by
  classical
  constructor
  · intro hu α β hα hαβ hβ
    set F : ℝ → ℕ → ℝ := fun c N ↦
      (((Finset.Icc 1 N).filter fun n ↦ Int.fract (Real.logb b (u n)) < c).card : ℝ) / (N : ℝ)
    set G : ℕ → ℝ := fun N ↦
      (((Finset.Icc 1 N).filter fun n ↦
        α ≤ Int.fract (Real.logb b (u n)) ∧ Int.fract (Real.logb b (u n)) ≤ β).card : ℝ) / (N : ℝ)
    have hlo (N : ℕ) : F β N - F α N ≤ G N :=
      card_sdiff_filter_div_le (fun _ _ h ↦ h.trans hαβ)
        (fun _ _ hq hp ↦ ⟨not_lt.mp hp, hq.le⟩) N
    rw [Metric.tendsto_atTop]; intro ε hε
    have hFα := tendsto_card_filter_lt_of_isBenfordSeq hb hu hα (hαβ.le.trans hβ)
    have hFβ := tendsto_card_filter_lt_of_isBenfordSeq hb hu (hα.trans hαβ.le) hβ
    have hlo_ev : ∀ᶠ N in atTop, β - α - ε < G N :=
      ((hFβ.sub hFα).eventually (Ioi_mem_nhds (by linarith : β - α - ε < β - α))).mono
        fun N hN ↦ hN.trans_le (hlo N)
    have hhi_ev : ∀ᶠ N in atTop, G N < β - α + ε := by
      rcases hβ.eq_or_lt with rfl | hβ1
      · have hhi1 (N : ℕ) : G N ≤ F 1 N - F α N :=
          card_filter_div_le_sdiff (fun _ _ _ ↦ Int.fract_lt_one _)
            (fun _ _ hr ↦ ⟨Int.fract_lt_one _, not_lt.mpr hr.1⟩) N
        have hF1 := tendsto_card_filter_lt_of_isBenfordSeq hb hu zero_le_one le_rfl
        exact ((hF1.sub hFα).eventually (Iio_mem_nhds (by linarith))).mono
          fun N hN ↦ (hhi1 N).trans_lt hN
      · set γ : ℝ := min ((β + 1) / 2) (β + ε / 2)
        have hβγ : β < γ := lt_min (by linarith) (by linarith)
        have hγ1 : γ ≤ 1 := (min_le_left _ _).trans (by linarith)
        have hhi (N : ℕ) : G N ≤ F γ N - F α N :=
          card_filter_div_le_sdiff (fun _ _ h ↦ h.trans (hαβ.trans hβγ))
            (fun _ _ hr ↦ ⟨hr.2.trans_lt hβγ, not_lt.mpr hr.1⟩) N
        have hFγ := tendsto_card_filter_lt_of_isBenfordSeq hb hu (hα.trans (hαβ.trans hβγ).le) hγ1
        exact ((hFγ.sub hFα).eventually (Iio_mem_nhds
          (by linarith [min_le_right ((β + 1) / 2) (β + ε / 2)]))).mono
          fun N hN ↦ (hhi N).trans_lt hN
    obtain ⟨N₀, hN₀⟩ := (hlo_ev.and hhi_ev).exists_forall_of_atTop
    exact ⟨N₀, fun N hN ↦ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(hN₀ N hN).1], by linarith [(hN₀ N hN).2]⟩⟩
  · intro heq a ha1 hab
    have ha0 : 0 < a := zero_lt_one.trans_le ha1
    simp_rw [indicator_mantissa_Ico_eq_card hb ha1 u]
    rcases ha1.eq_or_lt with rfl | ha1_lt
    · simp only [Real.logb_one]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      have hfilt : (Finset.Icc 1 N).filter (fun n ↦ Int.fract (Real.logb b (u n)) < 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ↦ not_lt.mpr (Int.fract_nonneg _)
      simp [hfilt]
    · set c : ℝ := Real.logb b a
      have hc0 : 0 < c := Real.logb_pos hb ha1_lt
      have hc1 : c < 1 := (Real.logb_lt_logb hb ha0 hab).trans_eq (Real.logb_self_eq_one hb)
      rw [Metric.tendsto_atTop]; intro ε hε
      set c₁ : ℝ := max (c / 2) (c - ε / 2)
      have hc₁_pos : 0 < c₁ := lt_max_of_lt_left (half_pos hc0)
      have hc₁_lt : c₁ < c := max_lt (by linarith) (by linarith)
      have hc₁_close : c - ε < c₁ := lt_max_of_lt_right (by linarith : c - ε < c - ε / 2)
      have hlo := heq 0 c₁ le_rfl hc₁_pos (hc₁_lt.le.trans hc1.le)
      have hhi := heq 0 c le_rfl hc0 hc1.le
      simp only [sub_zero] at hlo hhi
      obtain ⟨N₀, hN₀⟩ := ((hlo.eventually (Ioi_mem_nhds hc₁_close)).and
        (hhi.eventually (Iio_mem_nhds (by linarith : c < c + ε)))).exists_forall_of_atTop
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hle_lo :
          (((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (Real.logb b (u n)) ∧ Int.fract (Real.logb b (u n)) ≤ c₁).card : ℝ) /
            N ≤ (((Finset.Icc 1 N).filter fun n ↦
              Int.fract (Real.logb b (u n)) < c).card : ℝ) / N := by
        gcongr; exact fun h ↦ h.2.trans_lt hc₁_lt
      have hle_hi :
          (((Finset.Icc 1 N).filter fun n ↦
            Int.fract (Real.logb b (u n)) < c).card : ℝ) / N ≤
          (((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (Real.logb b (u n)) ∧ Int.fract (Real.logb b (u n)) ≤ c).card : ℝ) /
            N := by
        gcongr; exact fun h ↦ ⟨Int.fract_nonneg _, h.le⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(hN₀ N hN).1, hle_lo], by linarith [(hN₀ N hN).2, hle_hi]⟩

private lemma sum_Icc_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]

private lemma sum_Icc_sub_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) - ∑ n ∈ Finset.range N, f n = f N - f 0 := by
  rw [sum_Icc_eq_sum_range_succ]
  have h1 := Finset.sum_range_succ' f N
  have h2 := Finset.sum_range_succ f N
  linarith

private lemma tendsto_iff_of_abs_sub_le_inv {f g : ℕ → ℝ} {L : ℝ}
    (hdiff : ∀ N : ℕ, |f N - g N| ≤ (N : ℝ)⁻¹) :
    Filter.Tendsto f Filter.atTop (nhds L) ↔ Filter.Tendsto g Filter.atTop (nhds L) := by
  have hzero : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hfg : Filter.Tendsto (fun N ↦ f N - g N) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa only [Real.norm_eq_abs] using hdiff N) hzero
  exact ⟨fun hf ↦ by simpa only [sub_sub_cancel, sub_zero] using hf.sub hfg,
    fun hg ↦ by simpa only [sub_add_cancel, zero_add] using hfg.add hg⟩

/-- Equivalence between `1`-indexed (`Finset.Icc 1 N`) and `0`-indexed (`Finset.range N`)
definitions of `PaperLib.Real.IsBenfordSeq`. -/
theorem isBenfordSeq_iff_range (b : ℝ) (u : ℕ → ℝ) :
    IsBenfordSeq b u ↔
      ∀ a, 1 ≤ a → a < b → Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (mantissa b (u n)))
        Filter.atTop (nhds (Real.logb b a)) := by
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  refine tendsto_iff_of_abs_sub_le_inv fun N ↦ ?_
  let f : ℕ → ℝ := fun n ↦ (Set.Ico 1 a).indicator (fun _ ↦ (1 : ℝ)) (mantissa b (u n))
  have hf0 (n : ℕ) : 0 ≤ f n := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hf1 (n : ℕ) : f n ≤ 1 := by by_cases h : mantissa b (u n) ∈ Set.Ico 1 a <;> simp [f, h]
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    sum_Icc_sub_sum_range f N]
  calc (N : ℝ)⁻¹ * |f N - f 0|
    _ ≤ (N : ℝ)⁻¹ * 1 := by
      gcongr; rw [abs_le]; exact ⟨by linarith [hf0 N, hf1 0], by linarith [hf1 N, hf0 0]⟩
    _ = (N : ℝ)⁻¹ := mul_one _

/-- Shifting indices by any $k \in \mathbb{N}$ preserves `PaperLib.Real.IsBenfordSeq` ($b > 1$). -/
theorem isBenfordSeq_add_shift_iff {b : ℝ} (hb : 1 < b) (u : ℕ → ℝ) (k : ℕ) :
    IsBenfordSeq b (fun n ↦ u (n + k)) ↔ IsBenfordSeq b u := by
  rw [isBenfordSeq_iff_isEquidistributedModOne_logb hb,
    isBenfordSeq_iff_isEquidistributedModOne_logb hb]
  exact _root_.Real.isEquidistributedModOne_shift_iff (s := fun n ↦ Real.logb b (u n)) k

/-- Shifting indices by $1$ preserves `PaperLib.Real.IsBenfordSeq` ($b > 1$). -/
theorem isBenfordSeq_shift_iff {b : ℝ} (hb : 1 < b) (u : ℕ → ℝ) :
    IsBenfordSeq b (fun n ↦ u (n + 1)) ↔ IsBenfordSeq b u :=
  isBenfordSeq_add_shift_iff hb u 1

/-- Weyl's criterion for Benford sequences (`h : ℕ, 1 ≤ h`): $u$ is Benford in base $b > 1$ iff
$N^{-1} \sum_{n=1}^N e(h \log_b u_n) \to 0$ for every integer $h \ge 1$. -/
theorem isBenfordSeq_iff_weyl {b : ℝ} (hb : 1 < b) (u : ℕ → ℝ) :
    IsBenfordSeq b u ↔
      ∀ h : ℕ, 1 ≤ h → Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * Real.logb b (u n))) Filter.atTop (nhds 0) := by
  rw [isBenfordSeq_iff_isEquidistributedModOne_logb hb,
    _root_.Real.isEquidistributedModOne_iff_tendsto_stdExp]

/-- Nonzero-integer frequency form of Weyl's criterion for Benford sequences. -/
theorem isBenfordSeq_iff_weyl_int {b : ℝ} (hb : 1 < b) (u : ℕ → ℝ) :
    IsBenfordSeq b u ↔
      ∀ h : ℤ, h ≠ 0 → Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * Real.logb b (u n))) Filter.atTop (nhds 0) := by
  rw [isBenfordSeq_iff_isEquidistributedModOne_logb hb,
    _root_.Real.isEquidistributedModOne_iff_tendsto_stdExp_int]

/-- Kronecker–Weyl characterization for geometric progressions: for $b > 1$ and $c \in \mathbb{R}$
(in particular $c > 0$), $n \mapsto c^n$ is Benford in base $b$ iff $\log_b c$ is irrational. -/
theorem isBenfordSeq_pow_iff {b : ℝ} (hb : 1 < b) (c : ℝ) :
    IsBenfordSeq b (fun n : ℕ ↦ c ^ n) ↔ Irrational (Real.logb b c) := by
  rw [isBenfordSeq_iff_isEquidistributedModOne_logb hb]
  simpa only [Real.logb_pow] using _root_.Real.isEquidistributedModOne_nat_mul_iff (Real.logb b c)

/-- Explicit positive Benford sequence witness: $n \mapsto b^{n\sqrt{2}}$ ($b > 1$). -/
theorem isBenfordSeq_base_rpow_mul_sqrt_two {b : ℝ} (hb : 1 < b) :
    IsBenfordSeq b (fun n : ℕ ↦ b ^ ((n : ℝ) * √2)) := by
  rw [isBenfordSeq_iff_isEquidistributedModOne_logb hb]
  simpa only [Real.logb_rpow (zero_lt_one.trans hb) hb.ne'] using
    (_root_.Real.isEquidistributedModOne_nat_mul_iff √2).mpr irrational_sqrt_two

/-- Non-vacuity witness for `PaperLib.Real.IsBenfordSeq`. -/
theorem exists_isBenfordSeq {b : ℝ} (hb : 1 < b) : ∃ u : ℕ → ℝ, IsBenfordSeq b u :=
  ⟨fun n : ℕ ↦ b ^ ((n : ℝ) * √2), isBenfordSeq_base_rpow_mul_sqrt_two hb⟩

/-- Non-vacuity witness for `PaperLib.Real.IsBenfordSeqInIco`. -/
theorem exists_isBenfordSeqInIco {b : ℝ} (hb : 1 < b) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ Set.Ico 1 b) ∧ IsBenfordSeqInIco b v :=
  ⟨fun n : ℕ ↦ mantissa b (b ^ ((n : ℝ) * √2)),
    fun _ ↦ mantissa_mem_Ico hb _, isBenfordSeq_base_rpow_mul_sqrt_two hb⟩

/-- No constant sequence is Benford in $[1, b)$ for $b > 1$. -/
theorem not_isBenfordSeqInIco_const {b : ℝ} (hb : 1 < b) (c : ℝ) :
    ¬ IsBenfordSeqInIco b (fun _ ↦ c) := by
  intro h
  have hm1 : 1 < (1 + b) / 2 := by linarith
  have hmb : (1 + b) / 2 < b := by linarith
  have h1 := h ((1 + b) / 2) hm1.le hmb
  have h2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N,
      (Set.Ico 1 ((1 + b) / 2)).indicator (fun _ ↦ (1 : ℝ)) c)
      Filter.atTop (nhds ((Set.Ico 1 ((1 + b) / 2)).indicator (fun _ ↦ (1 : ℝ)) c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    field_simp [hN0]
  have heq := tendsto_nhds_unique h2 h1
  have hpos : 0 < Real.logb b ((1 + b) / 2) := Real.logb_pos hb hm1
  have hlt : Real.logb b ((1 + b) / 2) < 1 :=
    (Real.logb_lt_logb hb (zero_lt_one.trans hm1) hmb).trans_eq (Real.logb_self_eq_one hb)
  by_cases hc : c ∈ Set.Ico 1 ((1 + b) / 2) <;> simp [hc] at heq <;> linarith

/-- No constant sequence is Benford in base $b > 1$. -/
theorem not_isBenfordSeq_const {b : ℝ} (hb : 1 < b) (c : ℝ) : ¬ IsBenfordSeq b (fun _ ↦ c) :=
  not_isBenfordSeqInIco_const hb (mantissa b c)

/-- Negative witness for `PaperLib.Real.IsBenfordSeq`. -/
theorem exists_not_isBenfordSeq {b : ℝ} (hb : 1 < b) : ∃ u : ℕ → ℝ, ¬ IsBenfordSeq b u :=
  ⟨fun _ ↦ 1, not_isBenfordSeq_const hb 1⟩

/-- Negative witness for `PaperLib.Real.IsBenfordSeqInIco`. -/
theorem exists_not_isBenfordSeqInIco {b : ℝ} (hb : 1 < b) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ Set.Ico 1 b) ∧ ¬ IsBenfordSeqInIco b v :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hb⟩, not_isBenfordSeqInIco_const hb 1⟩

end PaperLib.Real

/-! ### Random Benford predicates and torus Fourier criteria -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-- A measure $\mu$ on $\mathbb{R}$ is Benford in base $b$ if `μ.map (PaperLib.Real.mantissa b)`
equals `benfordMeasure b`. -/
def IsBenfordMeasure (b : ℝ) (μ : Measure ℝ) : Prop :=
  μ.map (Real.mantissa b) = benfordMeasure b

theorem isBenfordMeasure_def (b : ℝ) (μ : Measure ℝ) :
    IsBenfordMeasure b μ = (μ.map (Real.mantissa b) = benfordMeasure b) := by rfl

@[simp, grind =]
theorem isBenfordMeasure_iff (b : ℝ) (μ : Measure ℝ) :
    IsBenfordMeasure b μ ↔ μ.map (Real.mantissa b) = benfordMeasure b := Iff.rfl

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random variable $Z : \Omega \to \mathbb{R}$ is Benford in base $b$ under $P$ if the law
of `PaperLib.Real.mantissa b (Z ω)` equals `benfordMeasure b`. -/
def IsBenfordRV (b : ℝ) (Z : Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  P.map (fun ω ↦ Real.mantissa b (Z ω)) = benfordMeasure b

theorem isBenfordRV_def (b : ℝ) (Z : Ω → ℝ) (P : Measure Ω) :
    IsBenfordRV b Z P = (P.map (fun ω ↦ Real.mantissa b (Z ω)) = benfordMeasure b) := by rfl

@[simp, grind =]
theorem isBenfordRV_iff (b : ℝ) (Z : Ω → ℝ) (P : Measure Ω) :
    IsBenfordRV b Z P ↔ P.map (fun ω ↦ Real.mantissa b (Z ω)) = benfordMeasure b := Iff.rfl

/-- A random variable $Z$ is Benford in base $b$ iff its law `P.map Z` is a Benford measure. -/
theorem isBenfordRV_iff_isBenfordMeasure_map (b : ℝ) {Z : Ω → ℝ} {P : Measure Ω}
    (hZ : AEMeasurable Z P) : IsBenfordRV b Z P ↔ IsBenfordMeasure b (P.map Z) := by
  rw [isBenfordRV_iff, isBenfordMeasure_iff,
    AEMeasurable.map_map_of_aemeasurable (Real.measurable_mantissa b).aemeasurable hZ]; rfl

/-- A sequence of random variables $Z : \mathbb{N} \to \Omega \to \mathbb{R}$ is almost surely
Benford in base $b$ under $P$ if $n \mapsto Z_n(\omega)$ is Benford for $P$-a.e. $\omega$. -/
def IsAEBenfordSeq (b : ℝ) (Z : ℕ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ᵐ ω ∂P, Real.IsBenfordSeq b (fun n ↦ Z n ω)

theorem isAEBenfordSeq_def (b : ℝ) (Z : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsAEBenfordSeq b Z P = (∀ᵐ ω ∂P, Real.IsBenfordSeq b (fun n ↦ Z n ω)) := by rfl

@[grind =]
theorem isAEBenfordSeq_iff (b : ℝ) (Z : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsAEBenfordSeq b Z P ↔ ∀ᵐ ω ∂P, Real.IsBenfordSeq b (fun n ↦ Z n ω) := Iff.rfl

/-- A sequence of random variables $Z : \mathbb{N} \to \Omega \to \mathbb{R}$ tends to be Benford
in base $b$ under $P$ if the mantissa laws converge weakly to `benfordMeasure b`. -/
def TendsToBenford (b : ℝ) (Z : ℕ → Ω → ℝ) (P : Measure Ω := by volume_tac)
    [IsProbabilityMeasure P] : Prop :=
  Filter.Tendsto (fun n ↦ (P.map (fun ω ↦ Real.mantissa b (Z n ω))).toProbabilityMeasure)
    Filter.atTop (nhds (benfordMeasure b).toProbabilityMeasure)

theorem tendsToBenford_def (b : ℝ) (Z : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    TendsToBenford b Z P = Filter.Tendsto
      (fun n ↦ (P.map (fun ω ↦ Real.mantissa b (Z n ω))).toProbabilityMeasure)
      Filter.atTop (nhds (benfordMeasure b).toProbabilityMeasure) := by rfl

@[simp, grind =]
theorem tendsToBenford_iff (b : ℝ) (Z : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    TendsToBenford b Z P ↔ Filter.Tendsto
      (fun n ↦ (P.map (fun ω ↦ Real.mantissa b (Z n ω))).toProbabilityMeasure)
      Filter.atTop (nhds (benfordMeasure b).toProbabilityMeasure) := Iff.rfl

/-- Almost-sure Weyl criterion for random Benford sequences (`h : ℕ, 1 ≤ h`). -/
theorem isAEBenfordSeq_iff_weyl {b : ℝ} (hb : 1 < b) (Z : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsAEBenfordSeq b Z P ↔ ∀ h : ℕ, 1 ≤ h → ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω))) Filter.atTop (nhds 0) := by
  simp only [isAEBenfordSeq_iff, Real.isBenfordSeq_iff_weyl hb, ae_all_iff]

/-- Almost-sure Weyl criterion for random Benford sequences (`h : ℤ, h ≠ 0`). -/
theorem isAEBenfordSeq_iff_weyl_int {b : ℝ} (hb : 1 < b) (Z : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsAEBenfordSeq b Z P ↔ ∀ h : ℤ, h ≠ 0 → ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω))) Filter.atTop (nhds 0) := by
  simp only [isAEBenfordSeq_iff, Real.isBenfordSeq_iff_weyl_int hb, ae_all_iff]

end RandomVariables

/-- Bounded continuous test function $y \mapsto e(h \log_b (\max(y, 1)))$ on $\mathbb{R}$,
agreeing with $y \mapsto e(h \log_b y)$ on $[1, \infty)$ with uniform norm $1$. -/
noncomputable def stdExpLogbMax (b : ℝ) (h : ℤ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (max y 1)), by
      have hmax : Continuous fun y : ℝ ↦ Real.log (max y 1) :=
        Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const)
          (fun y ↦ (zero_lt_one.trans_le (le_max_right y 1)).ne')
      exact CircleMethod.continuous_stdExp.comp
        (continuous_const.mul (hmax.div_const (Real.log b)))⟩
    2 (fun x y ↦ by
      rw [dist_eq_norm]
      calc ‖CircleMethod.stdExp ((h : ℝ) * Real.logb b (max x 1)) -
              CircleMethod.stdExp ((h : ℝ) * Real.logb b (max y 1))‖
        _ ≤ ‖CircleMethod.stdExp ((h : ℝ) * Real.logb b (max x 1))‖ +
            ‖CircleMethod.stdExp ((h : ℝ) * Real.logb b (max y 1))‖ := norm_sub_le _ _
        _ = 2 := by simp; norm_num)

@[simp, grind =]
theorem stdExpLogbMax_apply (b : ℝ) (h : ℤ) (y : ℝ) :
    stdExpLogbMax b h y = CircleMethod.stdExp ((h : ℝ) * Real.logb b (max y 1)) := by rfl

theorem stdExpLogbMax_apply_of_one_le (b : ℝ) (h : ℤ) {y : ℝ} (hy : 1 ≤ y) :
    stdExpLogbMax b h y = CircleMethod.stdExp ((h : ℝ) * Real.logb b y) := by
  rw [stdExpLogbMax_apply, max_eq_left hy]

private lemma integral_stdExp_logb_neg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (b : ℝ) (f : α → ℝ) (h : ℤ) :
    ∫ ω, CircleMethod.stdExp (-(h : ℝ) * Real.logb b (f ω)) ∂μ =
      star (∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (f ω)) ∂μ) := by
  rw [Complex.star_def, ← integral_conj]
  congr 1; ext ω
  rw [neg_mul, ← CircleMethod.star_stdExp, Complex.star_def]

private lemma measurable_stdExp_logb (b : ℝ) (h : ℝ) :
    Measurable fun x : ℝ ↦ CircleMethod.stdExp (h * Real.logb b x) :=
  CircleMethod.continuous_stdExp.measurable.comp
    (measurable_const.mul (Real.measurable_log.div_const _))

private lemma forall_nat_iff_forall_int_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (b : ℝ) (Z : ℕ → α → ℝ) :
    (∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun n ↦ ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂μ) atTop (nhds 0)) ↔
    (∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun n ↦ ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂μ) atTop (nhds 0)) := by
  constructor
  · intro hpos h hh
    rcases lt_or_gt_of_ne hh with hneg | hgt
    · have hcast : (h : ℝ) = -((-h).toNat : ℝ) := by
        exact_mod_cast (by omega : h = -((-h).toNat : ℤ))
      have heq (n : ℕ) : ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂μ =
          star (∫ ω, CircleMethod.stdExp (((-h).toNat : ℝ) * Real.logb b (Z n ω)) ∂μ) := by
        simpa only [Int.cast_natCast] using
          hcast ▸ integral_stdExp_logb_neg μ b (Z n) ((-h).toNat : ℤ)
      simp_rw [heq]
      simpa only [Function.comp_def, star_zero] using
        (continuous_star.tendsto 0).comp (hpos (-h).toNat (by omega))
    · have hcast : (h : ℝ) = (h.toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hgt.le).symm
      simp_rw [hcast]; exact hpos h.toNat (by omega)
  · intro hint h hh; simpa only [Int.cast_natCast] using hint (h : ℤ) (by omega)

private lemma forall_nat_iff_forall_int_eq_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (b : ℝ) (f : α → ℝ) :
    (∀ h : ℕ, 1 ≤ h → ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (f ω)) ∂μ = 0) ↔
    (∀ h : ℤ, h ≠ 0 → ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (f ω)) ∂μ = 0) := by
  simpa only [tendsto_const_nhds_iff] using forall_nat_iff_forall_int_tendsto μ b (fun _ ↦ f)

/-- Torus Fourier uniqueness on $[1, b]$: any probability measure $\nu$ supported on $[1, b]$
whose positive integer logarithmic Fourier moments vanish equals `benfordMeasure b`. In
particular, the boundary atoms $\nu(\{1\}) = \nu(\{b\}) = 0$ vanish automatically. -/
theorem eq_benfordMeasure_of_forall_integral_stdExp_logb_eq_zero {b : ℝ} (hb : 1 < b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc 1 b)ᶜ = 0)
    (hfourier : ∀ h : ℕ, 1 ≤ h →
      ∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x) ∂ν = 0) :
    ν = benfordMeasure b := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  let φ : ℝ → UnitAddCircle := fun x ↦ (Real.logb b x : UnitAddCircle)
  have hφ : Measurable φ := AddCircle.measurable_mk'.comp (Real.measurable_log.div_const _)
  have hint_all := (forall_nat_iff_forall_int_eq_zero ν b id).mp hfourier
  have hmap_eq : ν.map φ = AddCircle.haarAddCircle := by
    refine (Measure.toProbabilityMeasure_inj _ _).mp
      (ProbabilityMeasure.ext_of_forall_integral_fourier_eq fun k ↦ ?_)
    simp only [Measure.coe_toProbabilityMeasure]
    rw [integral_map hφ.aemeasurable
      (AddCircle.fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable]
    dsimp only [φ]
    simp_rw [← CircleMethod.stdExp_int_mul_eq_fourier]
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [show ∫ x, CircleMethod.stdExp ((k : ℝ) * Real.logb b x) ∂ν = 0 from hint_all k hk]
      symm; simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, neg_eq_zero, hk] using
        congr_fun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) 0) (-k)
  have hzero_unit : (AddCircle.haarAddCircle : Measure UnitAddCircle) {0} = 0 := by
    rw [haarAddCircle_eq_volume_unit, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp
  have hν_b : ν {b} = 0 := by
    have hmem : b ∈ φ ⁻¹' {(0 : UnitAddCircle)} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Real.logb_self_eq_one hb,
        AddCircle.coe_period]
    have hle : ν {b} ≤ (ν.map φ) {(0 : UnitAddCircle)} := by
      rw [Measure.map_apply hφ (measurableSet_singleton _)]
      exact measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [hmap_eq, hzero_unit] at hle
    exact le_antisymm hle bot_le
  have hν_Ico : ∀ᵐ x ∂ν, x ∈ Set.Ico 1 b := by
    have hsub : (Set.Ico 1 b)ᶜ ⊆ (Set.Icc 1 b)ᶜ ∪ {b} := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_Ico] at hx
      by_cases hxb : x = b
      · exact Or.inr hxb
      · exact Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hxb⟩
    exact measure_mono_null hsub (measure_union_null hsupp hν_b)
  let ψ : UnitAddCircle → ℝ := fun t ↦ b ^ ((AddCircle.equivIco (1 : ℝ) 0 t : ℝ))
  have hψ : Measurable ψ := (measurable_const.pow measurable_id).comp
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable)
  have hleft {x : ℝ} (hx : x ∈ Set.Ico 1 b) : ψ (φ x) = x := by
    have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    have hlog_mem : Real.logb b x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨Real.logb_nonneg hb hx.1,
        (Real.logb_lt_logb hb hx0 hx.2).trans_eq (Real.logb_self_eq_one hb)⟩
    simp only [ψ, φ, AddCircle.equivIco_coe_eq hlog_mem, Real.rpow_logb hb0 hb.ne' hx0]
  calc ν
    _ = ν.map id := Measure.map_id.symm
    _ = ν.map (ψ ∘ φ) := Measure.map_congr (hν_Ico.mono fun _ hx ↦ (hleft hx).symm)
    _ = (ν.map φ).map ψ := (Measure.map_map hψ hφ).symm
    _ = ((benfordMeasure b).map φ).map ψ := by
      rw [hmap_eq, map_logb_benfordMeasure_eq_haarAddCircle hb]
    _ = (benfordMeasure b).map (ψ ∘ φ) := Measure.map_map hψ hφ
    _ = (benfordMeasure b).map id :=
      Measure.map_congr ((ae_mem_Ico_benfordMeasure hb).mono fun _ hx ↦ hleft hx)
    _ = benfordMeasure b := Measure.map_id

section ProbabilisticCriteria

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma map_mantissa_compl_Icc_eq_zero {b : ℝ} (hb : 1 < b) {Z : Ω → ℝ} {P : Measure Ω}
    (hM : AEMeasurable (fun ω ↦ Real.mantissa b (Z ω)) P) :
    (P.map (fun ω ↦ Real.mantissa b (Z ω))) (Set.Icc 1 b)ᶜ = 0 := by
  rw [Measure.map_apply_of_aemeasurable hM measurableSet_Icc.compl]
  have hempty : (fun ω ↦ Real.mantissa b (Z ω)) ⁻¹' (Set.Icc 1 b)ᶜ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
      hω ⟨Real.one_le_mantissa hb.le _, (Real.mantissa_lt_base hb _).le⟩
  rw [hempty, measure_empty]

/-- Torus Fourier characterization of a Benford random variable (`h : ℕ, 1 ≤ h`). -/
theorem isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) :
    IsBenfordRV b Z P ↔ ∀ h : ℕ, 1 ≤ h →
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z ω)) ∂P = 0 := by
  have hM : AEMeasurable (fun ω ↦ Real.mantissa b (Z ω)) P :=
    (Real.measurable_mantissa b).comp_aemeasurable hZ
  have hbridge (h : ℤ) :
      ∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x)
        ∂(P.map (fun ω ↦ Real.mantissa b (Z ω))) =
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z ω)) ∂P := by
    rw [integral_map hM (measurable_stdExp_logb b (h : ℝ)).aestronglyMeasurable]
    congr 1; ext ω; exact Real.stdExp_logb_mantissa hb h (Z ω)
  constructor
  · intro hB h hh
    have h1 := hbridge (h : ℤ)
    rw [(isBenfordRV_iff b Z P).mp hB, Int.cast_natCast] at h1
    exact h1.symm.trans (integral_stdExp_logb_benfordMeasure hb (by omega : (h : ℤ) ≠ 0))
  · intro hfour
    refine eq_benfordMeasure_of_forall_integral_stdExp_logb_eq_zero hb
      (map_mantissa_compl_Icc_eq_zero hb hM) fun h hh ↦ ?_
    simpa only [Int.cast_natCast] using (hbridge (h : ℤ)).trans (hfour h hh)

/-- Nonzero-integer form of the torus Fourier characterization of a Benford random variable. -/
theorem isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero_int {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) :
    IsBenfordRV b Z P ↔ ∀ h : ℤ, h ≠ 0 →
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z ω)) ∂P = 0 :=
  (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hZ).trans
    (forall_nat_iff_forall_int_eq_zero P b Z)

/-- Torus Fourier characterization of weak convergence to Benford's law (`h : ℕ, 1 ≤ h`),
proved via Prokhorov compactness on `[1, b]` and torus Fourier uniqueness. -/
theorem tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero {b : ℝ} (hb : 1 < b)
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ n, AEMeasurable (Z n) P) :
    TendsToBenford b Z P ↔ ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂P)
      Filter.atTop (nhds 0) := by
  let μs : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ (P.map (fun ω ↦ Real.mantissa b (Z n ω))).toProbabilityMeasure
  have hM (n : ℕ) : AEMeasurable (fun ω ↦ Real.mantissa b (Z n ω)) P :=
    (Real.measurable_mantissa b).comp_aemeasurable (hZ n)
  have hint_eq (h : ℤ) (n : ℕ) :
      ∫ x, stdExpLogbMax b h x ∂(μs n : Measure ℝ) =
        ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂P := by
    simp only [μs, Measure.coe_toProbabilityMeasure]
    rw [integral_map (hM n) (stdExpLogbMax b h).continuous.aestronglyMeasurable]
    congr 1; ext ω
    rw [stdExpLogbMax_apply_of_one_le b h (Real.one_le_mantissa hb.le _),
      Real.stdExp_logb_mantissa hb h (Z n ω)]
  have hint_benford (h : ℤ) (hh : h ≠ 0) : ∫ x, stdExpLogbMax b h x ∂(benfordMeasure b) = 0 := by
    rw [← integral_stdExp_logb_benfordMeasure hb hh]
    exact integral_congr_ae ((ae_mem_Ico_benfordMeasure hb).mono fun _ hx ↦
      stdExpLogbMax_apply_of_one_le b h hx.1)
  constructor
  · intro hT h hh
    have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hT
      (stdExpLogbMax b (h : ℤ))
    rw [Measure.coe_toProbabilityMeasure, hint_benford (h : ℤ) (by omega)] at hf
    exact hf.congr fun n ↦ by simpa only [Int.cast_natCast] using hint_eq (h : ℤ) n
  · intro hfour
    let S : Set (ProbabilityMeasure ℝ) := {ν | ∀ _n : ℕ, ν (Set.Icc 1 b)ᶜ ≤ 0}
    have hS_compact : IsCompact S :=
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        (u := fun _ ↦ (0 : NNReal)) (K := fun _ ↦ Set.Icc 1 b)
        tendsto_const_nhds (fun _ ↦ isCompact_Icc) (Or.inr fun _ _ _ ↦ Set.Subset.rfl)
    have hmem : ∀ n, μs n ∈ S := fun n _ ↦ by
      have hzero := map_mantissa_compl_Icc_eq_zero hb (hM n)
      change ((μs n : Measure ℝ) (Set.Icc 1 b)ᶜ).toNNReal ≤ 0
      simp [μs, hzero]
    refine hS_compact.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hmem) ?_
    intro ν hνS hcl
    have hν_supp : (ν : Measure ℝ) (Set.Icc 1 b)ᶜ = 0 := by
      have h0 : ((ν : Measure ℝ) (Set.Icc 1 b)ᶜ).toNNReal = 0 := le_antisymm (hνS 0) bot_le
      exact ((ENNReal.toNNReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
    apply ProbabilityMeasure.toMeasure_injective
    refine eq_benfordMeasure_of_forall_integral_stdExp_logb_eq_zero hb hν_supp fun h hh ↦ ?_
    have hcont : Continuous fun ρ : ProbabilityMeasure ℝ ↦
        ∫ x, stdExpLogbMax b (h : ℤ) x ∂(ρ : Measure ℝ) :=
      continuous_iff_continuousAt.mpr fun ρ ↦
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp tendsto_id
          (stdExpLogbMax b (h : ℤ))
    have hlim : Filter.Tendsto (fun n ↦ ∫ x, stdExpLogbMax b (h : ℤ) x ∂(μs n : Measure ℝ))
        atTop (nhds 0) :=
      (hfour h hh).congr fun n ↦ by simpa only [Int.cast_natCast] using (hint_eq (h : ℤ) n).symm
    have hcl_val : ClusterPt (∫ x, stdExpLogbMax b (h : ℤ) x ∂(ν : Measure ℝ))
        (Filter.map (fun n ↦ ∫ x, stdExpLogbMax b (h : ℤ) x ∂(μs n : Measure ℝ)) atTop) := by
      have := hcl.map hcont.continuousAt tendsto_map
      rwa [Filter.map_map] at this
    have hzero_max : ∫ x, stdExpLogbMax b (h : ℤ) x ∂(ν : Measure ℝ) = 0 :=
      eq_of_nhds_neBot (hcl_val.mono hlim)
    rw [← hzero_max]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hν_supp] with x hx
    rw [compl_compl] at hx
    simpa only [Int.cast_natCast] using (stdExpLogbMax_apply_of_one_le b (h : ℤ) hx.1).symm

/-- Nonzero-integer form of the torus Fourier criterion for weak convergence to Benford's law. -/
theorem tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero_int {b : ℝ} (hb : 1 < b)
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ n, AEMeasurable (Z n) P) :
    TendsToBenford b Z P ↔ ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂P)
      Filter.atTop (nhds 0) :=
  (tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hZ).trans
    (forall_nat_iff_forall_int_tendsto P b Z)

/-! ### Identically distributed sequences and powers -/

/-- For identically distributed random variables $(Z_n)_{n \ge 1}$ with common distribution
matching $Z_0$, weak convergence to Benford's law holds iff $Z_0$ is Benford. -/
theorem tendsToBenford_iff_isBenfordRV_of_identDistrib {b : ℝ} {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hident : ∀ n, 1 ≤ n → IdentDistrib (Z n) Z₀ P P) :
    TendsToBenford b Z P ↔ IsBenfordRV b Z₀ P := by
  have heq : ∀ᶠ n in atTop,
      (P.map (fun ω ↦ Real.mantissa b (Z n ω))).toProbabilityMeasure =
        (P.map (fun ω ↦ Real.mantissa b (Z₀ ω))).toProbabilityMeasure := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    exact ((hident n hn).comp (Real.measurable_mantissa b)).map_eq
  rw [tendsToBenford_iff, isBenfordRV_iff, tendsto_congr' heq, tendsto_const_nhds_iff,
    Measure.toProbabilityMeasure_inj]

/-- If identically distributed random variables $(Z_n)_{n \ge 1}$ (each distributed as $Z_0$) are
almost surely Benford in base $b > 1$, then $Z_0$ itself is Benford in base $b$. -/
theorem isBenfordRV_of_isAEBenfordSeq_of_identDistrib {b : ℝ} (hb : 1 < b) {Z : ℕ → Ω → ℝ}
    {Z₀ : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hident : ∀ n, 1 ≤ n → IdentDistrib (Z n) Z₀ P P) (hae : IsAEBenfordSeq b Z P) :
    IsBenfordRV b Z₀ P := by
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb (hident 1 le_rfl).aemeasurable_snd]
  intro h hh
  have hweyl := (isAEBenfordSeq_iff_weyl hb Z P).mp hae h hh
  let F : ℕ → Ω → ℂ := fun N ω ↦
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω))
  have hmeas_term (n : ℕ) (hn : 1 ≤ n) :
      AEStronglyMeasurable (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω))) P :=
    ((measurable_stdExp_logb b (h : ℝ)).comp_aemeasurable
      (hident n hn).aemeasurable_fst).aestronglyMeasurable
  have hint_term (n : ℕ) (hn : 1 ≤ n) :
      Integrable (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω))) P :=
    Integrable.of_bound (hmeas_term n hn) 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) P :=
    (Finset.aestronglyMeasurable_fun_sum _ fun n hn ↦
      hmeas_term n (Finset.mem_Icc.mp hn).1).const_mul _
  have hF_bound (N : ℕ) : ∀ᵐ ω ∂P, ‖F N ω‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      simpa only [F, Nat.add_zero] using
        Real.norm_stdExp_avg_le_one (fun n ↦ Real.logb b (Z n ω)) (h : ℝ) N 0
  have hdct : Filter.Tendsto (fun N ↦ ∫ ω, F N ω ∂P) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) hF_meas (integrable_const 1)
        hF_bound hweyl
  have hconst : ∀ᶠ N in atTop,
      ∫ ω, F N ω ∂P = ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z₀ ω)) ∂P := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [F]
    rw [integral_const_mul,
      integral_finsetSum _ fun n hn ↦ hint_term n (Finset.mem_Icc.mp hn).1]
    have hterm_eq (n : ℕ) (hn : 1 ≤ n) :
        ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂P =
          ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Z₀ ω)) ∂P :=
      ((hident n hn).comp (measurable_stdExp_logb b (h : ℝ))).integral_eq
    rw [Finset.sum_congr rfl fun n hn ↦ hterm_eq n (Finset.mem_Icc.mp hn).1,
      Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN0, one_mul]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hdct

/-- Almost-sure Benford characterization for powers $X^n$: for $b > 1$ and an a.s. positive
random variable $X$, $(X^n)$ is a.s. Benford in base $b$ iff
$P(X \in \{b^r : r \in \mathbb{Q}\}) = 0$. -/
theorem isAEBenfordSeq_pow_iff_measure_rat_rpow_eq_zero {b : ℝ} (hb : 1 < b) {X : Ω → ℝ}
    {P : Measure Ω} (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    IsAEBenfordSeq b (fun n ω ↦ X ω ^ n) P ↔
      P (X ⁻¹' Set.range (fun r : ℚ ↦ b ^ (r : ℝ))) = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [isAEBenfordSeq_iff]
  have hae_iff : (∀ᵐ ω ∂P, Real.IsBenfordSeq b (fun n ↦ X ω ^ n)) ↔
      ∀ᵐ ω ∂P, X ω ∉ Set.range (fun r : ℚ ↦ b ^ (r : ℝ)) := by
    refine ⟨fun h ↦ h.mono fun ω hB ↦ ?_, fun h ↦ ?_⟩
    · rintro ⟨r, hr⟩
      exact (Real.isBenfordSeq_pow_iff hb (X ω)).mp hB ⟨r, by rw [← hr, Real.logb_rpow hb0 hb.ne']⟩
    · filter_upwards [h, hX_pos] with ω hnot hpos
      rw [Real.isBenfordSeq_pow_iff hb (X ω)]
      rintro ⟨r, hr⟩
      exact hnot ⟨r, by dsimp only; rw [hr, Real.rpow_logb hb0 hb.ne' hpos]⟩
  rw [hae_iff, ae_iff]
  simp only [not_not]; rfl

/-- Weak-convergence Benford characterization for powers $X^n$: for $b > 1$, $(X^n)$ tends to be
Benford in base $b$ iff $\mathbb{E}[e(nh \log_b X)] \to 0$ as $n \to \infty$ for every
$h \ge 1$. -/
theorem tendsToBenford_pow_iff_forall_tendsto_integral_stdExp_mul_logb_zero {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    TendsToBenford b (fun n ω ↦ X ω ^ n) P ↔ ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, CircleMethod.stdExp ((n : ℝ) * (h : ℝ) * Real.logb b (X ω)) ∂P)
      Filter.atTop (nhds 0) := by
  rw [tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb fun n ↦ hX.pow_const n]
  refine forall_congr' fun h ↦ imp_congr_right fun _ ↦ ?_
  have heq (n : ℕ) (ω : Ω) :
      (h : ℝ) * Real.logb b (X ω ^ n) = (n : ℝ) * (h : ℝ) * Real.logb b (X ω) := by
    rw [Real.logb_pow]; ring
  simp_rw [heq]

/-- If $X$ is a.s. positive and `P.map X ≪ volume`, then $(X^n)$ is a.s. Benford ($b > 1$). -/
theorem isAEBenfordSeq_pow_of_ac {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hac : P.map X ≪ volume) :
    IsAEBenfordSeq b (fun n ω ↦ X ω ^ n) P := by
  rw [isAEBenfordSeq_pow_iff_measure_rat_rpow_eq_zero hb hX_pos]
  have hSc : (Set.range (fun r : ℚ ↦ b ^ (r : ℝ))).Countable := Set.countable_range _
  rw [← Measure.map_apply_of_aemeasurable hX hSc.measurableSet]
  exact hac (hSc.measure_zero volume)

/-- If $X$ is a.s. positive and `P.map X ≪ volume`, then $(X^n)$ tends to be Benford in base
$b > 1$ (via the Riemann–Lebesgue lemma). -/
theorem tendsToBenford_pow_of_ac {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    (hac : P.map X ≪ volume) :
    TendsToBenford b (fun n ω ↦ X ω ^ n) P := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [tendsToBenford_pow_iff_forall_tendsto_integral_stdExp_mul_logb_zero hb hX]
  let μY : Measure ℝ := P.map (fun ω ↦ Real.logb b (X ω))
  have hlog_meas : Measurable (Real.logb b) := Real.measurable_log.div_const _
  have hY_aem : AEMeasurable (fun ω ↦ Real.logb b (X ω)) P := hlog_meas.comp_aemeasurable hX
  have hμY_eq : μY = (P.map X).map (Real.logb b) :=
    (AEMeasurable.map_map_of_aemeasurable hlog_meas.aemeasurable hX).symm
  have hμY_ac : μY ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    rw [hμY_eq, Measure.map_apply hlog_meas hs]
    have hpos_map : (P.map X) (Set.Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ioi.compl]
      exact ae_iff.mp hX_pos
    have hsub : Real.logb b ⁻¹' s ⊆ ((fun u : ℝ ↦ b ^ u) '' s) ∪ (Set.Ioi (0 : ℝ))ᶜ := by
      intro x hx; by_cases hx0 : 0 < x
      · exact Or.inl ⟨Real.logb b x, hx, Real.rpow_logb hb0 hb.ne' hx0⟩
      · exact Or.inr hx0
    refine measure_mono_null hsub (measure_union_null (hac ?_) hpos_map)
    have hrpow : (fun u : ℝ ↦ b ^ u) = fun u : ℝ ↦ Real.exp (Real.log b * u) :=
      funext fun u ↦ by rw [Real.rpow_def_of_pos hb0]
    have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ b ^ u) s :=
      hrpow ▸ (Real.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hvol
  have hμY_dens : volume.withDensity (μY.rnDeriv volume) = μY :=
    Measure.withDensity_rnDeriv_eq μY volume hμY_ac
  have hRL := Real.tendsto_integral_exp_smul_cocompact
    (fun u : ℝ ↦ ((μY.rnDeriv volume u).toReal : ℂ))
  intro h hh
  have hfreq : Filter.Tendsto (fun n : ℕ ↦ -((n : ℝ) * (h : ℝ))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hh))).mono_right
      atBot_le_cocompact
  refine (hRL.comp hfreq).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hmap : ∫ ω, CircleMethod.stdExp ((n : ℝ) * (h : ℝ) * Real.logb b (X ω)) ∂P =
      ∫ u, CircleMethod.stdExp ((n : ℝ) * (h : ℝ) * u) ∂μY :=
    (integral_map hY_aem (CircleMethod.continuous_stdExp.measurable.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable).symm
  rw [hmap]
  conv_rhs => rw [← hμY_dens]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top μY volume)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, CircleMethod.stdExp_def,
    Complex.real_smul, mul_neg, neg_neg]
  push_cast; ring_nf

end ProbabilisticCriteria

/-! ### Positive, negative, and separation witnesses -/

/-- `benfordMeasure b` is a Benford measure in base $b > 1$. -/
theorem isBenfordMeasure_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsBenfordMeasure b (benfordMeasure b) := by
  rw [isBenfordMeasure_iff]
  have hid : Real.mantissa b =ᵐ[benfordMeasure b] id :=
    (ae_mem_Ico_benfordMeasure hb).mono fun _ hx ↦ Real.mantissa_of_mem_Ico hb hx
  rw [Measure.map_congr hid, Measure.map_id]

/-- No Dirac mass is a Benford measure in base $b > 1$. -/
theorem not_isBenfordMeasure_dirac {b : ℝ} (hb : 1 < b) (c : ℝ) :
    ¬ IsBenfordMeasure b (Measure.dirac c) := by
  intro h
  rw [isBenfordMeasure_iff, Measure.map_dirac' (Real.measurable_mantissa b)] at h
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ {Real.mantissa b c}) h
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
    benfordMeasure_singleton hb] at h1
  exact one_ne_zero h1

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.IsBenfordMeasure`. -/
theorem exists_isBenfordMeasure {b : ℝ} (hb : 1 < b) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBenfordMeasure b μ :=
  ⟨benfordMeasure b, inferInstance, isBenfordMeasure_benfordMeasure hb⟩

/-- Negative witness for `PaperLib.ProbabilityTheory.IsBenfordMeasure`. -/
theorem exists_not_isBenfordMeasure {b : ℝ} (hb : 1 < b) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ IsBenfordMeasure b μ :=
  ⟨Measure.dirac 1, inferInstance, not_isBenfordMeasure_dirac hb 1⟩

/-- The identity random variable on `(ℝ, benfordMeasure b)` ($b > 1$) is Benford in base $b$. -/
theorem isBenfordRV_id_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsBenfordRV b id (benfordMeasure b) :=
  isBenfordMeasure_benfordMeasure hb

/-- No constant random variable on a probability space is Benford in base $b > 1$. -/
theorem not_isBenfordRV_const {Ω : Type*} [MeasurableSpace Ω] {b : ℝ} (hb : 1 < b)
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) : ¬ IsBenfordRV b (fun _ ↦ c) P := by
  intro h
  rw [isBenfordRV_iff, Measure.map_const, measure_univ, one_smul] at h
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ {Real.mantissa b c}) h
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
    benfordMeasure_singleton hb] at h1
  exact one_ne_zero h1

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.IsBenfordRV` on the nontrivial carrier
`ℝ`. -/
theorem exists_isBenfordRV {b : ℝ} (hb : 1 < b) :
    ∃ Z : ℝ → ℝ, IsBenfordRV b Z (benfordMeasure b) :=
  ⟨id, isBenfordRV_id_benfordMeasure hb⟩

/-- Negative witness for `PaperLib.ProbabilityTheory.IsBenfordRV` on the nontrivial carrier `ℝ`. -/
theorem exists_not_isBenfordRV {b : ℝ} (hb : 1 < b) :
    ∃ Z : ℝ → ℝ, ¬ IsBenfordRV b Z (benfordMeasure b) :=
  ⟨fun _ ↦ 1, not_isBenfordRV_const hb (benfordMeasure b) 1⟩

/-- Any deterministic Benford sequence viewed as constant random variables is almost surely
Benford under any measure $P$. -/
theorem isAEBenfordSeq_const_of_isBenfordSeq {Ω : Type*} [MeasurableSpace Ω] {b : ℝ}
    {u : ℕ → ℝ} (hu : Real.IsBenfordSeq b u) (P : Measure Ω) :
    IsAEBenfordSeq b (fun n _ ↦ u n) P :=
  Filter.Eventually.of_forall fun _ ↦ hu

/-- If $u$ is a deterministic Benford sequence in base $b > 1$, then the mantissa laws of the
constant random variables $Z_n(\omega) = u_n$ do not converge weakly to ANY probability measure
on $\mathbb{R}$. -/
theorem not_tendsto_const_of_isBenfordSeq {Ω : Type*} [MeasurableSpace Ω] {b : ℝ} (hb : 1 < b)
    {u : ℕ → ℝ} (hu : Real.IsBenfordSeq b u) (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ ∃ μ : ProbabilityMeasure ℝ,
        Filter.Tendsto (fun n ↦ (P.map (fun _ ↦ Real.mantissa b (u n))).toProbabilityMeasure)
          Filter.atTop (nhds μ) := by
  rintro ⟨μ, hμ⟩
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (stdExpLogbMax b 1)
  let L : ℂ := ∫ x, stdExpLogbMax b 1 x ∂(μ : Measure ℝ)
  have hval (n : ℕ) :
      ∫ x, stdExpLogbMax b 1 x ∂(P.map (fun _ ↦ Real.mantissa b (u n))) =
        CircleMethod.stdExp (Real.logb b (u n)) := by
    rw [integral_map measurable_const.aemeasurable
      (stdExpLogbMax b 1).continuous.aestronglyMeasurable,
      integral_const, probReal_univ, one_smul,
      stdExpLogbMax_apply_of_one_le b 1 (Real.one_le_mantissa hb.le _)]
    simpa only [Int.cast_one, one_mul] using Real.stdExp_logb_mantissa hb 1 (u n)
  have hlim : Filter.Tendsto (fun n ↦ CircleMethod.stdExp (Real.logb b (u n))) atTop (nhds L) := by
    simpa only [Measure.coe_toProbabilityMeasure, hval] using hf
  have hnorm : ‖L‖ = 1 :=
    tendsto_nhds_unique ((continuous_norm.tendsto L).comp hlim)
      (by simpa only [Function.comp_def, CircleMethod.norm_stdExp] using tendsto_const_nhds)
  have hces : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (Real.logb b (u n)))
      atTop (nhds L) := by
    refine ((hlim.comp (Filter.tendsto_add_atTop_nat 1)).cesaro_smul).congr fun N ↦ ?_
    rw [Function.comp_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← Real.sum_Icc_eq_sum_range_succ (fun n ↦ CircleMethod.stdExp (Real.logb b (u n))) N]
  have hweyl := (Real.isBenfordSeq_iff_weyl hb u).mp hu 1 le_rfl
  simp only [Nat.cast_one, one_mul] at hweyl
  have hL0 : L = 0 := tendsto_nhds_unique hces hweyl
  rw [hL0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- A deterministic Benford sequence viewed as constant random variables does not tend to be
Benford in base $b > 1$. -/
theorem not_tendsToBenford_const_of_isBenfordSeq {Ω : Type*} [MeasurableSpace Ω] {b : ℝ}
    (hb : 1 < b) {u : ℕ → ℝ} (hu : Real.IsBenfordSeq b u) (P : Measure Ω)
    [IsProbabilityMeasure P] : ¬ TendsToBenford b (fun n _ ↦ u n) P :=
  fun h ↦ not_tendsto_const_of_isBenfordSeq hb hu P ⟨(benfordMeasure b).toProbabilityMeasure, h⟩

/-- A constant sequence of copies of a Benford random variable $T$ tends to be Benford. -/
theorem tendsToBenford_const_of_isBenfordRV {Ω : Type*} [MeasurableSpace Ω] {b : ℝ}
    {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hT : IsBenfordRV b T P) :
    TendsToBenford b (fun _ ↦ T) P := by
  rw [tendsToBenford_iff]
  have heq : P.map (fun ω ↦ Real.mantissa b (T ω)) = benfordMeasure b :=
    (isBenfordRV_iff b T P).mp hT
  simpa only [heq] using tendsto_const_nhds

/-- On any measure space with $P(\Omega) > 0$, a constant sequence $Z_n = T$ is NOT almost
surely Benford in base $b > 1$. -/
theorem not_isAEBenfordSeq_const_of_pos {Ω : Type*} [MeasurableSpace Ω] {b : ℝ} (hb : 1 < b)
    {P : Measure Ω} (hP : 0 < P Set.univ) (T : Ω → ℝ) : ¬ IsAEBenfordSeq b (fun _ ↦ T) P := by
  intro h
  rw [isAEBenfordSeq_iff, ae_iff] at h
  have huniv : {ω : Ω | ¬ Real.IsBenfordSeq b (fun _ ↦ T ω)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ Real.not_isBenfordSeq_const hb (T ω)
  rw [huniv] at h
  exact hP.ne' h

/-- Separation witness (almost surely Benford, not weakly convergent to Benford) on the
nontrivial probability space `(ℝ, benfordMeasure b)` with $Z_n(\omega) = b^{n\sqrt{2}}$. -/
theorem exists_isAEBenfordSeq_and_not_tendsToBenford {b : ℝ} (hb : 1 < b) :
    ∃ Z : ℕ → ℝ → ℝ,
      IsAEBenfordSeq b Z (benfordMeasure b) ∧ ¬ TendsToBenford b Z (benfordMeasure b) :=
  ⟨fun n _ ↦ b ^ ((n : ℝ) * √2),
    isAEBenfordSeq_const_of_isBenfordSeq (Real.isBenfordSeq_base_rpow_mul_sqrt_two hb) _,
    not_tendsToBenford_const_of_isBenfordSeq hb (Real.isBenfordSeq_base_rpow_mul_sqrt_two hb) _⟩

/-- Separation witness (tends to Benford, not almost surely Benford) on the nontrivial
probability space `(ℝ, benfordMeasure b)` with $Z_n(\omega) = \omega$. -/
theorem exists_tendsToBenford_and_not_isAEBenfordSeq {b : ℝ} (hb : 1 < b) :
    ∃ Z : ℕ → ℝ → ℝ,
      TendsToBenford b Z (benfordMeasure b) ∧ ¬ IsAEBenfordSeq b Z (benfordMeasure b) :=
  ⟨fun _ x ↦ x,
    tendsToBenford_const_of_isBenfordRV (isBenfordRV_id_benfordMeasure hb),
    not_isAEBenfordSeq_const_of_pos hb (by simp) id⟩

end PaperLib.ProbabilityTheory
