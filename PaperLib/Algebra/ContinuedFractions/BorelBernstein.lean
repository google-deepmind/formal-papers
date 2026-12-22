module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The Borel–Bernstein Zero–One Law for Continued-Fraction Partial Quotients

Classical metrical zero–one law of Borel (1909) and Bernstein (1912) for the growth of regular
continued-fraction partial quotients `cfDigit x n` on `[0, 1)`:

1. **Measurability, rational tail vanishing, and `borelBernsteinSet`**: Borel measurability of
   `cfDigit` and `borelBernsteinSet`, eventual vanishing of `cfDigit x` on `[0, 1) ∩ ℚ`,
   unconditional a.e. / measure coincidence with `{x ∈ [0, 1) | ∃ᶠ n in atTop, φ n ≤ cfDigit x n}`,
   and exact set equality under `∀ᶠ n in atTop, 0 < φ n`.
2. **Single-digit tail Lebesgue measure bounds**: summing `cylinderTailUnion` and
   `tail_ratio_bounds` across the countable cylinder partition of `[0, 1) \ ℚ` yields
   `1 / M ≤ volume {x ∈ [0, 1) | M ≤ cfDigit x n} ≤ 2 / (M + 1) ≤ 2 / M` (`1 ≤ n`, `1 ≤ M`) and
   `volume {x ∈ [0, 1) | r ≤ cfDigit x n} ≤ 2 / r` (`0 < r`).
3. **Borel–Bernstein zero–one law, dichotomy, and `iff` criteria**: convergent half via first
   Borel–Cantelli; divergent half via inductive cylinder step-contraction by
   `1 - 1 / max 1 ⌈φ n⌉₊ ≤ exp (- 1 / max 1 ⌈φ n⌉₊)`; full `iff` criteria (`1 / φ n` and
   `1 / φ (n + 1)`), `0`-or-`1` dichotomy, and a.e. laws on `volume.restrict (Ico 0 1)`.
4. **Corollaries and witnesses**: a.e. unboundedness of partial quotients, Lebesgue nullity of
   badly approximable numbers in `[0, 1)`, `p`-series criteria (`φ n = n ^ p`), harmonic,
   quadratic, golden-ratio, and positivity-sharpness (`φ = 0` under `1 / 0 = 0`) witnesses.

## Main declarations

- **Set & measurability**: `borelBernsteinSet`, `borelBernsteinSet_def`,
  `mem_borelBernsteinSet_iff`, `borelBernsteinSet_subset_Ico`, `borelBernsteinSet_antitone`,
  `borelBernsteinSet_mono_of_eventually_le`, `borelBernsteinSet_congr_eventuallyEq`,
  `measurable_cfDigit`, `measurableSet_borelBernsteinSet`,
  `eventually_cfDigit_eq_zero_of_not_irrational`, `irrational_iff_frequently_one_le_cfDigit`,
  `borelBernsteinSet_symmDiff_subset_ratCast`, `volume_symmDiff_borelBernsteinSet`,
  `borelBernsteinSet_ae_eq`, `volume_borelBernsteinSet_eq_setOf_frequently`,
  `borelBernsteinSet_eq_of_eventually_pos`, `borelBernsteinSet_eq_of_pos`.
- **Single-digit bounds**: `volume_cfDigit_ge_bounds`, `one_div_le_volume_cfDigit_ge`,
  `volume_cfDigit_ge_le_two_div_add_one`, `volume_cfDigit_ge_le_two_div`,
  `volume_real_le_cfDigit_le_two_div`.
- **Zero–one law & dichotomy**: `volume_borelBernsteinSet_eq_zero_of_eventually_pos`,
  `volume_borelBernsteinSet_eq_zero`, `volume_setOf_frequently_cfDigit_ge_eq_zero`,
  `volume_diff_borelBernsteinSet_eq_zero_of_eventually_pos`,
  `volume_borelBernsteinSet_eq_one_of_eventually_pos`, `volume_diff_borelBernsteinSet_eq_zero`,
  `volume_borelBernsteinSet_eq_one`, `volume_setOf_frequently_cfDigit_ge_eq_one`,
  `volume_borelBernsteinSet_eq_zero_iff_of_eventually_pos`,
  `volume_borelBernsteinSet_eq_one_iff_of_eventually_pos`,
  `volume_borelBernsteinSet_dichotomy_of_eventually_pos`, `volume_borelBernsteinSet_eq_zero_iff`,
  `volume_borelBernsteinSet_eq_zero_iff_succ`, `volume_borelBernsteinSet_eq_one_iff`,
  `volume_borelBernsteinSet_eq_one_iff_succ`, `volume_borelBernsteinSet_dichotomy`,
  `ae_eventually_cfDigit_lt_of_summable`, `ae_frequently_cfDigit_ge_of_not_summable`.
- **Corollaries & witnesses**: `ae_frequently_le_cfDigit`, `ae_not_bddAbove_range_cfDigit`,
  `volume_setOf_bddAbove_cfDigit_eq_zero`, `volume_borelBernsteinSet_rpow_eq_zero_iff`,
  `volume_borelBernsteinSet_rpow_eq_one_iff`, `volume_borelBernsteinSet_pow_eq_zero_iff`,
  `volume_borelBernsteinSet_pow_eq_one_iff`, `borelBernstein_harmonic_witness`,
  `borelBernstein_sq_witness`, `borelBernstein_golden_ratio_witness`,
  `borelBernstein_zero_sharpness_witness`.

## References

* Gerardo González Robert, *A Complex Borel-Bernstein Theorem*, arXiv:2104.05129 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

/-! ### Core Set, Measurability, and Rational Tail Vanishing -/

section BasicAPI
private abbrev unitIrr : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | Irrational x}

/-- The Borel–Bernstein limsup set of irrational numbers in `[0, 1)` whose continued-fraction
partial quotients satisfy `φ n ≤ cfDigit x n` for infinitely many `n`. -/
def borelBernsteinSet (φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `GenContFract.borelBernsteinSet`. -/
theorem borelBernsteinSet_def (φ : ℕ → ℝ) :
    borelBernsteinSet φ =
      {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_borelBernsteinSet_iff {φ : ℕ → ℝ} {x : ℝ} :
    x ∈ borelBernsteinSet φ ↔
      x ∈ Ico (0 : ℝ) 1 ∧ Irrational x ∧ ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ) := Iff.rfl

/-- Inclusion `borelBernsteinSet φ ⊆ [0, 1)`. -/
theorem borelBernsteinSet_subset_Ico (φ : ℕ → ℝ) : borelBernsteinSet φ ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Pointwise antitonicity: larger growth thresholds yield smaller Borel–Bernstein sets. -/
theorem borelBernsteinSet_antitone : Antitone borelBernsteinSet :=
  fun _ _ hle _ ⟨hx, hirr, hfreq⟩ ↦ ⟨hx, hirr, hfreq.mono fun n hn ↦ (hle n).trans hn⟩

/-- Eventual inequality `φ ≤ᶠ[atTop] ψ` reverses inclusion of Borel–Bernstein sets. -/
theorem borelBernsteinSet_mono_of_eventually_le {φ ψ : ℕ → ℝ} (hle : φ ≤ᶠ[atTop] ψ) :
    borelBernsteinSet ψ ⊆ borelBernsteinSet φ :=
  fun _ ⟨hx, hirr, hfreq⟩ ↦ ⟨hx, hirr, (hfreq.and_eventually hle).mono fun _ ⟨h1, h2⟩ ↦ h2.trans h1⟩

/-- Eventual equality `φ =ᶠ[atTop] ψ` preserves `borelBernsteinSet`. -/
theorem borelBernsteinSet_congr_eventuallyEq {φ ψ : ℕ → ℝ} (heq : φ =ᶠ[atTop] ψ) :
    borelBernsteinSet φ = borelBernsteinSet ψ :=
  Subset.antisymm (borelBernsteinSet_mono_of_eventually_le heq.symm.le)
    (borelBernsteinSet_mono_of_eventually_le heq.le)

private lemma measurable_gaussMap_real : Measurable (gaussMap : ℝ → ℝ) := by
  rw [funext gaussMap_eq_fract_inv]; exact measurable_id.inv.fract

private lemma measurable_gaussDigit_real : Measurable (gaussDigit : ℝ → ℤ) := by
  rw [funext gaussDigit_eq_floor_inv]; exact measurable_id.inv.floor

/-- Global Borel measurability of `x ↦ cfDigit x n`. -/
theorem measurable_cfDigit (n : ℕ) : Measurable fun x : ℝ ↦ cfDigit x n := by
  cases n with
  | zero => rw [funext cfDigit_zero]; exact measurable_const
  | succ k =>
    have heq : (fun x : ℝ ↦ cfDigit x (k + 1)) =
        Int.toNat ∘ gaussDigit ∘ (gaussMap : ℝ → ℝ)^[k] := funext fun x ↦ cfDigit_succ x k
    rw [heq]; exact (measurable_of_countable Int.toNat).comp
      (measurable_gaussDigit_real.comp (measurable_gaussMap_real.iterate k))

private lemma measurableSet_unitIrrationals : MeasurableSet unitIrr := by
  have heq : {x : ℝ | Irrational x} = (Set.range (Rat.cast : ℚ → ℝ))ᶜ := by
    ext x; exact ⟨fun hx hm ↦ hx hm, fun hx hm ↦ hx hm⟩
  exact measurableSet_Ico.inter (heq ▸ (countable_range _).measurableSet.compl)

private lemma volume_ratCast_eq_zero : volume (Set.range (Rat.cast : ℚ → ℝ)) = 0 :=
  (countable_range _).measure_zero volume

private lemma measure_eq_of_subset_of_diff_null {s t : Set ℝ} (hst : s ⊆ t)
    (hd : volume (t \ s) = 0) : volume s = volume t := by
  refine le_antisymm (measure_mono hst) ?_
  calc volume t = volume (s ∪ (t \ s)) := by
          rw [Set.union_sdiff_self, union_eq_self_of_subset_left hst]
    _ ≤ volume s + volume (t \ s) := measure_union_le s (t \ s)
    _ = volume s := by rw [hd, add_zero]

private lemma volume_unitIrrationals : volume unitIrr = 1 := by
  have hsub : unitIrr ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1
  have hdiff : Ico (0 : ℝ) 1 \ unitIrr ⊆ Set.range (Rat.cast : ℚ → ℝ) :=
    fun x ⟨hx, hnot⟩ ↦ by by_contra hnr; exact hnot ⟨hx, hnr⟩
  rw [measure_eq_of_subset_of_diff_null hsub (measure_mono_null hdiff volume_ratCast_eq_zero),
    Real.volume_Ico]; norm_num

/-- Global Borel measurability of `borelBernsteinSet φ` for every threshold function `φ : ℕ → ℝ`. -/
theorem measurableSet_borelBernsteinSet (φ : ℕ → ℝ) : MeasurableSet (borelBernsteinSet φ) := by
  have heq : {x : ℝ | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} =
      ⋂ N : ℕ, ⋃ n ≥ N, {x : ℝ | φ n ≤ (cfDigit x n : ℝ)} := by ext x; simp [frequently_atTop]
  have hfreq : MeasurableSet {x : ℝ | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} := by
    rw [heq]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_Ici.preimage
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_cfDigit n))
  have hset : borelBernsteinSet φ =
      unitIrr ∩ {x : ℝ | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} := by
    ext x; simp only [mem_borelBernsteinSet_iff, unitIrr, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [hset]; exact measurableSet_unitIrrationals.inter hfreq

/-- Every rational `x ∈ [0, 1)` has eventually vanishing partial quotients `cfDigit x n = 0`. -/
theorem eventually_cfDigit_eq_zero_of_not_irrational {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hrat : ¬ Irrational x) : ∀ᶠ n in atTop, cfDigit x n = 0 := by
  have hnot : ¬ ∀ n, 1 ≤ n → 1 ≤ cfDigit x n := mt (irrational_of_one_le_cfDigit hx) hrat
  push Not at hnot; obtain ⟨n₀, hn₀, hlt⟩ := hnot; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  have hgk0 : gaussMap^[k] x = 0 := by
    have hle0 : ¬ 0 < gaussMap^[k] x := mt (one_le_cfDigit_succ_iff hx k).mpr (by omega)
    linarith [(iterate_gaussMap_mem_Ico hx k).1]
  have hiter0 : ∀ d : ℕ, gaussMap^[k + d] x = 0 := fun d ↦ by
    induction d with
    | zero => simpa using hgk0
    | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, gaussMap_zero]
  rw [eventually_atTop]; refine ⟨k + 1, fun n hn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hadd : k + 1 + d = (k + d) + 1 := by omega
  rw [hadd, cfDigit_succ, hiter0 d, gaussDigit_zero]; rfl

/-- On `[0, 1)`, `Irrational x` holds iff `1 ≤ cfDigit x n` for infinitely many `n`. -/
theorem irrational_iff_frequently_one_le_cfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Irrational x ↔ ∃ᶠ n in atTop, 1 ≤ cfDigit x n := by
  refine ⟨fun hirr ↦ (Filter.eventually_atTop.mpr
    ⟨1, (irrational_iff_forall_one_le_cfDigit hx).mp hirr⟩).frequently, fun hfreq ↦ ?_⟩
  by_contra hrat
  obtain ⟨n, h1, h0⟩ :=
    (hfreq.and_eventually (eventually_cfDigit_eq_zero_of_not_irrational hx hrat)).exists
  omega

/-- The symmetric difference with `{x ∈ [0, 1) | ∃ᶠ n, φ n ≤ cfDigit x n}` lies in `ℚ`. -/
theorem borelBernsteinSet_symmDiff_subset_ratCast (φ : ℕ → ℝ) :
    symmDiff (borelBernsteinSet φ)
      {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} ⊆
      Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦ by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd ⟨h1.1, h1.2.2⟩ h2
  · by_contra hnr; exact h2 ⟨h1.1, hnr, h1.2⟩

/-- Zero Lebesgue measure of the symmetric difference with the unrestricted `[0, 1)` limsup set. -/
theorem volume_symmDiff_borelBernsteinSet (φ : ℕ → ℝ) :
    volume (symmDiff (borelBernsteinSet φ)
      {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)}) = 0 :=
  measure_mono_null (borelBernsteinSet_symmDiff_subset_ratCast φ) volume_ratCast_eq_zero

/-- Unconditional almost-everywhere equality with `{x ∈ [0, 1) | ∃ᶠ n, φ n ≤ cfDigit x n}`. -/
theorem borelBernsteinSet_ae_eq (φ : ℕ → ℝ) :
    borelBernsteinSet φ =ᵐ[volume]
      {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} :=
  MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null subset_union_left (volume_symmDiff_borelBernsteinSet φ),
      measure_mono_null subset_union_right (volume_symmDiff_borelBernsteinSet φ)⟩

/-- Unconditional Lebesgue measure equality with `{x ∈ [0, 1) | ∃ᶠ n, φ n ≤ cfDigit x n}`. -/
theorem volume_borelBernsteinSet_eq_setOf_frequently (φ : ℕ → ℝ) :
    volume (borelBernsteinSet φ) =
      volume {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} :=
  measure_congr (borelBernsteinSet_ae_eq φ)

/-- Exact set equality with `{x ∈ [0, 1) | ∃ᶠ n, φ n ≤ cfDigit x n}` when `∀ᶠ n, 0 < φ n`. -/
theorem borelBernsteinSet_eq_of_eventually_pos {φ : ℕ → ℝ} (hφ : ∀ᶠ n in atTop, 0 < φ n) :
    borelBernsteinSet φ = {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} := by
  ext x; simp only [mem_borelBernsteinSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hx, _, hfreq⟩ ↦ ⟨hx, hfreq⟩, fun ⟨hx, hfreq⟩ ↦ ⟨hx, ?_, hfreq⟩⟩
  rw [irrational_iff_frequently_one_le_cfDigit hx]
  exact (hfreq.and_eventually hφ).mono fun _ ⟨hle, hpos⟩ ↦
    Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le hpos hle))

/-- Exact set equality with `{x ∈ [0, 1) | ∃ᶠ n, φ n ≤ cfDigit x n}` when `0 < φ n` for `1 ≤ n`. -/
theorem borelBernsteinSet_eq_of_pos {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    borelBernsteinSet φ = {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} :=
  borelBernsteinSet_eq_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩)
end BasicAPI

/-! ### Countable Cylinder Partition and Single-Digit Tail Measure Bounds -/

section CylinderPartitionAndTailBounds
private abbrev PosDigit := {m : ℕ // 1 ≤ m}

private def wordSeq {d : ℕ} (w : Fin d → PosDigit) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ d then (w ⟨j - 1, by omega⟩).val else 1

private lemma one_le_wordSeq {d : ℕ} (w : Fin d → PosDigit) (j : ℕ) : 1 ≤ wordSeq w j := by
  unfold wordSeq; split_ifs with h <;> [exact (w ⟨j - 1, by omega⟩).property; exact le_rfl]

private lemma wordSeq_apply {d : ℕ} (w : Fin d → PosDigit) {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    wordSeq w j = (w ⟨j - 1, by omega⟩).val := by
  unfold wordSeq; exact dite_eq_left_of_eq_true (eq_true ⟨hj1, hjd⟩)

private lemma one_le_update_wordSeq {d m : ℕ} (w : Fin d → PosDigit) (hm : 1 ≤ m) :
    ∀ j, 1 ≤ j → j ≤ d + 1 → 1 ≤ Function.update (wordSeq w) (d + 1) m j := fun j _ _ ↦ by
  by_cases hj : j = d + 1 <;> [subst hj; skip]
  · simpa using hm
  · simp only [Function.update_of_ne hj]; exact one_le_wordSeq w j

private noncomputable def cylIrr {d : ℕ} (w : Fin d → PosDigit) : Set ℝ :=
  cylinder (wordSeq w) d ∩ unitIrr

private lemma measurableSet_cylIrr {d : ℕ} (w : Fin d → PosDigit) : MeasurableSet (cylIrr w) :=
  (measurableSet_cylinder (wordSeq w) d).inter measurableSet_unitIrrationals

private lemma not_irrational_one : ¬ Irrational (1 : ℝ) := fun h ↦ h ⟨1, Rat.cast_one⟩

private lemma pairwise_disjoint_cylIrr (d : ℕ) :
    Pairwise fun w₁ w₂ : Fin d → PosDigit ↦ Disjoint (cylIrr w₁) (cylIrr w₂) := fun w₁ w₂ hne ↦ by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine (disjoint_cylinder_of_exists_ne (fun j _ _ ↦ one_le_wordSeq w₁ j)
    (fun j _ _ ↦ one_le_wordSeq w₂ j) ⟨i.val + 1, by omega, by omega, ?_⟩).mono
    inter_subset_left inter_subset_left
  rw [wordSeq_apply w₁ (by omega) (by omega), wordSeq_apply w₂ (by omega) (by omega)]
  exact fun heq ↦ hi (Subtype.ext (by simpa using heq))

private lemma volume_cylIrr {d : ℕ} (w : Fin d → PosDigit) :
    volume (cylIrr w) = volume (cylinder (wordSeq w) d) := by
  refine measure_eq_of_subset_of_diff_null inter_subset_left
    (measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) volume_ratCast_eq_zero)
  have hIcc := cylinder_subset_Icc_zero_one (fun j _ _ ↦ one_le_wordSeq w j) hx
  by_contra hnr
  exact hnot ⟨hx, ⟨hIcc.1, lt_of_le_of_ne hIcc.2 fun h1 ↦ not_irrational_one (h1 ▸ hnr)⟩, hnr⟩

private lemma volume_cylIrr_ne_top {d : ℕ} (w : Fin d → PosDigit) : volume (cylIrr w) ≠ ⊤ :=
  ne_top_of_le_ne_top (b := volume (Ico (0 : ℝ) 1))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono fun _ hx ↦ hx.2.1)

private lemma iUnion_cylIrr_eq (d : ℕ) : (⋃ w : Fin d → PosDigit, cylIrr w) = unitIrr := by
  ext x; simp only [mem_iUnion, cylIrr, unitIrr, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun ⟨hx, hirr⟩ ↦ ?_⟩
  have hdig := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  let w : Fin d → PosDigit := fun i ↦ ⟨cfDigit x (i.val + 1), hdig (i.val + 1) (by omega)⟩
  refine ⟨w, ?_, hx, hirr⟩
  rw [mem_cylinder_iff_of_irrational hx hirr (fun j _ _ ↦ one_le_wordSeq w j)]
  intro k hk1 hkd; rw [wordSeq_apply w hk1 hkd]; dsimp only [w]; congr 2; omega

private lemma tsum_volume_cylIrr (d : ℕ) : (∑' w : Fin d → PosDigit, volume (cylIrr w)) = 1 := by
  rw [← measure_iUnion (pairwise_disjoint_cylIrr d) measurableSet_cylIrr, iUnion_cylIrr_eq,
    volume_unitIrrationals]

private lemma mem_cylIrr_and_le_cfDigit_iff {d M : ℕ} (w : Fin d → PosDigit) (hM : 1 ≤ M) {x : ℝ} :
    (x ∈ cylIrr w ∧ M ≤ cfDigit x (d + 1)) ↔ x ∈ cylinderTailUnion (wordSeq w) d M ∩ unitIrr := by
  simp only [cylIrr, unitIrr, cylinderTailUnion_def, mem_inter_iff, mem_iUnion, exists_prop,
    mem_ofPred_eq]
  refine ⟨fun ⟨⟨hxc, hx, hirr⟩, hge⟩ ↦ ⟨⟨cfDigit x (d + 1), hge, ?_⟩, hx, hirr⟩,
    fun ⟨⟨m, hmM, hxm⟩, hx, hirr⟩ ↦ ?_⟩
  · rw [mem_cylinder_iff_of_irrational hx hirr (one_le_update_wordSeq w (hM.trans hge))]
    have hpre := (mem_cylinder_iff_of_irrational hx hirr (fun j _ _ ↦ one_le_wordSeq w j)).mp hxc
    intro k hk1 hkd1
    by_cases hk : k = d + 1 <;> [subst hk; skip]
    · simp
    · simp only [Function.update_of_ne hk]; exact hpre k hk1 (by omega)
  · have hall := (mem_cylinder_iff_of_irrational hx hirr
      (one_le_update_wordSeq w (hM.trans hmM))).mp hxm
    have hxc : x ∈ cylinder (wordSeq w) d := by
      rw [mem_cylinder_iff_of_irrational hx hirr (fun j _ _ ↦ one_le_wordSeq w j)]
      intro k hk1 hkd
      have hk : k ≠ d + 1 := by omega
      simpa [Function.update_of_ne hk] using hall k hk1 (by omega)
    have hlast : cfDigit x (d + 1) = m := by simpa using hall (d + 1) (by omega) le_rfl
    exact ⟨⟨hxc, hx, hirr⟩, by omega⟩

private lemma volume_cylIrr_tail_eq {d M : ℕ} (w : Fin d → PosDigit) (hM : 1 ≤ M) :
    volume {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} = volume (cylinderTailUnion (wordSeq w) d M) := by
  have hset : {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} =
      cylinderTailUnion (wordSeq w) d M ∩ unitIrr := by
    ext x; exact mem_cylIrr_and_le_cfDigit_iff w hM
  rw [hset]
  refine measure_eq_of_subset_of_diff_null inter_subset_left
    (measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) volume_ratCast_eq_zero)
  have hIcc := closedCylinder_subset_Icc_zero_one (fun j _ _ ↦ one_le_wordSeq w j)
    (cylinderTailUnion_subset_closedCylinder (fun j _ _ ↦ one_le_wordSeq w j) hM hx)
  by_contra hnr
  exact hnot ⟨hx, ⟨hIcc.1, lt_of_le_of_ne hIcc.2 fun h1 ↦ not_irrational_one (h1 ▸ hnr)⟩, hnr⟩

private lemma volume_cylIrr_tail_bounds {d M : ℕ} (w : Fin d → PosDigit) (hM : 1 ≤ M) :
    ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) ≤
        volume {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} ∧
      volume {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} ≤
        ENNReal.ofReal (2 / ((M : ℝ) + 1)) * volume (cylIrr w) := by
  have ha : ∀ j, 1 ≤ j → j ≤ d → 1 ≤ wordSeq w j := fun j _ _ ↦ one_le_wordSeq w j
  have hratio := toReal_volume_cylinderTailUnion_eq_mul ha hM
  obtain ⟨hlo, hhi⟩ := tail_ratio_bounds ha hM
  have hfinC : volume (cylinder (wordSeq w) d) ≠ ⊤ := volume_cylIrr w ▸ volume_cylIrr_ne_top w
  have hfinT : volume (cylinderTailUnion (wordSeq w) d M) ≠ ⊤ := volume_cylIrr_tail_eq w hM ▸
    ne_top_of_le_ne_top (volume_cylIrr_ne_top w) (measure_mono fun _ hx ↦ hx.1)
  have hvC_nn : 0 ≤ (volume (cylinder (wordSeq w) d)).toReal := ENNReal.toReal_nonneg
  rw [volume_cylIrr w, volume_cylIrr_tail_eq w hM]
  refine ⟨?_, ?_⟩
  · have h := ENNReal.ofReal_le_ofReal (hratio ▸ mul_le_mul_of_nonneg_right hlo hvC_nn)
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfinC,
      ENNReal.ofReal_toReal hfinT] at h
  · have h := ENNReal.ofReal_le_ofReal (hratio ▸ mul_le_mul_of_nonneg_right hhi hvC_nn)
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfinC,
      ENNReal.ofReal_toReal hfinT] at h

private lemma volume_cylIrr_lt_le {d M : ℕ} (w : Fin d → PosDigit) (hM : 1 ≤ M) :
    volume {x ∈ cylIrr w | cfDigit x (d + 1) < M} ≤
      ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w) := by
  set Slt : Set ℝ := {x ∈ cylIrr w | cfDigit x (d + 1) < M}
  set Sge : Set ℝ := {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)}
  have hmge : MeasurableSet Sge := by
    have hset : Sge = cylinderTailUnion (wordSeq w) d M ∩ unitIrr := by
      ext x; exact mem_cylIrr_and_le_cfDigit_iff w hM
    rw [hset]; exact (measurableSet_cylinderTailUnion _ d M).inter measurableSet_unitIrrationals
  have hdisj : Disjoint Slt Sge := disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.2
  have hunion : Slt ∪ Sge = cylIrr w := by
    ext x; simp only [Slt, Sge, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (lt_or_ge (cfDigit x (d + 1)) M).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hfinC : volume (cylIrr w) ≠ ⊤ := volume_cylIrr_ne_top w
  have hfinLt : volume Slt ≠ ⊤ := ne_top_of_le_ne_top hfinC (measure_mono fun _ hx ↦ hx.1)
  have hfinGe : volume Sge ≠ ⊤ := ne_top_of_le_ne_top hfinC (measure_mono fun _ hx ↦ hx.1)
  have hadd : (volume (cylIrr w)).toReal = (volume Slt).toReal + (volume Sge).toReal := by
    rw [← hunion, measure_union hdisj hmge, ENNReal.toReal_add hfinLt hfinGe]
  have hloR : (1 / (M : ℝ)) * (volume (cylIrr w)).toReal ≤ (volume Sge).toReal := by
    have h1 := ENNReal.toReal_mono hfinGe (volume_cylIrr_tail_bounds w hM).1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnn : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hMr)
  have h := ENNReal.ofReal_le_ofReal
    (by linarith : (volume Slt).toReal ≤ (1 - 1 / (M : ℝ)) * (volume (cylIrr w)).toReal)
  rwa [ENNReal.ofReal_mul hnn, ENNReal.ofReal_toReal hfinC, ENNReal.ofReal_toReal hfinLt] at h

/-- Sharp unconditional Lebesgue measure bounds for the single-digit tail event
`{x ∈ [0, 1) | M ≤ cfDigit x n}` (`1 ≤ n`, `1 ≤ M`):
`1 / M ≤ volume {x ∈ [0, 1) | M ≤ cfDigit x n} ≤ 2 / (M + 1)`. -/
theorem volume_cfDigit_ge_bounds {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    ENNReal.ofReal (1 / (M : ℝ)) ≤ volume {x ∈ Ico (0 : ℝ) 1 | M ≤ cfDigit x n} ∧
      volume {x ∈ Ico (0 : ℝ) 1 | M ≤ cfDigit x n} ≤ ENNReal.ofReal (2 / ((M : ℝ) + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set Sirr : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ M ≤ cfDigit x (d + 1)}
  have hveq : volume Sirr = volume {x ∈ Ico (0 : ℝ) 1 | M ≤ cfDigit x (d + 1)} := by
    refine measure_eq_of_subset_of_diff_null (fun _ ⟨hx, _, hM'⟩ ↦ ⟨hx, hM'⟩)
      (measure_mono_null (fun x ⟨⟨hx, hM'⟩, hnot⟩ ↦ ?_) volume_ratCast_eq_zero)
    by_contra hnr; exact hnot ⟨hx, hnr, hM'⟩
  have hpart : Sirr = ⋃ w : Fin d → PosDigit, {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} := by
    ext x; simp only [Sirr, mem_iUnion]
    refine ⟨fun ⟨hx, hirr, hge⟩ ↦ ?_, fun ⟨w, ⟨_, hx, hirr⟩, hge⟩ ↦ ⟨hx, hirr, hge⟩⟩
    have hmem : x ∈ ⋃ w : Fin d → PosDigit, cylIrr w := by rw [iUnion_cylIrr_eq]; exact ⟨hx, hirr⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp hmem; exact ⟨w, hw, hge⟩
  have hdisj : Pairwise fun w₁ w₂ : Fin d → PosDigit ↦
      Disjoint {x ∈ cylIrr w₁ | M ≤ cfDigit x (d + 1)} {x ∈ cylIrr w₂ | M ≤ cfDigit x (d + 1)} :=
    fun _ _ hne ↦ (pairwise_disjoint_cylIrr d hne).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hmeas : ∀ w : Fin d → PosDigit,
      MeasurableSet {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} := fun w ↦ by
    have hset : {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} =
        cylinderTailUnion (wordSeq w) d M ∩ unitIrr := by
      ext x; exact mem_cylIrr_and_le_cfDigit_iff w hM
    rw [hset]; exact (measurableSet_cylinderTailUnion _ d M).inter measurableSet_unitIrrationals
  rw [← hveq, hpart, measure_iUnion hdisj hmeas]
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (1 / (M : ℝ))
        = ∑' w : Fin d → PosDigit, ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) := by
          rw [ENNReal.tsum_mul_left, tsum_volume_cylIrr d, mul_one]
      _ ≤ ∑' w : Fin d → PosDigit, volume {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)} :=
          tsum_le_tsum fun w ↦ (volume_cylIrr_tail_bounds w hM).1
  · calc (∑' w : Fin d → PosDigit, volume {x ∈ cylIrr w | M ≤ cfDigit x (d + 1)})
        ≤ ∑' w : Fin d → PosDigit, ENNReal.ofReal (2 / ((M : ℝ) + 1)) * volume (cylIrr w) :=
          tsum_le_tsum fun w ↦ (volume_cylIrr_tail_bounds w hM).2
      _ = ENNReal.ofReal (2 / ((M : ℝ) + 1)) := by
          rw [ENNReal.tsum_mul_left, tsum_volume_cylIrr d, mul_one]

/-- Lower bound `1 / M ≤ volume {x ∈ [0, 1) | M ≤ cfDigit x n}` for `1 ≤ n` and `1 ≤ M`. -/
theorem one_div_le_volume_cfDigit_ge {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    ENNReal.ofReal (1 / (M : ℝ)) ≤ volume {x ∈ Ico (0 : ℝ) 1 | M ≤ cfDigit x n} :=
  (volume_cfDigit_ge_bounds hn hM).1

/-- Upper bound `volume {x ∈ [0, 1) | M ≤ cfDigit x n} ≤ 2 / (M + 1)` for `1 ≤ n` and `1 ≤ M`. -/
theorem volume_cfDigit_ge_le_two_div_add_one {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    volume {x ∈ Ico (0 : ℝ) 1 | M ≤ cfDigit x n} ≤ ENNReal.ofReal (2 / ((M : ℝ) + 1)) :=
  (volume_cfDigit_ge_bounds hn hM).2

/-- Reciprocal upper bound `volume {x ∈ [0, 1) | M ≤ cfDigit x n} ≤ 2 / M` (`1 ≤ n`, `1 ≤ M`). -/
theorem volume_cfDigit_ge_le_two_div {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    volume {x ∈ Ico (0 : ℝ) 1 | M ≤ cfDigit x n} ≤ ENNReal.ofReal (2 / (M : ℝ)) :=
  (volume_cfDigit_ge_le_two_div_add_one hn hM).trans <| ENNReal.ofReal_le_ofReal <|
    div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hM) (by linarith)

/-- Real-threshold tail upper bound `volume {x ∈ [0, 1) | r ≤ cfDigit x n} ≤ 2 / r` (`0 < r`). -/
theorem volume_real_le_cfDigit_le_two_div {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) :
    volume {x ∈ Ico (0 : ℝ) 1 | r ≤ (cfDigit x n : ℝ)} ≤ ENNReal.ofReal (2 / r) := by
  have hM : 1 ≤ ⌈r⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hr)
  have hset : {x ∈ Ico (0 : ℝ) 1 | r ≤ (cfDigit x n : ℝ)} =
      {x ∈ Ico (0 : ℝ) 1 | ⌈r⌉₊ ≤ cfDigit x n} := by ext x; simp only [mem_ofPred_eq, Nat.ceil_le]
  rw [hset]
  exact (volume_cfDigit_ge_le_two_div hn hM).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) hr (Nat.le_ceil r)))
end CylinderPartitionAndTailBounds

/-! ### The Borel–Bernstein Zero–One Law, Dichotomy, and Almost-Everywhere Laws -/

section ZeroOneLaw

/-- **Convergent half of the Borel–Bernstein theorem** (eventually-positive form): if
`∀ᶠ n in atTop, 0 < φ n` and `∑ 1 / φ n < ∞`, then `volume (borelBernsteinSet φ) = 0`. -/
theorem volume_borelBernsteinSet_eq_zero_of_eventually_pos {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in atTop, 0 < φ n) (hs : Summable fun n : ℕ ↦ 1 / φ n) :
    volume (borelBernsteinSet φ) = 0 := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hφ
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hpos : ∀ k : ℕ, 0 < φ (k + N) :=
    fun k ↦ hN₀ (k + N) (le_trans (le_max_right 1 N₀) (by omega))
  have hs_shift : Summable fun k : ℕ ↦ 2 / φ (k + N) := by
    have h1 : Summable fun k : ℕ ↦ 1 / φ (k + N) := (_root_.summable_nat_add_iff N).mpr hs
    simpa [div_eq_mul_inv, mul_assoc] using h1.mul_left 2
  let s : ℕ → Set ℝ := fun k ↦ {x ∈ Ico (0 : ℝ) 1 | φ (k + N) ≤ (cfDigit x (k + N) : ℝ)}
  have hle : ∀ k : ℕ, volume (s k) ≤ ENNReal.ofReal (2 / φ (k + N)) :=
    fun k ↦ volume_real_le_cfDigit_le_two_div (by omega) (hpos k)
  have hsum_top : (∑' k : ℕ, ENNReal.ofReal (2 / φ (k + N))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg zero_le_two (hpos k).le) hs_shift]
    exact ENNReal.ofReal_ne_top
  have hbc : volume {x : ℝ | ∃ᶠ k in atTop, x ∈ s k} = 0 :=
    MeasureTheory.measure_setOfPred_frequently_eq_zero (ne_top_of_le_ne_top hsum_top
      (tsum_le_tsum hle))
  refine measure_mono_null (fun x ⟨hx, _, hfreq⟩ ↦ ?_) hbc
  rw [mem_ofPred_eq, frequently_atTop]; rw [frequently_atTop] at hfreq
  intro M; obtain ⟨n, hn, hfn⟩ := hfreq (M + N)
  refine ⟨n - N, by omega, hx, ?_⟩
  have hsub : n - N + N = n := by omega
  rwa [hsub]

/-- **Convergent half of the Borel–Bernstein theorem**: for `φ : ℕ → ℝ` with `0 < φ n` (`1 ≤ n`),
summability of `1 / φ n` implies `volume (borelBernsteinSet φ) = 0`. -/
theorem volume_borelBernsteinSet_eq_zero {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hs : Summable fun n : ℕ ↦ 1 / φ n) : volume (borelBernsteinSet φ) = 0 :=
  volume_borelBernsteinSet_eq_zero_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩) hs

/-- Convergent half for `{x ∈ [0, 1) | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)}`. -/
theorem volume_setOf_frequently_cfDigit_ge_eq_zero {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hs : Summable fun n : ℕ ↦ 1 / φ n) :
    volume {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} = 0 :=
  volume_borelBernsteinSet_eq_setOf_frequently φ ▸ volume_borelBernsteinSet_eq_zero hφ hs

private noncomputable def boundedTailSet (M : ℕ → ℕ) (m₀ K : ℕ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ ∀ n, m₀ + 1 ≤ n → n ≤ m₀ + K → cfDigit x n < M n}

private lemma boundedTailSet_eq_iUnion (M : ℕ → ℕ) (m₀ K : ℕ) :
    boundedTailSet M m₀ K =
      ⋃ w : {w : Fin (m₀ + K) → PosDigit //
          ∀ i : Fin (m₀ + K), m₀ ≤ i.val → (w i).val < M (i.val + 1)}, cylIrr w.val := by
  ext x; simp only [boundedTailSet, mem_iUnion, Subtype.exists]
  refine ⟨fun ⟨hx, hirr, hbd⟩ ↦ ?_, fun ⟨w, hw, hxc, hx, hirr⟩ ↦ ⟨hx, hirr, ?_⟩⟩
  · have hmem : x ∈ ⋃ w : Fin (m₀ + K) → PosDigit, cylIrr w := by
      rw [iUnion_cylIrr_eq]; exact ⟨hx, hirr⟩
    obtain ⟨w, hxc, _, _⟩ := mem_iUnion.mp hmem
    have hdig := (mem_cylinder_iff_of_irrational hx hirr (fun j _ _ ↦ one_le_wordSeq w j)).mp hxc
    refine ⟨w, fun i hi ↦ ?_, hxc, hx, hirr⟩
    have heq := hdig (i.val + 1) (by omega) (by omega)
    rw [wordSeq_apply w (by omega) (by omega)] at heq
    have hlt := hbd (i.val + 1) (by omega) (by omega); rwa [heq] at hlt
  · intro n hn1 hn2
    have hdig := (mem_cylinder_iff_of_irrational hx hirr (fun j _ _ ↦ one_le_wordSeq w j)).mp hxc
    have heq := hdig n (by omega) hn2; rw [wordSeq_apply w (by omega) hn2] at heq
    have hlt := hw ⟨n - 1, by omega⟩ (by dsimp only; omega)
    have hidx : n - 1 + 1 = n := by omega
    rw [hidx] at hlt; omega

private lemma volume_boundedTailSet_succ_le {M : ℕ → ℕ} (hM : ∀ n, 1 ≤ M n) (m₀ K : ℕ) :
    volume (boundedTailSet M m₀ (K + 1)) ≤
      ENNReal.ofReal (1 - 1 / (M (m₀ + K + 1) : ℝ)) * volume (boundedTailSet M m₀ K) := by
  let Idx := {w : Fin (m₀ + K) → PosDigit // ∀ i : Fin (m₀ + K), m₀ ≤ i.val →
    (w i).val < M (i.val + 1)}
  have hstep : boundedTailSet M m₀ (K + 1) =
      {x ∈ boundedTailSet M m₀ K | cfDigit x (m₀ + K + 1) < M (m₀ + K + 1)} := by
    ext x; simp only [boundedTailSet, mem_ofPred_eq]
    refine ⟨fun ⟨hx, hirr, hbd⟩ ↦ ⟨⟨hx, hirr, fun n h1 h2 ↦ hbd n h1 (by omega)⟩,
      hbd (m₀ + K + 1) (by omega) (by omega)⟩,
      fun ⟨⟨hx, hirr, hbd⟩, hlast⟩ ↦ ⟨hx, hirr, fun n h1 h2 ↦ ?_⟩⟩
    rcases eq_or_lt_of_le h2 with rfl | hlt <;> [exact hlast; exact hbd n h1 (by omega)]
  have hpartK : boundedTailSet M m₀ K = ⋃ w : Idx, cylIrr w.val := boundedTailSet_eq_iUnion M m₀ K
  have hpartK1 : boundedTailSet M m₀ (K + 1) =
      ⋃ w : Idx, {x ∈ cylIrr w.val | cfDigit x (m₀ + K + 1) < M (m₀ + K + 1)} := by
    rw [hstep, hpartK]; ext x; simp [mem_iUnion]
  have hdisj0 : Pairwise fun w₁ w₂ : Idx ↦ Disjoint (cylIrr w₁.val) (cylIrr w₂.val) :=
    fun _ _ hne ↦ pairwise_disjoint_cylIrr (m₀ + K) (Subtype.coe_ne_coe.mpr hne)
  have hdisj1 : Pairwise fun w₁ w₂ : Idx ↦
      Disjoint {x ∈ cylIrr w₁.val | cfDigit x (m₀ + K + 1) < M (m₀ + K + 1)}
        {x ∈ cylIrr w₂.val | cfDigit x (m₀ + K + 1) < M (m₀ + K + 1)} :=
    fun _ _ hne ↦ (hdisj0 hne).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hmeas1 : ∀ w : Idx,
      MeasurableSet {x ∈ cylIrr w.val | cfDigit x (m₀ + K + 1) < M (m₀ + K + 1)} := fun w ↦
    (measurableSet_cylIrr w.val).inter
      (measurableSet_Iio.preimage (measurable_cfDigit (m₀ + K + 1)))
  rw [hpartK1, hpartK, measure_iUnion hdisj1 hmeas1,
    measure_iUnion hdisj0 (fun w ↦ measurableSet_cylIrr w.val), ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun w ↦ volume_cylIrr_lt_le w.val (hM (m₀ + K + 1))

private lemma volume_boundedTailSet_le_exp {M : ℕ → ℕ} (hM : ∀ n, 1 ≤ M n) (m₀ K : ℕ) :
    volume (boundedTailSet M m₀ K) ≤
      ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.range K, 1 / (M (k + (m₀ + 1)) : ℝ))) := by
  have hprod : volume (boundedTailSet M m₀ K) ≤
      ∏ k ∈ Finset.range K, ENNReal.ofReal (1 - 1 / (M (k + (m₀ + 1)) : ℝ)) := by
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have hsub : boundedTailSet M m₀ 0 ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1
      refine (measure_mono hsub).trans ?_; rw [Real.volume_Ico]; norm_num
    | succ K ih =>
      rw [Finset.prod_range_succ, mul_comm]
      have hcomm : K + (m₀ + 1) = m₀ + K + 1 := by omega
      rw [hcomm]; exact (volume_boundedTailSet_succ_le hM m₀ K).trans (mul_le_mul_right ih _)
  refine hprod.trans ?_
  calc (∏ k ∈ Finset.range K, ENNReal.ofReal (1 - 1 / (M (k + (m₀ + 1)) : ℝ)))
      ≤ ∏ k ∈ Finset.range K, ENNReal.ofReal (Real.exp (- (1 / (M (k + (m₀ + 1)) : ℝ)))) :=
        Finset.prod_le_prod fun k _ ↦ ENNReal.ofReal_le_ofReal
          (by linarith [Real.add_one_le_exp (- (1 / (M (k + (m₀ + 1)) : ℝ)))])
    _ = ENNReal.ofReal (∏ k ∈ Finset.range K, Real.exp (- (1 / (M (k + (m₀ + 1)) : ℝ)))) :=
        (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
    _ = ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.range K, 1 / (M (k + (m₀ + 1)) : ℝ))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

private lemma not_summable_one_div_max_one_ceil {φ : ℕ → ℝ} (hφ : ∀ᶠ n in atTop, 0 < φ n)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) :
    ¬ Summable fun n : ℕ ↦ 1 / ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ) := by
  intro hsM; apply hns
  have ht0 : ∀ᶠ n in atTop, 1 / ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ) < 1 / 2 :=
    hsM.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ 2 * (1 / ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ)))
    (hsM.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]; refine (hφ.and ht0).mono fun n ⟨hpos, hlt⟩ ↦ ?_
  have hMpos : (0 : ℝ) < ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ) := by positivity
  have hgt2 : (2 : ℝ) < ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ) := by
    linarith [(div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)).mp hlt]
  have hM3 : 3 ≤ max 1 ⌈φ n⌉₊ := by
    have h2n : 2 < max 1 ⌈φ n⌉₊ := by exact_mod_cast hgt2
    omega
  have hceil_lt : ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ) < 2 * φ n := by
    have hceil_eq : max 1 ⌈φ n⌉₊ = ⌈φ n⌉₊ := max_eq_right (by omega)
    have hφgt2 : 2 < φ n := Nat.lt_ceil.mp (by omega : 2 < ⌈φ n⌉₊)
    rw [hceil_eq]; linarith [Nat.ceil_lt_add_one hpos.le]
  have hmul : 2 * (1 / ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ)) = 2 / ((max 1 ⌈φ n⌉₊ : ℕ) : ℝ) := by ring
  rw [Real.norm_of_nonneg (by positivity), hmul, div_le_div_iff₀ hpos hMpos]; linarith

/-- **Divergent half of the Borel–Bernstein theorem** (complement nullity, eventually-positive):
`∀ᶠ n in atTop, 0 < φ n` and `∑ 1 / φ n = ∞` imply
`volume ([0, 1) \ borelBernsteinSet φ) = 0`. -/
theorem volume_diff_borelBernsteinSet_eq_zero_of_eventually_pos {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in atTop, 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) :
    volume (Ico (0 : ℝ) 1 \ borelBernsteinSet φ) = 0 := by
  let M : ℕ → ℕ := fun n ↦ max 1 ⌈φ n⌉₊
  have hM1 : ∀ n, 1 ≤ M n := fun n ↦ le_max_left 1 _
  have hnsM : ¬ Summable fun n : ℕ ↦ 1 / (M n : ℝ) := not_summable_one_div_max_one_ceil hφ hns
  have hnull_m₀ : ∀ m₀ : ℕ,
      volume {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ ∀ n, m₀ + 1 ≤ n → (cfDigit x n : ℝ) < φ n} =
        0 := fun m₀ ↦ by
    have hns_shift : ¬ Summable fun k : ℕ ↦ 1 / (M (k + (m₀ + 1)) : ℝ) :=
      mt (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (M n : ℝ)) (m₀ + 1)).mp hnsM
    have htend_top : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, 1 / (M (k + (m₀ + 1)) : ℝ))
        atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ by positivity).mp hns_shift
    have hexp0 : Tendsto
        (fun K ↦ Real.exp (- ∑ k ∈ Finset.range K, 1 / (M (k + (m₀ + 1)) : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend_top)
    have htend_zero : Tendsto
        (fun K ↦ ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.range K, 1 / (M (k + (m₀ + 1)) : ℝ))))
        atTop (𝓝 0) := by
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hexp0; rwa [ENNReal.ofReal_zero] at h0
    refine bot_unique <| ge_of_tendsto' htend_zero fun K ↦ ?_
    have hsub : {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ ∀ n, m₀ + 1 ≤ n → (cfDigit x n : ℝ) < φ n} ⊆
        boundedTailSet M m₀ K := fun x ⟨hx, hirr, hall⟩ ↦
      ⟨hx, hirr, fun n hn1 _ ↦ lt_max_of_lt_right (Nat.lt_ceil.mpr (hall n hn1))⟩
    exact (measure_mono hsub).trans (volume_boundedTailSet_le_exp hM1 m₀ K)
  have hcov : Ico (0 : ℝ) 1 \ borelBernsteinSet φ ⊆ Set.range (Rat.cast : ℚ → ℝ) ∪
      ⋃ m₀ : ℕ,
        {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧ ∀ n, m₀ + 1 ≤ n → (cfDigit x n : ℝ) < φ n} := by
    intro x ⟨hx, hnot⟩
    by_cases hirr : Irrational x
    · right
      have hnf : ¬ ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ) := fun hf ↦ hnot ⟨hx, hirr, hf⟩
      rw [Filter.not_frequently, eventually_atTop] at hnf; obtain ⟨N, hN⟩ := hnf
      exact mem_iUnion.mpr ⟨N, hx, hirr, fun n hn ↦ lt_of_not_ge (hN n (by omega))⟩
    · left; obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr; exact ⟨q, hq.symm⟩
  exact measure_mono_null hcov
    (measure_union_null volume_ratCast_eq_zero (measure_iUnion_null hnull_m₀))

/-- **Divergent half of the Borel–Bernstein theorem** (eventually-positive form): `∀ᶠ n, 0 < φ n`
and `∑ 1 / φ n = ∞` imply `volume (borelBernsteinSet φ) = 1`. -/
theorem volume_borelBernsteinSet_eq_one_of_eventually_pos {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in atTop, 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) :
    volume (borelBernsteinSet φ) = 1 := by
  rw [measure_eq_of_subset_of_diff_null (borelBernsteinSet_subset_Ico φ)
    (volume_diff_borelBernsteinSet_eq_zero_of_eventually_pos hφ hns), Real.volume_Ico]
  norm_num

/-- **Divergent half of the Borel–Bernstein theorem** (complement nullity). -/
theorem volume_diff_borelBernsteinSet_eq_zero {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) :
    volume (Ico (0 : ℝ) 1 \ borelBernsteinSet φ) = 0 :=
  volume_diff_borelBernsteinSet_eq_zero_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩) hns

/-- **Divergent half of the Borel–Bernstein theorem**: `volume (borelBernsteinSet φ) = 1`. -/
theorem volume_borelBernsteinSet_eq_one {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) : volume (borelBernsteinSet φ) = 1 :=
  volume_borelBernsteinSet_eq_one_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩) hns

/-- Divergent half for `{x ∈ [0, 1) | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)}`. -/
theorem volume_setOf_frequently_cfDigit_ge_eq_one {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) :
    volume {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ)} = 1 :=
  volume_borelBernsteinSet_eq_setOf_frequently φ ▸ volume_borelBernsteinSet_eq_one hφ hns

/-- **Borel–Bernstein nullity criterion** (eventually-positive form). -/
theorem volume_borelBernsteinSet_eq_zero_iff_of_eventually_pos {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in atTop, 0 < φ n) :
    volume (borelBernsteinSet φ) = 0 ↔ Summable fun n : ℕ ↦ 1 / φ n := by
  refine ⟨fun h0 ↦ ?_, volume_borelBernsteinSet_eq_zero_of_eventually_pos hφ⟩
  by_contra hns; exact zero_ne_one (h0 ▸ volume_borelBernsteinSet_eq_one_of_eventually_pos hφ hns)

/-- **Borel–Bernstein full-measure criterion** (eventually-positive form). -/
theorem volume_borelBernsteinSet_eq_one_iff_of_eventually_pos {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in atTop, 0 < φ n) :
    volume (borelBernsteinSet φ) = 1 ↔ ¬ Summable fun n : ℕ ↦ 1 / φ n :=
  ⟨fun h1 hs ↦ zero_ne_one (volume_borelBernsteinSet_eq_zero_of_eventually_pos hφ hs ▸ h1),
    volume_borelBernsteinSet_eq_one_of_eventually_pos hφ⟩

/-- **Borel–Bernstein zero–one dichotomy** (eventually-positive form). -/
theorem volume_borelBernsteinSet_dichotomy_of_eventually_pos {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in atTop, 0 < φ n) :
    volume (borelBernsteinSet φ) = 0 ∨ volume (borelBernsteinSet φ) = 1 := by
  by_cases hs : Summable fun n : ℕ ↦ 1 / φ n
  · exact Or.inl (volume_borelBernsteinSet_eq_zero_of_eventually_pos hφ hs)
  · exact Or.inr (volume_borelBernsteinSet_eq_one_of_eventually_pos hφ hs)

/-- **Borel–Bernstein nullity criterion** for `φ : ℕ → ℝ` with `0 < φ n` (`1 ≤ n`). -/
theorem volume_borelBernsteinSet_eq_zero_iff {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    volume (borelBernsteinSet φ) = 0 ↔ Summable fun n : ℕ ↦ 1 / φ n :=
  volume_borelBernsteinSet_eq_zero_iff_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩)

/-- `1`-indexed summability variant of `volume_borelBernsteinSet_eq_zero_iff` (`1 / φ (n + 1)`). -/
theorem volume_borelBernsteinSet_eq_zero_iff_succ {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    volume (borelBernsteinSet φ) = 0 ↔ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  rw [volume_borelBernsteinSet_eq_zero_iff hφ, ← _root_.summable_nat_add_iff 1]

/-- **Borel–Bernstein full-measure criterion** for `φ : ℕ → ℝ` with `0 < φ n` (`1 ≤ n`). -/
theorem volume_borelBernsteinSet_eq_one_iff {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    volume (borelBernsteinSet φ) = 1 ↔ ¬ Summable fun n : ℕ ↦ 1 / φ n :=
  volume_borelBernsteinSet_eq_one_iff_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩)

/-- `1`-indexed summability variant of `volume_borelBernsteinSet_eq_one_iff` (`1 / φ (n + 1)`). -/
theorem volume_borelBernsteinSet_eq_one_iff_succ {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    volume (borelBernsteinSet φ) = 1 ↔ ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  rw [volume_borelBernsteinSet_eq_one_iff hφ, ← _root_.summable_nat_add_iff 1]

/-- **Borel–Bernstein zero–one dichotomy**: `volume (borelBernsteinSet φ)` is `0` or `1`. -/
theorem volume_borelBernsteinSet_dichotomy {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    volume (borelBernsteinSet φ) = 0 ∨ volume (borelBernsteinSet φ) = 1 :=
  volume_borelBernsteinSet_dichotomy_of_eventually_pos (Filter.eventually_atTop.mpr ⟨1, hφ⟩)

/-- Almost-everywhere eventual upper bound on `[0, 1)` when `∑ 1 / φ n < ∞`. -/
theorem ae_eventually_cfDigit_lt_of_summable {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hs : Summable fun n : ℕ ↦ 1 / φ n) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Irrational x ∧ ∀ᶠ n in atTop, (cfDigit x n : ℝ) < φ n := by
  rw [ae_restrict_iff' measurableSet_Ico, eventually_iff_exists_mem]
  refine ⟨(Set.range (Rat.cast : ℚ → ℝ) ∪ borelBernsteinSet φ)ᶜ, ?_, fun x hx hIco ↦ ?_⟩
  · rw [mem_ae_iff, compl_compl]
    exact measure_union_null volume_ratCast_eq_zero (volume_borelBernsteinSet_eq_zero hφ hs)
  · simp only [mem_compl_iff, mem_union] at hx; push Not at hx
    have hnf : ¬ ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ) := fun hf ↦ hx.2 ⟨hIco, hx.1, hf⟩
    rw [Filter.not_frequently] at hnf; exact ⟨hx.1, hnf.mono fun _ h ↦ lt_of_not_ge h⟩

/-- Almost-everywhere infinitely-often lower bound on `[0, 1)` when `∑ 1 / φ n = ∞`. -/
theorem ae_frequently_cfDigit_ge_of_not_summable {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ n) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Irrational x ∧ ∃ᶠ n in atTop, φ n ≤ (cfDigit x n : ℝ) := by
  rw [ae_restrict_iff' measurableSet_Ico, eventually_iff_exists_mem]
  refine ⟨(Ico (0 : ℝ) 1 \ borelBernsteinSet φ)ᶜ, ?_, fun x hx hIco ↦ ?_⟩
  · rw [mem_ae_iff, compl_compl]; exact volume_diff_borelBernsteinSet_eq_zero hφ hns
  · simp only [mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx; exact (hx hIco).2
end ZeroOneLaw

/-! ### Unbounded Partial Quotients, `p`-Series Growth, and Concrete Witnesses -/

section ApplicationsAndWitnesses
/-- For every `M : ℕ`, a.e. `x ∈ [0, 1)` satisfies `M ≤ cfDigit x n` infinitely often. -/
theorem ae_frequently_le_cfDigit (M : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∃ᶠ n in atTop, M ≤ cfDigit x n := by
  let c : ℝ := ((max 1 M : ℕ) : ℝ)
  have hc : 0 < c := by positivity
  have hns : ¬ Summable fun _ : ℕ ↦ 1 / c := fun hs ↦
    (one_div_pos.mpr hc).ne'
      (tendsto_nhds_unique hs.tendsto_atTop_zero (tendsto_const_nhds (x := 1 / c))).symm
  refine (ae_frequently_cfDigit_ge_of_not_summable (fun _ _ ↦ hc) hns).mono fun _ ⟨_, hfreq⟩ ↦ ?_
  exact hfreq.mono fun _ hn ↦ Nat.cast_le.mp ((Nat.cast_le.mpr (le_max_right 1 M)).trans hn)

/-- For Lebesgue-almost every `x ∈ [0, 1)`, the partial quotients `cfDigit x` are unbounded. -/
theorem ae_not_bddAbove_range_cfDigit :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ¬ BddAbove (Set.range (cfDigit x)) := by
  refine (eventually_countable_forall.mpr ae_frequently_le_cfDigit).mono fun x hx ⟨B, hB⟩ ↦ ?_
  obtain ⟨n, hn⟩ := (hx (B + 1)).exists; have hle : cfDigit x n ≤ B := hB ⟨n, rfl⟩; omega

/-- The set of numbers in `[0, 1)` with bounded partial quotients has Lebesgue measure `0`. -/
theorem volume_setOf_bddAbove_cfDigit_eq_zero :
    volume {x ∈ Ico (0 : ℝ) 1 | BddAbove (Set.range (cfDigit x))} = 0 := by
  have hae := ae_not_bddAbove_range_cfDigit
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff] at hae
  refine measure_mono_null (fun _ ⟨hx, hbdd⟩ ↦ ?_) hae
  simp only [mem_ofPred_eq, not_imp, not_not]; exact ⟨hx, hbdd⟩

/-- Real `p`-series Borel–Bernstein nullity criterion: `volume = 0 ↔ 1 < p`. -/
theorem volume_borelBernsteinSet_rpow_eq_zero_iff (p : ℝ) :
    volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ) ^ p) = 0 ↔ 1 < p := by
  rw [volume_borelBernsteinSet_eq_zero_iff
    (fun _ hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) p), Real.summable_one_div_nat_rpow]

/-- Real `p`-series Borel–Bernstein full-measure criterion: `volume = 1 ↔ p ≤ 1`. -/
theorem volume_borelBernsteinSet_rpow_eq_one_iff (p : ℝ) :
    volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ) ^ p) = 1 ↔ p ≤ 1 := by
  rw [volume_borelBernsteinSet_eq_one_iff
    (fun _ hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) p),
    Real.summable_one_div_nat_rpow, not_lt]

/-- Natural-exponent `p`-series Borel–Bernstein nullity criterion: `volume = 0 ↔ 1 < p`. -/
theorem volume_borelBernsteinSet_pow_eq_zero_iff (p : ℕ) :
    volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ) ^ p) = 0 ↔ 1 < p := by
  rw [volume_borelBernsteinSet_eq_zero_iff (fun _ hn ↦ pow_pos (Nat.cast_pos.mpr hn) p),
    Real.summable_one_div_nat_pow]

/-- Natural-exponent `p`-series Borel–Bernstein full-measure criterion: `volume = 1 ↔ p ≤ 1`. -/
theorem volume_borelBernsteinSet_pow_eq_one_iff (p : ℕ) :
    volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ) ^ p) = 1 ↔ p ≤ 1 := by
  rw [volume_borelBernsteinSet_eq_one_iff (fun _ hn ↦ pow_pos (Nat.cast_pos.mpr hn) p),
    Real.summable_one_div_nat_pow, not_lt]

/-- **Harmonic divergence witness** (`φ n = n`): full Lebesgue measure `1`. -/
theorem borelBernstein_harmonic_witness :
    volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ)) = 1 ∧
      volume {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n : ℕ in atTop, (n : ℝ) ≤ (cfDigit x n : ℝ)} = 1 ∧
      (∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∃ᶠ n in atTop, n ≤ cfDigit x n) := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) := fun _ hn ↦ Nat.cast_pos.mpr hn
  have hv1 : volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ)) = 1 :=
    volume_borelBernsteinSet_eq_one hpos Real.not_summable_one_div_natCast
  refine ⟨hv1, volume_borelBernsteinSet_eq_setOf_frequently _ ▸ hv1, ?_⟩
  exact (ae_frequently_cfDigit_ge_of_not_summable hpos Real.not_summable_one_div_natCast).mono
    fun _ ⟨_, hfreq⟩ ↦ hfreq.mono fun _ hn ↦ Nat.cast_le.mp hn

/-- **Quadratic convergence witness** (`φ n = n ^ 2`): Lebesgue measure `0`. -/
theorem borelBernstein_sq_witness :
    volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ) ^ 2) = 0 ∧
      volume {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ (cfDigit x n : ℝ)} = 0 ∧
      (∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ᶠ n in atTop, cfDigit x n < n ^ 2) := by
  have hv0 : volume (borelBernsteinSet fun n : ℕ ↦ (n : ℝ) ^ 2) = 0 :=
    (volume_borelBernsteinSet_pow_eq_zero_iff 2).mpr (by omega)
  have hs : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by omega)
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ 2 := fun _ hn ↦ pow_pos (Nat.cast_pos.mpr hn) 2
  refine ⟨hv0, volume_borelBernsteinSet_eq_setOf_frequently _ ▸ hv0, ?_⟩
  exact (ae_eventually_cfDigit_lt_of_summable hpos hs).mono fun _ ⟨_, hev⟩ ↦
    hev.mono fun _ hn ↦ by exact_mod_cast hn

/-- **Pointwise golden-ratio membership & non-membership witness**: `(√5 - 1) / 2` lies in
`borelBernsteinSet (fun _ ↦ 1)` but outside `borelBernsteinSet (fun n ↦ (n : ℝ))`. -/
theorem borelBernstein_golden_ratio_witness :
    (√5 - 1) / 2 ∈ borelBernsteinSet (fun _ ↦ 1) ∧
      (√5 - 1) / 2 ∉ borelBernsteinSet (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨heq, _, hlo, hhi, hirr0, hdig⟩ := golden_ratio_infEval_witness
  refine ⟨⟨⟨by linarith, by linarith⟩, heq ▸ hirr0, ?_⟩, fun ⟨_, _, hfreq⟩ ↦ ?_⟩
  · refine (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩).frequently
    rw [hdig n hn]; norm_num
  · have hev : ∀ᶠ n : ℕ in atTop, ¬ ((n : ℝ) ≤ (cfDigit ((√5 - 1) / 2) n : ℝ)) := by
      rw [eventually_atTop]; refine ⟨2, fun n hn ↦ ?_⟩
      rw [hdig n (by omega), Nat.cast_le]; omega
    obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists; exact h2 h1

/-- **Positivity-hypothesis sharpness witness against totalized division `1 / 0 = 0`**:
for `φ = 0`, `Summable (fun n ↦ 1 / φ n)` holds (`1 / 0 = 0`), yet `borelBernsteinSet φ` has
measure `1`. -/
theorem borelBernstein_zero_sharpness_witness :
    let φ : ℕ → ℝ := fun _ ↦ 0
    (Summable fun n : ℕ ↦ 1 / φ n) ∧ volume (borelBernsteinSet φ) = 1 := by
  dsimp only; refine ⟨by simp, ?_⟩
  have heq : borelBernsteinSet (fun _ : ℕ ↦ (0 : ℝ)) = unitIrr := by
    ext x
    simp only [mem_borelBernsteinSet_iff, unitIrr, mem_ofPred_eq, Nat.cast_nonneg,
      frequently_true_iff_neBot, atTop_neBot, and_true]
  rw [heq, volume_unitIrrationals]
end ApplicationsAndWitnesses

end GenContFract
