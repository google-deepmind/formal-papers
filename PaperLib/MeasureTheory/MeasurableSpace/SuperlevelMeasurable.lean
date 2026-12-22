module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.Data.NNRat.Encodable

/-!
# Rational Order Density, Superlevel Measurability, and Partial-Suprema Level Sets

This module develops three reusable components for measurable functions and running suprema over an
arbitrary measurable space $(\Omega, \bm{\Sigma})$:

1. **Rational cast compatibility and order density of $\mathbb{Q}_{\ge 0}$ in
   $\mathbb{R}_{\ge 0}^\infty$**: compatibility of the cast of `Real.toNNReal (q : ℚ)` with `↑q`
   (`ENNReal.coe_toNNReal_rat_eq_nnratCast`), strict order density of $\mathbb{Q}_{\ge 0}$ in
   $\mathbb{R}_{\ge 0}^\infty$ (`ENNReal.lt_iff_exists_nnrat_btwn`), approximation of every element
   of $\mathbb{R}_{\ge 0}^\infty$ as the supremum of strictly smaller non-negative rationals
   (`ENNReal.biSup_nnrat_lt_eq`), and countable rational union decomposition of strict superlevel
   sets (`ENNReal.setOf_gt_eq_biUnion_nnrat`).
2. **Superlevel and sublevel measurability characterizations for `EReal` and `ℝ≥0∞`**: equivalence
   of measurability of $f : \Omega \to [-\infty, +\infty]$ with measurability of strict and weak
   superlevel and sublevel sets at real and rational thresholds
   (`EReal.measurable_iff_measurableSet_gt`, `EReal.measurable_iff_measurableSet_rat_gt`,
   `EReal.measurable_iff_measurableSet_ge`, `EReal.measurable_iff_measurableSet_lt`,
   `EReal.measurable_iff_measurableSet_le`, `EReal.measurable_superlevel_tfae`), and equivalence of
   measurability of $f : \Omega \to [0, +\infty]$ with measurability of strict superlevel sets over
   $\mathbb{R}_{\ge 0}^\infty$, $\mathbb{R}_{\ge 0}$, $\mathbb{Q}_{\ge 0}$, $\mathbb{R}$ via
   `ENNReal.ofReal`, and $\mathbb{R}$ via coercion to `EReal`
   (`ENNReal.measurable_iff_measurableSet_gt`, `ENNReal.measurable_iff_measurableSet_nnreal_gt`,
   `ENNReal.measurable_iff_measurableSet_nnrat_gt`,
   `ENNReal.measurable_iff_measurableSet_ofReal_gt`,
   `ENNReal.measurable_iff_measurableSet_ereal_gt`, `ENNReal.measurable_superlevel_tfae`).
3. **Measurability, almost everywhere measurability, and level sets of `partialSups`**:
   measurability (`Measurable.partialSups`) and $\mu$-almost everywhere measurability
   (`MeasureTheory.AEMeasurable.partialSups`) of finite partial suprema over any locally finite
   preorder with bottom into a measurable join-semilattice with jointly measurable binary suprema,
   together with strict superlevel, weak sublevel, and strict positivity set decompositions
   (`setOf_lt_sup_eq_union`, `setOf_lt_partialSups_eq_biUnion`, `setOf_sup_le_eq_inter`,
   `setOf_partialSups_le_eq_biInter`, `ENNReal.setOf_pos_sup_eq_union`,
   `ENNReal.setOf_pos_partialSups_eq_biUnion`).

## Main declarations

- `ENNReal.coe_toNNReal_rat_eq_nnratCast`, `ENNReal.lt_iff_exists_nnrat_btwn`,
  `ENNReal.biSup_nnrat_lt_eq`, `ENNReal.setOf_gt_eq_biUnion_nnrat`: rational cast compatibility,
  order density of $\mathbb{Q}_{\ge 0}$ in $\mathbb{R}_{\ge 0}^\infty$, rational supremum
  representation, and rational union decomposition of strict superlevel sets.
- `EReal.measurable_iff_measurableSet_gt`, `EReal.measurable_iff_measurableSet_rat_gt`,
  `EReal.measurable_iff_measurableSet_ge`, `EReal.measurable_iff_measurableSet_lt`,
  `EReal.measurable_iff_measurableSet_le`, `EReal.measurable_superlevel_tfae`: superlevel and
  sublevel measurability characterizations for $f : \Omega \to [-\infty, +\infty]$.
- `ENNReal.measurable_iff_measurableSet_gt`, `ENNReal.measurable_iff_measurableSet_nnreal_gt`,
  `ENNReal.measurable_iff_measurableSet_nnrat_gt`,
  `ENNReal.measurable_iff_measurableSet_ofReal_gt`,
  `ENNReal.measurable_iff_measurableSet_ereal_gt`, `ENNReal.measurable_superlevel_tfae`: superlevel
  measurability characterizations for $f : \Omega \to [0, +\infty]$.
- `Measurable.partialSups`, `MeasureTheory.AEMeasurable.partialSups`, `setOf_lt_sup_eq_union`,
  `setOf_lt_partialSups_eq_biUnion`, `setOf_sup_le_eq_inter`,
  `setOf_partialSups_le_eq_biInter`, `ENNReal.setOf_pos_sup_eq_union`,
  `ENNReal.setOf_pos_partialSups_eq_biUnion`: measurability, almost everywhere measurability, and
  level set decompositions of binary and finite partial suprema.

## References

* Jesse Hemerik, *Resampling-based multi-resolution false discovery exceedance control*,
  arXiv:2509.02376 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section NNRatOrderDensity

open Set
open scoped ENNReal NNReal

/-- For every non-negative rational $q \in \mathbb{Q}_{\ge 0}$, casting `Real.toNNReal (q : ℚ)` to
$\mathbb{R}_{\ge 0}^\infty$ coincides with the direct canonical cast `↑q`. -/
theorem ENNReal.coe_toNNReal_rat_eq_nnratCast (q : ℚ≥0) :
    (Real.toNNReal (q : ℚ) : ℝ≥0∞) = ↑q := by
  rw [← ENNReal.coe_nnratCast, ENNReal.coe_inj]
  ext
  exact Real.coe_toNNReal (q : ℝ) (Rat.cast_nonneg.mpr q.val_nonneg)

/-- Strict order density of $\mathbb{Q}_{\ge 0}$ in $\mathbb{R}_{\ge 0}^\infty$: for any
$a, b \in \mathbb{R}_{\ge 0}^\infty$, $a < b$ if and only if there exists $q \in \mathbb{Q}_{\ge 0}$
such that $a < q < b$. -/
theorem ENNReal.lt_iff_exists_nnrat_btwn {a b : ℝ≥0∞} :
    a < b ↔ ∃ q : ℚ≥0, a < ↑q ∧ ↑q < b := by
  rw [ENNReal.lt_iff_exists_rat_btwn]
  refine ⟨fun ⟨q, hq0, haq, hqb⟩ ↦ ?_, fun ⟨q, haq, hqb⟩ ↦ ⟨q, q.val_nonneg, ?_, ?_⟩⟩
  · let q' : ℚ≥0 := ⟨q, hq0⟩
    have h_eq : (Real.toNNReal q : ℝ≥0∞) = (q' : ℝ≥0∞) :=
      ENNReal.coe_toNNReal_rat_eq_nnratCast q'
    exact ⟨q', h_eq ▸ haq, h_eq ▸ hqb⟩
  · rwa [ENNReal.coe_toNNReal_rat_eq_nnratCast]
  · rwa [ENNReal.coe_toNNReal_rat_eq_nnratCast]

/-- Every $a \in \mathbb{R}_{\ge 0}^\infty$ equals the supremum of all non-negative rationals
$q \in \mathbb{Q}_{\ge 0}$ strictly less than $a$. -/
theorem ENNReal.biSup_nnrat_lt_eq (a : ℝ≥0∞) :
    (⨆ (q : ℚ≥0) (_ : (q : ℝ≥0∞) < a), (q : ℝ≥0∞)) = a := by
  refine le_antisymm (iSup₂_le fun _ hq ↦ hq.le) ?_
  rw [← not_lt]
  intro hlt
  obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnrat_btwn.mp hlt
  exact hq1.not_ge (le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0∞) < a) ↦ (q : ℝ≥0∞)) q hq2)

/-- For any function $f : \Omega \to \mathbb{R}_{\ge 0}^\infty$ and threshold
$t \in \mathbb{R}_{\ge 0}^\infty$, the strict superlevel set $\{x \mid t < f(x)\}$ decomposes as
the union over all $q \in \mathbb{Q}_{\ge 0}$ with $t < q$ of $\{x \mid q < f(x)\}$. -/
theorem ENNReal.setOf_gt_eq_biUnion_nnrat {Ω : Type*} (f : Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < f x} = ⋃ (q : ℚ≥0) (_ : t < ↑q), {x | ↑q < f x} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  exact ENNReal.lt_iff_exists_nnrat_btwn

end NNRatOrderDensity

section MeasurableSuperlevel

open Set
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A function $f : \Omega \to [-\infty, +\infty]$ is measurable if and only if the strict
superlevel set $\{x \in \Omega \mid t < f(x)\}$ is measurable for every $t \in \mathbb{R}$. -/
theorem EReal.measurable_iff_measurableSet_gt {f : Ω → EReal} :
    Measurable f ↔ ∀ t : ℝ, MeasurableSet {x | (t : EReal) < f x} := by
  refine ⟨fun hf t ↦ hf measurableSet_Ioi, fun h ↦ measurable_of_Ioi fun a ↦ ?_⟩
  induction a with
  | bot =>
    have h_bot : (Ioi (⊥ : EReal) : Set EReal) = ⋃ n : ℕ, Ioi ((-n : ℝ) : EReal) := by
      ext y
      simp only [mem_Ioi, mem_iUnion]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ lt_trans (EReal.bot_lt_coe _) hn⟩
      rcases eq_or_ne y ⊤ with htop | hntop
      · exact ⟨0, by simp [htop]⟩
      · lift y to ℝ using ⟨hntop, hy.ne'⟩ with r
        rcases exists_nat_gt (-r) with ⟨n, hn⟩
        exact ⟨n, EReal.coe_lt_coe_iff.mpr (neg_lt.mp hn)⟩
    rw [h_bot, preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦ h (-n)
  | coe t => exact h t
  | top =>
    have h_top : (Ioi (⊤ : EReal) : Set EReal) = ∅ := by
      ext y
      simp
    rw [h_top, preimage_empty]
    exact MeasurableSet.empty

/-- A function $f : \Omega \to [-\infty, +\infty]$ is measurable if and only if the strict
superlevel set $\{x \in \Omega \mid q < f(x)\}$ is measurable for every $q \in \mathbb{Q}$. -/
theorem EReal.measurable_iff_measurableSet_rat_gt {f : Ω → EReal} :
    Measurable f ↔ ∀ q : ℚ, MeasurableSet {x | ((q : ℝ) : EReal) < f x} := by
  rw [EReal.measurable_iff_measurableSet_gt]
  refine ⟨fun h q ↦ h q, fun h t ↦ ?_⟩
  have h_eq : {x | (t : EReal) < f x} =
      ⋃ (q : ℚ) (_ : t < (q : ℝ)), {x | ((q : ℝ) : EReal) < f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [EReal.lt_iff_exists_rat_btwn]
    simp only [EReal.coe_lt_coe_iff]
  rw [h_eq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ h q

/-- A function $f : \Omega \to [-\infty, +\infty]$ is measurable if and only if the strict sublevel
set $\{x \in \Omega \mid f(x) < t\}$ is measurable for every $t \in \mathbb{R}$. -/
theorem EReal.measurable_iff_measurableSet_lt {f : Ω → EReal} :
    Measurable f ↔ ∀ t : ℝ, MeasurableSet {x | f x < (t : EReal)} := by
  refine ⟨fun hf t ↦ hf measurableSet_Iio, fun h ↦ measurable_of_Iio fun a ↦ ?_⟩
  induction a with
  | bot =>
    have h_bot : (Iio (⊥ : EReal) : Set EReal) = ∅ := by
      ext y
      simp
    rw [h_bot, preimage_empty]
    exact MeasurableSet.empty
  | coe t => exact h t
  | top =>
    have h_top : (Iio (⊤ : EReal) : Set EReal) = ⋃ n : ℕ, Iio ((n : ℝ) : EReal) := by
      ext y
      simp only [mem_Iio, mem_iUnion]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ lt_trans hn (EReal.coe_lt_top _)⟩
      rcases eq_or_ne y ⊥ with hbot | hnbot
      · exact ⟨0, by simp [hbot]⟩
      · lift y to ℝ using ⟨hy.ne, hnbot⟩ with r
        rcases exists_nat_gt r with ⟨n, hn⟩
        exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
    rw [h_top, preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦ h n

/-- A function $f : \Omega \to [-\infty, +\infty]$ is measurable if and only if the weak superlevel
set $\{x \in \Omega \mid t \le f(x)\}$ is measurable for every $t \in \mathbb{R}$. -/
theorem EReal.measurable_iff_measurableSet_ge {f : Ω → EReal} :
    Measurable f ↔ ∀ t : ℝ, MeasurableSet {x | (t : EReal) ≤ f x} := by
  rw [EReal.measurable_iff_measurableSet_lt]
  refine forall_congr' fun t ↦ ?_
  have h_compl : {x | f x < (t : EReal)}ᶜ = {x | (t : EReal) ≤ f x} := by
    ext x
    simp
  rw [← MeasurableSet.compl_iff, h_compl]

/-- A function $f : \Omega \to [-\infty, +\infty]$ is measurable if and only if the weak sublevel
set $\{x \in \Omega \mid f(x) \le t\}$ is measurable for every $t \in \mathbb{R}$. -/
theorem EReal.measurable_iff_measurableSet_le {f : Ω → EReal} :
    Measurable f ↔ ∀ t : ℝ, MeasurableSet {x | f x ≤ (t : EReal)} := by
  rw [EReal.measurable_iff_measurableSet_gt]
  refine forall_congr' fun t ↦ ?_
  have h_compl : {x | (t : EReal) < f x}ᶜ = {x | f x ≤ (t : EReal)} := by
    ext x
    simp
  rw [← MeasurableSet.compl_iff, h_compl]

/-- Equivalent superlevel and sublevel characterizations of measurability for an extended real
function $f : \Omega \to [-\infty, +\infty]$. -/
theorem EReal.measurable_superlevel_tfae (f : Ω → EReal) :
    List.TFAE [
      Measurable f,
      ∀ t : ℝ, MeasurableSet {x | (t : EReal) < f x},
      ∀ q : ℚ, MeasurableSet {x | ((q : ℝ) : EReal) < f x},
      ∀ t : ℝ, MeasurableSet {x | (t : EReal) ≤ f x},
      ∀ t : ℝ, MeasurableSet {x | f x < (t : EReal)},
      ∀ t : ℝ, MeasurableSet {x | f x ≤ (t : EReal)} ] := by
  tfae_have 1 ↔ 2 := EReal.measurable_iff_measurableSet_gt
  tfae_have 1 ↔ 3 := EReal.measurable_iff_measurableSet_rat_gt
  tfae_have 1 ↔ 4 := EReal.measurable_iff_measurableSet_ge
  tfae_have 1 ↔ 5 := EReal.measurable_iff_measurableSet_lt
  tfae_have 1 ↔ 6 := EReal.measurable_iff_measurableSet_le
  tfae_finish

/-- A function $f : \Omega \to [0, +\infty]$ is measurable if and only if the strict superlevel set
$\{x \in \Omega \mid t < f(x)\}$ is measurable for every $t \in [0, +\infty]$. -/
theorem ENNReal.measurable_iff_measurableSet_gt {f : Ω → ℝ≥0∞} :
    Measurable f ↔ ∀ t : ℝ≥0∞, MeasurableSet {x | t < f x} :=
  ⟨fun hf _ ↦ hf measurableSet_Ioi, measurable_of_Ioi⟩

/-- A function $f : \Omega \to [0, +\infty]$ is measurable if and only if the strict superlevel set
$\{x \in \Omega \mid q < f(x)\}$ is measurable for every $q \in \mathbb{Q}_{\ge 0}$. -/
theorem ENNReal.measurable_iff_measurableSet_nnrat_gt {f : Ω → ℝ≥0∞} :
    Measurable f ↔ ∀ q : ℚ≥0, MeasurableSet {x | (q : ℝ≥0∞) < f x} := by
  rw [ENNReal.measurable_iff_measurableSet_gt]
  refine ⟨fun h q ↦ h q, fun h t ↦ ?_⟩
  rw [ENNReal.setOf_gt_eq_biUnion_nnrat]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ h q

/-- A function $f : \Omega \to [0, +\infty]$ is measurable if and only if the strict superlevel set
$\{x \in \Omega \mid r < f(x)\}$ is measurable for every $r \in \mathbb{R}_{\ge 0}$. -/
theorem ENNReal.measurable_iff_measurableSet_nnreal_gt {f : Ω → ℝ≥0∞} :
    Measurable f ↔ ∀ r : ℝ≥0, MeasurableSet {x | (r : ℝ≥0∞) < f x} := by
  refine ⟨fun hf r ↦ hf measurableSet_Ioi, fun h ↦ ?_⟩
  rw [ENNReal.measurable_iff_measurableSet_nnrat_gt]
  intro q
  rw [← ENNReal.coe_nnratCast]
  exact h q

/-- A function $f : \Omega \to [0, +\infty]$ is measurable if and only if the strict superlevel set
`{x | ENNReal.ofReal t < f x}` is measurable for every $t \in \mathbb{R}$. -/
theorem ENNReal.measurable_iff_measurableSet_ofReal_gt {f : Ω → ℝ≥0∞} :
    Measurable f ↔ ∀ t : ℝ, MeasurableSet {x | ENNReal.ofReal t < f x} := by
  refine ⟨fun hf t ↦ hf measurableSet_Ioi, fun h ↦ ?_⟩
  rw [ENNReal.measurable_iff_measurableSet_nnreal_gt]
  intro r
  rw [ENNReal.coe_nnreal_eq]
  exact h r

/-- A function $f : \Omega \to [0, +\infty]$ is measurable if and only if the strict superlevel set
`{x | (t : EReal) < (f x : EReal)}` is measurable for every $t \in \mathbb{R}$. -/
theorem ENNReal.measurable_iff_measurableSet_ereal_gt {f : Ω → ℝ≥0∞} :
    Measurable f ↔ ∀ t : ℝ, MeasurableSet {x | (t : EReal) < (f x : EReal)} := by
  rw [ENNReal.measurable_iff_measurableSet_ofReal_gt]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · rcases lt_or_ge t 0 with ht | ht
    · have h_univ : {x | (t : EReal) < (f x : EReal)} = univ := by
        ext x
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact lt_of_lt_of_le (EReal.coe_neg'.mpr ht) (EReal.coe_ennreal_nonneg (f x))
      rw [h_univ]
      exact MeasurableSet.univ
    · have h_eq : {x | (t : EReal) < (f x : EReal)} = {x | ENNReal.ofReal t < f x} := by
        ext x
        have h_coe : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = ↑t := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left ht]
        simp only [mem_ofPred_eq, ← h_coe, EReal.coe_ennreal_lt_coe_ennreal_iff]
      rw [h_eq]
      exact h t
  · rcases lt_or_ge t 0 with ht | ht
    · simpa [ENNReal.ofReal_of_nonpos ht.le, ← EReal.coe_ennreal_pos] using h 0
    · have h_eq : {x | ENNReal.ofReal t < f x} = {x | (t : EReal) < (f x : EReal)} := by
        ext x
        have h_coe : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = ↑t := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left ht]
        simp only [mem_ofPred_eq, ← h_coe, EReal.coe_ennreal_lt_coe_ennreal_iff]
      rw [h_eq]
      exact h t

/-- Equivalent superlevel set characterizations of measurability for a function
$f : \Omega \to [0, +\infty]$. -/
theorem ENNReal.measurable_superlevel_tfae (f : Ω → ℝ≥0∞) :
    List.TFAE [
      Measurable f,
      ∀ t : ℝ≥0∞, MeasurableSet {x | t < f x},
      ∀ r : ℝ≥0, MeasurableSet {x | (r : ℝ≥0∞) < f x},
      ∀ q : ℚ≥0, MeasurableSet {x | (q : ℝ≥0∞) < f x},
      ∀ t : ℝ, MeasurableSet {x | ENNReal.ofReal t < f x},
      ∀ t : ℝ, MeasurableSet {x | (t : EReal) < (f x : EReal)} ] := by
  tfae_have 1 ↔ 2 := ENNReal.measurable_iff_measurableSet_gt
  tfae_have 1 ↔ 3 := ENNReal.measurable_iff_measurableSet_nnreal_gt
  tfae_have 1 ↔ 4 := ENNReal.measurable_iff_measurableSet_nnrat_gt
  tfae_have 1 ↔ 5 := ENNReal.measurable_iff_measurableSet_ofReal_gt
  tfae_have 1 ↔ 6 := ENNReal.measurable_iff_measurableSet_ereal_gt
  tfae_finish

/-- Over any locally finite preorder $\iota$ with bottom, if each $h_i : \Omega \to \alpha$ is
measurable into a measurable join-semilattice $\alpha$ with jointly measurable binary suprema, then
the partial supremum `partialSups h n` is measurable for every $n \in \iota$. -/
theorem Measurable.partialSups {ι α : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [MeasurableSpace α] [SemilatticeSup α] [MeasurableSup₂ α]
    {h : ι → Ω → α} (hh : ∀ i, Measurable (h i)) (n : ι) :
    Measurable (partialSups h n) := by
  rw [partialSups_apply]
  exact Finset.measurable_sup' _ fun i _ ↦ hh i

/-- Over any locally finite preorder $\iota$ with bottom, if each $h_i : \Omega \to \alpha$ is
$\mu$-almost everywhere measurable into a measurable join-semilattice $\alpha$ with jointly
measurable binary suprema, then `partialSups h n` is $\mu$-almost everywhere measurable for every
$n \in \iota$. -/
theorem MeasureTheory.AEMeasurable.partialSups {ι α : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [MeasurableSpace α] [SemilatticeSup α] [MeasurableSup₂ α]
    {μ : MeasureTheory.Measure Ω} {h : ι → Ω → α} (hh : ∀ i, AEMeasurable (h i) μ) (n : ι) :
    AEMeasurable (partialSups h n) μ := by
  rw [partialSups_apply]
  exact Finset.sup'_induction (p := fun g ↦ AEMeasurable g μ) _ _
    (fun _ hf _ hg ↦ hf.sup hg) fun i _ ↦ hh i

end MeasurableSuperlevel

section LevelSetsOfSuprema

open scoped ENNReal

variable {Ω : Type*}

/-- For any threshold $a$ in a linear order $\alpha$ and functions $h, k : \Omega \to \alpha$, the
strict superlevel set of $h \sqcup k$ above $a$ is the union of the strict superlevel sets of $h$
and $k$. -/
theorem setOf_lt_sup_eq_union {α : Type*} [LinearOrder α] (a : α) (h k : Ω → α) :
    {x | a < (h ⊔ k) x} = {x | a < h x} ∪ {x | a < k x} := by
  ext x
  simp

/-- Over any locally finite preorder $\iota$ with bottom and linear order $\alpha$, the strict
superlevel set of `partialSups h n` above $a$ is $\bigcup_{i \le n} \{x \mid a < h_i(x)\}$. -/
theorem setOf_lt_partialSups_eq_biUnion {ι α : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [LinearOrder α] (a : α) (h : ι → Ω → α) (n : ι) :
    {x | a < partialSups h n x} = ⋃ i ≤ n, {x | a < h i x} := by
  ext x
  simp [partialSups_apply]

/-- For any threshold $a$ in a linear order $\alpha$ and functions $h, k : \Omega \to \alpha$, the
weak sublevel set of $h \sqcup k$ below $a$ is the intersection of the weak sublevel sets of $h$
and $k$. -/
theorem setOf_sup_le_eq_inter {α : Type*} [LinearOrder α] (a : α) (h k : Ω → α) :
    {x | (h ⊔ k) x ≤ a} = {x | h x ≤ a} ∩ {x | k x ≤ a} := by
  ext x
  simp

/-- Over any locally finite preorder $\iota$ with bottom and linear order $\alpha$, the weak
sublevel set of `partialSups h n` below $a$ is $\bigcap_{i \le n} \{x \mid h_i(x) \le a\}$. -/
theorem setOf_partialSups_le_eq_biInter {ι α : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [LinearOrder α] (a : α) (h : ι → Ω → α) (n : ι) :
    {x | partialSups h n x ≤ a} = ⋂ i ≤ n, {x | h i x ≤ a} := by
  ext x
  simp [partialSups_apply]

/-- For any two functions $h, k : \Omega \to [0, +\infty]$, the strict positivity set of
$h \sqcup k$ is the union of the strict positivity sets of $h$ and $k$. -/
theorem ENNReal.setOf_pos_sup_eq_union (h k : Ω → ℝ≥0∞) :
    {x | 0 < (h ⊔ k) x} = {x | 0 < h x} ∪ {x | 0 < k x} :=
  setOf_lt_sup_eq_union 0 h k

/-- Over any locally finite preorder $\iota$ with bottom, the strict positivity set of
`partialSups h n` for $h : \iota \to \Omega \to [0, +\infty]$ is
$\bigcup_{i \le n} \{x \mid 0 < h_i(x)\}$. -/
theorem ENNReal.setOf_pos_partialSups_eq_biUnion {ι : Type*} [Preorder ι]
    [LocallyFiniteOrderBot ι] (h : ι → Ω → ℝ≥0∞) (n : ι) :
    {x | 0 < partialSups h n x} = ⋃ i ≤ n, {x | 0 < h i x} :=
  setOf_lt_partialSups_eq_biUnion 0 h n

end LevelSetsOfSuprema
