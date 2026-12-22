module

public import PaperLib.Topology.MetricSpace.OpenCovering
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Open Spanning Sets and Open Spanning Numbers

This module develops open spanning sets (`PaperLib.Metric.IsOpenSpanning`) and the open
spanning number adapter (`PaperLib.Metric.openSpanNumber`, factored onto
`Metric.internalOpenCoveringNumber`) in arbitrary pseudometric spaces, together with their basic
API, radius and subset monotonicity, comparison under pointwise distance domination between two
pseudometrics, bridges with Mathlib's closed-ball covering numbers (`Metric.coveringNumber`),
finiteness and `Finset` attainment on totally bounded sets, and concrete witnesses on `ℝ`.

## Main definitions

* `PaperLib.Metric.IsOpenSpanning`: open $\varepsilon$-spanning predicate for subsets of a
  pseudometric space.
* `PaperLib.Metric.openSpanNumber`: internal open $\varepsilon$-spanning number in `ℕ∞`, factored
  onto `Metric.internalOpenCoveringNumber`.

## Main results

* `PaperLib.Metric.isOpenSpanning_def`, `PaperLib.Metric.isOpenSpanning_iff`,
  `PaperLib.Metric.isOpenSpanning_iff_subset_iUnion_ball`,
  `PaperLib.Metric.IsOpenSpanning.empty`, `PaperLib.Metric.isOpenSpanning_empty_right`,
  `PaperLib.Metric.IsOpenSpanning.refl`, `PaperLib.Metric.IsOpenSpanning.mono`,
  `PaperLib.Metric.IsOpenSpanning.anti`, `PaperLib.Metric.IsOpenSpanning.mono_radius`: basic API
  for open $\varepsilon$-spanning sets.
* `PaperLib.Metric.openSpanNumber_eq_internalOpenCoveringNumber`,
  `PaperLib.Metric.openSpanNumber_def`, `PaperLib.Metric.openSpanNumber_empty`,
  `PaperLib.Metric.openSpanNumber_eq_zero_iff`, `PaperLib.Metric.one_le_openSpanNumber`,
  `PaperLib.Metric.IsOpenSpanning.openSpanNumber_le_encard`,
  `PaperLib.Metric.openSpanNumber_le_encard_self`, `PaperLib.Metric.openSpanNumber_anti_radius`,
  `PaperLib.Metric.openSpanNumber_singleton`, `PaperLib.Metric.openSpanNumber_eq_one_of_diam_lt`,
  `PaperLib.Metric.openSpanNumber_subset_two_mul_le`: basic properties and subset monotonicity of
  internal open $\varepsilon$-spanning numbers.
* `PaperLib.Metric.openSpanNumber_le_of_dist_le`,
  `PaperLib.Metric.openSpanNumber_two_mul_le_of_subset_of_dist_le`: monotonicity under pointwise
  pseudometric domination and subset inclusion.
* `PaperLib.Metric.coveringNumber_le_openSpanNumber`,
  `PaperLib.Metric.openSpanNumber_le_coveringNumber_half`: two-sided comparison bridges with
  `Metric.coveringNumber`.
* `PaperLib.Metric.openSpanNumber_ne_top_of_totallyBounded`,
  `PaperLib.Metric.exists_finset_encard_eq_openSpanNumber`,
  `PaperLib.Metric.exists_finset_card_eq_toNat_openSpanNumber_of_totallyBounded`: finiteness on
  totally bounded subsets and finite attainment by `Finset X`.
* `PaperLib.Metric.openSpanNumber_Icc_zero_one_half_le`,
  `PaperLib.Metric.openSpanNumber_univ_real_eq_top`: positive and negative benchmark evaluations on
  `ℝ`.

## References

* A. N. Kolmogorov and V. M. Tikhomirov, *$\varepsilon$-entropy and $\varepsilon$-capacity of sets
  in functional spaces*, American Mathematical Society Translations, 1961,
  `doi:10.1090/trans2/017/10`.
* Rufus Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Transactions of the
  American Mathematical Society, 1971, `doi:10.1090/s0002-9947-1971-0274707-x`.
* Gerald Beer and Sandro Levi, *Total boundedness and bornologies*, Topology and its Applications,
  2009, `doi:10.1016/j.topol.2008.12.030`.
* Michel Coornaert, *Topological Dimension and Dynamical Systems*, Springer, 2015,
  `doi:10.1007/978-3-319-19794-4`.
* Ryszard Engelking, *General Topology*, Heldermann Verlag, 1989, `ISBN:3-88538-006-4`.
* Nicolas Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Addison-Wesley, 1966.
* Xianqiang Li, Zhuowei Liu, *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric
  Variational Formula*, arXiv:2607.21376 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Set _root_.Metric
open scoped NNReal

namespace PaperLib.Metric

/-! ### Open Spanning Sets -/

section OpenSpanning

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `E` of a pseudometric space is an *open `ε`-spanning set* for `s` if every point
`y ∈ s` lies at distance strictly less than `ε` from some point `x ∈ E`. -/
@[expose]
def IsOpenSpanning (ε : ℝ) (s E : Set X) : Prop :=
  ∀ y ∈ s, ∃ x ∈ E, dist y x < ε

/-- Definitional unfolding of `PaperLib.Metric.IsOpenSpanning`. -/
theorem isOpenSpanning_def (ε : ℝ) (s E : Set X) :
    IsOpenSpanning ε s E = ∀ y ∈ s, ∃ x ∈ E, dist y x < ε :=
  rfl

/-- Logical characterization of `PaperLib.Metric.IsOpenSpanning`. -/
@[grind =]
theorem isOpenSpanning_iff {ε : ℝ} {s E : Set X} :
    IsOpenSpanning ε s E ↔ ∀ y ∈ s, ∃ x ∈ E, dist y x < ε :=
  Iff.rfl

/-- `IsOpenSpanning ε s E` holds if and only if `s` is covered by the open `ε`-balls centered in
`E`. -/
theorem isOpenSpanning_iff_subset_iUnion_ball {ε : ℝ} {s E : Set X} :
    IsOpenSpanning ε s E ↔ s ⊆ ⋃ x ∈ E, ball x ε := by
  simp [isOpenSpanning_def, subset_def, mem_ball]

/-- Every set is an open `ε`-spanning set for the empty set. -/
@[grind .]
protected theorem IsOpenSpanning.empty {ε : ℝ} {E : Set X} : IsOpenSpanning ε ∅ E :=
  fun _ hy ↦ False.elim (notMem_empty _ hy)

/-- The empty set is an open `ε`-spanning set for `s` if and only if `s = ∅`. -/
theorem isOpenSpanning_empty_right {ε : ℝ} {s : Set X} : IsOpenSpanning ε s ∅ ↔ s = ∅ :=
  ⟨fun h ↦ eq_empty_of_forall_notMem fun y hy ↦ by
    obtain ⟨_, hx, _⟩ := h y hy
    exact hx, fun h ↦ by rw [h]; exact .empty⟩

/-- When `0 < ε`, every set `s` openly `ε`-spans itself. -/
theorem IsOpenSpanning.refl {ε : ℝ} (hε : 0 < ε) (s : Set X) : IsOpenSpanning ε s s :=
  fun y hy ↦ ⟨y, hy, by simpa only [dist_self] using hε⟩

/-- Enlarging the spanning set `E₁ ⊆ E₂` preserves `PaperLib.Metric.IsOpenSpanning`. -/
theorem IsOpenSpanning.mono {ε : ℝ} {s E₁ E₂ : Set X} (h : IsOpenSpanning ε s E₁)
    (hE : E₁ ⊆ E₂) : IsOpenSpanning ε s E₂ :=
  fun y hy ↦ let ⟨x, hx, hlt⟩ := h y hy; ⟨x, hE hx, hlt⟩

/-- Shrinking the target set `s ⊆ t` preserves `PaperLib.Metric.IsOpenSpanning`. -/
theorem IsOpenSpanning.anti {ε : ℝ} {s t E : Set X} (h : IsOpenSpanning ε t E) (hst : s ⊆ t) :
    IsOpenSpanning ε s E :=
  fun y hy ↦ h y (hst hy)

/-- Increasing the radius `ε₁ ≤ ε₂` preserves `PaperLib.Metric.IsOpenSpanning`. -/
theorem IsOpenSpanning.mono_radius {ε₁ ε₂ : ℝ} {s E : Set X} (h : IsOpenSpanning ε₁ s E)
    (hε : ε₁ ≤ ε₂) : IsOpenSpanning ε₂ s E :=
  fun y hy ↦ let ⟨x, hx, hlt⟩ := h y hy; ⟨x, hx, hlt.trans_le hε⟩

end OpenSpanning

/-! ### Open Spanning Numbers -/

section OpenSpanNumber

variable {X : Type*} [PseudoMetricSpace X]

/-- The internal open `ε`-spanning number of a subset `s` in a pseudometric space `X`, factored
onto `Metric.internalOpenCoveringNumber`. -/
@[expose]
noncomputable def openSpanNumber (ε : ℝ) (s : Set X) : ℕ∞ :=
  internalOpenCoveringNumber s ε

/-- Bridge relating `PaperLib.Metric.openSpanNumber` to `Metric.internalOpenCoveringNumber`. -/
theorem openSpanNumber_eq_internalOpenCoveringNumber (ε : ℝ) (s : Set X) :
    openSpanNumber ε s = internalOpenCoveringNumber s ε :=
  rfl

/-- Definitional unfolding of `PaperLib.Metric.openSpanNumber`. -/
theorem openSpanNumber_def (ε : ℝ) (s : Set X) :
    openSpanNumber ε s = ⨅ (E : Set X) (_ : E ⊆ s) (_ : IsOpenSpanning ε s E), E.encard := by
  rw [openSpanNumber_eq_internalOpenCoveringNumber, internalOpenCoveringNumber_eq_iInf_encard]
  simp_rw [isOpenSpanning_iff_subset_iUnion_ball]

/-- The open spanning number of the empty set is `0`. -/
@[simp, grind =]
theorem openSpanNumber_empty (ε : ℝ) : openSpanNumber ε (∅ : Set X) = 0 :=
  internalOpenCoveringNumber_empty ε

/-- Any internal open `ε`-spanning set `E ⊆ s` bounds `openSpanNumber ε s` from above by
`E.encard`. -/
theorem IsOpenSpanning.openSpanNumber_le_encard {ε : ℝ} {s E : Set X} (hE : E ⊆ s)
    (hspan : IsOpenSpanning ε s E) : openSpanNumber ε s ≤ E.encard :=
  internalOpenCoveringNumber_le_encard hE (isOpenSpanning_iff_subset_iUnion_ball.mp hspan)

/-- For `0 < ε`, the open `ε`-spanning number of `s` is at most `s.encard`. -/
theorem openSpanNumber_le_encard_self {ε : ℝ} (hε : 0 < ε) (s : Set X) :
    openSpanNumber ε s ≤ s.encard :=
  internalOpenCoveringNumber_le_encard_self hε s

/-- Increasing the radius does not increase the open spanning number. -/
theorem openSpanNumber_anti_radius {s : Set X} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    openSpanNumber ε₂ s ≤ openSpanNumber ε₁ s :=
  internalOpenCoveringNumber_anti_radius h

/-- Subset monotonicity with radius doubling: if `A ⊆ B`, then
`openSpanNumber (2 * ε) A ≤ openSpanNumber ε B`. -/
theorem openSpanNumber_subset_two_mul_le {A B : Set X} (hAB : A ⊆ B) (ε : ℝ) :
    openSpanNumber (2 * ε) A ≤ openSpanNumber ε B := by
  simpa [openSpanNumber_eq_internalOpenCoveringNumber, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    using internalOpenCoveringNumber_mono_set_half hAB (ρ := 2 * ε)

end OpenSpanNumber

/-! ### Explicit-Pseudometric Monotonicity -/

section PseudometricMonotonicity

/-- Pointwise domination of pseudometrics `d₀ ≤ d₁` implies `openSpanNumber` monotonicity
with respect to `d₀` and `d₁`. -/
theorem openSpanNumber_le_of_dist_le {X : Type*} (d₀ d₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X d₀.toDist x y ≤ @dist X d₁.toDist x y)
    {ε : ℝ} {A : Set X} :
    @openSpanNumber X d₀ ε A ≤ @openSpanNumber X d₁ ε A :=
  internalOpenCoveringNumber_le_of_dist_le d₀ d₁ hd

/-- Combining subset inclusion `A ⊆ B` and pointwise pseudometric domination `d₀ ≤ d₁`
yields `@openSpanNumber X d₀ (2 * ε) A ≤ @openSpanNumber X d₁ ε B`. -/
theorem openSpanNumber_two_mul_le_of_subset_of_dist_le {X : Type*}
    (d₀ d₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X d₀.toDist x y ≤ @dist X d₁.toDist x y)
    {A B : Set X} (hAB : A ⊆ B) (ε : ℝ) :
    @openSpanNumber X d₀ (2 * ε) A ≤ @openSpanNumber X d₁ ε B :=
  (@openSpanNumber_subset_two_mul_le X d₀ A B hAB ε).trans
    (openSpanNumber_le_of_dist_le d₀ d₁ hd)

end PseudometricMonotonicity

/-! ### Bridges with Covering Numbers, Nonemptiness, and Total Boundedness -/

section CoveringBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-ball covering numbers are bounded above by open spanning numbers at the same
nonnegative radius. -/
theorem coveringNumber_le_openSpanNumber {ε : ℝ≥0} {s : Set X} :
    coveringNumber ε s ≤ openSpanNumber (ε : ℝ) s := by
  rw [openSpanNumber_eq_internalOpenCoveringNumber]
  simpa only [Real.toNNReal_coe] using
    coveringNumber_le_internalOpenCoveringNumber (A := s) ε.coe_nonneg

/-- Every nonempty set has open `ε`-spanning number at least `1` when `0 < ε`. -/
theorem one_le_openSpanNumber {ε : ℝ} {s : Set X} (hs : s.Nonempty) (_hε : 0 < ε) :
    1 ≤ openSpanNumber ε s :=
  Order.one_le_iff_pos.mpr (internalOpenCoveringNumber_pos_iff.mpr hs)

/-- For `0 < ε`, the open `ε`-spanning number of `s` vanishes if and only if `s` is empty. -/
theorem openSpanNumber_eq_zero_iff {ε : ℝ} {s : Set X} (_hε : 0 < ε) :
    openSpanNumber ε s = 0 ↔ s = ∅ :=
  internalOpenCoveringNumber_eq_zero

/-- Every singleton has open `ε`-spanning number `1` when `0 < ε`. -/
theorem openSpanNumber_singleton {ε : ℝ} (hε : 0 < ε) (x : X) :
    openSpanNumber ε ({x} : Set X) = 1 :=
  internalOpenCoveringNumber_singleton x hε

/-- Any nonempty bounded set of diameter strictly less than `ε` has open `ε`-spanning number
`1`. -/
theorem openSpanNumber_eq_one_of_diam_lt {ε : ℝ} {s : Set X} (hε : 0 < ε) (hs : s.Nonempty)
    (hbdd : Bornology.IsBounded s) (hdiam : diam s < ε) : openSpanNumber ε s = 1 :=
  internalOpenCoveringNumber_eq_one_of_diam_lt hε hs hbdd hdiam

/-- For `0 < ε`, open `ε`-spanning numbers are bounded above by closed-ball covering numbers
at radius `ε / 2`. -/
theorem openSpanNumber_le_coveringNumber_half {ε : ℝ} {s : Set X} (hε : 0 < ε) :
    openSpanNumber ε s ≤ coveringNumber (Real.toNNReal (ε / 2)) s :=
  internalOpenCoveringNumber_le_coveringNumber_half hε

/-- Every totally bounded subset has finite open `ε`-spanning number for `0 < ε`. -/
theorem openSpanNumber_ne_top_of_totallyBounded {ε : ℝ} {s : Set X} (hε : 0 < ε)
    (hs : TotallyBounded s) : openSpanNumber ε s ≠ ⊤ :=
  (totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp hs ε hε).ne

/-- Whenever `openSpanNumber ε s ≠ ⊤`, there exists a finite subset `E : Finset X` inside `s`
that openly `ε`-spans `s` and attains `openSpanNumber ε s`. -/
theorem exists_finset_encard_eq_openSpanNumber {ε : ℝ} {s : Set X}
    (h : openSpanNumber ε s ≠ ⊤) :
    ∃ E : Finset X, (E : Set X) ⊆ s ∧ IsOpenSpanning ε s (E : Set X) ∧
      (E.card : ℕ∞) = openSpanNumber ε s := by
  obtain ⟨E, hEs, hcard, hcov⟩ :=
    exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top (lt_top_iff_ne_top.mpr h)
  exact ⟨E, hEs, isOpenSpanning_iff_subset_iUnion_ball.mpr hcov, hcard⟩

/-- Every totally bounded subset `s` admits a finite subset `E : Finset X` inside `s` that
openly `ε`-spans `s` with `E.card = (openSpanNumber ε s).toNat` for `0 < ε`. -/
theorem exists_finset_card_eq_toNat_openSpanNumber_of_totallyBounded {ε : ℝ} {s : Set X}
    (hε : 0 < ε) (hs : TotallyBounded s) :
    ∃ E : Finset X, (E : Set X) ⊆ s ∧ IsOpenSpanning ε s (E : Set X) ∧
      E.card = (openSpanNumber ε s).toNat := by
  obtain ⟨E, hEs, hE_span, hcard⟩ :=
    exists_finset_encard_eq_openSpanNumber (openSpanNumber_ne_top_of_totallyBounded hε hs)
  exact ⟨E, hEs, hE_span, by simpa only [ENat.toNat_natCast] using congrArg ENat.toNat hcard⟩

end CoveringBridges

/-! ### Witnesses on `ℝ` -/

section RealWitnesses

/-- The open `(1 / 2)`-spanning number of `[0, 1] ⊆ ℝ` is at most `3`. -/
theorem openSpanNumber_Icc_zero_one_half_le :
    openSpanNumber (1 / 2 : ℝ) (Icc (0 : ℝ) 1) ≤ 3 := by
  let E : Set ℝ := {1 / 4, 3 / 4}
  have hE_sub : E ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hE_span : IsOpenSpanning (1 / 2 : ℝ) (Icc (0 : ℝ) 1) E := by
    intro y hy
    rcases le_or_gt y (1 / 2 : ℝ) with hy_le | hy_gt
    · refine ⟨1 / 4, Or.inl rfl, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hy.1]
    · refine ⟨3 / 4, Or.inr rfl, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hy.2]
  have hE_card : E.encard ≤ 3 := by
    calc
      E.encard ≤ (({3 / 4} : Set ℝ).encard) + 1 := encard_insert_le {3 / 4} (1 / 4 : ℝ)
      _ = 2 := by rw [encard_singleton]; norm_num
      _ ≤ 3 := by norm_num
  exact (hE_span.openSpanNumber_le_encard hE_sub).trans hE_card

/-- The open `1`-spanning number of `Set.univ ⊆ ℝ` is `⊤`. -/
theorem openSpanNumber_univ_real_eq_top :
    openSpanNumber (1 : ℝ) (univ : Set ℝ) = ⊤ := by
  by_contra hne
  obtain ⟨E, _, hE_span, _⟩ := exists_finset_encard_eq_openSpanNumber hne
  let y : ℝ := (∑ x ∈ E, |x|) + 1
  obtain ⟨x, hxE, hlt⟩ := hE_span y (mem_univ y)
  have hx_le : x ≤ ∑ z ∈ E, |z| :=
    (le_abs_self x).trans (Finset.single_le_sum (fun z _ ↦ abs_nonneg z) hxE)
  have hdist : 1 ≤ dist y x := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  linarith

end RealWitnesses

end PaperLib.Metric

end
