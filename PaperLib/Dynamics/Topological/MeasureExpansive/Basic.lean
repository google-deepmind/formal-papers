module

public import PaperLib.Dynamics.TopologicalEntropy.MetricMeanDimension
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Measure-Expansive, Entropy-Expansive, and Metric-Mean-Dimension-Expansive Homeomorphisms

This module develops bi-infinite closed dynamical balls
(`PaperLib.Dynamics.twoSidedBowenClosedBall`), measure-expansive homeomorphisms
(`PaperLib.Dynamics.IsMeasureExpansiveWith`, `PaperLib.Dynamics.IsMeasureExpansive`), Bowen subset
separated entropy (`PaperLib.Dynamics.sepSubsetEntropy`), and entropy-expansive and upper/lower
metric-mean-dimension-expansive homeomorphisms (`PaperLib.Dynamics.IsEntropyExpansive`,
`PaperLib.Dynamics.IsUpperMmdExpansive`, `PaperLib.Dynamics.IsLowerMmdExpansive`). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.twoSidedBowenClosedBall`: bi-infinite closed Bowen dynamical ball
  `{y : X | ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ}` of a self-homeomorphism `f : X ≃ₜ X`.
- `PaperLib.Dynamics.IsMeasureExpansiveWith`, `PaperLib.Dynamics.IsMeasureExpansive`: measure
  expansivity of a self-homeomorphism with respect to a measure `μ`.
- `PaperLib.Dynamics.sepSubsetEntropy`, `PaperLib.Dynamics.IsEntropyExpansiveWith`,
  `PaperLib.Dynamics.IsEntropyExpansive`, `PaperLib.Dynamics.IsUpperMmdExpansiveWith`,
  `PaperLib.Dynamics.IsUpperMmdExpansive`, `PaperLib.Dynamics.IsLowerMmdExpansiveWith`,
  `PaperLib.Dynamics.IsLowerMmdExpansive`: Bowen separated subset entropy and entropy / upper-mmd
  / lower-mmd expansiveness.

## Main results

- `PaperLib.Dynamics.isClosed_twoSidedBowenClosedBall`,
  `PaperLib.Dynamics.isCompact_twoSidedBowenClosedBall`,
  `PaperLib.Dynamics.measurableSet_twoSidedBowenClosedBall`,
  `PaperLib.Dynamics.image_twoSidedBowenClosedBall`,
  `PaperLib.Dynamics.preimage_twoSidedBowenClosedBall`,
  `PaperLib.Dynamics.twoSidedBowenClosedBall_subset_two_mul_of_mem`,
  `PaperLib.Dynamics.mem_twoSidedBowenClosedBall_two_mul_of_nonempty_inter`,
  `PaperLib.Dynamics.twoSidedBowenClosedBall_subset_three_mul_of_nonempty_inter`,
  `PaperLib.Dynamics.isTwoSidedExpansiveWith_iff_twoSidedBowenClosedBall_eq_singleton`,
  `PaperLib.Dynamics.exists_isOpen_twoSidedBowenClosedBall_subset`: closedness, compactness, Borel
  measurability, equivariance, triangle inclusions, equivalence with two-sided expansivity, and
  upper semicontinuity of `x ↦ PaperLib.Dynamics.twoSidedBowenClosedBall f δ x` on compact spaces.
- `PaperLib.Dynamics.IsMeasureExpansiveWith.noAtoms`,
  `PaperLib.Dynamics.IsMeasureExpansive.noAtoms`,
  `PaperLib.Dynamics.IsMeasureExpansiveWith.of_absolutelyContinuous`,
  `PaperLib.Dynamics.IsMeasureExpansive.of_absolutelyContinuous`,
  `PaperLib.Dynamics.IsTwoSidedExpansiveWith.isMeasureExpansiveWith`,
  `PaperLib.Dynamics.IsTwoSidedExpansive.isMeasureExpansive`: atomlessness (`NullSingletonClass`),
  transfer under absolute continuity, and implication from topological two-sided expansivity.
- `PaperLib.Dynamics.isMeasureExpansiveWith_half_of_measure_compl_eq_zero`,
  `PaperLib.Dynamics.isOpen_setOf_measure_twoSidedBowenClosedBall_lt`,
  `PaperLib.Dynamics.measurableSet_setOf_measure_twoSidedBowenClosedBall_eq_zero`,
  `PaperLib.Dynamics.isMeasureExpansiveWith_half_of_measure_setOf_eq_one`: Morales–Sirvent
  full-measure halving criterion and upper semicontinuity / Borel measurability of the
  dynamical-ball measure.
- `PaperLib.Dynamics.IsTwoSidedExpansive.isEntropyExpansive`,
  `PaperLib.Dynamics.IsEntropyExpansive.isUpperMmdExpansive`,
  `PaperLib.Dynamics.IsUpperMmdExpansive.isLowerMmdExpansive`,
  `PaperLib.Dynamics.not_isMeasureExpansive_refl_unitInterval`,
  `PaperLib.Dynamics.isEntropyExpansive_refl`, `PaperLib.Dynamics.isEntropyExpansive_refl_iff`:
  implication hierarchy and positive/negative witnesses on `unitInterval` and proper pseudometric
  spaces.

## References

- Alfonso Artigue and Dante Carrasco-Olivera, *A note on measure-expansive diffeomorphisms*,
  J. Math. Anal. Appl. **428** (2015), 713–716, `doi:10.1016/j.jmaa.2015.02.052`.
- Kazuhiro Sakai, Naoya Sumi, and Kenichiro Yamamoto, *Measure-expansive diffeomorphisms*,
  J. Math. Anal. Appl. **414** (2014), 546–552, `doi:10.1016/j.jmaa.2014.01.023`.
- Rufus Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. **164** (1972), 323–331,
  `doi:10.1090/s0002-9947-1972-0285689-x`.
- Elon Lindenstrauss and Benjamin Weiss, *Mean topological dimension*, Israel J. Math. **115**
  (2000), 1–24, `doi:10.1007/bf02810577`.
- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
* Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*, arXiv:2610.09482
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology MeasureTheory ExpGrowth
open _root_.Dynamics
open scoped NNReal ENNReal

namespace PaperLib.Dynamics

/-! ## Section 1: Bi-Infinite Closed Dynamical Balls -/

section TwoSidedBowenClosedBall

variable {X : Type*} [PseudoMetricSpace X]

/-- Bi-infinite closed Bowen dynamical ball `Γ_δ(f, x)` of radius `δ` around `x` under a
self-homeomorphism `f : X ≃ₜ X`: the set of all `y : X` whose full integer orbit stays within
distance `δ` of the full integer orbit of `x`. -/
@[expose] def twoSidedBowenClosedBall (f : X ≃ₜ X) (δ : ℝ) (x : X) : Set X :=
  {y : X | ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ}

/-- Definitional unfolding of `PaperLib.Dynamics.twoSidedBowenClosedBall`. -/
lemma twoSidedBowenClosedBall_def (f : X ≃ₜ X) (δ : ℝ) (x : X) :
    twoSidedBowenClosedBall f δ x = {y : X | ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ} := rfl

@[grind =]
lemma mem_twoSidedBowenClosedBall_iff {f : X ≃ₜ X} {δ : ℝ} {x y : X} :
    y ∈ twoSidedBowenClosedBall f δ x ↔ ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ := Iff.rfl

/-- Every point belongs to its own bi-infinite closed dynamical ball of nonnegative radius `δ`. -/
theorem mem_twoSidedBowenClosedBall_self {f : X ≃ₜ X} {δ : ℝ} {x : X} (hδ : 0 ≤ δ) :
    x ∈ twoSidedBowenClosedBall f δ x :=
  fun i ↦ by rw [dist_self]; exact hδ

/-- Symmetry of membership in `Dynamics.twoSidedBowenClosedBall`. -/
theorem mem_twoSidedBowenClosedBall_comm {f : X ≃ₜ X} {δ : ℝ} {x y : X} :
    y ∈ twoSidedBowenClosedBall f δ x ↔ x ∈ twoSidedBowenClosedBall f δ y :=
  forall_congr' fun i ↦ by rw [dist_comm]

/-- Monotonicity of `Dynamics.twoSidedBowenClosedBall` in the radius `δ`. -/
theorem twoSidedBowenClosedBall_mono {f : X ≃ₜ X} {δ₁ δ₂ : ℝ} {x : X} (hδ : δ₁ ≤ δ₂) :
    twoSidedBowenClosedBall f δ₁ x ⊆ twoSidedBowenClosedBall f δ₂ x :=
  fun _ hy i ↦ (hy i).trans hδ

/-- Inversion symmetry: replacing `f` by `f.symm` leaves every bi-infinite closed dynamical ball
unchanged. -/
@[simp]
theorem twoSidedBowenClosedBall_symm_eq (f : X ≃ₜ X) (δ : ℝ) (x : X) :
    twoSidedBowenClosedBall f.symm δ x = twoSidedBowenClosedBall f δ x := by
  ext y
  simp only [mem_twoSidedBowenClosedBall_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (-i)
    rwa [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply, neg_neg] at hi
  · rw [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply]
    exact h (-i)

/-- For the identity homeomorphism `Homeomorph.refl X`, the bi-infinite closed dynamical ball
around `x` of radius `δ` coincides with the metric closed ball `Metric.closedBall x δ`. -/
@[simp]
theorem twoSidedBowenClosedBall_refl (δ : ℝ) (x : X) :
    twoSidedBowenClosedBall (Homeomorph.refl X) δ x = Metric.closedBall x δ := by
  ext y
  simp only [mem_twoSidedBowenClosedBall_iff, Metric.mem_closedBall]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · simpa [dist_comm] using h 0
  · rw [homeomorph_zpow_fixed_of_fixed rfl i, homeomorph_zpow_fixed_of_fixed rfl i, dist_comm]
    exact h

/-- Every bi-infinite closed dynamical ball is a closed subset of `X`. -/
theorem isClosed_twoSidedBowenClosedBall {f : X ≃ₜ X} {δ : ℝ} {x : X} :
    IsClosed (twoSidedBowenClosedBall f δ x) := by
  rw [twoSidedBowenClosedBall_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.dist (f ^ i).continuous)
    continuous_const

/-- On a compact pseudometric space, every bi-infinite closed dynamical ball is compact. -/
theorem isCompact_twoSidedBowenClosedBall [CompactSpace X] {f : X ≃ₜ X} {δ : ℝ} {x : X} :
    IsCompact (twoSidedBowenClosedBall f δ x) :=
  isClosed_twoSidedBowenClosedBall.isCompact

/-- On a pseudometric space equipped with an opens-measurable σ-algebra, every bi-infinite closed
dynamical ball is measurable. -/
theorem measurableSet_twoSidedBowenClosedBall [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X ≃ₜ X} {δ : ℝ} {x : X} :
    MeasurableSet (twoSidedBowenClosedBall f δ x) :=
  isClosed_twoSidedBowenClosedBall.measurableSet

private lemma homeomorph_zpow_apply_self (f : X ≃ₜ X) (i : ℤ) (x : X) :
    (f ^ i) (f x) = (f ^ (i + 1)) x := by
  rw [homeomorph_zpow_add_apply, zpow_one]

/-- Forward equivariance of bi-infinite closed dynamical balls under `f`. -/
theorem image_twoSidedBowenClosedBall (f : X ≃ₜ X) (δ : ℝ) (x : X) :
    ⇑f '' twoSidedBowenClosedBall f δ x = twoSidedBowenClosedBall f δ (f x) := by
  ext z
  simp only [Set.mem_image, mem_twoSidedBowenClosedBall_iff]
  refine ⟨?_, fun hz ↦ ⟨f.symm z, fun i ↦ ?_, f.apply_symm_apply z⟩⟩
  · rintro ⟨y, hy, rfl⟩ i
    rw [homeomorph_zpow_apply_self, homeomorph_zpow_apply_self]
    exact hy (i + 1)
  · have hi := hz (i - 1)
    rwa [homeomorph_zpow_apply_self, sub_add_cancel, ← f.apply_symm_apply z,
      homeomorph_zpow_apply_self, sub_add_cancel] at hi

/-- Preimage equivariance of bi-infinite closed dynamical balls under `f`. -/
theorem preimage_twoSidedBowenClosedBall (f : X ≃ₜ X) (δ : ℝ) (x : X) :
    ⇑f ⁻¹' twoSidedBowenClosedBall f δ (f x) = twoSidedBowenClosedBall f δ x := by
  rw [← image_twoSidedBowenClosedBall, Set.preimage_image_eq _ f.injective]

/-- Triangle inclusion for a shifted center: if `x ∈ twoSidedBowenClosedBall f δ z`, then
`twoSidedBowenClosedBall f δ x ⊆ twoSidedBowenClosedBall f (2 * δ) z`. -/
theorem twoSidedBowenClosedBall_subset_two_mul_of_mem {f : X ≃ₜ X} {δ : ℝ} {x z : X}
    (hx : x ∈ twoSidedBowenClosedBall f δ z) :
    twoSidedBowenClosedBall f δ x ⊆ twoSidedBowenClosedBall f (2 * δ) z :=
  fun y hy i ↦ by
    linarith [dist_triangle ((f ^ i) z) ((f ^ i) x) ((f ^ i) y), hx i, hy i]

/-- If two bi-infinite closed `δ`-balls around `x` and `z` intersect, then `x` lies in the
`(2 * δ)`-ball around `z`. -/
theorem mem_twoSidedBowenClosedBall_two_mul_of_nonempty_inter {f : X ≃ₜ X} {δ : ℝ} {x z : X}
    (h : (twoSidedBowenClosedBall f δ x ∩ twoSidedBowenClosedBall f δ z).Nonempty) :
    x ∈ twoSidedBowenClosedBall f (2 * δ) z := by
  obtain ⟨w, hwx, hwz⟩ := h
  exact twoSidedBowenClosedBall_subset_two_mul_of_mem hwz (mem_twoSidedBowenClosedBall_comm.mp hwx)

/-- If two bi-infinite closed `δ`-balls around `x` and `z` intersect, then the `δ`-ball around `x`
is contained in the `(3 * δ)`-ball around `z`. -/
theorem twoSidedBowenClosedBall_subset_three_mul_of_nonempty_inter {f : X ≃ₜ X} {δ : ℝ} {x z : X}
    (h : (twoSidedBowenClosedBall f δ x ∩ twoSidedBowenClosedBall f δ z).Nonempty) :
    twoSidedBowenClosedBall f δ x ⊆ twoSidedBowenClosedBall f (3 * δ) z := by
  have hxz := mem_twoSidedBowenClosedBall_two_mul_of_nonempty_inter h
  exact fun y hy i ↦ by
    linarith [dist_triangle ((f ^ i) z) ((f ^ i) x) ((f ^ i) y), hxz i, hy i]

/-- Characterization of topological two-sided expansivity with constant `δ` in terms of singleton
bi-infinite closed dynamical balls. -/
theorem isTwoSidedExpansiveWith_iff_twoSidedBowenClosedBall_eq_singleton {δ : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveWith δ f ↔ 0 < δ ∧ ∀ x : X, twoSidedBowenClosedBall f δ x = {x} := by
  rw [isTwoSidedExpansiveWith_iff]
  refine and_congr_right fun hδ ↦ ⟨fun hexp x ↦ Set.Subset.antisymm ?_ ?_, fun hsing x y hxy ↦ ?_⟩
  · exact fun y hy ↦ Set.mem_singleton_iff.mpr (hexp hy).symm
  · exact Set.singleton_subset_iff.mpr (mem_twoSidedBowenClosedBall_self hδ.le)
  · have hy : y ∈ twoSidedBowenClosedBall f δ x := hxy
    rw [hsing x, Set.mem_singleton_iff] at hy
    exact hy.symm

/-- **Upper semicontinuity of bi-infinite closed dynamical balls**: on a compact pseudometric space
`X`, if `twoSidedBowenClosedBall f δ x` is contained in an open set `U`, then there exists an open
neighborhood `V` of `x` such that `twoSidedBowenClosedBall f δ x' ⊆ U` for every `x' ∈ V`. -/
theorem exists_isOpen_twoSidedBowenClosedBall_subset [CompactSpace X] {f : X ≃ₜ X} {δ : ℝ}
    {x : X} {U : Set X} (hU : IsOpen U) (hsub : twoSidedBowenClosedBall f δ x ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ x' ∈ V, twoSidedBowenClosedBall f δ x' ⊆ U := by
  let K : ℕ → Set X := fun N ↦
    (⋂ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      {y : X | dist ((f ^ i) x) ((f ^ i) y) ≤ δ + 1 / (N + 1 : ℝ)}) ∩ Uᶜ
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    (isClosed_biInter fun i _ ↦
      isClosed_le (continuous_const.dist (f ^ i).continuous)
        continuous_const).inter hU.isClosed_compl
  have hK_anti : Antitone K := fun M N hMN y hy ↦ by
    refine ⟨Set.mem_iInter₂.mpr fun i hi ↦ ?_, hy.2⟩
    have hiN : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hi ⊢; omega
    have h1 : 1 / (N + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMN 1)
    exact (Set.mem_iInter₂.mp hy.1 i hiN).trans (add_le_add_right h1 δ)
  have h_inter_empty : (⋂ N : ℕ, K N) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      (Set.mem_iInter.mp hy 0).2 (hsub fun i ↦ ?_)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    let N : ℕ := max M i.natAbs
    have hiN : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have hle : i.natAbs ≤ N := le_max_right M i.natAbs
      omega
    have h1 : 1 / (N + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left M i.natAbs) 1)
    exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hy N).1 i hiN).trans
      (add_le_add_right (h1.trans hM.le) δ)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed K hK_closed
    (by rw [h_inter_empty]; exact disjoint_bot_right)
  let N : ℕ := t.sup id
  have hKN_empty : K N = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
    Set.disjoint_left.mp ht (Set.mem_univ y)
      (Set.mem_iInter₂.mpr fun m hm ↦ hK_anti (Finset.le_sup (f := id) hm) hy)
  let V : Set X := ⋂ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    {x' : X | dist ((f ^ i) x) ((f ^ i) x') < 1 / (N + 1 : ℝ)}
  refine ⟨V, isOpen_biInter_finset fun i _ ↦
    isOpen_lt (continuous_const.dist (f ^ i).continuous) continuous_const, ?_, ?_⟩
  · refine Set.mem_iInter₂.mpr fun i _ ↦ ?_
    change dist ((f ^ i) x) ((f ^ i) x) < 1 / (N + 1 : ℝ)
    rw [dist_self]; positivity
  · intro x' hx' y hy
    by_contra hyU
    have hyK : y ∈ K N := by
      refine ⟨Set.mem_iInter₂.mpr fun i hi ↦ ?_, hyU⟩
      have hx'i : dist ((f ^ i) x) ((f ^ i) x') < 1 / (N + 1 : ℝ) :=
        Set.mem_iInter₂.mp hx' i hi
      change dist ((f ^ i) x) ((f ^ i) y) ≤ δ + 1 / (N + 1 : ℝ)
      linarith [dist_triangle ((f ^ i) x) ((f ^ i) x') ((f ^ i) y), hy i]
    rw [hKN_empty] at hyK
    exact hyK

end TwoSidedBowenClosedBall

/-! ## Section 2: Measure-Expansive Homeomorphisms -/

section MeasureExpansive

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Measure expansivity of `f : X ≃ₜ X` with respect to `μ : Measure X` at constant `δ`: `0 < δ`
and every bi-infinite closed dynamical `δ`-ball has `μ`-measure zero. -/
@[expose] def IsMeasureExpansiveWith (δ : ℝ) (f : X ≃ₜ X) (μ : Measure X) : Prop :=
  0 < δ ∧ ∀ x : X, μ (twoSidedBowenClosedBall f δ x) = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsMeasureExpansiveWith`. -/
lemma isMeasureExpansiveWith_def (δ : ℝ) (f : X ≃ₜ X) (μ : Measure X) :
    IsMeasureExpansiveWith δ f μ =
      (0 < δ ∧ ∀ x : X, μ (twoSidedBowenClosedBall f δ x) = 0) := rfl

@[grind =]
lemma isMeasureExpansiveWith_iff {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X} :
    IsMeasureExpansiveWith δ f μ ↔ 0 < δ ∧ ∀ x : X, μ (twoSidedBowenClosedBall f δ x) = 0 :=
  Iff.rfl

/-- Measure expansivity of `f : X ≃ₜ X` with respect to `μ : Measure X`: existence of a positive
constant `δ > 0` for which `IsMeasureExpansiveWith δ f μ` holds. -/
@[expose] def IsMeasureExpansive (f : X ≃ₜ X) (μ : Measure X) : Prop :=
  ∃ δ : ℝ, IsMeasureExpansiveWith δ f μ

/-- Definitional unfolding of `PaperLib.Dynamics.IsMeasureExpansive`. -/
lemma isMeasureExpansive_def (f : X ≃ₜ X) (μ : Measure X) :
    IsMeasureExpansive f μ = ∃ δ : ℝ, IsMeasureExpansiveWith δ f μ := rfl

@[grind =]
lemma isMeasureExpansive_iff {f : X ≃ₜ X} {μ : Measure X} :
    IsMeasureExpansive f μ ↔ ∃ δ : ℝ, IsMeasureExpansiveWith δ f μ := Iff.rfl

/-- Positivity of the expansivity constant in `Dynamics.IsMeasureExpansiveWith`. -/
theorem IsMeasureExpansiveWith.pos {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (h : IsMeasureExpansiveWith δ f μ) : 0 < δ := h.1

/-- Vanishing of `μ (twoSidedBowenClosedBall f δ x)` under `Dynamics.IsMeasureExpansiveWith`. -/
theorem IsMeasureExpansiveWith.measure_twoSidedBowenClosedBall_eq_zero {δ : ℝ} {f : X ≃ₜ X}
    {μ : Measure X} (h : IsMeasureExpansiveWith δ f μ) (x : X) :
    μ (twoSidedBowenClosedBall f δ x) = 0 := h.2 x

/-- Downward monotonicity of `Dynamics.IsMeasureExpansiveWith` in the positive constant `δ`. -/
theorem IsMeasureExpansiveWith.anti {δ₁ δ₂ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (h : IsMeasureExpansiveWith δ₂ f μ) :
    IsMeasureExpansiveWith δ₁ f μ :=
  ⟨hδ₁, fun x ↦ measure_mono_null (twoSidedBowenClosedBall_mono hδ) (h.2 x)⟩

/-- Measure expansivity with constant `δ` transfers to the inverse homeomorphism `f.symm`. -/
theorem IsMeasureExpansiveWith.symm {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (h : IsMeasureExpansiveWith δ f μ) : IsMeasureExpansiveWith δ f.symm μ := by
  refine ⟨h.1, fun x ↦ ?_⟩
  rw [twoSidedBowenClosedBall_symm_eq]
  exact h.2 x

/-- Measure expansivity with constant `δ` is invariant under replacing `f` by `f.symm`. -/
theorem isMeasureExpansiveWith_symm_iff {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X} :
    IsMeasureExpansiveWith δ f.symm μ ↔ IsMeasureExpansiveWith δ f μ :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Measure expansivity transfers to the inverse homeomorphism `f.symm`. -/
theorem IsMeasureExpansive.symm {f : X ≃ₜ X} {μ : Measure X}
    (h : IsMeasureExpansive f μ) : IsMeasureExpansive f.symm μ :=
  let ⟨δ, hδ⟩ := h; ⟨δ, hδ.symm⟩

/-- Measure expansivity is invariant under replacing `f` by `f.symm`. -/
theorem isMeasureExpansive_symm_iff {f : X ≃ₜ X} {μ : Measure X} :
    IsMeasureExpansive f.symm μ ↔ IsMeasureExpansive f μ :=
  exists_congr fun _ ↦ isMeasureExpansiveWith_symm_iff

/-- Every measure that is `δ`-expansive for a self-homeomorphism vanishes on singletons. -/
theorem IsMeasureExpansiveWith.measure_singleton_eq_zero {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (h : IsMeasureExpansiveWith δ f μ) (x : X) : μ {x} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr (mem_twoSidedBowenClosedBall_self h.pos.le))
    (h.measure_twoSidedBowenClosedBall_eq_zero x)

/-- Every `δ`-expansive measure for `f` satisfies `NullSingletonClass` (is atomless on points). -/
theorem IsMeasureExpansiveWith.noAtoms {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (h : IsMeasureExpansiveWith δ f μ) : NullSingletonClass μ :=
  ⟨h.measure_singleton_eq_zero⟩

/-- Every expansive measure for `f` satisfies `NullSingletonClass` (is atomless on points). -/
theorem IsMeasureExpansive.noAtoms {f : X ≃ₜ X} {μ : Measure X}
    (h : IsMeasureExpansive f μ) : NullSingletonClass μ :=
  let ⟨_, hδ⟩ := h; hδ.noAtoms

/-- Measure expansivity with constant `δ` transfers to any absolutely continuous measure `ν ≪ μ`. -/
theorem IsMeasureExpansiveWith.of_absolutelyContinuous {δ : ℝ} {f : X ≃ₜ X} {μ ν : Measure X}
    (h : IsMeasureExpansiveWith δ f μ) (hνμ : ν ≪ μ) : IsMeasureExpansiveWith δ f ν :=
  ⟨h.pos, fun x ↦ hνμ (h.measure_twoSidedBowenClosedBall_eq_zero x)⟩

/-- Measure expansivity transfers to any absolutely continuous measure `ν ≪ μ`. -/
theorem IsMeasureExpansive.of_absolutelyContinuous {f : X ≃ₜ X} {μ ν : Measure X}
    (h : IsMeasureExpansive f μ) (hνμ : ν ≪ μ) : IsMeasureExpansive f ν :=
  let ⟨δ, hδ⟩ := h; ⟨δ, hδ.of_absolutelyContinuous hνμ⟩

/-- Every topologically `δ`-two-sided expansive homeomorphism is `δ`-measure-expansive with respect
to any measure vanishing on singletons (`[NullSingletonClass μ]`). -/
theorem IsTwoSidedExpansiveWith.isMeasureExpansiveWith {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    [NullSingletonClass μ] (h : IsTwoSidedExpansiveWith δ f) :
    IsMeasureExpansiveWith δ f μ := by
  obtain ⟨hδ, hball⟩ := isTwoSidedExpansiveWith_iff_twoSidedBowenClosedBall_eq_singleton.mp h
  exact ⟨hδ, fun x ↦ by rw [hball x, measure_singleton]⟩

/-- Every topologically two-sided expansive homeomorphism is measure-expansive with respect to any
measure vanishing on singletons (`[NullSingletonClass μ]`). -/
theorem IsTwoSidedExpansive.isMeasureExpansive {f : X ≃ₜ X} {μ : Measure X}
    [NullSingletonClass μ] (h : IsTwoSidedExpansive f) :
    IsMeasureExpansive f μ :=
  let ⟨δ, hδ⟩ := h; ⟨δ, PaperLib.Dynamics.IsTwoSidedExpansiveWith.isMeasureExpansiveWith hδ⟩

/-- **Morales–Sirvent halving lemma (null-complement form)**: if `0 < δ` and the set of points `x`
with `μ (twoSidedBowenClosedBall f δ x) ≠ 0` has `μ`-measure zero, then `f` is `(δ / 2)`-expansive
with respect to `μ`. -/
theorem isMeasureExpansiveWith_half_of_measure_compl_eq_zero {δ : ℝ} {f : X ≃ₜ X}
    {μ : Measure X} (hδ : 0 < δ)
    (hnull : μ {x : X | μ (twoSidedBowenClosedBall f δ x) ≠ 0} = 0) :
    IsMeasureExpansiveWith (δ / 2) f μ := by
  refine ⟨half_pos hδ, fun z ↦ ?_⟩
  let S : Set X := {x : X | μ (twoSidedBowenClosedBall f δ x) = 0}
  rcases (twoSidedBowenClosedBall f (δ / 2) z ∩ S).eq_empty_or_nonempty with hempty | ⟨x, hxz, hxS⟩
  · have hsub : twoSidedBowenClosedBall f (δ / 2) z ⊆
        {x : X | μ (twoSidedBowenClosedBall f δ x) ≠ 0} :=
      fun y hy hyS ↦ Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, hyS⟩
    exact measure_mono_null hsub hnull
  · have hsub : twoSidedBowenClosedBall f (δ / 2) z ⊆ twoSidedBowenClosedBall f δ x := by
      have h2 := twoSidedBowenClosedBall_subset_two_mul_of_mem
        (mem_twoSidedBowenClosedBall_comm.mp hxz)
      rwa [mul_div_cancel₀ δ two_ne_zero] at h2
    exact measure_mono_null hsub hxS

/-- On a compact pseudometric space with an opens-measurable σ-algebra and a finite measure `μ`,
the sublevel set `{x : X | μ (twoSidedBowenClosedBall f δ x) < r}` is open for every `r : ℝ≥0∞`
(upper semicontinuity of `x ↦ μ (twoSidedBowenClosedBall f δ x)`). -/
theorem isOpen_setOf_measure_twoSidedBowenClosedBall_lt [CompactSpace X] [OpensMeasurableSpace X]
    {f : X ≃ₜ X} {δ : ℝ} {μ : Measure X} [IsFiniteMeasure μ] {r : ℝ≥0∞} :
    IsOpen {x : X | μ (twoSidedBowenClosedBall f δ x) < r} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have htend : Tendsto (fun ε : ℝ ↦ μ (Metric.thickening ε (twoSidedBowenClosedBall f δ x)))
      (𝓝[>] 0) (𝓝 (μ (twoSidedBowenClosedBall f δ x))) :=
    tendsto_measure_thickening_of_isClosed ⟨1, zero_lt_one, measure_ne_top μ _⟩
      isClosed_twoSidedBowenClosedBall
  obtain ⟨ε, hlt, hε⟩ := ((htend.eventually (gt_mem_nhds hx)).and self_mem_nhdsWithin).exists
  obtain ⟨V, hV_open, hxV, hV_sub⟩ := exists_isOpen_twoSidedBowenClosedBall_subset
    Metric.isOpen_thickening (Metric.self_subset_thickening hε (twoSidedBowenClosedBall f δ x))
  exact ⟨V, fun x' hx' ↦ (measure_mono (hV_sub x' hx')).trans_lt hlt, hV_open, hxV⟩

/-- On a compact pseudometric space with an opens-measurable σ-algebra and a finite measure `μ`,
the zero-measure locus `{x : X | μ (twoSidedBowenClosedBall f δ x) = 0}` is measurable. -/
theorem measurableSet_setOf_measure_twoSidedBowenClosedBall_eq_zero [CompactSpace X]
    [OpensMeasurableSpace X] {f : X ≃ₜ X} {δ : ℝ} {μ : Measure X} [IsFiniteMeasure μ] :
    MeasurableSet {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} := by
  have heq : {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} =
      ⋂ k : ℕ, {x : X | μ (twoSidedBowenClosedBall f δ x) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hx k ↦ by rw [hx]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1)),
      fun hk ↦ nonpos_iff_eq_zero.mp ?_⟩
    exact ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun k ↦ (hk k).le)
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ isOpen_setOf_measure_twoSidedBowenClosedBall_lt.measurableSet

/-- **Morales–Sirvent halving lemma (probability-one form)**: on a compact pseudometric space with
an opens-measurable σ-algebra, if `μ` is a probability measure and
`μ {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} = 1` for some `0 < δ`, then `f` is
`(δ / 2)`-measure-expansive with respect to `μ`. -/
theorem isMeasureExpansiveWith_half_of_measure_setOf_eq_one [CompactSpace X]
    [OpensMeasurableSpace X] {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hδ : 0 < δ) (hone : μ {x : X | μ (twoSidedBowenClosedBall f δ x) = 0} = 1) :
    IsMeasureExpansiveWith (δ / 2) f μ := by
  refine isMeasureExpansiveWith_half_of_measure_compl_eq_zero hδ ?_
  change μ {x : X | μ (twoSidedBowenClosedBall f δ x) = 0}ᶜ = 0
  rw [measure_compl measurableSet_setOf_measure_twoSidedBowenClosedBall_eq_zero
    (measure_ne_top μ _), measure_univ, hone, tsub_self]

end MeasureExpansive

/-! ## Section 3: Bowen Subset Entropy and Entropy / Metric-Mean-Dimension Expansiveness -/

section EntropyAndMmdExpansive

variable {X : Type*} [PseudoMetricSpace X]

/-- Bowen separated subset entropy `h_sep(f, K) = ⨆ ε > 0, scaleEntropySep f K ε ∈ ℝ≥0∞` of a map
`f : X → X` on a subset `K ⊆ X`. -/
@[expose] noncomputable def sepSubsetEntropy (f : X → X) (K : Set X) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), scaleEntropySep f K ε

/-- Definitional unfolding of `PaperLib.Dynamics.sepSubsetEntropy`. -/
theorem sepSubsetEntropy_def (f : X → X) (K : Set X) :
    sepSubsetEntropy f K = ⨆ ε ∈ Set.Ioi (0 : ℝ), scaleEntropySep f K ε := rfl

/-- The Bowen separated subset entropy of the empty set is `0`. -/
@[simp]
theorem sepSubsetEntropy_empty (f : X → X) : sepSubsetEntropy f ∅ = 0 := by
  simp [sepSubsetEntropy_def]

/-- Subset monotonicity of `PaperLib.Dynamics.sepSubsetEntropy`. -/
theorem sepSubsetEntropy_mono_subset {f : X → X} {K₁ K₂ : Set X} (hK : K₁ ⊆ K₂) :
    sepSubsetEntropy f K₁ ≤ sepSubsetEntropy f K₂ :=
  iSup₂_mono fun ε _ ↦ scaleEntropySep_mono_subset hK ε

/-- Right-hand limit characterization: `scaleEntropySep f K ε` tends to `sepSubsetEntropy f K` as
`ε → 0⁺`. -/
theorem tendsto_scaleEntropySep_nhdsGT_zero (f : X → X) (K : Set X) :
    Tendsto (scaleEntropySep f K) (𝓝[>] 0) (𝓝 (sepSubsetEntropy f K)) := by
  have heq : sepSubsetEntropy f K = sSup (scaleEntropySep f K '' Set.Ioi (0 : ℝ)) := by
    rw [sepSubsetEntropy_def, sSup_image]
  rw [heq]
  exact ((scaleEntropySep_anti_radius f K).antitoneOn (Set.Ioi (0 : ℝ))).tendsto_nhdsGT
    (OrderTop.bddAbove _)

/-- Any subsingleton subset `K ⊆ X` has zero Bowen separated subset entropy. -/
theorem sepSubsetEntropy_subsingleton {f : X → X} {K : Set X} (hK : K.Subsingleton) :
    sepSubsetEntropy f K = 0 := by
  rw [sepSubsetEntropy_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun ε _ ↦ ?_)
  rw [scaleEntropySep_def, ← EReal.toENNReal_zero]
  refine EReal.toENNReal_le_toENNReal ?_
  have hle : ∀ n : ℕ, (metricSepMaxcard f K n ε : ℝ≥0∞) ≤ 1 * 1 := fun n ↦ by
    rw [mul_one]
    have h1 : metricSepMaxcard f K n ε ≤ 1 := by
      rw [metricSepMaxcard_def]
      refine iSup₂_le fun s hs ↦ ?_
      exact_mod_cast Finset.card_le_one.mpr fun a ha b hb ↦ hK (hs.1 ha) (hs.1 hb)
    exact_mod_cast h1
  exact (expGrowthSup_le_of_eventually_le ENNReal.one_ne_top (Eventually.of_forall hle)).trans_eq
    (expGrowthSup_const one_ne_zero ENNReal.one_ne_top)

/-- Every singleton `{x}` has zero Bowen separated subset entropy. -/
@[simp]
theorem sepSubsetEntropy_singleton (f : X → X) (x : X) : sepSubsetEntropy f {x} = 0 :=
  sepSubsetEntropy_subsingleton Set.subsingleton_singleton

/-- Vanishing of `PaperLib.Dynamics.sepSubsetEntropy` forces vanishing of
`Dynamics.upperMetricMeanDim`. -/
theorem upperMetricMeanDim_eq_zero_of_sepSubsetEntropy_eq_zero {f : X → X} {K : Set X}
    (hK : sepSubsetEntropy f K = 0) : upperMetricMeanDim f K = 0 := by
  rw [upperMetricMeanDim_eq_limsup_sep]
  have hev : (fun ε : ℝ ↦ scaleEntropySep f K ε / ENNReal.ofReal (-Real.log ε)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h0 : scaleEntropySep f K ε = 0 := nonpos_iff_eq_zero.mp <|
      (le_iSup₂ (f := fun η (_ : η ∈ Set.Ioi (0 : ℝ)) ↦ scaleEntropySep f K η) ε hε).trans_eq hK
    rw [h0, ENNReal.zero_div]
  rw [limsup_congr hev, limsup_const]

/-- Bowen entropy expansivity of `f : X ≃ₜ X` with constant `δ`: `0 < δ` and every bi-infinite
closed dynamical `δ`-ball has zero Bowen separated subset entropy under `f`. -/
@[expose] def IsEntropyExpansiveWith (δ : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < δ ∧ ∀ x : X, sepSubsetEntropy (⇑f) (twoSidedBowenClosedBall f δ x) = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsEntropyExpansiveWith`. -/
lemma isEntropyExpansiveWith_def (δ : ℝ) (f : X ≃ₜ X) :
    IsEntropyExpansiveWith δ f =
      (0 < δ ∧ ∀ x : X, sepSubsetEntropy (⇑f) (twoSidedBowenClosedBall f δ x) = 0) := rfl

@[grind =]
lemma isEntropyExpansiveWith_iff {δ : ℝ} {f : X ≃ₜ X} :
    IsEntropyExpansiveWith δ f ↔
      0 < δ ∧ ∀ x : X, sepSubsetEntropy (⇑f) (twoSidedBowenClosedBall f δ x) = 0 := Iff.rfl

/-- Bowen entropy expansivity of `f : X ≃ₜ X`: existence of an entropy-expansivity constant
`δ > 0`. -/
@[expose] def IsEntropyExpansive (f : X ≃ₜ X) : Prop := ∃ δ : ℝ, IsEntropyExpansiveWith δ f

/-- Definitional unfolding of `PaperLib.Dynamics.IsEntropyExpansive`. -/
lemma isEntropyExpansive_def (f : X ≃ₜ X) :
    IsEntropyExpansive f = ∃ δ : ℝ, IsEntropyExpansiveWith δ f := rfl

@[grind =]
lemma isEntropyExpansive_iff {f : X ≃ₜ X} :
    IsEntropyExpansive f ↔ ∃ δ : ℝ, IsEntropyExpansiveWith δ f := Iff.rfl

/-- Upper metric-mean-dimension expansivity of `f : X ≃ₜ X` with constant `δ`: `0 < δ` and every
bi-infinite closed dynamical `δ`-ball has zero upper metric mean dimension under `f`. -/
@[expose] def IsUpperMmdExpansiveWith (δ : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < δ ∧ ∀ x : X, upperMetricMeanDim (⇑f) (twoSidedBowenClosedBall f δ x) = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsUpperMmdExpansiveWith`. -/
lemma isUpperMmdExpansiveWith_def (δ : ℝ) (f : X ≃ₜ X) :
    IsUpperMmdExpansiveWith δ f =
      (0 < δ ∧ ∀ x : X, upperMetricMeanDim (⇑f) (twoSidedBowenClosedBall f δ x) = 0) := rfl

@[grind =]
lemma isUpperMmdExpansiveWith_iff {δ : ℝ} {f : X ≃ₜ X} :
    IsUpperMmdExpansiveWith δ f ↔
      0 < δ ∧ ∀ x : X, upperMetricMeanDim (⇑f) (twoSidedBowenClosedBall f δ x) = 0 := Iff.rfl

/-- Upper metric-mean-dimension expansivity of `f : X ≃ₜ X`: existence of a positive constant
`δ > 0` for which `IsUpperMmdExpansiveWith δ f` holds. -/
@[expose] def IsUpperMmdExpansive (f : X ≃ₜ X) : Prop := ∃ δ : ℝ, IsUpperMmdExpansiveWith δ f

/-- Definitional unfolding of `PaperLib.Dynamics.IsUpperMmdExpansive`. -/
lemma isUpperMmdExpansive_def (f : X ≃ₜ X) :
    IsUpperMmdExpansive f = ∃ δ : ℝ, IsUpperMmdExpansiveWith δ f := rfl

@[grind =]
lemma isUpperMmdExpansive_iff {f : X ≃ₜ X} :
    IsUpperMmdExpansive f ↔ ∃ δ : ℝ, IsUpperMmdExpansiveWith δ f := Iff.rfl

/-- Lower metric-mean-dimension expansivity of `f : X ≃ₜ X` with constant `δ`: `0 < δ` and every
bi-infinite closed dynamical `δ`-ball has zero lower metric mean dimension under `f`. -/
@[expose] def IsLowerMmdExpansiveWith (δ : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < δ ∧ ∀ x : X, lowerMetricMeanDim (⇑f) (twoSidedBowenClosedBall f δ x) = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsLowerMmdExpansiveWith`. -/
lemma isLowerMmdExpansiveWith_def (δ : ℝ) (f : X ≃ₜ X) :
    IsLowerMmdExpansiveWith δ f =
      (0 < δ ∧ ∀ x : X, lowerMetricMeanDim (⇑f) (twoSidedBowenClosedBall f δ x) = 0) := rfl

@[grind =]
lemma isLowerMmdExpansiveWith_iff {δ : ℝ} {f : X ≃ₜ X} :
    IsLowerMmdExpansiveWith δ f ↔
      0 < δ ∧ ∀ x : X, lowerMetricMeanDim (⇑f) (twoSidedBowenClosedBall f δ x) = 0 := Iff.rfl

/-- Lower metric-mean-dimension expansivity of `f : X ≃ₜ X`: existence of a positive constant
`δ > 0` for which `IsLowerMmdExpansiveWith δ f` holds. -/
@[expose] def IsLowerMmdExpansive (f : X ≃ₜ X) : Prop := ∃ δ : ℝ, IsLowerMmdExpansiveWith δ f

/-- Definitional unfolding of `PaperLib.Dynamics.IsLowerMmdExpansive`. -/
lemma isLowerMmdExpansive_def (f : X ≃ₜ X) :
    IsLowerMmdExpansive f = ∃ δ : ℝ, IsLowerMmdExpansiveWith δ f := rfl

@[grind =]
lemma isLowerMmdExpansive_iff {f : X ≃ₜ X} :
    IsLowerMmdExpansive f ↔ ∃ δ : ℝ, IsLowerMmdExpansiveWith δ f := Iff.rfl

/-- Downward monotonicity of `Dynamics.IsEntropyExpansiveWith` in the positive constant `δ`. -/
theorem IsEntropyExpansiveWith.anti {δ₁ δ₂ : ℝ} {f : X ≃ₜ X} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (h : IsEntropyExpansiveWith δ₂ f) : IsEntropyExpansiveWith δ₁ f :=
  ⟨hδ₁, fun x ↦ nonpos_iff_eq_zero.mp <|
    (sepSubsetEntropy_mono_subset (twoSidedBowenClosedBall_mono hδ)).trans_eq (h.2 x)⟩

/-- Downward monotonicity of `Dynamics.IsUpperMmdExpansiveWith` in the positive constant `δ`. -/
theorem IsUpperMmdExpansiveWith.anti {δ₁ δ₂ : ℝ} {f : X ≃ₜ X} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (h : IsUpperMmdExpansiveWith δ₂ f) : IsUpperMmdExpansiveWith δ₁ f :=
  ⟨hδ₁, fun x ↦ nonpos_iff_eq_zero.mp <|
    (upperMetricMeanDim_mono_subset (twoSidedBowenClosedBall_mono hδ)).trans_eq (h.2 x)⟩

/-- Downward monotonicity of `Dynamics.IsLowerMmdExpansiveWith` in the positive constant `δ`. -/
theorem IsLowerMmdExpansiveWith.anti {δ₁ δ₂ : ℝ} {f : X ≃ₜ X} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (h : IsLowerMmdExpansiveWith δ₂ f) : IsLowerMmdExpansiveWith δ₁ f :=
  ⟨hδ₁, fun x ↦ nonpos_iff_eq_zero.mp <|
    (lowerMetricMeanDim_mono_subset (twoSidedBowenClosedBall_mono hδ)).trans_eq (h.2 x)⟩

/-- Topological two-sided expansivity with constant `δ` implies entropy expansivity with the same
constant `δ`. -/
theorem IsTwoSidedExpansiveWith.isEntropyExpansiveWith {δ : ℝ} {f : X ≃ₜ X}
    (h : IsTwoSidedExpansiveWith δ f) : IsEntropyExpansiveWith δ f := by
  obtain ⟨hδ, hball⟩ := isTwoSidedExpansiveWith_iff_twoSidedBowenClosedBall_eq_singleton.mp h
  exact ⟨hδ, fun x ↦ by rw [hball x, sepSubsetEntropy_singleton]⟩

/-- Topological two-sided expansivity implies Bowen entropy expansivity. -/
theorem IsTwoSidedExpansive.isEntropyExpansive {f : X ≃ₜ X} (h : IsTwoSidedExpansive f) :
    IsEntropyExpansive f :=
  let ⟨δ, hδ⟩ := h; ⟨δ, PaperLib.Dynamics.IsTwoSidedExpansiveWith.isEntropyExpansiveWith hδ⟩

/-- Entropy expansivity with constant `δ` implies upper metric-mean-dimension expansivity with the
same constant `δ`. -/
theorem IsEntropyExpansiveWith.isUpperMmdExpansiveWith {δ : ℝ} {f : X ≃ₜ X}
    (h : IsEntropyExpansiveWith δ f) : IsUpperMmdExpansiveWith δ f :=
  ⟨h.1, fun x ↦ upperMetricMeanDim_eq_zero_of_sepSubsetEntropy_eq_zero (h.2 x)⟩

/-- Bowen entropy expansivity implies upper metric-mean-dimension expansivity. -/
theorem IsEntropyExpansive.isUpperMmdExpansive {f : X ≃ₜ X} (h : IsEntropyExpansive f) :
    IsUpperMmdExpansive f :=
  let ⟨δ, hδ⟩ := h; ⟨δ, hδ.isUpperMmdExpansiveWith⟩

/-- Upper metric-mean-dimension expansivity with constant `δ` implies lower metric-mean-dimension
expansivity with the same constant `δ`. -/
theorem IsUpperMmdExpansiveWith.isLowerMmdExpansiveWith {δ : ℝ} {f : X ≃ₜ X}
    (h : IsUpperMmdExpansiveWith δ f) : IsLowerMmdExpansiveWith δ f :=
  ⟨h.1, fun x ↦ nonpos_iff_eq_zero.mp <|
    (lowerMetricMeanDim_le_upperMetricMeanDim (⇑f) _).trans_eq (h.2 x)⟩

/-- Upper metric-mean-dimension expansivity implies lower metric-mean-dimension expansivity. -/
theorem IsUpperMmdExpansive.isLowerMmdExpansive {f : X ≃ₜ X} (h : IsUpperMmdExpansive f) :
    IsLowerMmdExpansive f :=
  let ⟨δ, hδ⟩ := h; ⟨δ, hδ.isLowerMmdExpansiveWith⟩

end EntropyAndMmdExpansive

/-! ## Section 4: Positive and Negative Witnesses -/

section Witnesses

/-- **Negative witness**: the identity homeomorphism on `unitInterval` is not measure-expansive with
respect to Lebesgue measure `MeasureTheory.volume`. -/
theorem not_isMeasureExpansive_refl_unitInterval :
    ¬ IsMeasureExpansive (Homeomorph.refl unitInterval) MeasureTheory.volume := by
  rintro ⟨δ, hδ, hnull⟩
  let r : unitInterval := ⟨min δ 1, ⟨le_min hδ.le zero_le_one, min_le_right δ 1⟩⟩
  have hr_pos : 0 < (r : ℝ) := lt_min hδ zero_lt_one
  have hsub : Set.Iic r ⊆ twoSidedBowenClosedBall (Homeomorph.refl unitInterval) δ 0 := by
    rw [twoSidedBowenClosedBall_refl]
    intro y hy
    rw [Metric.mem_closedBall, Subtype.dist_eq, Icc.coe_zero, Real.dist_0_eq_abs,
      abs_of_nonneg (_root_.unitInterval.nonneg y)]
    exact (Subtype.coe_le_coe.mpr hy).trans (min_le_left δ 1)
  have hpos : 0 < MeasureTheory.volume (Set.Iic r) := by
    rw [_root_.unitInterval.volume_Iic]
    exact ENNReal.ofReal_pos.mpr hr_pos
  exact hpos.ne' (measure_mono_null hsub (hnull 0))

/-- Every isometry `f : X → X` has zero Bowen separated subset entropy on any totally bounded subset
`K ⊆ X`. -/
theorem sepSubsetEntropy_eq_zero_of_isometry {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {K : Set X} (hiso : Isometry f) (hK : TotallyBounded K) :
    sepSubsetEntropy f K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact sepSubsetEntropy_empty f
  · have hcov : coverEntropy f K = 0 := coverEntropy_eq_zero_of_isometry hK_ne hK hiso
    rw [sepSubsetEntropy_def]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun ε hε ↦ ?_)
    rw [scaleEntropySep_def, ← EReal.toENNReal_zero]
    refine EReal.toENNReal_le_toENNReal ?_
    rw [← hcov, coverEntropy_eq_sSup_metricSep, sSup_image]
    exact le_iSup₂ (f := fun η (_ : η ∈ Set.Ioi (0 : ℝ)) ↦
      expGrowthSup fun n ↦ (metricSepMaxcard f K n η : ℝ≥0∞)) ε hε

private lemma sepSubsetEntropy_id_eq_top_of_not_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : ¬ TotallyBounded K) :
    sepSubsetEntropy (id : X → X) K = ⊤ := by
  classical
  rw [Metric.totallyBounded_iff] at hK
  push Not at hK
  obtain ⟨ε, hε, hnotcov⟩ := hK
  have hex_sep : ∀ m : ℕ, ∃ s : Finset X, s.card = m ∧ IsMetricSeparated (id : X → X) K 1 ε s := by
    intro m
    induction m with
    | zero => exact ⟨∅, Finset.card_empty, by simp [isMetricSeparated_iff]⟩
    | succ m ih =>
      obtain ⟨s, hcard, hs⟩ := ih
      obtain ⟨z, hzK, hz_far⟩ := Set.not_subset.mp (hnotcov (s : Set X) s.finite_toSet)
      have hdist : ∀ y ∈ s, ε ≤ dist z y := fun y hys ↦ by
        by_contra! hlt
        exact hz_far (Set.mem_iUnion₂.mpr ⟨y, hys, Metric.mem_ball.mpr hlt⟩)
      have hz_notMem : z ∉ s := fun hzs ↦ by
        have hle := hdist z hzs
        rw [dist_self] at hle
        exact hle.not_gt hε
      refine ⟨insert z s, by rw [Finset.card_insert_of_notMem hz_notMem, hcard], ?_⟩
      rw [isMetricSeparated_iff, Finset.coe_insert]
      refine ⟨Set.insert_subset hzK hs.1, fun a ha b hb hab ↦ ?_⟩
      rcases Set.mem_insert_iff.mp ha with rfl | has <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbs
      · exact absurd rfl hab
      · exact ⟨0, zero_lt_one, hdist b hbs⟩
      · exact ⟨0, zero_lt_one, by rw [dist_comm]; exact hdist a has⟩
      · exact hs.2 has hbs hab
  have hmax_top : ∀ n : ℕ, 1 ≤ n → metricSepMaxcard (id : X → X) K n ε = ⊤ := fun n hn ↦ by
    by_contra hne
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨s, hcard, hs⟩ := hex_sep (c + 1)
    have hs_n : IsMetricSeparated (id : X → X) K n ε s :=
      ⟨hs.1, fun x hx y hy hxy ↦ let ⟨k, hk, hd⟩ := hs.2 hx hy hxy; ⟨k, hk.trans_le hn, hd⟩⟩
    have hle : ((c + 1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) := by
      calc ((c + 1 : ℕ) : ℕ∞) = (s.card : ℕ∞) := by rw [hcard]
        _ ≤ metricSepMaxcard (id : X → X) K n ε := by
            rw [metricSepMaxcard_def]
            exact le_iSup₂ (f := fun (t : Finset X) (_ : IsMetricSeparated id K n ε t) ↦
              (t.card : ℕ∞)) s hs_n
        _ = c := hc.symm
    exact Nat.not_succ_le_self c (ENat.natCast_le_natCast.mp hle)
  have hscale_top : scaleEntropySep (id : X → X) K ε = ⊤ := by
    rw [scaleEntropySep_def]
    have hev : (⊤ : ℕ → ℝ≥0∞) ≤ᶠ[atTop] fun n ↦ (metricSepMaxcard (id : X → X) K n ε : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [hmax_top n hn]
    have hgr : expGrowthSup (fun n ↦ (metricSepMaxcard (id : X → X) K n ε : ℝ≥0∞)) = ⊤ :=
      top_unique (expGrowthSup_top ▸ expGrowthSup_eventually_monotone hev)
    simp [hgr]
  exact top_unique <| hscale_top ▸
    le_iSup₂ (f := fun η (_ : η ∈ Set.Ioi (0 : ℝ)) ↦ scaleEntropySep (id : X → X) K η) ε hε

/-- Exact characterization of entropy expansivity for the identity homeomorphism on an arbitrary
pseudometric space `X`: `Homeomorph.refl X` is entropy-expansive if and only if there is a uniform
radius `δ > 0` for which every closed `δ`-ball in `X` is totally bounded. -/
theorem isEntropyExpansive_refl_iff (X : Type*) [PseudoMetricSpace X] :
    IsEntropyExpansive (Homeomorph.refl X) ↔
      ∃ δ > 0, ∀ x : X, TotallyBounded (Metric.closedBall x δ) := by
  simp only [isEntropyExpansive_iff, isEntropyExpansiveWith_iff, twoSidedBowenClosedBall_refl]
  refine exists_congr fun δ ↦ ⟨fun ⟨hδ, hall⟩ ↦ ⟨hδ, fun x ↦ ?_⟩, fun ⟨hδ, htb⟩ ↦ ⟨hδ, fun x ↦ ?_⟩⟩
  · by_contra hnot
    have htop := sepSubsetEntropy_id_eq_top_of_not_totallyBounded hnot
    have hzero : sepSubsetEntropy (id : X → X) (Metric.closedBall x δ) = 0 := hall x
    exact ENNReal.top_ne_zero (htop.symm.trans hzero)
  · exact sepSubsetEntropy_eq_zero_of_isometry isometry_id (htb x)

/-- **Positive witness**: on any proper pseudometric space `X` (including every compact pseudometric
space such as `unitInterval`), the identity homeomorphism `Homeomorph.refl X` is
entropy-expansive. -/
theorem isEntropyExpansive_refl (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    IsEntropyExpansive (Homeomorph.refl X) :=
  (isEntropyExpansive_refl_iff X).mpr
    ⟨1, zero_lt_one, fun x ↦ (isCompact_closedBall x 1).totallyBounded⟩

end Witnesses

end PaperLib.Dynamics
