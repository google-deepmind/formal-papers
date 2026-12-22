module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.Normed.Module.FilledHull

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Outer Boundary Maximum Modulus Principle and Uniform Sup-Norms

This module develops the universe-polymorphic uniform supremum norm `Set.supNormOn` on subsets of
an arbitrary domain for maps into a normed additive commutative group, the outer boundary
`Complex.outerBoundary` of a planar set (defined as the frontier of its filled hull
`TauCeti.filledHull`), subharmonicity of `z ↦ ‖f z‖` and finite sums `z ↦ ∑ j ∈ s, ‖φ j z‖` for
holomorphic functions and complex polynomials, and the resulting **Outer Boundary Maximum Modulus
Principle** reducing uniform sup-norms on a compact set `K ⊆ ℂ` to `Complex.outerBoundary K`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Set.supNormOn`, `Set.supNormOn_def`, `Set.supNormOn_nonneg`, `Set.supNormOn_empty`,
  `Set.supNormOn_zero`, `Set.supNormOn_neg`, `Set.supNormOn_const`, `Set.supNormOn_congr`,
  `Set.supNormOn_finset_eq_sup'`, `Set.le_supNormOn`, `Set.supNormOn_le`,
  `Set.supNormOn_le_of_forall_mem`, `Set.supNormOn_le_iff`, `Set.supNormOn_mono`,
  `Set.supNormOn_union`, `Set.bddAbove_norm_image_of_isCompact`,
  `Set.exists_mem_norm_eq_supNormOn`, `Set.supNormOn_eq_zero_iff`, `Set.supNormOn_smul`,
  `Set.supNormOn_add_le`, `Set.supNormOn_sum_le`: uniform supremum norm
  `sSup ((fun x ↦ ‖f x‖) '' Y)` on subsets `Y : Set α` for `f : α → β` into a
  `NormedAddCommGroup β`, together with finite-set, union, compactness, homogeneity,
  subadditivity, and definiteness API.
* `Complex.outerBoundary`, `Complex.outerBoundary_def`, `Complex.outerBoundary_empty`,
  `Complex.outerBoundary_eq_frontier_compl`,
  `Complex.outerBoundary_eq_frontier_unboundedComponent`, `Complex.outerBoundary_subset`,
  `Complex.isCompact_outerBoundary`, `Complex.outerBoundary_nonempty`: the outer boundary
  `frontier (TauCeti.filledHull K)`, its identification with the frontier of the unbounded
  complementary component of `K`, and compactness/nonemptiness for compact `K`.
* `Complex.subharmonicOn_norm_of_differentiableOn`,
  `Complex.subharmonicOn_norm_of_differentiable`,
  `Complex.subharmonicOn_sum_norm_of_differentiableOn`,
  `Complex.subharmonicOn_sum_norm_of_differentiable`, `Complex.subharmonicOn_sum_norm_poly`:
  subharmonicity in the sense of `TauCeti.SubharmonicOn` for `‖f z‖` and finite sums
  `∑ j ∈ s, ‖φ j z‖` of holomorphic functions and polynomials.
* `Complex.supNormOn_eq_outerBoundary_of_subharmonicOn`,
  `Complex.supNormOn_eq_outerBoundary_of_diffContOnCl`,
  `Complex.supNormOn_eq_outerBoundary_of_differentiable`,
  `Complex.supNormOn_eval_eq_outerBoundary`, `Complex.supNormOn_sum_norm_eq_outerBoundary`,
  `Complex.supNormOn_sum_norm_eval_eq_outerBoundary`: the Outer Boundary Maximum Modulus
  Principle for subharmonic functions, holomorphic functions, complex polynomials, and finite
  sums of moduli of holomorphic functions and polynomials.
* `Complex.filledHull_closedBall`, `Complex.outerBoundary_closedBall`,
  `Complex.outerBoundary_sphere`, `Complex.filledHull_annulus`, `Complex.outerBoundary_annulus`,
  `Complex.notMem_outerBoundary_annulus_of_norm_eq`, `Complex.mem_annulus_notMem_outerBoundary`,
  `Complex.supNormOn_annulus_eq_outerBoundary`,
  `Complex.supNormOn_annulus_sum_norm_eq_outerBoundary`,
  `Complex.supNormOn_annulus_inv_ne_outerBoundary`, `Complex.not_subharmonicOn_neg_norm_sq`:
  concrete disk, circle, and annulus witnesses together with negative sharpness witnesses showing
  necessity of holomorphicity across the filled hull and subharmonicity.

## Source correspondence

Standard background: Steven G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed.,
AMS Chelsea Publishing, 2001; Thomas Ransford, *Potential Theory in the Complex Plane*, LMS
Student Texts 28, Cambridge University Press, 1995; Edward B. Saff and Vilmos Totik, *Logarithmic
Potentials with External Fields*, Springer, 1997.

## References

* Leokadia Bialas-Ciez, Dimitri Jordan Kenne, Alvise Sommariva, Marco Vianello, *Chebyshev
  admissible meshes and Lebesgue constants of complex polynomial projections*, arXiv:2311.06511
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Metric Set Filter Topology
open scoped Polynomial

/-! ### 1. Uniform Supremum Norm on Arbitrary Subsets -/

namespace Set

section SupNormOn

variable {α β : Type*} [NormedAddCommGroup β]

/-- The uniform supremum norm `sSup ((fun x ↦ ‖f x‖) '' Y)` of a map `f : α → β` on a subset
`Y : Set α`. Under Lean's real-number `sSup` convention, it equals `0` when `Y = ∅` or when
`‖f ·‖` is not bounded above on `Y`. -/
noncomputable def supNormOn (Y : Set α) (f : α → β) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' Y)

/-- Definitional formula for `Set.supNormOn`. -/
theorem supNormOn_def (Y : Set α) (f : α → β) :
    Y.supNormOn f = sSup ((fun x ↦ ‖f x‖) '' Y) := by rfl

/-- `Set.supNormOn` is always nonnegative. -/
theorem supNormOn_nonneg (Y : Set α) (f : α → β) : 0 ≤ Y.supNormOn f :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- On the empty set, `Set.supNormOn` vanishes. -/
@[simp, grind =]
theorem supNormOn_empty (f : α → β) : (∅ : Set α).supNormOn f = 0 := by
  simp [supNormOn]

/-- The uniform supremum norm of the zero function vanishes on any set. -/
@[simp, grind =]
theorem supNormOn_zero (Y : Set α) : Y.supNormOn (0 : α → β) = 0 := by
  refine le_antisymm ?_ (supNormOn_nonneg Y 0)
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · exact csSup_le (hY.image _) (by rintro _ ⟨_, _, rfl⟩; simp)

/-- Negating a function preserves `Set.supNormOn`. -/
@[simp, grind =]
theorem supNormOn_neg (Y : Set α) (f : α → β) : Y.supNormOn (-f) = Y.supNormOn f := by
  simp [supNormOn, Pi.neg_apply, norm_neg]

/-- On a nonempty set, `Set.supNormOn` of a constant function equals the norm of its value. -/
theorem supNormOn_const {Y : Set α} (hY : Y.Nonempty) (c : β) :
    Y.supNormOn (fun _ ↦ c) = ‖c‖ := by
  rw [supNormOn_def, hY.image_const, csSup_singleton]

/-- `Set.supNormOn Y f` depends only on the values of `f` on `Y`. -/
theorem supNormOn_congr {Y : Set α} {f g : α → β} (h : EqOn f g Y) :
    Y.supNormOn f = Y.supNormOn g := by
  simp only [supNormOn]
  exact congrArg sSup (Set.image_congr fun x hx ↦ congrArg norm (h hx))

/-- On the coercion of a nonempty `Finset`, `Set.supNormOn` coincides with `Finset.sup'`. -/
theorem supNormOn_finset_eq_sup' {Z : Finset α} (hZ : Z.Nonempty) (f : α → β) :
    (Z : Set α).supNormOn f = Z.sup' hZ (fun x ↦ ‖f x‖) :=
  (Z.sup'_eq_csSup_image hZ (fun x ↦ ‖f x‖)).symm

/-- Pointwise norm bound by `Set.supNormOn` when `‖f ·‖` is bounded above on `Y`. -/
theorem le_supNormOn {Y : Set α} {f : α → β}
    (hf : BddAbove ((fun x ↦ ‖f x‖) '' Y)) {x : α} (hx : x ∈ Y) :
    ‖f x‖ ≤ Y.supNormOn f :=
  le_csSup hf ⟨x, hx, rfl⟩

/-- Upper bound on `Set.supNormOn` on a nonempty set from a pointwise norm bound. -/
theorem supNormOn_le {Y : Set α} (hY : Y.Nonempty) {f : α → β} {M : ℝ}
    (hM : ∀ x ∈ Y, ‖f x‖ ≤ M) : Y.supNormOn f ≤ M :=
  csSup_le (hY.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Upper bound on `Set.supNormOn` on an arbitrary (possibly empty) subset from a nonnegative
pointwise norm bound. -/
theorem supNormOn_le_of_forall_mem {Y : Set α} {f : α → β} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Y, ‖f x‖ ≤ M) : Y.supNormOn f ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx) hM0

/-- Least-upper-bound characterization of `Y.supNormOn f ≤ M` on a nonempty set `Y` when `‖f ·‖`
is bounded above on `Y`. -/
theorem supNormOn_le_iff {Y : Set α} (hY : Y.Nonempty) {f : α → β}
    (hf : BddAbove ((fun x ↦ ‖f x‖) '' Y)) {M : ℝ} :
    Y.supNormOn f ≤ M ↔ ∀ x ∈ Y, ‖f x‖ ≤ M :=
  ⟨fun h _ hx ↦ (le_supNormOn hf hx).trans h, supNormOn_le hY⟩

/-- Monotonicity of `Set.supNormOn` with respect to set inclusion, assuming boundedness above on
the larger set. -/
theorem supNormOn_mono {X Y : Set α} {f : α → β} (hXY : X ⊆ Y)
    (hf : BddAbove ((fun x ↦ ‖f x‖) '' Y)) : X.supNormOn f ≤ Y.supNormOn f := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [supNormOn_nonneg Y f]
  · exact csSup_le_csSup hf (hX.image _) (Set.image_mono hXY)

/-- The uniform supremum norm on `X ∪ Y` equals `max (X.supNormOn f) (Y.supNormOn f)` whenever
`‖f ·‖` is bounded above on both `X` and `Y`. -/
theorem supNormOn_union {X Y : Set α} {f : α → β}
    (hX : BddAbove ((fun x ↦ ‖f x‖) '' X)) (hY : BddAbove ((fun x ↦ ‖f x‖) '' Y)) :
    (X ∪ Y).supNormOn f = max (X.supNormOn f) (Y.supNormOn f) := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp [max_eq_right (supNormOn_nonneg Y f)]
  · rcases Y.eq_empty_or_nonempty with rfl | hYne
    · simp [max_eq_left (supNormOn_nonneg X f)]
    · rw [supNormOn_def, image_union, csSup_union hX (hXne.image _) hY (hYne.image _)]
      rfl

/-- A continuous function on a compact subset of a topological space has bounded norm image. -/
theorem bddAbove_norm_image_of_isCompact [TopologicalSpace α] {Y : Set α} (hY : IsCompact Y)
    {f : α → β} (hf : ContinuousOn f Y) : BddAbove ((fun x ↦ ‖f x‖) '' Y) :=
  hY.bddAbove_image hf.norm

/-- Compactness attainment: a continuous function on a nonempty compact subset `Y` of a
topological space attains `Y.supNormOn f` at some point of `Y`. -/
theorem exists_mem_norm_eq_supNormOn [TopologicalSpace α] {Y : Set α} (hY : IsCompact Y)
    (hYne : Y.Nonempty) {f : α → β} (hf : ContinuousOn f Y) :
    ∃ x ∈ Y, ‖f x‖ = Y.supNormOn f := by
  obtain ⟨x₀, hx₀, hmax⟩ := hY.exists_isMaxOn hYne hf.norm
  have hbdd := bddAbove_norm_image_of_isCompact hY hf
  exact ⟨x₀, hx₀, le_antisymm (le_supNormOn hbdd hx₀)
    ((supNormOn_le_iff hYne hbdd).mpr fun x hx ↦ hmax hx)⟩

/-- Definiteness of `Set.supNormOn`: for a continuous function `f` on a compact set `Y`,
`Y.supNormOn f = 0` if and only if `f` vanishes identically on `Y`. -/
theorem supNormOn_eq_zero_iff [TopologicalSpace α] {Y : Set α} (hY : IsCompact Y) {f : α → β}
    (hf : ContinuousOn f Y) : Y.supNormOn f = 0 ↔ ∀ x ∈ Y, f x = 0 := by
  constructor
  · intro h x hx
    have hbdd := bddAbove_norm_image_of_isCompact hY hf
    exact norm_le_zero_iff.mp ((le_supNormOn hbdd hx).trans_eq h)
  · intro h
    refine le_antisymm ?_ (supNormOn_nonneg Y f)
    exact supNormOn_le_of_forall_mem le_rfl fun x hx ↦ by simp [h x hx]

/-- Positive homogeneity of `Set.supNormOn` under scalar multiplication. -/
@[simp, grind =]
theorem supNormOn_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 β] [NormSMulClass 𝕜 β]
    (Y : Set α) (c : 𝕜) (f : α → β) :
    Y.supNormOn (c • f) = ‖c‖ * Y.supNormOn f := by
  have himg : (fun x ↦ ‖(c • f) x‖) '' Y = (fun r : ℝ ↦ ‖c‖ * r) '' ((fun x ↦ ‖f x‖) '' Y) := by
    ext y
    simp only [Set.mem_image, Pi.smul_apply, norm_smul, exists_exists_and_eq_and]
  rw [supNormOn_def, himg, supNormOn_def]
  rcases (norm_nonneg c).eq_or_lt with hc0 | hcpos
  · rw [← hc0, zero_mul]
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · simp
    · have hconst : (fun r : ℝ ↦ (0 : ℝ) * r) '' ((fun x ↦ ‖f x‖) '' Y) = {0} := by
        ext y
        simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl
          obtain ⟨x₀, hx₀⟩ := hY
          exact ⟨‖f x₀‖, ⟨x₀, hx₀, rfl⟩, rfl⟩
      rw [hconst, csSup_singleton]
  · set S : Set ℝ := (fun x ↦ ‖f x‖) '' Y
    by_cases hS_ne : S.Nonempty
    · by_cases hS_bdd : BddAbove S
      · have hmul_bdd : BddAbove ((fun r : ℝ ↦ ‖c‖ * r) '' S) := by
          obtain ⟨M, hM⟩ := hS_bdd
          exact ⟨‖c‖ * M, by
            rintro _ ⟨r, hr, rfl⟩
            exact mul_le_mul_of_nonneg_left (hM hr) hcpos.le⟩
        refine le_antisymm ?_ ?_
        · refine csSup_le (hS_ne.image _) ?_
          rintro _ ⟨r, hr, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd hr) hcpos.le
        · rw [← le_div_iff₀' hcpos]
          refine csSup_le hS_ne fun r hr ↦ ?_
          rw [le_div_iff₀' hcpos]
          exact le_csSup hmul_bdd ⟨r, hr, rfl⟩
      · have hnot : ¬ BddAbove ((fun r : ℝ ↦ ‖c‖ * r) '' S) := by
          rintro ⟨M, hM⟩
          refine hS_bdd ⟨M / ‖c‖, fun r hr ↦ ?_⟩
          exact (le_div_iff₀' hcpos).mpr (hM ⟨r, hr, rfl⟩)
        rw [Real.sSup_of_not_bddAbove hS_bdd, Real.sSup_of_not_bddAbove hnot, mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
      simp [hS_ne]

/-- Triangle inequality (subadditivity) for `Set.supNormOn` on sets where both summands have
bounded norm image. -/
theorem supNormOn_add_le {Y : Set α} {f g : α → β}
    (hf : BddAbove ((fun x ↦ ‖f x‖) '' Y)) (hg : BddAbove ((fun x ↦ ‖g x‖) '' Y)) :
    Y.supNormOn (f + g) ≤ Y.supNormOn f + Y.supNormOn g := by
  refine supNormOn_le_of_forall_mem (add_nonneg (supNormOn_nonneg Y f) (supNormOn_nonneg Y g))
    fun x hx ↦ ?_
  exact (norm_add_le (f x) (g x)).trans (add_le_add (le_supNormOn hf hx) (le_supNormOn hg hx))

/-- Finite-sum triangle inequality for `Set.supNormOn` when every summand has bounded norm image
on `Y`. -/
theorem supNormOn_sum_le {ι : Type*} {Y : Set α} {s : Finset ι} {f : ι → α → β}
    (hf : ∀ i ∈ s, BddAbove ((fun x ↦ ‖f i x‖) '' Y)) :
    Y.supNormOn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Y.supNormOn (f i) := by
  refine supNormOn_le_of_forall_mem (Finset.sum_nonneg fun i _ ↦ supNormOn_nonneg Y (f i))
    fun x hx ↦ ?_
  rw [Finset.sum_apply]
  exact (norm_sum_le s fun i ↦ f i x).trans
    (Finset.sum_le_sum fun i hi ↦ le_supNormOn (hf i hi) hx)

end SupNormOn

end Set

/-! ### 2. Outer Boundary of Planar Sets -/

namespace Complex

section OuterBoundary

/-- The **outer boundary** of a set `K ⊆ ℂ`, defined as `frontier (TauCeti.filledHull K)`. For a
compact set `K`, this is the boundary of the unbounded connected component of `Kᶜ`. -/
noncomputable def outerBoundary (K : Set ℂ) : Set ℂ :=
  frontier (TauCeti.filledHull K)

/-- Definitional formula for `Complex.outerBoundary`. -/
theorem outerBoundary_def (K : Set ℂ) :
    outerBoundary K = frontier (TauCeti.filledHull K) := by rfl

/-- The outer boundary of the empty set is empty. -/
@[simp, grind =]
theorem outerBoundary_empty : outerBoundary ∅ = ∅ := by
  rw [outerBoundary_def, TauCeti.filledHull_empty, frontier_empty]

/-- The outer boundary of `K` equals the frontier of `(TauCeti.filledHull K)ᶜ`. -/
theorem outerBoundary_eq_frontier_compl (K : Set ℂ) :
    outerBoundary K = frontier (TauCeti.filledHull K)ᶜ :=
  (frontier_compl (TauCeti.filledHull K)).symm

/-- For a bounded set `K ⊆ ℂ` and any point `z ∉ TauCeti.filledHull K`, `Complex.outerBoundary K`
equals the frontier of the unbounded complementary component `connectedComponentIn Kᶜ z`. -/
theorem outerBoundary_eq_frontier_unboundedComponent {K : Set ℂ} (hK : IsBounded K)
    {z : ℂ} (hz : z ∉ TauCeti.filledHull K) :
    outerBoundary K = frontier (connectedComponentIn Kᶜ z) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  rw [outerBoundary_eq_frontier_compl,
    TauCeti.compl_filledHull_eq_connectedComponentIn hrank hK hz]

/-- The outer boundary of a closed set `K ⊆ ℂ` is contained in `K`. -/
theorem outerBoundary_subset {K : Set ℂ} (hK : IsClosed K) : outerBoundary K ⊆ K := by
  intro z hz
  have hzH : z ∈ TauCeti.filledHull K := hK.isClosed_filledHull.frontier_subset hz
  by_contra hzK
  have hopen : IsOpen (TauCeti.filledHull K \ K) := hK.isOpen_filledHull_sdiff
  have hzint : z ∈ interior (TauCeti.filledHull K) :=
    interior_maximal sdiff_subset hopen ⟨hzH, hzK⟩
  exact hz.2 hzint

/-- The outer boundary of a compact set `K ⊆ ℂ` is compact. -/
theorem isCompact_outerBoundary {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (outerBoundary K) :=
  hK.of_isClosed_subset isClosed_frontier (outerBoundary_subset hK.isClosed)

/-- The outer boundary of a nonempty compact set `K ⊆ ℂ` is nonempty. -/
theorem outerBoundary_nonempty {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) :
    (outerBoundary K).Nonempty := by
  rw [outerBoundary_def, nonempty_frontier_iff]
  refine ⟨hKne.mono TauCeti.subset_filledHull, ?_⟩
  obtain ⟨z, hz⟩ := TauCeti.nonempty_compl_filledHull hK.isBounded
  intro huniv
  rw [huniv] at hz
  exact hz (mem_univ z)

end OuterBoundary

/-! ### 3. Subharmonicity and Outer Boundary Maximum Modulus Principle -/

section Subharmonicity

private lemma eventually_le_setAverage_norm_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {x : ℂ} (hx : x ∈ U) :
    ∀ᶠ r in 𝓝[>] 0, ‖f x‖ ≤ ⨍ y in ball x r, ‖f y‖ := by
  have hharm : InnerProductSpace.HarmonicOnNhd f U := fun z hz ↦
    (hf.analyticOnNhd hU z hz).harmonicAt
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  have hmean := (hharm.mono hrU).setIntegral_ball_eq (μ := MeasureTheory.volume)
  have hpos : 0 < MeasureTheory.volume.real (ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume x hr.1).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hnorm : MeasureTheory.volume.real (ball x r) * ‖f x‖ ≤
      ∫ y in ball x r, ‖f y‖ := by
    calc MeasureTheory.volume.real (ball x r) * ‖f x‖
        = ‖MeasureTheory.volume.real (ball x r) • f x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ = ‖∫ y in ball x r, f y‖ := by rw [← hmean]
      _ ≤ ∫ y in ball x r, ‖f y‖ := MeasureTheory.norm_integral_le_integral_norm _
  rw [MeasureTheory.setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact hnorm

/-- The modulus `z ↦ ‖f z‖` of a function holomorphic on an open set `U ⊆ ℂ` is subharmonic
on `U` in the sense of `TauCeti.SubharmonicOn`. -/
theorem subharmonicOn_norm_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : TauCeti.SubharmonicOn (fun z ↦ ‖f z‖) U :=
  ⟨hf.continuousOn.norm, fun _ hx ↦
    (eventually_le_setAverage_norm_of_differentiableOn hU hf hx).frequently⟩

/-- The modulus `z ↦ ‖f z‖` of an entire differentiable function `f : ℂ → ℂ` is subharmonic on
every subset `U ⊆ ℂ`. -/
theorem subharmonicOn_norm_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (U : Set ℂ) : TauCeti.SubharmonicOn (fun z ↦ ‖f z‖) U :=
  (subharmonicOn_norm_of_differentiableOn isOpen_univ hf.differentiableOn).mono (subset_univ U)

/-- A finite sum `z ↦ ∑ j ∈ s, ‖φ j z‖` of moduli of functions holomorphic on an open set
`U ⊆ ℂ` is subharmonic on `U` in the sense of `TauCeti.SubharmonicOn`. -/
theorem subharmonicOn_sum_norm_of_differentiableOn {ι : Type*} {s : Finset ι}
    {φ : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : ∀ j ∈ s, DifferentiableOn ℂ (φ j) U) :
    TauCeti.SubharmonicOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖) U := by
  refine ⟨continuousOn_finsetSum s fun j hj ↦ (hφ j hj).continuousOn.norm, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hall : ∀ᶠ r in 𝓝[>] 0, ∀ j ∈ s, ‖φ j x‖ ≤ ⨍ y in ball x r, ‖φ j y‖ :=
    (Filter.eventually_all_finset s).mpr fun j hj ↦
      eventually_le_setAverage_norm_of_differentiableOn hU (hφ j hj) hx
  refine (hall.and (Ioo_mem_nhdsGT hε)).frequently.mono fun r ⟨hjr, hrε⟩ ↦ ?_
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hrε.2.le).trans hεU
  have hint : ∀ j ∈ s, MeasureTheory.IntegrableOn (fun y ↦ ‖φ j y‖) (ball x r) := fun j hj ↦
    (((hφ j hj).continuousOn.norm.mono hrU).integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hsum_avg : ∑ j ∈ s, ⨍ y in ball x r, ‖φ j y‖ =
      ⨍ y in ball x r, ∑ j ∈ s, ‖φ j y‖ := by
    simpa only [Finset.sum_apply] using (MeasureTheory.setAverage_fun_finsetSum hint).symm
  calc ∑ j ∈ s, ‖φ j x‖
      ≤ ∑ j ∈ s, ⨍ y in ball x r, ‖φ j y‖ := Finset.sum_le_sum hjr
    _ = ⨍ y in ball x r, ∑ j ∈ s, ‖φ j y‖ := hsum_avg

/-- A finite sum `z ↦ ∑ j ∈ s, ‖φ j z‖` of moduli of entire differentiable functions `ℂ → ℂ`
is subharmonic on every subset `U ⊆ ℂ`. -/
theorem subharmonicOn_sum_norm_of_differentiable {ι : Type*} (s : Finset ι)
    (φ : ι → ℂ → ℂ) (hφ : ∀ j ∈ s, Differentiable ℂ (φ j)) (U : Set ℂ) :
    TauCeti.SubharmonicOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖) U :=
  (subharmonicOn_sum_norm_of_differentiableOn isOpen_univ
    fun j hj ↦ (hφ j hj).differentiableOn).mono (subset_univ U)

/-- A finite sum `z ↦ ∑ j ∈ s, ‖(p j).eval z‖` of moduli of complex polynomials is subharmonic
on every subset `U ⊆ ℂ`. -/
theorem subharmonicOn_sum_norm_poly {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) (U : Set ℂ) :
    TauCeti.SubharmonicOn (fun z ↦ ∑ j ∈ s, ‖(p j).eval z‖) U :=
  subharmonicOn_sum_norm_of_differentiable s (fun j ↦ (p j).eval)
    (fun j _ ↦ (p j).differentiable) U

end Subharmonicity

section OuterBoundaryMaxModulus

/-- **Outer Boundary Maximum Principle for Subharmonic Functions**: if `K ⊆ ℂ` is compact and
nonempty, and `u : ℂ → ℝ` is nonnegative on `K`, continuous on `TauCeti.filledHull K`, and
subharmonic on `interior (TauCeti.filledHull K)`, then
`K.supNormOn u = (outerBoundary K).supNormOn u`. -/
theorem supNormOn_eq_outerBoundary_of_subharmonicOn {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) {u : ℂ → ℝ} (hu_nn : ∀ z ∈ K, 0 ≤ u z)
    (hu_cont : ContinuousOn u (TauCeti.filledHull K))
    (hu_sub : TauCeti.SubharmonicOn u (interior (TauCeti.filledHull K))) :
    K.supNormOn u = (outerBoundary K).supNormOn u := by
  have hbddK : BddAbove ((fun z ↦ ‖u z‖) '' K) :=
    bddAbove_norm_image_of_isCompact hK (hu_cont.mono TauCeti.subset_filledHull)
  have hle₁ : (outerBoundary K).supNormOn u ≤ K.supNormOn u :=
    supNormOn_mono (outerBoundary_subset hK.isClosed) hbddK
  set H : Set ℂ := TauCeti.filledHull K
  have hH_closed : IsClosed H := hK.isClosed.isClosed_filledHull
  have hH_bdd : IsBounded H := TauCeti.isBounded_filledHull.mpr hK.isBounded
  have hcl_sub : closure (interior H) ⊆ H := closure_minimal interior_subset hH_closed
  have hbdd_out : BddAbove ((fun z ↦ ‖u z‖) '' outerBoundary K) :=
    bddAbove_norm_image_of_isCompact (isCompact_outerBoundary hK)
      (hu_cont.mono hH_closed.frontier_subset)
  set M : ℝ := (outerBoundary K).supNormOn u
  have hle_out : ∀ w ∈ outerBoundary K, u w ≤ M := fun w hw ↦
    (Real.le_norm_self (u w)).trans (le_supNormOn hbdd_out hw)
  have hle_cl : ∀ z ∈ closure (interior H), u z ≤ M :=
    hu_sub.le_of_le_frontier isOpen_interior (hH_bdd.subset interior_subset)
      (hu_cont.mono hcl_sub) (InnerProductSpace.harmonicOnNhd_const M) continuousOn_const
      fun w hw ↦ hle_out w (frontier_interior_subset hw)
  have hle₂ : K.supNormOn u ≤ M := by
    refine supNormOn_le hKne fun z hzK ↦ ?_
    rw [Real.norm_of_nonneg (hu_nn z hzK)]
    have hzH : z ∈ interior H ∪ frontier H := by
      rw [← closure_eq_interior_union_frontier, hH_closed.closure_eq]
      exact TauCeti.subset_filledHull hzK
    rcases hzH with hz_int | hz_fr
    · exact hle_cl z (subset_closure hz_int)
    · exact hle_out z hz_fr
  exact le_antisymm hle₂ hle₁

/-- **Outer Boundary Maximum Modulus Principle** for functions continuous on compact nonempty
`K ⊆ ℂ` and `DiffContOnCl` on `interior (TauCeti.filledHull K)`. -/
theorem supNormOn_eq_outerBoundary_of_diffContOnCl {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℂ β] {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {f : ℂ → β}
    (hfc : ContinuousOn f K) (hfd : DiffContOnCl ℂ f (interior (TauCeti.filledHull K))) :
    K.supNormOn f = (outerBoundary K).supNormOn f := by
  have hbddK : BddAbove ((fun z ↦ ‖f z‖) '' K) :=
    bddAbove_norm_image_of_isCompact hK hfc
  have hle₁ : (outerBoundary K).supNormOn f ≤ K.supNormOn f :=
    supNormOn_mono (outerBoundary_subset hK.isClosed) hbddK
  set H : Set ℂ := TauCeti.filledHull K
  have hH_closed : IsClosed H := hK.isClosed.isClosed_filledHull
  have hH_bdd : IsBounded H := TauCeti.isBounded_filledHull.mpr hK.isBounded
  have hbdd_out : BddAbove ((fun z ↦ ‖f z‖) '' outerBoundary K) :=
    bddAbove_norm_image_of_isCompact (isCompact_outerBoundary hK)
      (hfc.mono (outerBoundary_subset hK.isClosed))
  set M : ℝ := (outerBoundary K).supNormOn f
  have hle₂ : K.supNormOn f ≤ M := by
    refine supNormOn_le hKne fun z hzK ↦ ?_
    have hzH : z ∈ interior H ∪ frontier H := by
      rw [← closure_eq_interior_union_frontier, hH_closed.closure_eq]
      exact TauCeti.subset_filledHull hzK
    rcases hzH with hz_int | hz_fr
    · refine norm_le_of_forall_mem_frontier_norm_le (hH_bdd.subset interior_subset) hfd
        (fun w hw ↦ le_supNormOn hbdd_out (frontier_interior_subset hw))
        (subset_closure hz_int)
    · exact le_supNormOn hbdd_out hz_fr
  exact le_antisymm hle₂ hle₁

/-- **Outer Boundary Maximum Modulus Principle** for globally complex-differentiable functions on
compact nonempty `K ⊆ ℂ`. -/
theorem supNormOn_eq_outerBoundary_of_differentiable {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℂ β] {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {f : ℂ → β}
    (hf : Differentiable ℂ f) :
    K.supNormOn f = (outerBoundary K).supNormOn f :=
  supNormOn_eq_outerBoundary_of_diffContOnCl hK hKne hf.continuous.continuousOn hf.diffContOnCl

/-- **Outer Boundary Maximum Modulus Principle for Complex Polynomials**: for compact nonempty
`K ⊆ ℂ` and `p : ℂ[X]`, `K.supNormOn p.eval = (outerBoundary K).supNormOn p.eval`. -/
theorem supNormOn_eval_eq_outerBoundary {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (p : ℂ[X]) :
    K.supNormOn p.eval = (outerBoundary K).supNormOn p.eval :=
  supNormOn_eq_outerBoundary_of_differentiable hK hKne p.differentiable

/-- **Outer Boundary Maximum Principle for Finite Sums of Moduli of Holomorphic Functions**:
for compact nonempty `K ⊆ ℂ`, `s : Finset ι`, and `φ : ι → ℂ → ℂ` differentiable on `ℂ`,
`K.supNormOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖) =
(outerBoundary K).supNormOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖)`. -/
theorem supNormOn_sum_norm_eq_outerBoundary {ι : Type*} {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) (s : Finset ι) (φ : ι → ℂ → ℂ)
    (hφ : ∀ j ∈ s, Differentiable ℂ (φ j)) :
    K.supNormOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖) =
      (outerBoundary K).supNormOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖) :=
  supNormOn_eq_outerBoundary_of_subharmonicOn hK hKne
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (continuous_finsetSum s fun j hj ↦ (hφ j hj).continuous.norm).continuousOn
    (subharmonicOn_sum_norm_of_differentiable s φ hφ (interior (TauCeti.filledHull K)))

/-- **Outer Boundary Maximum Principle for Finite Sums of Moduli of Polynomials**:
for compact nonempty `K ⊆ ℂ`, `s : Finset ι`, and `p : ι → ℂ[X]`,
`K.supNormOn (fun z ↦ ∑ j ∈ s, ‖(p j).eval z‖) =
(outerBoundary K).supNormOn (fun z ↦ ∑ j ∈ s, ‖(p j).eval z‖)`. -/
theorem supNormOn_sum_norm_eval_eq_outerBoundary {ι : Type*} {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) (s : Finset ι) (p : ι → ℂ[X]) :
    K.supNormOn (fun z ↦ ∑ j ∈ s, ‖(p j).eval z‖) =
      (outerBoundary K).supNormOn (fun z ↦ ∑ j ∈ s, ‖(p j).eval z‖) :=
  supNormOn_sum_norm_eq_outerBoundary hK hKne s (fun j ↦ (p j).eval)
    fun j _ ↦ (p j).differentiable

end OuterBoundaryMaxModulus

/-! ### 4. Concrete Disk, Circle, and Annulus Witnesses -/

section Witnesses

/-- The filled hull of a closed disk `Metric.closedBall c r` in `ℂ` is itself. -/
theorem filledHull_closedBall (c : ℂ) (r : ℝ) :
    TauCeti.filledHull (closedBall c r) = closedBall c r := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  refine TauCeti.filledHull_eq_self
    (TauCeti.isPathConnected_compl_closedBall hrank c r).isConnected.isPreconnected ?_
  intro hbdd
  exact NormedSpace.unbounded_univ ℝ ℂ
    (union_compl_self (closedBall c r) ▸ isBounded_closedBall.union hbdd)

/-- The outer boundary of a closed disk `Metric.closedBall c r` in `ℂ` is the boundary circle
`Metric.sphere c r`. -/
@[simp, grind =]
theorem outerBoundary_closedBall (c : ℂ) (r : ℝ) :
    outerBoundary (closedBall c r) = sphere c r := by
  rw [outerBoundary_def, filledHull_closedBall, frontier_closedBall' c r]

/-- The outer boundary of a circle `Metric.sphere c r` in `ℂ` is `Metric.sphere c r`. -/
@[simp, grind =]
theorem outerBoundary_sphere (c : ℂ) (r : ℝ) :
    outerBoundary (sphere c r) = sphere c r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [outerBoundary_def, TauCeti.filledHull_sphere c hr, frontier_closedBall' c r]
  · have hemp : sphere c r = ∅ := sphere_eq_empty_of_neg hr
    rw [hemp, outerBoundary_empty]

/-- The filled hull of the closed annulus `{z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}` for `0 ≤ r ≤ R` is
the closed disk `Metric.closedBall 0 R`. -/
theorem filledHull_annulus {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    TauCeti.filledHull {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} = closedBall 0 R := by
  have hR : 0 ≤ R := hr.trans hrR
  have hsphere_sub : sphere (0 : ℂ) R ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz.symm ▸ hrR, hz.le⟩
  have hsub_ball : {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} ⊆ closedBall (0 : ℂ) R := fun z hz ↦
    mem_closedBall_zero_iff.mpr hz.2
  refine Subset.antisymm ?_ ?_
  · exact (TauCeti.filledHull_mono hsub_ball).trans_eq (filledHull_closedBall 0 R)
  · rw [← TauCeti.filledHull_sphere (0 : ℂ) hR]
    exact TauCeti.filledHull_mono hsphere_sub

/-- The outer boundary of the closed annulus `{z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}` for `0 ≤ r ≤ R` is
the outer circle `Metric.sphere 0 R`. -/
theorem outerBoundary_annulus {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    outerBoundary {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} = sphere 0 R := by
  rw [outerBoundary_def, filledHull_annulus hr hrR, frontier_closedBall' 0 R]

/-- No point of the inner circle `‖z‖ = r` belongs to the outer boundary of the annulus
`{w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R}` when `0 ≤ r < R`. -/
theorem notMem_outerBoundary_annulus_of_norm_eq {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {z : ℂ} (hz : ‖z‖ = r) : z ∉ outerBoundary {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
  rw [outerBoundary_annulus hr hrR.le, mem_sphere_zero_iff_norm]
  linarith

/-- Non-vacuous annulus separation witness: for `0 < r < R`, the point `(r : ℂ)` lies in the
annulus `{w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R}` (on the inner circle) and does not lie in its outer
boundary. -/
theorem mem_annulus_notMem_outerBoundary {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (r : ℂ) ∈ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} ∧
      (r : ℂ) ∉ outerBoundary {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact ⟨⟨hnorm.ge, hnorm.le.trans hrR.le⟩,
    notMem_outerBoundary_annulus_of_norm_eq hr.le hrR hnorm⟩

private lemma isCompact_annulus (r R : ℝ) :
    IsCompact {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ (fun z hz ↦
    mem_closedBall_zero_iff.mpr hz.2)
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

private lemma nonempty_annulus {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}.Nonempty :=
  ⟨(R : ℂ), by
    have hR : 0 ≤ R := hr.trans hrR
    rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hR]
    exact ⟨hrR, le_rfl⟩⟩

/-- On the closed annulus `0 < r < R`, the uniform sup-norm of any globally holomorphic function
equals its uniform sup-norm on the outer boundary (which is just the outer circle `‖z‖ = R`). -/
theorem supNormOn_annulus_eq_outerBoundary {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℂ β] {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → β}
    (hf : Differentiable ℂ f) :
    Set.supNormOn {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} f =
      (outerBoundary {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}).supNormOn f :=
  supNormOn_eq_outerBoundary_of_differentiable (isCompact_annulus r R)
    (nonempty_annulus hr.le hrR.le) hf

/-- On the closed annulus `0 < r < R`, the uniform sup-norm of any finite sum
`∑ j ∈ s, ‖φ j z‖` of moduli of globally holomorphic functions equals its uniform sup-norm on the
outer boundary. -/
theorem supNormOn_annulus_sum_norm_eq_outerBoundary {ι : Type*} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (s : Finset ι) (φ : ι → ℂ → ℂ) (hφ : ∀ j ∈ s, Differentiable ℂ (φ j)) :
    Set.supNormOn {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} (fun z ↦ ∑ j ∈ s, ‖φ j z‖) =
      (outerBoundary {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}).supNormOn (fun z ↦ ∑ j ∈ s, ‖φ j z‖) :=
  supNormOn_sum_norm_eq_outerBoundary (isCompact_annulus r R)
    (nonempty_annulus hr.le hrR.le) s φ hφ

/-- Sharpness witness: on the annulus `{z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}`, the function `z ↦ z⁻¹`
is holomorphic on the annulus itself (and continuous on it) but fails to be holomorphic across the
hole `ball 0 1`, and its uniform sup-norm on the annulus (`1`) strictly differs from its uniform
sup-norm on the outer boundary `sphere 0 2` (`1 / 2`). -/
theorem supNormOn_annulus_inv_ne_outerBoundary :
    Set.supNormOn {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} (fun z : ℂ ↦ z⁻¹) ≠
      (outerBoundary {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}).supNormOn (fun z : ℂ ↦ z⁻¹) := by
  have h1 : Set.supNormOn {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} (fun z : ℂ ↦ z⁻¹) = 1 := by
    refine le_antisymm ?_ ?_
    · refine supNormOn_le (nonempty_annulus (by norm_num) (by norm_num)) fun z hz ↦ ?_
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz.1
    · have hbdd : BddAbove ((fun z ↦ ‖z⁻¹‖) '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hz.1
      have hmem : (1 : ℂ) ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by norm_num
      simpa using le_supNormOn hbdd hmem
  have h2 :
      (outerBoundary {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}).supNormOn (fun z : ℂ ↦ z⁻¹) = 1 / 2 := by
    rw [outerBoundary_annulus (by norm_num) (by norm_num)]
    refine le_antisymm ?_ ?_
    · refine supNormOn_le (NormedSpace.sphere_nonempty.mpr (by norm_num)) fun z hz ↦ ?_
      rw [mem_sphere_zero_iff_norm] at hz
      rw [norm_inv, hz]
      norm_num
    · have hbdd : BddAbove ((fun z ↦ ‖z⁻¹‖) '' sphere (0 : ℂ) 2) := by
        refine ⟨1 / 2, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        dsimp only
        rw [norm_inv, hz]
        norm_num
      have hmem : (2 : ℂ) ∈ sphere (0 : ℂ) 2 := by simp
      simpa using le_supNormOn hbdd hmem
  rw [h1, h2]
  norm_num

/-- Negative subharmonicity witness: `z ↦ -‖z‖ ^ 2` fails `TauCeti.SubharmonicOn` on every
nonempty open set `U ⊆ ℂ`. -/
theorem not_subharmonicOn_neg_norm_sq {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) :
    ¬ TauCeti.SubharmonicOn (fun z : ℂ ↦ -‖z‖ ^ 2) U := by
  intro hsub
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz₀)
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρU : closedBall z₀ ρ ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  let h : ℂ → ℝ := fun z ↦ -ρ ^ 2 + ‖z₀‖ ^ 2 - 2 * (z * starRingEnd ℂ z₀).re
  have hharm : InnerProductSpace.HarmonicOnNhd h (ball z₀ ρ) := by
    have hlin : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((‖z₀‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) -
        2 * (z * starRingEnd ℂ z₀)) (ball z₀ ρ) := fun z _ ↦
      analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.mul analyticAt_const))
    have hre : InnerProductSpace.HarmonicOnNhd
        (fun z : ℂ ↦ (((‖z₀‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) - 2 * (z * starRingEnd ℂ z₀)).re)
        (ball z₀ ρ) := fun z hz ↦ (hlin z hz).harmonicAt_re
    convert hre using 1
    ext z
    simp only [h, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have hle_sph : ∀ z ∈ sphere z₀ ρ, -‖z‖ ^ 2 ≤ h z := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hsq : ‖z - z₀‖ ^ 2 = ρ ^ 2 := by rw [hz]
    have hexp : ‖z - z₀‖ ^ 2 = ‖z‖ ^ 2 + ‖z₀‖ ^ 2 - 2 * (z * starRingEnd ℂ z₀).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    dsimp only [h]
    linarith
  have hle_ball := (hsub.mono (ball_subset_closedBall.trans hρU)).le_of_le_sphere
    (continuous_norm.pow 2).neg.continuousOn hharm (by fun_prop) hle_sph z₀
    (mem_closedBall_self hρ.le)
  have hz₀_re : (z₀ * starRingEnd ℂ z₀).re = ‖z₀‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  dsimp only [h] at hle_ball
  rw [hz₀_re] at hle_ball
  nlinarith [sq_pos_of_pos hρ]

end Witnesses

end Complex
