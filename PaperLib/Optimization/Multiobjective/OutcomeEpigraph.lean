module

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact

/-!
# Outcome Epigraphs, Normal Sets, and Boundary Attainment in Multiobjective Optimization

This module develops orthant-normal sets in the objective space `ι → ℝ`, automatic isotonicity of
continuous strictly dominance-monotone functions on upper (reverse-normal / free-disposal) sets,
the algebraic and topological boundary structure of the outcome epigraph `Multiobjective.upperImage`
(`J '' S + Set.Ici 0`), and Tuy-type boundary attainment and optimal-set equivalence under standard
Lean axioms:

- **Nonnegative orthant and orthant-normal sets**: closedness of `Set.Ici (0 : ι → ℝ)`
  (`isClosed_Ici_zero`), `IsNormalInNonneg` (downward-closed subsets truncated at the nonnegative
  orthant in monotonic optimization), origin-anchored box normality `isNormalInNonneg_Icc_zero`,
  shifted-box downward closure `mem_Icc_of_le`, positive-lower-bound failure
  `not_isNormalInNonneg_Icc_of_pos`, and emptiness of untruncated lower sets inside `Set.Ici 0`
  (`eq_empty_of_subset_Ici_zero_of_isLowerSet`).
- **Strict dominance monotonicity and automatic isotonicity**: `IsStrictlyMonotoneDomOn`,
  coordinate evaluation `isStrictlyMonotoneDomOn_eval`, failure on constant maps
  `not_isStrictlyMonotoneDomOn_const`, and `IsStrictlyMonotoneDomOn.monotoneOn_of_continuousOn`,
  establishing that every continuous strictly dominance-monotone real-valued function on an upper
  set `IsUpperSet H` is automatically monotone with respect to the componentwise product order.
- **Outcome epigraph structure and boundary characterization**: reduction to image sets
  `upperImage_eq_upperImage_image`, upper-set property `isUpperSet_upperImage`, idempotence
  `upperImage_id_idem`, Minkowski-sum representations `upperImage_id_eq_add` and
  `upperImage_eq_image_add`, closedness `isClosed_upperImage_id_of_isCompact` and
  `isClosed_upperImage_of_isCompact`, weak-Pareto trace identities
  `weakParetoSet_upperImage_id_inter` and `weakParetoSet_upperImage_inter_image`, boundary
  inclusion `weakParetoSet_subset_frontier`, boundary identity
  `frontier_eq_weakParetoSet_of_isClosed_isUpperSet` for closed upper sets over finite index types,
  and the open-ray sharpness counterexample `not_isClosed_upperImage_Ioi`.
- **Boundary attainment and optimal-solution-set equivalence**: diagonal-ray boundary projection
  `exists_mem_weakParetoSet_le_of_isClosed_isUpperSet`, equality of global minimizer sets over
  `weakParetoSet H id ∩ Q` and `H ∩ Q` for orthant-normal sets
  (`minSet_weakParetoSet_inter_eq_of_isNormalInNonneg`) and untruncated lower sets
  (`minSet_weakParetoSet_inter_eq_of_isLowerSet`), and compact dominance descent to the Pareto and
  weak Pareto sets (`exists_mem_paretoSet_le_of_isCompact` and
  `exists_mem_weakParetoSet_le_of_isCompact`).

## References

- Dinh The Luc (1989), *Theory of Vector Optimization*, Lecture Notes in Economics and
  Mathematical Systems, vol. 319, Springer.
- Hoang Tuy (2000), *Monotonic optimization: Problems and solution approaches*, SIAM Journal on
  Optimization 11(2), 464–494.
- Nguyen Thi Bach Kim and Tran Ngoc Thang (2013), *Optimization over the efficient set of a
  bicriteria convex programming problem*, Pacific Journal of Optimization 9(1), 103–115.
* Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang, *A Hyper-Transformer model for Controllable
  Pareto Front Learning with Split Feasibility Constraints*, arXiv:2402.05955 (2024) (source
  licensed under CC BY 4.0).

## Main declarations

- `Multiobjective.isClosed_Ici_zero`, `Multiobjective.IsNormalInNonneg`,
  `Multiobjective.isNormalInNonneg_Icc_zero`, `Multiobjective.mem_Icc_of_le`,
  `Multiobjective.not_isNormalInNonneg_Icc_of_pos`,
  `Multiobjective.eq_empty_of_subset_Ici_zero_of_isLowerSet`.
- `Multiobjective.IsStrictlyMonotoneDomOn`, `Multiobjective.isStrictlyMonotoneDomOn_eval`,
  `Multiobjective.not_isStrictlyMonotoneDomOn_const`,
  `Multiobjective.IsStrictlyMonotoneDomOn.monotoneOn_of_continuousOn`.
- `Multiobjective.subset_upperImage_id`, `Multiobjective.upperImage_eq_upperImage_image`,
  `Multiobjective.isUpperSet_upperImage`, `Multiobjective.upperImage_id_idem`,
  `Multiobjective.upperImage_subset_Ici_zero`, `Multiobjective.upperImage_id_subset_Ici_zero`,
  `Multiobjective.upperImage_id_eq_add`, `Multiobjective.upperImage_eq_image_add`,
  `Multiobjective.isClosed_upperImage_id_of_isCompact`,
  `Multiobjective.isClosed_upperImage_of_isCompact`,
  `Multiobjective.weakParetoSet_image_id`, `Multiobjective.weakParetoSet_upperImage_id_inter`,
  `Multiobjective.weakParetoSet_upperImage_inter_image`,
  `Multiobjective.weakParetoSet_subset_frontier`,
  `Multiobjective.frontier_eq_weakParetoSet_of_isClosed_isUpperSet`,
  `Multiobjective.not_isClosed_upperImage_Ioi`.
- `Multiobjective.exists_mem_weakParetoSet_le_of_isClosed_isUpperSet`,
  `Multiobjective.minSet_weakParetoSet_inter_eq_of_isNormalInNonneg`,
  `Multiobjective.minSet_weakParetoSet_inter_eq_of_isLowerSet`,
  `Multiobjective.exists_mem_paretoSet_le_of_isCompact`,
  `Multiobjective.exists_mem_weakParetoSet_le_of_isCompact`.
-/

public section

namespace Multiobjective

open Filter
open scoped Pointwise Topology

/-! ### Nonnegative orthant and orthant-normal sets -/

section NormalInNonneg

/-- The nonnegative orthant `Set.Ici (0 : ι → ℝ)` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_Ici_zero (ι : Type*) :
    IsClosed (Set.Ici (0 : ι → ℝ)) := by
  have h : Set.Ici (0 : ι → ℝ) = ⋂ i : ι, (fun y : ι → ℝ ↦ y i) ⁻¹' Set.Ici 0 := by
    ext y
    simp [Set.mem_Ici, Pi.le_def]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- A subset `Q ⊆ ℝ^ι` is normal in the nonnegative orthant `Set.Ici 0` if `Q ⊆ Set.Ici 0` and `Q`
is downward closed within `Set.Ici 0`: whenever `y ∈ Q` and `0 ≤ y' ≤ y`, one has `y' ∈ Q`. -/
def IsNormalInNonneg {ι : Type*} (Q : Set (ι → ℝ)) : Prop :=
  Q ⊆ Set.Ici 0 ∧ ∀ ⦃y⦄, y ∈ Q → ∀ ⦃y'⦄, 0 ≤ y' → y' ≤ y → y' ∈ Q

/-- Definitional equality for `Multiobjective.IsNormalInNonneg`. -/
theorem isNormalInNonneg_def {ι : Type*} (Q : Set (ι → ℝ)) :
    IsNormalInNonneg Q =
      (Q ⊆ Set.Ici 0 ∧ ∀ ⦃y⦄, y ∈ Q → ∀ ⦃y'⦄, 0 ≤ y' → y' ≤ y → y' ∈ Q) := by
  rfl

/-- Logical characterization of `Multiobjective.IsNormalInNonneg`. -/
@[simp, grind =]
theorem isNormalInNonneg_iff {ι : Type*} {Q : Set (ι → ℝ)} :
    IsNormalInNonneg Q ↔
      Q ⊆ Set.Ici 0 ∧ ∀ ⦃y⦄, y ∈ Q → ∀ ⦃y'⦄, 0 ≤ y' → y' ≤ y → y' ∈ Q := by
  rfl

/-- Every set normal in `Set.Ici 0` is contained in `Set.Ici 0`. -/
theorem IsNormalInNonneg.subset_Ici_zero {ι : Type*} {Q : Set (ι → ℝ)}
    (hQ : IsNormalInNonneg Q) : Q ⊆ Set.Ici 0 :=
  hQ.1

/-- Downward closure within `Set.Ici 0` for sets satisfying `IsNormalInNonneg`. -/
theorem IsNormalInNonneg.mem_of_le {ι : Type*} {Q : Set (ι → ℝ)}
    (hQ : IsNormalInNonneg Q) {y y' : ι → ℝ} (hy : y ∈ Q) (hy'₀ : 0 ≤ y') (hy'y : y' ≤ y) :
    y' ∈ Q :=
  hQ.2 hy hy'₀ hy'y

/-- Shifted-box downward closure: if `y ∈ Set.Icc a b` and `a ≤ y' ≤ y`, then `y' ∈ Set.Icc a b`. -/
theorem mem_Icc_of_le {ι : Type*} {a b y y' : ι → ℝ}
    (hy : y ∈ Set.Icc a b) (hay' : a ≤ y') (hy'y : y' ≤ y) :
    y' ∈ Set.Icc a b := by
  rw [Set.mem_Icc] at hy ⊢
  exact ⟨hay', hy'y.trans hy.2⟩

/-- Any order box `Set.Icc 0 b` anchored at the origin is normal in `Set.Ici 0`. -/
theorem isNormalInNonneg_Icc_zero {ι : Type*} (b : ι → ℝ) :
    IsNormalInNonneg (Set.Icc 0 b) := by
  rw [isNormalInNonneg_iff]
  refine ⟨fun _ hy ↦ Set.mem_Ici.mpr (Set.mem_Icc.mp hy).1, ?_⟩
  intro y hy y' hy'₀ hy'y
  exact mem_Icc_of_le hy hy'₀ hy'y

/-- A nonempty order box `Set.Icc a b` (`a ≤ b`) having a strictly positive lower coordinate
`0 < a i₀` fails to be normal in `Set.Ici 0`. -/
theorem not_isNormalInNonneg_Icc_of_pos {ι : Type*} {a b : ι → ℝ} (hab : a ≤ b)
    {i₀ : ι} (ha : 0 < a i₀) : ¬ IsNormalInNonneg (Set.Icc a b) := by
  intro h
  have hb_mem : b ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨hab, le_rfl⟩
  have hb_nn : 0 ≤ b := Set.mem_Ici.mp (h.subset_Ici_zero hb_mem)
  have h0_mem : (0 : ι → ℝ) ∈ Set.Icc a b := h.mem_of_le hb_mem le_rfl hb_nn
  exact not_le_of_gt ha ((Set.mem_Icc.mp h0_mem).1 i₀)

/-- Every untruncated lower set `Q ⊆ ℝ^ι` contained in `Set.Ici 0` over a nonempty index type `ι`
is empty. -/
theorem eq_empty_of_subset_Ici_zero_of_isLowerSet {ι : Type*} [Nonempty ι]
    {Q : Set (ι → ℝ)} (hQ : Q ⊆ Set.Ici 0) (hlow : IsLowerSet Q) :
    Q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hy_nn : 0 ≤ y := Set.mem_Ici.mp (hQ hy)
  let y' : ι → ℝ := fun _ ↦ -1
  have hy'y : y' ≤ y := fun i ↦ by
    have h0 : 0 ≤ y i := hy_nn i
    change (-1 : ℝ) ≤ y i
    linarith
  have hy'_nn : 0 ≤ y' := Set.mem_Ici.mp (hQ (hlow hy'y hy))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : (0 : ℝ) ≤ -1 := hy'_nn i₀
  linarith

end NormalInNonneg

/-! ### Strict dominance monotonicity and automatic isotonicity -/

section DominanceMonotonicity

/-- A scalar function `S : (ι → ℝ) → ℝ` is strictly dominance-monotone on `D ⊆ ℝ^ι` if
`S y₁ < S y₂` whenever `y₁, y₂ ∈ D` and `StronglyDominates y₁ y₂` (`∀ i, y₁ i < y₂ i`). -/
def IsStrictlyMonotoneDomOn {ι : Type*} (S : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)) : Prop :=
  ∀ ⦃y₁⦄, y₁ ∈ D → ∀ ⦃y₂⦄, y₂ ∈ D → StronglyDominates y₁ y₂ → S y₁ < S y₂

/-- Definitional equality for `Multiobjective.IsStrictlyMonotoneDomOn`. -/
theorem isStrictlyMonotoneDomOn_def {ι : Type*} (S : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)) :
    IsStrictlyMonotoneDomOn S D =
      (∀ ⦃y₁⦄, y₁ ∈ D → ∀ ⦃y₂⦄, y₂ ∈ D → StronglyDominates y₁ y₂ → S y₁ < S y₂) := by
  rfl

/-- Logical characterization of `Multiobjective.IsStrictlyMonotoneDomOn`. -/
@[simp, grind =]
theorem isStrictlyMonotoneDomOn_iff {ι : Type*} {S : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} :
    IsStrictlyMonotoneDomOn S D ↔
      ∀ ⦃y₁⦄, y₁ ∈ D → ∀ ⦃y₂⦄, y₂ ∈ D → StronglyDominates y₁ y₂ → S y₁ < S y₂ := by
  rfl

/-- Restriction of `IsStrictlyMonotoneDomOn` to a subset `D₁ ⊆ D₂`. -/
theorem IsStrictlyMonotoneDomOn.mono {ι : Type*} {S : (ι → ℝ) → ℝ} {D₁ D₂ : Set (ι → ℝ)}
    (h : IsStrictlyMonotoneDomOn S D₂) (hsub : D₁ ⊆ D₂) :
    IsStrictlyMonotoneDomOn S D₁ := by
  rw [isStrictlyMonotoneDomOn_iff] at h ⊢
  exact fun _ hy₁ _ hy₂ hdom ↦ h (hsub hy₁) (hsub hy₂) hdom

/-- Coordinate evaluation `y ↦ y i₀` is strictly dominance-monotone on every domain `D ⊆ ℝ^ι`. -/
theorem isStrictlyMonotoneDomOn_eval {ι : Type*} (i₀ : ι) (D : Set (ι → ℝ)) :
    IsStrictlyMonotoneDomOn (fun y ↦ y i₀) D := by
  rw [isStrictlyMonotoneDomOn_iff]
  exact fun _ _ _ _ hdom ↦ hdom i₀

/-- A constant function `y ↦ c` fails `IsStrictlyMonotoneDomOn` on `Set.univ`. -/
theorem not_isStrictlyMonotoneDomOn_const {ι : Type*} (c : ℝ) :
    ¬ IsStrictlyMonotoneDomOn (fun _ : ι → ℝ ↦ c) Set.univ := by
  rw [isStrictlyMonotoneDomOn_iff]
  intro h
  have hlt : c < c := h (Set.mem_univ (0 : ι → ℝ)) (Set.mem_univ (1 : ι → ℝ))
    (stronglyDominates_iff.mpr fun _ ↦ zero_lt_one)
  exact lt_irrefl c hlt

/-- Every continuous scalar function on an upper (reverse-normal) set `H ⊆ ℝ^ι` that is strictly
monotone with respect to strong Pareto dominance is automatically monotone (`MonotoneOn S H`)
with respect to the componentwise product order. -/
theorem IsStrictlyMonotoneDomOn.monotoneOn_of_continuousOn {ι : Type*}
    {H : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}
    (hup : IsUpperSet H) (hcont : ContinuousOn S H)
    (hdom : IsStrictlyMonotoneDomOn S H) :
    MonotoneOn S H := by
  rw [isStrictlyMonotoneDomOn_iff] at hdom
  intro y₁ hy₁ y₂ hy₂ hy
  let z : ℕ → ι → ℝ := fun n i ↦ y₂ i + 1 / ((n : ℝ) + 1)
  have hz_mem : ∀ n : ℕ, z n ∈ H := by
    intro n
    refine hup ?_ hy₂
    intro i
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    change y₂ i ≤ y₂ i + 1 / ((n : ℝ) + 1)
    linarith
  have hle : ∀ n : ℕ, S y₁ ≤ S (z n) := by
    intro n
    apply le_of_lt (hdom hy₁ (hz_mem n) _)
    rw [stronglyDominates_iff]
    intro i
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hyi : y₁ i ≤ y₂ i := hy i
    change y₁ i < y₂ i + 1 / ((n : ℝ) + 1)
    linarith
  have hz_tendsto : Tendsto z atTop (𝓝 y₂) := by
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hadd : Tendsto (fun n : ℕ ↦ y₂ i + 1 / ((n : ℝ) + 1)) atTop (𝓝 (y₂ i + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at hadd
    exact hadd
  have hz_nhdsWithin : Tendsto z atTop (𝓝[H] y₂) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_tendsto, Filter.Eventually.of_forall hz_mem⟩
  have hS_tendsto : Tendsto (fun n ↦ S (z n)) atTop (𝓝 (S y₂)) :=
    (hcont y₂ hy₂).tendsto.comp hz_nhdsWithin
  exact ge_of_tendsto hS_tendsto (Filter.Eventually.of_forall hle)

end DominanceMonotonicity

/-! ### Outcome epigraph (`upperImage`) and topological boundary characterization -/

section OutcomeEpigraphStructure

/-- Every outcome set `Y ⊆ ℝ^ι` is contained in its outcome epigraph `upperImage Y id`. -/
theorem subset_upperImage_id {ι : Type*} (Y : Set (ι → ℝ)) :
    Y ⊆ upperImage Y id :=
  fun y hy ↦ mem_upperImage_iff.mpr ⟨y, hy, fun _ ↦ le_rfl⟩

/-- Reduction of `upperImage S J` to the outcome epigraph `upperImage (J '' S) id` of the image
outcome set `J '' S`. -/
theorem upperImage_eq_upperImage_image {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    upperImage S J = upperImage (J '' S) id := by
  ext y
  simp only [mem_upperImage_iff, Set.mem_image, id_eq]
  exact ⟨fun ⟨u, hu, hle⟩ ↦ ⟨J u, ⟨u, hu, rfl⟩, hle⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, hle⟩ ↦ ⟨u, hu, hle⟩⟩

/-- The outcome epigraph `upperImage S J` is always an upper (reverse-normal / free-disposal) set
in `ι → ℝ`. -/
theorem isUpperSet_upperImage {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    IsUpperSet (upperImage S J) := by
  intro y z hyz hy
  rcases mem_upperImage_iff.mp hy with ⟨u, hu, huy⟩
  exact mem_upperImage_iff.mpr ⟨u, hu, fun i ↦ (huy i).trans (hyz i)⟩

/-- Idempotence of the outcome-epigraph operator `Y ↦ upperImage Y id`. -/
@[simp]
theorem upperImage_id_idem {ι : Type*} (Y : Set (ι → ℝ)) :
    upperImage (upperImage Y id) id = upperImage Y id := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases mem_upperImage_iff.mp hy with ⟨z, hz, hzy⟩
    rcases mem_upperImage_iff.mp hz with ⟨q, hq, hqz⟩
    exact mem_upperImage_iff.mpr ⟨q, hq, fun i ↦ (hqz i).trans (hzy i)⟩
  · exact subset_upperImage_id _

/-- If `0 ≤ J u` for all `u ∈ S`, then `upperImage S J ⊆ Set.Ici 0`. -/
theorem upperImage_subset_Ici_zero {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    (hJ : ∀ u ∈ S, 0 ≤ J u) :
    upperImage S J ⊆ Set.Ici 0 := by
  intro y hy
  rcases mem_upperImage_iff.mp hy with ⟨u, hu, huy⟩
  exact Set.mem_Ici.mpr fun i ↦ (hJ u hu i).trans (huy i)

/-- If `Y ⊆ Set.Ici 0`, then `upperImage Y id ⊆ Set.Ici 0`. -/
theorem upperImage_id_subset_Ici_zero {ι : Type*} {Y : Set (ι → ℝ)}
    (hY : Y ⊆ Set.Ici 0) :
    upperImage Y id ⊆ Set.Ici 0 :=
  upperImage_subset_Ici_zero fun _ hy ↦ Set.mem_Ici.mp (hY hy)

/-- Minkowski-sum representation `upperImage Y id = Y + Set.Ici 0` of the outcome epigraph. -/
theorem upperImage_id_eq_add {ι : Type*} (Y : Set (ι → ℝ)) :
    upperImage Y id = Y + Set.Ici 0 := by
  ext y
  simp only [mem_upperImage_iff, id_eq, Set.mem_add, Set.mem_Ici]
  constructor
  · rintro ⟨q, hq, hqy⟩
    exact ⟨q, hq, y - q, fun i ↦ sub_nonneg.mpr (hqy i), add_sub_cancel q y⟩
  · rintro ⟨q, hq, d, hd, rfl⟩
    exact ⟨q, hq, fun i ↦ le_add_of_nonneg_right (hd i)⟩

/-- Minkowski-sum representation `upperImage S J = J '' S + Set.Ici 0`. -/
theorem upperImage_eq_image_add {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    upperImage S J = J '' S + Set.Ici 0 := by
  rw [upperImage_eq_upperImage_image, upperImage_id_eq_add]

/-- If `Y ⊆ ℝ^ι` is compact, then `upperImage Y id` is closed. -/
theorem isClosed_upperImage_id_of_isCompact {ι : Type*} {Y : Set (ι → ℝ)}
    (hY : IsCompact Y) : IsClosed (upperImage Y id) := by
  rw [upperImage_id_eq_add]
  exact (isClosed_Ici_zero ι).add_left_of_isCompact hY

/-- If `S` is compact and `J : U → ι → ℝ` is continuous on `S`, then `upperImage S J` is closed. -/
theorem isClosed_upperImage_of_isCompact {U ι : Type*} [TopologicalSpace U]
    {S : Set U} {J : U → ι → ℝ} (hS : IsCompact S) (hJ : ContinuousOn J S) :
    IsClosed (upperImage S J) := by
  rw [upperImage_eq_upperImage_image]
  exact isClosed_upperImage_id_of_isCompact (hS.image_of_continuousOn hJ)

/-- The weak Pareto set of the image `J '' S` under `id` equals `weakParetoFront S J`. -/
theorem weakParetoSet_image_id {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    weakParetoSet (J '' S) id = weakParetoFront S J := by
  ext y
  simp only [mem_weakParetoSet_iff, mem_weakParetoFront_iff, isWeaklyEfficient_iff,
    Set.mem_image, id_eq]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hndom⟩
    exact ⟨u, ⟨hu, fun u' hu' ↦ hndom (J u') ⟨u', hu', rfl⟩⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hndom⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨u', hu', rfl⟩
    exact hndom u' hu'

/-- Intersecting the weak Pareto set of `upperImage Y id` with `Y` recovers `weakParetoSet Y id`. -/
theorem weakParetoSet_upperImage_id_inter {ι : Type*} (Y : Set (ι → ℝ)) :
    weakParetoSet (upperImage Y id) id ∩ Y = weakParetoSet Y id := by
  ext y
  simp only [Set.mem_inter_iff, mem_weakParetoSet_iff, isWeaklyEfficient_iff,
    mem_upperImage_iff, id_eq]
  constructor
  · rintro ⟨⟨_, hndom⟩, hy⟩
    exact ⟨hy, fun q hq hdom ↦ hndom q ⟨q, hq, fun _ ↦ le_rfl⟩ hdom⟩
  · rintro ⟨hy, hndom⟩
    refine ⟨⟨⟨y, hy, fun _ ↦ le_rfl⟩, ?_⟩, hy⟩
    rintro z ⟨q, hq, hqz⟩ hdom
    apply hndom q hq
    rw [stronglyDominates_iff] at hdom ⊢
    exact fun i ↦ lt_of_le_of_lt (hqz i) (hdom i)

/-- Intersecting the weak Pareto set of `upperImage S J` with `J '' S` recovers
`weakParetoFront S J`. -/
theorem weakParetoSet_upperImage_inter_image {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    weakParetoSet (upperImage S J) id ∩ J '' S = weakParetoFront S J := by
  rw [upperImage_eq_upperImage_image, weakParetoSet_upperImage_id_inter, weakParetoSet_image_id]

/-- Every weakly Pareto-efficient point of a subset `H ⊆ ℝ^ι` lies in the topological boundary
`frontier H`. -/
theorem weakParetoSet_subset_frontier {ι : Type*} (H : Set (ι → ℝ)) :
    weakParetoSet H id ⊆ frontier H := by
  intro y hy
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff] at hy
  rcases hy with ⟨hyH, hndom⟩
  refine ⟨subset_closure hyH, ?_⟩
  intro hy_int
  let g : ℝ → ι → ℝ := fun t i ↦ y i - t
  have hg_cont : Continuous g :=
    continuous_pi fun i ↦ continuous_const.sub continuous_id'
  have hg0 : g 0 = y := by ext i; simp [g]
  have hmem_nhds : g ⁻¹' H ∈ 𝓝 (0 : ℝ) := by
    apply hg_cont.continuousAt.preimage_mem_nhds
    rw [hg0]
    exact mem_interior_iff_mem_nhds.mp hy_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hg_mem : g (ε / 2) ∈ H := hball hhalf_mem
  apply hndom (g (ε / 2)) hg_mem
  rw [stronglyDominates_iff]
  intro i
  change y i - ε / 2 < y i
  linarith

/-- For a closed upper (reverse-normal) set `H ⊆ ℝ^ι` over a finite index type `ι`, the
topological boundary `frontier H` coincides with the weak Pareto set `weakParetoSet H id`. -/
theorem frontier_eq_weakParetoSet_of_isClosed_isUpperSet {ι : Type*} [Finite ι]
    {H : Set (ι → ℝ)} (hcl : IsClosed H) (hup : IsUpperSet H) :
    frontier H = weakParetoSet H id := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨hy_cl, hy_nint⟩
    have hyH : y ∈ H := hcl.closure_eq ▸ hy_cl
    rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff]
    refine ⟨hyH, ?_⟩
    intro z hz hdom
    apply hy_nint
    rw [stronglyDominates_iff] at hdom
    let U : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioi (z i)
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioi
    have hyU : y ∈ U := fun i _ ↦ hdom i
    have hUH : U ⊆ H := fun w hw ↦ hup (fun i ↦ le_of_lt (hw i trivial)) hz
    exact mem_interior.mpr ⟨U, hUH, hU_open, hyU⟩
  · exact weakParetoSet_subset_frontier H

private lemma upperImage_Ioi_fin_one :
    upperImage {y : Fin 1 → ℝ | 0 < y 0} id = {y : Fin 1 → ℝ | 0 < y 0} := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases mem_upperImage_iff.mp hy with ⟨q, hq, hqy⟩
    exact lt_of_lt_of_le hq (hqy 0)
  · exact subset_upperImage_id _

/-- Sharpness counterexample: for the non-compact open ray `Y = {y : Fin 1 → ℝ | 0 < y 0}`,
`upperImage Y id = Y` is not closed, its boundary is `{0}`, and its weak Pareto set is empty. -/
theorem not_isClosed_upperImage_Ioi :
    ¬ IsClosed (upperImage {y : Fin 1 → ℝ | 0 < y 0} id) ∧
      frontier (upperImage {y : Fin 1 → ℝ | 0 < y 0} id) = {0} ∧
      weakParetoSet (upperImage {y : Fin 1 → ℝ | 0 < y 0} id) id = ∅ := by
  rw [upperImage_Ioi_fin_one]
  let Y : Set (Fin 1 → ℝ) := {y | 0 < y 0}
  have hY_open : IsOpen Y := isOpen_Ioi.preimage (continuous_apply 0)
  have h0_closure : (0 : Fin 1 → ℝ) ∈ closure Y := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n _ ↦ 1 / ((n : ℝ) + 1),
      fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, ?_⟩
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hnot_closed : ¬ IsClosed Y := by
    intro hcl
    have h0Y : (0 : Fin 1 → ℝ) ∈ Y := hcl.closure_eq ▸ h0_closure
    exact lt_irrefl (0 : ℝ) h0Y
  have hfrontier : frontier Y = {0} := by
    ext y
    simp only [frontier, hY_open.interior_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy_cl, hy_nY⟩
      have hcl_nonneg : IsClosed {w : Fin 1 → ℝ | 0 ≤ w 0} :=
        isClosed_Ici.preimage (continuous_apply 0)
      have hsub : Y ⊆ {w : Fin 1 → ℝ | 0 ≤ w 0} := fun w hw ↦
        Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hw))
      have hy_nn : 0 ≤ y 0 := (closure_minimal hsub hcl_nonneg) hy_cl
      have hy0 : y 0 = 0 := le_antisymm (not_lt.mp hy_nY) hy_nn
      ext i
      rw [Subsingleton.elim i 0]
      exact hy0
    · rintro rfl
      exact ⟨h0_closure, lt_irrefl (0 : ℝ)⟩
  have hwp : weakParetoSet Y id = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff] at hy
    rcases hy with ⟨hyY, hndom⟩
    have hy0 : 0 < y 0 := hyY
    let z : Fin 1 → ℝ := fun _ ↦ y 0 / 2
    have hzY : z ∈ Y := half_pos hy0
    apply hndom z hzY
    rw [stronglyDominates_iff]
    intro i
    rw [Subsingleton.elim i 0]
    exact half_lt_self hy0
  exact ⟨hnot_closed, hfrontier, hwp⟩

end OutcomeEpigraphStructure

/-! ### Boundary attainment and optimal-solution-set equivalence -/

section BoundaryAttainment

/-- Diagonal-ray boundary projection: for a closed upper (reverse-normal) set `H ⊆ ℝ^ι` over a
finite index type `ι` whose `i₀`-th coordinate is bounded below, every `y ∈ H` dominates a weakly
Pareto-efficient point `z ∈ weakParetoSet H id` of the form `z i = y i - t` with `0 ≤ t`. -/
theorem exists_mem_weakParetoSet_le_of_isClosed_isUpperSet
    {ι : Type*} [Finite ι] {H : Set (ι → ℝ)}
    (hcl : IsClosed H) (hup : IsUpperSet H)
    {i₀ : ι} (hbdd : BddBelow ((fun y : ι → ℝ ↦ y i₀) '' H))
    {y : ι → ℝ} (hy : y ∈ H) :
    ∃ z ∈ weakParetoSet H id, z ≤ y ∧ ∃ t : ℝ, 0 ≤ t ∧ z = fun i ↦ y i - t := by
  have : Nonempty ι := ⟨i₀⟩
  cases nonempty_fintype ι
  let g : ℝ → ι → ℝ := fun t i ↦ y i - t
  have hg_cont : Continuous g :=
    continuous_pi fun i ↦ continuous_const.sub continuous_id'
  let T : Set ℝ := Set.Ici 0 ∩ g ⁻¹' H
  have hT_closed : IsClosed T := isClosed_Ici.inter (hcl.preimage hg_cont)
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨Set.mem_Ici.mpr le_rfl, ?_⟩
    have hg0 : g 0 = y := by ext i; simp [g]
    rw [Set.mem_preimage, hg0]
    exact hy
  have hT_bdd : BddAbove T := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨y i₀ - m, ?_⟩
    rintro t ⟨_, htH⟩
    have hmi : m ≤ g t i₀ := hm ⟨g t, htH, rfl⟩
    change m ≤ y i₀ - t at hmi
    linarith
  let tStar : ℝ := sSup T
  have htStar_mem : tStar ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  rw [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage] at htStar_mem
  rcases htStar_mem with ⟨htStar_nn, hzH⟩
  let z : ι → ℝ := g tStar
  have hzy : z ≤ y := fun i ↦ sub_le_self (y i) htStar_nn
  have hz_wp : z ∈ weakParetoSet H id := by
    rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff]
    refine ⟨hzH, ?_⟩
    intro w hw hdom
    rw [stronglyDominates_iff] at hdom
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ z j - w j
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hdom j)
    have hw_le : w ≤ g (tStar + δ) := by
      intro i
      have hδ_le : δ ≤ z i - w i := Finset.inf'_le (fun j ↦ z j - w j) (Finset.mem_univ i)
      have hzi : z i = y i - tStar := rfl
      change w i ≤ y i - (tStar + δ)
      linarith
    have hnext_mem : tStar + δ ∈ T :=
      ⟨Set.mem_Ici.mpr (add_nonneg htStar_nn hδ_pos.le), hup hw_le hw⟩
    have hnext_le : tStar + δ ≤ tStar := le_csSup hT_bdd hnext_mem
    linarith
  exact ⟨z, hz_wp, hzy, tStar, htStar_nn, rfl⟩

private lemma pos_of_mem_interior_of_subset_Ici_zero {ι : Type*}
    {H : Set (ι → ℝ)} (hH_nn : H ⊆ Set.Ici 0) {y : ι → ℝ} (hy : y ∈ interior H)
    (i : ι) : 0 < y i := by
  classical
  let φ : ℝ → ι → ℝ := Function.update y i
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      have h_eq : (fun t : ℝ ↦ φ t j) = fun t ↦ t := by
        ext t
        simp [φ]
      rw [h_eq]
      exact continuous_id'
    · have h_eq : (fun t : ℝ ↦ φ t j) = fun _ ↦ y j := by
        ext t
        simp [φ, hji]
      rw [h_eq]
      exact continuous_const
  have hφ_mem : φ ⁻¹' H ∈ 𝓝 (y i) := by
    apply hφ_cont.continuousAt.preimage_mem_nhds
    have hφ_self : φ (y i) = y := Function.update_eq_self i y
    rw [hφ_self]
    exact mem_interior_iff_mem_nhds.mp hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hφ_mem
  have hhalf_ball : y i - δ / 2 ∈ Metric.ball (y i) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |(y i - δ / 2) - y i| = δ / 2 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    rw [habs]
    linarith
  have hw_nn : 0 ≤ φ (y i - δ / 2) := Set.mem_Ici.mp (hH_nn (hball hhalf_ball))
  have hwi : 0 ≤ y i - δ / 2 := by
    have hval : φ (y i - δ / 2) i = y i - δ / 2 := Function.update_self i (y i - δ / 2) y
    have hnn : 0 ≤ φ (y i - δ / 2) i := hw_nn i
    linarith
  linarith

/-- Optimal-set equivalence on orthant-normal sets: when `H ⊆ Set.Ici 0` is closed and an upper
set, `Q` is normal in `Set.Ici 0`, and `S` is monotone and strictly dominance-monotone on `H ∩ Q`,
minimizing `S` over `weakParetoSet H id ∩ Q` yields the exact same optimal solution set as
minimizing `S` over `H ∩ Q`. -/
theorem minSet_weakParetoSet_inter_eq_of_isNormalInNonneg
    {ι : Type*} [Finite ι] [Nonempty ι] {H Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}
    (hcl : IsClosed H) (hup : IsUpperSet H) (hH_nn : H ⊆ Set.Ici 0)
    (hQ : IsNormalInNonneg Q)
    (hmono : MonotoneOn S (H ∩ Q)) (hstrict : IsStrictlyMonotoneDomOn S (H ∩ Q)) :
    {y ∈ weakParetoSet H id ∩ Q | IsMinOn S (weakParetoSet H id ∩ Q) y} =
      {y ∈ H ∩ Q | IsMinOn S (H ∩ Q) y} := by
  cases nonempty_fintype ι
  rw [isStrictlyMonotoneDomOn_iff] at hstrict
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hbdd : BddBelow ((fun y : ι → ℝ ↦ y i₀) '' H) :=
    ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact Set.mem_Ici.mp (hH_nn hw) i₀⟩
  apply Set.Subset.antisymm
  · rintro yStar ⟨⟨hyStar_wp, hyStar_Q⟩, hmin_wp⟩
    have hyStar_H : yStar ∈ H := weakParetoSet_subset H id hyStar_wp
    refine ⟨⟨hyStar_H, hyStar_Q⟩, ?_⟩
    rintro y ⟨hyH, hyQ⟩
    obtain ⟨z, hz_wp, hzy, -⟩ :=
      exists_mem_weakParetoSet_le_of_isClosed_isUpperSet hcl hup hbdd hyH
    have hzH : z ∈ H := weakParetoSet_subset H id hz_wp
    have hz_nn : 0 ≤ z := Set.mem_Ici.mp (hH_nn hzH)
    have hzQ : z ∈ Q := hQ.mem_of_le hyQ hz_nn hzy
    have h1 : S yStar ≤ S z := hmin_wp ⟨hz_wp, hzQ⟩
    have h2 : S z ≤ S y := hmono ⟨hzH, hzQ⟩ ⟨hyH, hyQ⟩ hzy
    exact h1.trans h2
  · rintro yStar ⟨⟨hyStar_H, hyStar_Q⟩, hmin⟩
    have hsub : weakParetoSet H id ∩ Q ⊆ H ∩ Q :=
      Set.inter_subset_inter_left Q (weakParetoSet_subset H id)
    refine ⟨⟨?_, hyStar_Q⟩, hmin.of_subset hsub⟩
    by_contra hyStar_nwp
    have hyStar_nfr : yStar ∉ frontier H := by
      rwa [frontier_eq_weakParetoSet_of_isClosed_isUpperSet hcl hup]
    have hyStar_int : yStar ∈ interior H := by
      by_contra h_nint
      exact hyStar_nfr ⟨subset_closure hyStar_H, h_nint⟩
    have hyStar_pos : ∀ i : ι, 0 < yStar i :=
      pos_of_mem_interior_of_subset_Ici_zero hH_nn hyStar_int
    let g : ℝ → ι → ℝ := fun t i ↦ yStar i - t
    have hg_cont : Continuous g :=
      continuous_pi fun i ↦ continuous_const.sub continuous_id'
    have hg_mem : g ⁻¹' H ∈ 𝓝 (0 : ℝ) := by
      apply hg_cont.continuousAt.preimage_mem_nhds
      have hg0 : g 0 = yStar := by ext i; simp [g]
      rw [hg0]
      exact mem_interior_iff_mem_nhds.mp hyStar_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hg_mem
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ yStar i
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hyStar_pos i
    let ε : ℝ := min (r / 2) m
    have hε_pos : 0 < ε := lt_min (half_pos hr) hm_pos
    have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      have hε_le : ε ≤ r / 2 := min_le_left _ _
      linarith
    have hy'H : g ε ∈ H := hball hε_ball
    have hy'_nn : 0 ≤ g ε := by
      intro i
      have hε_m : ε ≤ m := min_le_right _ _
      have hm_i : m ≤ yStar i := Finset.inf'_le (fun j ↦ yStar j) (Finset.mem_univ i)
      change 0 ≤ yStar i - ε
      linarith
    have hy'_le : g ε ≤ yStar := fun i ↦ sub_le_self (yStar i) (le_of_lt hε_pos)
    have hy'Q : g ε ∈ Q := hQ.mem_of_le hyStar_Q hy'_nn hy'_le
    have hdom : StronglyDominates (g ε) yStar := by
      rw [stronglyDominates_iff]
      intro i
      change yStar i - ε < yStar i
      linarith
    have hlt : S (g ε) < S yStar := hstrict ⟨hy'H, hy'Q⟩ ⟨hyStar_H, hyStar_Q⟩ hdom
    exact not_lt_of_ge (hmin ⟨hy'H, hy'Q⟩) hlt

/-- Companion optimal-set equivalence for untruncated lower sets `IsLowerSet Q`: when `H ⊆ ℝ^ι` is
closed, an upper set, and bounded below in at least one coordinate `i₀`, minimizing `S` over
`weakParetoSet H id ∩ Q` coincides with minimizing `S` over `H ∩ Q`. -/
theorem minSet_weakParetoSet_inter_eq_of_isLowerSet
    {ι : Type*} [Finite ι] {H Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}
    (hcl : IsClosed H) (hup : IsUpperSet H)
    {i₀ : ι} (hbdd : BddBelow ((fun y : ι → ℝ ↦ y i₀) '' H))
    (hQ : IsLowerSet Q)
    (hmono : MonotoneOn S (H ∩ Q)) (hstrict : IsStrictlyMonotoneDomOn S (H ∩ Q)) :
    {y ∈ weakParetoSet H id ∩ Q | IsMinOn S (weakParetoSet H id ∩ Q) y} =
      {y ∈ H ∩ Q | IsMinOn S (H ∩ Q) y} := by
  rw [isStrictlyMonotoneDomOn_iff] at hstrict
  apply Set.Subset.antisymm
  · rintro yStar ⟨⟨hyStar_wp, hyStar_Q⟩, hmin_wp⟩
    have hyStar_H : yStar ∈ H := weakParetoSet_subset H id hyStar_wp
    refine ⟨⟨hyStar_H, hyStar_Q⟩, ?_⟩
    rintro y ⟨hyH, hyQ⟩
    obtain ⟨z, hz_wp, hzy, -⟩ :=
      exists_mem_weakParetoSet_le_of_isClosed_isUpperSet hcl hup hbdd hyH
    have hzH : z ∈ H := weakParetoSet_subset H id hz_wp
    have hzQ : z ∈ Q := hQ hzy hyQ
    exact (hmin_wp ⟨hz_wp, hzQ⟩).trans (hmono ⟨hzH, hzQ⟩ ⟨hyH, hyQ⟩ hzy)
  · rintro yStar ⟨⟨hyStar_H, hyStar_Q⟩, hmin⟩
    have hsub : weakParetoSet H id ∩ Q ⊆ H ∩ Q :=
      Set.inter_subset_inter_left Q (weakParetoSet_subset H id)
    refine ⟨⟨?_, hyStar_Q⟩, hmin.of_subset hsub⟩
    by_contra hyStar_nwp
    have hyStar_nfr : yStar ∉ frontier H := by
      rwa [frontier_eq_weakParetoSet_of_isClosed_isUpperSet hcl hup]
    have hyStar_int : yStar ∈ interior H := by
      by_contra h_nint
      exact hyStar_nfr ⟨subset_closure hyStar_H, h_nint⟩
    let g : ℝ → ι → ℝ := fun t i ↦ yStar i - t
    have hg_cont : Continuous g :=
      continuous_pi fun i ↦ continuous_const.sub continuous_id'
    have hg_mem : g ⁻¹' H ∈ 𝓝 (0 : ℝ) := by
      apply hg_cont.continuousAt.preimage_mem_nhds
      have hg0 : g 0 = yStar := by ext i; simp [g]
      rw [hg0]
      exact mem_interior_iff_mem_nhds.mp hyStar_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hg_mem
    have hr_ball : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      linarith
    have hy'H : g (r / 2) ∈ H := hball hr_ball
    have hy'_le : g (r / 2) ≤ yStar := fun i ↦ sub_le_self (yStar i) (le_of_lt (half_pos hr))
    have hy'Q : g (r / 2) ∈ Q := hQ hy'_le hyStar_Q
    have hdom : StronglyDominates (g (r / 2)) yStar := by
      rw [stronglyDominates_iff]
      intro i
      change yStar i - r / 2 < yStar i
      linarith
    exact not_lt_of_ge (hmin ⟨hy'H, hy'Q⟩) (hstrict ⟨hy'H, hy'Q⟩ ⟨hyStar_H, hyStar_Q⟩ hdom)

/-- Compact dominance descent to the Pareto efficient set: for every compact outcome set
`Y ⊆ ℝ^ι` over a finite index type `ι` and every `q ∈ Y`, there exists a Pareto-efficient point
`y ∈ paretoSet Y id` with `y ≤ q`. -/
theorem exists_mem_paretoSet_le_of_isCompact {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY : IsCompact Y) {q : ι → ℝ} (hq : q ∈ Y) :
    ∃ y ∈ paretoSet Y id, y ≤ q := by
  cases nonempty_fintype ι
  let S_q : Set (ι → ℝ) := Y ∩ Set.Iic q
  have hIic_closed : IsClosed (Set.Iic q) := by
    have h : Set.Iic q = ⋂ i : ι, (fun y : ι → ℝ ↦ y i) ⁻¹' Set.Iic (q i) := by
      ext y
      simp [Set.mem_Iic, Pi.le_def]
    rw [h]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i)
  have hSq_compact : IsCompact S_q := hY.inter_right hIic_closed
  have hf_cont : Continuous (fun y : ι → ℝ ↦ ∑ i : ι, y i) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · simpa using (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ))
    · intro i s hi hs
      have h_eq : (fun y : ι → ℝ ↦ ∑ j ∈ insert i s, y j) =
          fun y ↦ y i + ∑ j ∈ s, y j := by
        ext y
        exact Finset.sum_insert hi
      rw [h_eq]
      exact (continuous_apply i).add hs
  obtain ⟨y, ⟨hyY, hyq_mem⟩, hmin⟩ :=
    hSq_compact.exists_isMinOn ⟨q, hq, Set.mem_Iic.mpr le_rfl⟩ hf_cont.continuousOn
  have hyq : y ≤ q := Set.mem_Iic.mp hyq_mem
  refine ⟨y, ?_, hyq⟩
  rw [mem_paretoSet_iff, isEfficient_iff_eq_of_le]
  refine ⟨hyY, ?_⟩
  intro z hzY hzy
  have hzSq : z ∈ S_q := ⟨hzY, Set.mem_Iic.mpr (hzy.trans hyq)⟩
  have hsum_le : ∑ i : ι, y i ≤ ∑ i : ι, z i := hmin hzSq
  have hsub_le : ∑ i : ι, (y i - z i) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hsub_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ y i - z i :=
    fun i _ ↦ sub_nonneg.mpr (hzy i)
  have hsum_zero : ∑ i : ι, (y i - z i) = 0 :=
    le_antisymm hsub_le (Finset.sum_nonneg hsub_nn)
  have hall_zero : ∀ i ∈ (Finset.univ : Finset ι), y i - z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hsub_nn).mp hsum_zero
  ext i
  dsimp only [id_eq]
  linarith [hall_zero i (Finset.mem_univ i)]

/-- Compact dominance descent to the weak Pareto set: for every compact outcome set `Y ⊆ ℝ^ι`
over a finite nonempty index type `ι` and every `q ∈ Y`, there exists `y ∈ weakParetoSet Y id`
with `y ≤ q`. -/
theorem exists_mem_weakParetoSet_le_of_isCompact {ι : Type*} [Finite ι] [Nonempty ι]
    {Y : Set (ι → ℝ)} (hY : IsCompact Y) {q : ι → ℝ} (hq : q ∈ Y) :
    ∃ y ∈ weakParetoSet Y id, y ≤ q := by
  obtain ⟨y, hy, hyq⟩ := exists_mem_paretoSet_le_of_isCompact hY hq
  exact ⟨y, paretoSet_subset_weakParetoSet Y id hy, hyq⟩

end BoundaryAttainment

end Multiobjective
