module

public import PaperLib.SetTheory.Descriptive.TotallyImperfect

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.CantorScheme
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.MetricSpace.Perfect

/-!
# The Marczewski Ideal $s_0$

This module formalizes the Marczewski ideal $s_0$ (`Descriptive.IsMarczewskiNull`) on arbitrary
topological spaces, completely metrizable spaces, and Polish spaces without isolated points:

1. **Definition and ideal / symmetry API (`Descriptive.IsMarczewskiNull`)**:
   A subset $Y \subseteq X$ is Marczewski null if every nonempty perfect subset $P \subseteq X$
   contains a nonempty perfect subset $Q \subseteq P$ disjoint from $Y$. We establish the
   `@[simp]` characterization, closure under subsets, set differences, intersections, and finite
   unions on arbitrary topological spaces, homeomorphism invariance, and left/right translation and
   inversion invariance (`@[to_additive]`) on topological groups.
2. **Comparison with totally imperfect, nowhere dense, and Bernstein sets**:
   Every Marczewski null set is totally imperfect
   (`Descriptive.IsMarczewskiNull.isTotallyImperfect`)
   and hence on $\mathbb{R}$ has inner Lebesgue measure zero. We prove sharpness against nowhere
   density on Cantor space $\mathbb{N} \to \mathrm{Bool}$ via the clopen cylinder
   $\{x \mid x(0) = \mathrm{false}\}$ and the closed, compact, perfect, nonempty, nowhere dense set
   $\{x \mid \forall n,\; x(2n) = \mathrm{false}\}$
   (`Descriptive.exists_isClosed_isNowhereDense_not_isMarczewskiNull`), and strict separation from
   `Descriptive.IsTotallyImperfect` via Bernstein sets
   (`Descriptive.IsBernsteinSet.not_isMarczewskiNull`,
   `Descriptive.exists_isTotallyImperfect_and_not_isMarczewskiNull`).
3. **Small sets, small-intersection criterion, $\sigma$-ideal closure, and continuum-sized $s_0$
   sets**:
   In any completely metrizable space, subsets of cardinality strictly less than $\mathfrak{c}$
   (in particular countable sets and singletons) are Marczewski null, `IsMarczewskiNull Y` is
   characterized by `∀ P, Perfect P → P.Nonempty → ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ #(Q ∩ Y) < 𝔠`,
   and `IsMarczewskiNull` is closed under countable unions (`Descriptive.IsMarczewskiNull.iUnion`)
   via a Cantor-scheme fusion argument. In any nonempty Polish space without isolated points, Zorn's
   lemma and transfinite selection yield a Marczewski null subset of cardinality $\mathfrak{c}$
   (`Descriptive.exists_isMarczewskiNull_and_card_eq_continuum`).
4. **Non-vacuity and non-tautology witnesses**:
   Domain-authentic `[Nontrivial]` positive and negative witnesses on $\mathbb{R}$ and
   $\mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `Descriptive.IsMarczewskiNull`, `Descriptive.isMarczewskiNull_def`,
  `Descriptive.isMarczewskiNull_iff`, `Descriptive.isMarczewskiNull_empty`,
  `Descriptive.IsMarczewskiNull.mono`, `Descriptive.IsMarczewskiNull.sdiff`,
  `Descriptive.IsMarczewskiNull.inter_left`, `Descriptive.IsMarczewskiNull.inter_right`,
  `Descriptive.IsMarczewskiNull.union`, `Homeomorph.isMarczewskiNull_image_iff`,
  `Homeomorph.isMarczewskiNull_preimage_iff`, `Descriptive.isMarczewskiNull_image_mul_left_iff`,
  `Descriptive.isMarczewskiNull_image_mul_right_iff`, `Descriptive.isMarczewskiNull_inv_iff`:
  the Marczewski ideal $s_0$ and its topological / group symmetries.
- `Descriptive.IsMarczewskiNull.not_perfect_nonempty_subset`,
  `Descriptive.IsMarczewskiNull.isTotallyImperfect`,
  `Descriptive.IsMarczewskiNull.volume_eq_zero_of_nullMeasurableSet_subset`,
  `Descriptive.not_isMarczewskiNull_of_perfect_nonempty`, `Descriptive.not_isMarczewskiNull_univ`,
  `Descriptive.isClopen_cantor_eval_zero_false`,
  `Descriptive.exists_isClosed_isNowhereDense_not_isMarczewskiNull`,
  `Descriptive.IsBernsteinSet.not_isMarczewskiNull`,
  `Descriptive.exists_isTotallyImperfect_and_not_isMarczewskiNull`: comparison with total
  imperfection, nowhere density, and Bernstein sets.
- `Descriptive.isMarczewskiNull_of_card_lt_continuum`, `Set.Countable.isMarczewskiNull`,
  `Descriptive.isMarczewskiNull_singleton`,
  `Descriptive.isMarczewskiNull_iff_forall_perfect_exists_card_lt_continuum`,
  `Descriptive.IsMarczewskiNull.iUnion`,
  `Descriptive.exists_isMarczewskiNull_and_card_eq_continuum`: small-cardinality criteria,
  $\sigma$-ideal closure, and existence of continuum-sized Marczewski null sets.
- `Descriptive.exists_nontrivial_isMarczewskiNull`,
  `Descriptive.exists_nontrivial_not_isMarczewskiNull`,
  `Descriptive.exists_nontrivial_isMarczewskiNull_and_card_eq_continuum`:
  domain-authentic `[Nontrivial]` witnesses.

## References

* Joerg Brendle, Wolfgang Wohofsky, *Borel Conjecture for the Marczewski ideal*,
  arXiv:2401.04300 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

section BasicIdealAndSymmetries

open Set Filter
open scoped Topology

/-- A subset $Y$ of a topological space $X$ is **Marczewski null** (belongs to the Marczewski
ideal $s_0$, `IsMarczewskiNull Y`) if every nonempty perfect subset $P \subseteq X$ contains a
nonempty perfect subset $Q \subseteq P$ disjoint from $Y$. -/
def IsMarczewskiNull {X : Type*} [TopologicalSpace X] (Y : Set X) : Prop :=
  ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty → ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ Disjoint Q Y

/-- Definitional equality unfolding `IsMarczewskiNull`. -/
lemma isMarczewskiNull_def {X : Type*} [TopologicalSpace X] (Y : Set X) :
    IsMarczewskiNull Y =
      (∀ ⦃P : Set X⦄, Perfect P → P.Nonempty →
        ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ Disjoint Q Y) :=
  rfl

/-- Characterization of `IsMarczewskiNull`. -/
@[simp, grind =]
theorem isMarczewskiNull_iff {X : Type*} [TopologicalSpace X] {Y : Set X} :
    IsMarczewskiNull Y ↔
      ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty → ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ Disjoint Q Y :=
  Iff.rfl

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- The empty subset of any topological space is Marczewski null. -/
@[grind .]
theorem isMarczewskiNull_empty : IsMarczewskiNull (∅ : Set X) :=
  fun P hP hne ↦ ⟨P, Subset.rfl, hP, hne, disjoint_empty P⟩

/-- Subsets of Marczewski null sets are Marczewski null. -/
theorem IsMarczewskiNull.mono {Y₁ Y₂ : Set X} (hY₂ : IsMarczewskiNull Y₂) (hsub : Y₁ ⊆ Y₂) :
    IsMarczewskiNull Y₁ := by
  intro P hP hne
  obtain ⟨Q, hQP, hQ_perf, hQ_ne, hQ_disj⟩ := hY₂ hP hne
  exact ⟨Q, hQP, hQ_perf, hQ_ne, hQ_disj.mono_right hsub⟩

/-- Set differences with a Marczewski null minuend are Marczewski null. -/
theorem IsMarczewskiNull.sdiff {Y₁ Y₂ : Set X} (hY₁ : IsMarczewskiNull Y₁) :
    IsMarczewskiNull (Y₁ \ Y₂) :=
  hY₁.mono sdiff_subset

/-- Intersections with a Marczewski null left factor are Marczewski null. -/
theorem IsMarczewskiNull.inter_left {Y₁ Y₂ : Set X} (hY₁ : IsMarczewskiNull Y₁) :
    IsMarczewskiNull (Y₁ ∩ Y₂) :=
  hY₁.mono inter_subset_left

/-- Intersections with a Marczewski null right factor are Marczewski null. -/
theorem IsMarczewskiNull.inter_right {Y₁ Y₂ : Set X} (hY₂ : IsMarczewskiNull Y₂) :
    IsMarczewskiNull (Y₁ ∩ Y₂) :=
  hY₂.mono inter_subset_right

/-- The Marczewski ideal $s_0$ is closed under binary unions in any topological space. -/
theorem IsMarczewskiNull.union {Y₁ Y₂ : Set X} (hY₁ : IsMarczewskiNull Y₁)
    (hY₂ : IsMarczewskiNull Y₂) : IsMarczewskiNull (Y₁ ∪ Y₂) := by
  intro P hP hne
  obtain ⟨Q₁, hQ₁P, hQ₁_perf, hQ₁_ne, hQ₁_disj⟩ := hY₁ hP hne
  obtain ⟨Q₂, hQ₂Q₁, hQ₂_perf, hQ₂_ne, hQ₂_disj⟩ := hY₂ hQ₁_perf hQ₁_ne
  exact ⟨Q₂, hQ₂Q₁.trans hQ₁P, hQ₂_perf, hQ₂_ne,
    disjoint_union_right.mpr ⟨hQ₁_disj.mono_left hQ₂Q₁, hQ₂_disj⟩⟩

/-- Finite indexed unions of Marczewski null sets are Marczewski null in any topological space. -/
theorem IsMarczewskiNull.biUnion_finset {ι : Type*} (s : Finset ι) {Y : ι → Set X}
    (hY : ∀ i ∈ s, IsMarczewskiNull (Y i)) : IsMarczewskiNull (⋃ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isMarczewskiNull_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hY a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))

private lemma perfect_image_homeomorph (e : X ≃ₜ Z) {P : Set X} (hP : Perfect P) :
    Perfect (e '' P) := by
  refine ⟨e.isClosed_image.mpr hP.isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x, hxP, rfl⟩ U hU
  obtain ⟨z, ⟨hzU, hzP⟩, hzx⟩ :=
    preperfect_iff_nhds.mp hP.preperfect x hxP (e ⁻¹' U)
        (e.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨e z, ⟨hzU, mem_image_of_mem e hzP⟩, e.injective.ne hzx⟩

/-- Direct images of Marczewski null sets under homeomorphisms are Marczewski null. -/
theorem IsMarczewskiNull.image_homeomorph (e : X ≃ₜ Z) {Y : Set X} (hY : IsMarczewskiNull Y) :
    IsMarczewskiNull (e '' Y) := by
  intro P hP hne
  obtain ⟨Q, hQP, hQ_perf, hQ_ne, hQ_disj⟩ :=
    hY (perfect_image_homeomorph e.symm hP) (hne.image e.symm)
  refine ⟨e '' Q, ?_, perfect_image_homeomorph e hQ_perf, hQ_ne.image e,
    (Set.disjoint_image_iff e.injective).mpr hQ_disj⟩
  rintro _ ⟨x, hxQ, rfl⟩
  obtain ⟨y, hyP, rfl⟩ := hQP hxQ
  simpa using hyP

/-- Preimages of Marczewski null sets under homeomorphisms are Marczewski null. -/
theorem IsMarczewskiNull.preimage_homeomorph (e : X ≃ₜ Z) {Y : Set Z} (hY : IsMarczewskiNull Y) :
    IsMarczewskiNull (e ⁻¹' Y) := by
  have heq : e ⁻¹' Y = e.symm '' Y := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hxy⟩ ↦ by simpa [← hxy] using hy⟩
  rw [heq]
  exact hY.image_homeomorph e.symm

/-- Direct image under a homeomorphism preserves `IsMarczewskiNull` exactly. -/
@[grind =]
theorem _root_.Homeomorph.isMarczewskiNull_image_iff (e : X ≃ₜ Z) {Y : Set X} :
    IsMarczewskiNull (e '' Y) ↔ IsMarczewskiNull Y :=
  ⟨fun h ↦ by simpa using h.preimage_homeomorph e, fun h ↦ h.image_homeomorph e⟩

/-- Preimage under a homeomorphism preserves `IsMarczewskiNull` exactly. -/
@[grind =]
theorem _root_.Homeomorph.isMarczewskiNull_preimage_iff (e : X ≃ₜ Z) {Y : Set Z} :
    IsMarczewskiNull (e ⁻¹' Y) ↔ IsMarczewskiNull Y :=
  ⟨fun h ↦ by simpa using h.image_homeomorph e, fun h ↦ h.preimage_homeomorph e⟩

end BasicIdealAndSymmetries

section TopologicalGroupSymmetries

open Set
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation preserves and reflects Marczewski null sets in a topological group. -/
@[to_additive
/-- Left translation preserves and reflects Marczewski null sets in an additive topological
group. -/]
theorem isMarczewskiNull_image_mul_left_iff (t : G) {Y : Set G} :
    IsMarczewskiNull ((t * ·) '' Y) ↔ IsMarczewskiNull Y :=
  (Homeomorph.mulLeft t).isMarczewskiNull_image_iff

/-- Right translation preserves and reflects Marczewski null sets in a topological group. -/
@[to_additive
/-- Right translation preserves and reflects Marczewski null sets in an additive topological
group. -/]
theorem isMarczewskiNull_image_mul_right_iff (t : G) {Y : Set G} :
    IsMarczewskiNull ((· * t) '' Y) ↔ IsMarczewskiNull Y :=
  (Homeomorph.mulRight t).isMarczewskiNull_image_iff

/-- Inversion preserves and reflects Marczewski null sets in a topological group. -/
@[to_additive
/-- Negation preserves and reflects Marczewski null sets in an additive topological group. -/]
theorem isMarczewskiNull_inv_iff {Y : Set G} : IsMarczewskiNull Y⁻¹ ↔ IsMarczewskiNull Y :=
  (Homeomorph.inv G).isMarczewskiNull_preimage_iff

/-- Left translates of a Marczewski null set in a topological group are Marczewski null. -/
@[to_additive
/-- Left translates of a Marczewski null set in an additive topological group are Marczewski
null. -/]
theorem IsMarczewskiNull.image_mul_left {Y : Set G} (hY : IsMarczewskiNull Y) (t : G) :
    IsMarczewskiNull ((t * ·) '' Y) :=
  (isMarczewskiNull_image_mul_left_iff t).mpr hY

/-- Right translates of a Marczewski null set in a topological group are Marczewski null. -/
@[to_additive
/-- Right translates of a Marczewski null set in an additive topological group are Marczewski
null. -/]
theorem IsMarczewskiNull.image_mul_right {Y : Set G} (hY : IsMarczewskiNull Y) (t : G) :
    IsMarczewskiNull ((· * t) '' Y) :=
  (isMarczewskiNull_image_mul_right_iff t).mpr hY

/-- The pointwise inverse of a Marczewski null set in a topological group is Marczewski null. -/
@[to_additive
/-- The pointwise negation of a Marczewski null set in an additive topological group is Marczewski
null. -/]
theorem IsMarczewskiNull.inv {Y : Set G} (hY : IsMarczewskiNull Y) : IsMarczewskiNull Y⁻¹ :=
  isMarczewskiNull_inv_iff.mpr hY

end TopologicalGroupSymmetries

section ComparisonAndSharpness

open Set MeasureTheory Filter
open scoped Topology

/-- No Marczewski null subset contains a nonempty perfect subset. -/
theorem IsMarczewskiNull.not_perfect_nonempty_subset {X : Type*} [TopologicalSpace X]
    {Y P : Set X} (hY : IsMarczewskiNull Y) (hP : Perfect P) (hne : P.Nonempty) : ¬ P ⊆ Y := by
  intro hsub
  obtain ⟨Q, hQP, _, ⟨x, hxQ⟩, hQ_disj⟩ := hY hP hne
  exact Set.disjoint_left.mp hQ_disj hxQ (hsub (hQP hxQ))

/-- Every Marczewski null subset of a topological space is totally imperfect. -/
theorem IsMarczewskiNull.isTotallyImperfect {X : Type*} [TopologicalSpace X] {Y : Set X}
    (hY : IsMarczewskiNull Y) : IsTotallyImperfect Y :=
  fun _ hP hne ↦ hY.not_perfect_nonempty_subset hP hne

/-- Every Lebesgue null-measurable subset contained in a Marczewski null subset of $\mathbb{R}$ has
Lebesgue measure zero. -/
theorem IsMarczewskiNull.volume_eq_zero_of_nullMeasurableSet_subset {Y E : Set ℝ}
    (hY : IsMarczewskiNull Y) (hE : NullMeasurableSet E volume) (hsub : E ⊆ Y) : volume E = 0 :=
  hY.isTotallyImperfect.volume_eq_zero_of_nullMeasurableSet_subset hE hsub

/-- Every measurable subset contained in a Marczewski null subset of $\mathbb{R}$ has Lebesgue
measure zero. -/
theorem IsMarczewskiNull.volume_eq_zero_of_measurableSet_subset {Y E : Set ℝ}
    (hY : IsMarczewskiNull Y) (hE : MeasurableSet E) (hsub : E ⊆ Y) : volume E = 0 :=
  hY.isTotallyImperfect.volume_eq_zero_of_measurableSet_subset hE hsub

/-- In a topological space without isolated points, every closed subset of a Marczewski null set has
empty interior. -/
theorem IsMarczewskiNull.interior_eq_empty_of_isClosed_subset {X : Type*} [TopologicalSpace X]
    [PerfectSpace X] {Y F : Set X} (hY : IsMarczewskiNull Y) (hF : IsClosed F) (hsub : F ⊆ Y) :
    interior F = ∅ :=
  hY.isTotallyImperfect.interior_eq_empty_of_isClosed_subset hF hsub

/-- In a topological space without isolated points, every closed subset of a Marczewski null set is
nowhere dense. -/
theorem IsMarczewskiNull.isNowhereDense_of_isClosed_subset {X : Type*} [TopologicalSpace X]
    [PerfectSpace X] {Y F : Set X} (hY : IsMarczewskiNull Y) (hF : IsClosed F) (hsub : F ⊆ Y) :
    IsNowhereDense F :=
  hY.isTotallyImperfect.isNowhereDense_of_isClosed_subset hF hsub

/-- In a regular topological space without isolated points, every Marczewski null subset has empty
interior. -/
theorem IsMarczewskiNull.interior_eq_empty {X : Type*} [TopologicalSpace X] [PerfectSpace X]
    [RegularSpace X] {Y : Set X} (hY : IsMarczewskiNull Y) : interior Y = ∅ :=
  hY.isTotallyImperfect.interior_eq_empty

/-- In a regular topological space without isolated points, the complement of every Marczewski null
subset is dense. -/
theorem IsMarczewskiNull.dense_compl {X : Type*} [TopologicalSpace X] [PerfectSpace X]
    [RegularSpace X] {Y : Set X} (hY : IsMarczewskiNull Y) : Dense Yᶜ :=
  hY.isTotallyImperfect.dense_compl

/-- No nonempty perfect subset is Marczewski null. -/
theorem not_isMarczewskiNull_of_perfect_nonempty {X : Type*} [TopologicalSpace X] {P : Set X}
    (hP : Perfect P) (hne : P.Nonempty) : ¬ IsMarczewskiNull P :=
  fun h ↦ h.not_perfect_nonempty_subset hP hne Subset.rfl

/-- In a nonempty topological space without isolated points, the full space is not Marczewski
null. -/
@[grind .]
theorem not_isMarczewskiNull_univ {X : Type*} [TopologicalSpace X] [PerfectSpace X] [Nonempty X] :
    ¬ IsMarczewskiNull (univ : Set X) :=
  not_isMarczewskiNull_of_perfect_nonempty (PerfectSpace.univ_perfect X) univ_nonempty

/-- In Cantor space $\mathbb{N} \to \mathrm{Bool}$, the basic cylinder
$\{x \mid x(0) = \mathrm{false}\}$ is clopen. -/
theorem isClopen_cantor_eval_zero_false : IsClopen {x : ℕ → Bool | x 0 = false} :=
  isClopen_discrete {false} |>.preimage (continuous_apply 0)

private lemma exists_fin_bound_of_mem_nhds_pi {x : ℕ → Bool} {U : Set (ℕ → Bool)} (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ y : ℕ → Bool, (∀ i < N, y i = x i) → y ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hsub⟩ := hU
  refine ⟨I.sup id + 1, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact mem_of_mem_nhds (ht i)

/-- Sharpness against nowhere density: in Cantor space $\mathbb{N} \to \mathrm{Bool}$, the subset
$\{x \mid \forall n,\; x(2n) = \mathrm{false}\}$ is closed, compact, perfect, nonempty, and nowhere
dense, yet not Marczewski null. -/
theorem exists_isClosed_isNowhereDense_not_isMarczewskiNull :
    ∃ F : Set (ℕ → Bool), IsClosed F ∧ IsCompact F ∧ Perfect F ∧ F.Nonempty ∧
      IsNowhereDense F ∧ ¬ IsMarczewskiNull F := by
  let F : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ n : ℕ, x (2 * n) = false}
  have hF_closed : IsClosed F := by
    have h_eq : F = ⋂ n : ℕ, (fun x : ℕ → Bool ↦ x (2 * n)) ⁻¹' {false} := by
      ext x
      simp [F]
    rw [h_eq]
    exact isClosed_iInter fun n ↦ (isClosed_discrete {false}).preimage (continuous_apply (2 * n))
  have hF_compact : IsCompact F := hF_closed.isCompact
  have hF_ne : F.Nonempty := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  have hF_perf : Perfect F := by
    refine ⟨hF_closed, preperfect_iff_nhds.mpr fun x hxF U hU ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_fin_bound_of_mem_nhds_pi hU
    let y : ℕ → Bool := PiNat.flipAt (2 * N + 1) x
    have hyU : y ∈ U := hN y fun i hi ↦ by
      rw [show y = PiNat.flipAt (2 * N + 1) x from rfl, PiNat.coe_flipAt]
      exact TauCeti.bitFlip_apply_of_ne (by omega) x
    have hyF : y ∈ F := fun n ↦ by
      dsimp only [y]
      rw [PiNat.coe_flipAt, TauCeti.bitFlip_apply_of_ne (by omega) x]
      exact hxF n
    have hyx : y ≠ x := fun h ↦ by
      have hcoord := congrFun h (2 * N + 1)
      simp [y] at hcoord
    exact ⟨y, ⟨hyU, hyF⟩, hyx⟩
  have hF_nwd : IsNowhereDense F := by
    refine hF_closed.isNowhereDense_iff.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
    obtain ⟨N, hN⟩ := exists_fin_bound_of_mem_nhds_pi (isOpen_interior.mem_nhds hx)
    let y : ℕ → Bool := PiNat.flipAt (2 * N) x
    have hyF : y ∈ F := interior_subset (hN y fun i hi ↦ by
      rw [show y = PiNat.flipAt (2 * N) x from rfl, PiNat.coe_flipAt]
      exact TauCeti.bitFlip_apply_of_ne (by omega) x)
    have hxF : x (2 * N) = false := (interior_subset hx) N
    have hy_true : y (2 * N) = true := by simp [y, hxF]
    have hy_false : y (2 * N) = false := hyF N
    simp [hy_true] at hy_false
  exact ⟨F, hF_closed, hF_compact, hF_perf, hF_ne, hF_nwd,
    not_isMarczewskiNull_of_perfect_nonempty hF_perf hF_ne⟩

/-- In any completely metrizable space containing a nonempty perfect subset, no Bernstein set is
Marczewski null. -/
theorem IsBernsteinSet.not_isMarczewskiNull_of_perfect {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] {B P : Set X} (hB : IsBernsteinSet B)
    (hP : Perfect P) (hne : P.Nonempty) : ¬ IsMarczewskiNull B := by
  intro hMar
  obtain ⟨Q, _, hQ_perf, hQ_ne, hQ_disj⟩ := hMar hP hne
  obtain ⟨x, hxQ, hxB⟩ := hB.inter_perfect_nonempty hQ_perf hQ_ne
  exact Set.disjoint_left.mp hQ_disj hxQ hxB

/-- In any nonempty completely metrizable space without isolated points, no Bernstein set is
Marczewski null. -/
theorem IsBernsteinSet.not_isMarczewskiNull {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] {B : Set X}
    (hB : IsBernsteinSet B) : ¬ IsMarczewskiNull B :=
  hB.not_isMarczewskiNull_of_perfect (PerfectSpace.univ_perfect X) univ_nonempty

/-- Strict separation of $s_0$ from total imperfection: every nonempty second-countable complete
metric space without isolated points admits a totally imperfect subset that is not Marczewski
null. -/
theorem exists_isTotallyImperfect_and_not_isMarczewskiNull {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X] :
    ∃ B : Set X, IsTotallyImperfect B ∧ ¬ IsMarczewskiNull B := by
  obtain ⟨B, hB⟩ := exists_isBernsteinSet X
  exact ⟨B, hB.isTotallyImperfect, hB.not_isMarczewskiNull⟩

end ComparisonAndSharpness

section SmallSetsAndSigmaIdeal

open Set Filter Metric Function Cardinal TopologicalSpace
open scoped Cardinal Topology ENNReal

private lemma perfect_range_of_continuous_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : (ℕ → Bool) → X} (hg_cont : Continuous g) (hg_inj : Injective g) :
    IsCompact (range g) ∧ Perfect (range g) ∧ (range g).Nonempty := by
  have hcomp : IsCompact (range g) := isCompact_range hg_cont
  refine ⟨hcomp, ⟨hcomp.isClosed, preperfect_iff_nhds.mpr ?_⟩, range_nonempty g⟩
  rintro _ ⟨w, rfl⟩ U hU
  let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
  have h_tendsto : Tendsto wSeq atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
      fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
  obtain ⟨n, hnU⟩ := ((hg_cont.tendsto w).comp h_tendsto).eventually hU |>.exists
  refine ⟨g (wSeq n), ⟨hnU, mem_range_self (wSeq n)⟩, hg_inj.ne fun h ↦ ?_⟩
  have h_coord : wSeq n n = w n := congrFun h n
  simp [wSeq] at h_coord

/-- In any completely metrizable space, every subset of cardinality strictly less than
$\mathfrak{c}$ is Marczewski null. -/
theorem isMarczewskiNull_of_card_lt_continuum {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {Y : Set X} (hY : #Y < 𝔠) : IsMarczewskiNull Y := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  intro P hP hne
  obtain ⟨Q, hdisj, hQ⟩ := hP.exists_disjoint_family_isCompact_perfect_nonempty hne
  by_contra! h_all
  have h_inter : ∀ z : ℕ → Bool, (Q z ∩ Y).Nonempty := fun z ↦
    Set.not_disjoint_iff.mp (h_all (Q z) (hQ z).2.2.2 (hQ z).2.1 (hQ z).2.2.1)
  choose y hy using h_inter
  have hinj : Injective (fun z : ℕ → Bool ↦ (⟨y z, (hy z).2⟩ : Y)) := fun z₁ z₂ h_eq ↦ by
    have hy_eq : y z₁ = y z₂ := congrArg Subtype.val h_eq
    by_contra hz
    exact Set.disjoint_left.mp (hdisj hz) (hy z₁).1 (hy_eq ▸ (hy z₂).1)
  have hle : Cardinal.lift.{_, 0} #(ℕ → Bool) ≤ Cardinal.lift.{0, _} #Y :=
    Cardinal.lift_mk_le'.mpr ⟨⟨fun z : ℕ → Bool ↦ (⟨y z, (hy z).2⟩ : Y), hinj⟩⟩
  simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
    Cardinal.two_power_aleph0, Cardinal.lift_continuum] at hle
  exact not_lt_of_ge hle hY

/-- In any completely metrizable space, every countable subset is Marczewski null. -/
theorem _root_.Set.Countable.isMarczewskiNull {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {Y : Set X} (hY : Y.Countable) : IsMarczewskiNull Y :=
  isMarczewskiNull_of_card_lt_continuum (hY.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)

/-- In any completely metrizable space, every singleton is Marczewski null. -/
@[grind .]
theorem isMarczewskiNull_singleton {X : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    (x : X) : IsMarczewskiNull ({x} : Set X) :=
  (Set.countable_singleton x).isMarczewskiNull

/-- In any completely metrizable space, a subset $Y$ is Marczewski null if and only if every
nonempty perfect subset $P$ contains a nonempty perfect subset $Q \subseteq P$ whose intersection
$Q \cap Y$ has cardinality strictly less than $\mathfrak{c}$. -/
theorem isMarczewskiNull_iff_forall_perfect_exists_card_lt_continuum {X : Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] {Y : Set X} :
    IsMarczewskiNull Y ↔
      ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty →
        ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ #(Q ∩ Y : Set X) < 𝔠 := by
  refine ⟨fun hY P hP hne ↦ ?_, fun h P hP hne ↦ ?_⟩
  · obtain ⟨Q, hQP, hQ_perf, hQ_ne, hQ_disj⟩ := hY hP hne
    refine ⟨Q, hQP, hQ_perf, hQ_ne, ?_⟩
    rw [hQ_disj.inter_eq]
    simpa using Cardinal.continuum_pos
  · obtain ⟨Q, hQP, hQ_perf, hQ_ne, hQY_lt⟩ := h hP hne
    obtain ⟨R, hRQ, hR_perf, hR_ne, hR_disj⟩ :=
      (isMarczewskiNull_of_card_lt_continuum hQY_lt) hQ_perf hQ_ne
    refine ⟨R, hRQ.trans hQP, hR_perf, hR_ne, ?_⟩
    rw [disjoint_left]
    intro x hxR hxY
    exact Set.disjoint_left.mp hR_disj hxR ⟨hRQ hxR, hxY⟩

private lemma exists_isCompact_perfect_nonempty_disjoint_ediam_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] {P Z : Set X} (hP : Perfect P) (hne : P.Nonempty)
    (hZ : IsMarczewskiNull Z) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Q ⊆ P, IsCompact Q ∧ Perfect Q ∧ Q.Nonempty ∧ Disjoint Q Z ∧ Metric.ediam Q ≤ ε := by
  obtain ⟨Q₀, hQ₀P, hQ₀_perf, hQ₀_ne, hQ₀_disj⟩ := hZ hP hne
  obtain ⟨f, hf_range, hf_cont, hf_inj⟩ := hQ₀_perf.exists_nat_bool_injection hQ₀_ne
  let x₀ : ℕ → Bool := fun _ ↦ false
  have hnhds : f ⁻¹' Metric.eball (f x₀) (ε / 2) ∈ 𝓝 x₀ :=
    (Metric.isOpen_eball.preimage hf_cont).mem_nhds
      (Metric.mem_eball_self (ENNReal.half_pos hε.ne'))
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  let N : ℕ := I.sup id + 1
  let w : List Bool := List.replicate N false
  have h_ball : PiNat.wordCylinder w ⊆ f ⁻¹' Metric.eball (f x₀) (ε / 2) := by
    intro y hy
    refine hsub fun i hi ↦ ?_
    have hi_len : i < w.length := by
      simpa [w, N] using Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hyi : y i = false := by
      simpa [w] using (PiNat.mem_wordCylinder_iff.mp hy i hi_len)
    simpa [x₀, hyi] using mem_of_mem_nhds (ht i)
  let g : (ℕ → Bool) → X := f ∘ PiNat.prependWord w
  have hg_cont : Continuous g := hf_cont.comp (PiNat.continuous_prependWord w)
  have hg_inj : Injective g := hf_inj.comp (PiNat.prependWord_injective w)
  obtain ⟨hcomp, hperf, hne_g⟩ := perfect_range_of_continuous_injective hg_cont hg_inj
  have h_range_eq : range g = f '' PiNat.wordCylinder w := by
    rw [range_comp, PiNat.range_prependWord]
  have h_sub_Q₀ : range g ⊆ Q₀ := (range_comp_subset_range _ _).trans hf_range
  have h_ediam : Metric.ediam (range g) ≤ ε := by
    rw [h_range_eq]
    calc
      Metric.ediam (f '' PiNat.wordCylinder w) ≤ Metric.ediam (Metric.eball (f x₀) (ε / 2)) :=
        Metric.ediam_mono (image_subset_iff.mpr h_ball)
      _ ≤ 2 * (ε / 2) := Metric.ediam_eball_le
      _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  exact ⟨range g, h_sub_Q₀.trans hQ₀P, hcomp, hperf, hne_g, hQ₀_disj.mono_left h_sub_Q₀, h_ediam⟩

private lemma exists_pair_isCompact_perfect_nonempty_disjoint_ediam_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] {P Z : Set X} (hP : Perfect P) (hne : P.Nonempty)
    (hZ : IsMarczewskiNull Z) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Q₀ Q₁ : Set X,
      (Q₀ ⊆ P ∧ IsCompact Q₀ ∧ Perfect Q₀ ∧ Q₀.Nonempty ∧ Disjoint Q₀ Z ∧ Metric.ediam Q₀ ≤ ε) ∧
      (Q₁ ⊆ P ∧ IsCompact Q₁ ∧ Perfect Q₁ ∧ Q₁.Nonempty ∧ Disjoint Q₁ Z ∧ Metric.ediam Q₁ ≤ ε) ∧
      Disjoint Q₀ Q₁ := by
  obtain ⟨F, hF_disj, hF⟩ := hP.exists_disjoint_family_isCompact_perfect_nonempty hne
  let z₀ : ℕ → Bool := fun _ ↦ false
  let z₁ : ℕ → Bool := fun _ ↦ true
  have hz_ne : z₀ ≠ z₁ := fun h ↦ by
    have h0 := congrFun h 0
    simp [z₀, z₁] at h0
  obtain ⟨Q₀, hQ₀F, hQ₀_comp, hQ₀_perf, hQ₀_ne, hQ₀_disj, hQ₀_diam⟩ :=
    exists_isCompact_perfect_nonempty_disjoint_ediam_le (hF z₀).2.1 (hF z₀).2.2.1 hZ hε
  obtain ⟨Q₁, hQ₁F, hQ₁_comp, hQ₁_perf, hQ₁_ne, hQ₁_disj, hQ₁_diam⟩ :=
    exists_isCompact_perfect_nonempty_disjoint_ediam_le (hF z₁).2.1 (hF z₁).2.2.1 hZ hε
  refine ⟨Q₀, Q₁,
    ⟨hQ₀F.trans (hF z₀).2.2.2, hQ₀_comp, hQ₀_perf, hQ₀_ne, hQ₀_disj, hQ₀_diam⟩,
    ⟨hQ₁F.trans (hF z₁).2.2.2, hQ₁_comp, hQ₁_perf, hQ₁_ne, hQ₁_disj, hQ₁_diam⟩,
    (hF_disj hz_ne).mono hQ₀F hQ₁F⟩

/-- **$\sigma$-Ideal Closure of the Marczewski Ideal**: in any completely metrizable space,
countable unions of Marczewski null subsets are Marczewski null. -/
theorem IsMarczewskiNull.iUnion {X : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    {Y : ℕ → Set X} (hY : ∀ n : ℕ, IsMarczewskiNull (Y n)) : IsMarczewskiNull (⋃ n, Y n) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  intro P hP hne
  let ε : ℕ → ℝ≥0∞ := fun n ↦ (1 / 2 : ℝ≥0∞) ^ n
  have hε_pos (n : ℕ) : 0 < ε n := ENNReal.pow_pos (by simp) n
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨A₀, hA₀P, hA₀_comp, hA₀_perf, hA₀_ne, hA₀_disj, _⟩ :=
    exists_isCompact_perfect_nonempty_disjoint_ediam_le hP hne (hY 0) (hε_pos 0)
  let Node := {S : Set X // IsCompact S ∧ Perfect S ∧ S.Nonempty}
  choose split0 split1 hsplit0 hsplit1 hsplit_disj using
    fun (S : Node) (n : ℕ) ↦
      exists_pair_isCompact_perfect_nonempty_disjoint_ediam_le
        S.property.2.1 S.property.2.2 (hY (n + 1)) (hε_pos (n + 1))
  let D : List Bool → Node := fun l ↦ l.rec
    ⟨A₀, hA₀_comp, hA₀_perf, hA₀_ne⟩
    fun b l S ↦ match b with
      | false => ⟨split0 S l.length, (hsplit0 S l.length).2.1, (hsplit0 S l.length).2.2.1,
          (hsplit0 S l.length).2.2.2.1⟩
      | true => ⟨split1 S l.length, (hsplit1 S l.length).2.1, (hsplit1 S l.length).2.2.1,
          (hsplit1 S l.length).2.2.2.1⟩
  let A : List Bool → Set X := fun l ↦ (D l).val
  have hanti : CantorScheme.ClosureAntitone A := by
    refine CantorScheme.Antitone.closureAntitone (fun l b ↦ ?_) fun l ↦ (D l).property.2.1.isClosed
    cases b
    · exact (hsplit0 (D l) l.length).1
    · exact (hsplit1 (D l) l.length).1
  have hdisj : CantorScheme.Disjoint A := by
    rintro l (a | a) (b | b) hab
    · exact absurd rfl hab
    · exact hsplit_disj (D l) l.length
    · exact (hsplit_disj (D l) l.length).symm
    · exact absurd rfl hab
  have hdiam : CantorScheme.VanishingDiam A := fun x ↦ by
    refine (tendsto_add_atTop_iff_nat 1).mp <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_add_atTop_iff_nat 1).mpr hε_tendsto) (fun _ ↦ bot_le) fun n ↦ ?_
    rw [PiNat.res_succ]
    change Metric.ediam (A (x n :: PiNat.res x n)) ≤ ε (n + 1)
    cases hx : x n
    · simpa [A, D, hx, PiNat.res_length] using (hsplit0 (D (PiNat.res x n)) n).2.2.2.2.2
    · simpa [A, D, hx, PiNat.res_length] using (hsplit1 (D (PiNat.res x n)) n).2.2.2.2.2
  have hdom : (CantorScheme.inducedMap A).1 = Set.univ :=
    hanti.map_of_vanishingDiam hdiam fun l ↦ (D l).property.2.2
  let g : (ℕ → Bool) → X := fun x ↦
    (CantorScheme.inducedMap A).2 ⟨x, hdom ▸ mem_univ x⟩
  have hg_cont : Continuous g := hdiam.map_continuous.comp (by fun_prop)
  have hg_inj : Injective g := fun x y hxy ↦
    congrArg Subtype.val (hdisj.map_injective hxy)
  obtain ⟨_, hQ_perf, hQ_ne⟩ := perfect_range_of_continuous_injective hg_cont hg_inj
  refine ⟨range g, ?_, hQ_perf, hQ_ne, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hx0 : g x ∈ A [] := by
      simpa using CantorScheme.map_mem (A := A) ⟨x, hdom ▸ mem_univ x⟩ 0
    exact hA₀P hx0
  · rw [disjoint_iUnion_right]
    intro n
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ hxYn
    cases n with
    | zero =>
      have hx0 : g x ∈ A [] := by
        simpa using CantorScheme.map_mem (A := A) ⟨x, hdom ▸ mem_univ x⟩ 0
      exact Set.disjoint_left.mp hA₀_disj hx0 hxYn
    | succ m =>
      have hxm : g x ∈ A (x m :: PiNat.res x m) := by
        simpa [PiNat.res_succ] using
          CantorScheme.map_mem (A := A) ⟨x, hdom ▸ mem_univ x⟩ (m + 1)
      cases hx : x m
      · have hdisj_m := (hsplit0 (D (PiNat.res x m)) m).2.2.2.2.1
        exact Set.disjoint_left.mp hdisj_m (by simpa [A, D, hx, PiNat.res_length] using hxm) hxYn
      · have hdisj_m := (hsplit1 (D (PiNat.res x m)) m).2.2.2.2.1
        exact Set.disjoint_left.mp hdisj_m (by simpa [A, D, hx, PiNat.res_length] using hxm) hxYn

/-- Countable indexed unions of Marczewski null sets are Marczewski null in any completely
metrizable space. -/
theorem IsMarczewskiNull.biUnion_countable {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {ι : Type*} {s : Set ι} (hs : s.Countable)
    {Y : ι → Set X} (hY : ∀ i ∈ s, IsMarczewskiNull (Y i)) :
    IsMarczewskiNull (⋃ i ∈ s, Y i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using isMarczewskiNull_empty
  · obtain ⟨f, hf⟩ := hs.exists_surjective hne
    have h_eq : (⋃ i ∈ s, Y i) = ⋃ n : ℕ, Y (f n).val := by
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun ⟨i, his, hxi⟩ ↦ ?_, fun ⟨n, hxn⟩ ↦ ⟨(f n).val, (f n).property, hxn⟩⟩
      obtain ⟨n, hn⟩ := hf ⟨i, his⟩
      exact ⟨n, by simpa [hn] using hxi⟩
    rw [h_eq]
    exact IsMarczewskiNull.iUnion fun n ↦ hY (f n).val (f n).property

private def IsPerfAntichain {X : Type*} [TopologicalSpace X] (𝒞 : Set (Set X)) : Prop :=
  (∀ P ∈ 𝒞, Perfect P ∧ P.Nonempty) ∧ 𝒞.Pairwise (fun P Q ↦ (P ∩ Q).Countable)

private lemma exists_maximal_isPerfAntichain {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] :
    ∃ 𝒜 : Set (Set X),
      IsPerfAntichain 𝒜 ∧
      #𝒜 ≥ 𝔠 ∧
      (∀ P : Set X, Perfect P → P.Nonempty → ∃ Q ∈ 𝒜, ¬ (P ∩ Q).Countable) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨F, hF_disj, hF⟩ :=
    (PerfectSpace.univ_perfect X).exists_disjoint_family_isCompact_perfect_nonempty univ_nonempty
  let 𝒞₀ : Set (Set X) := range F
  have h𝒞₀_mem : IsPerfAntichain 𝒞₀ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(hF z).2.1, (hF z).2.2.1⟩
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
      have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (congrArg F h)
      rw [(hF_disj hz_ne).inter_eq]
      exact countable_empty
  have hzorn := zorn_subset_nonempty {𝒞 : Set (Set X) | IsPerfAntichain 𝒞}
    (fun c hc_sub hc_chain hc_ne ↦ ?_) 𝒞₀ h𝒞₀_mem
  · obtain ⟨𝒜, h𝒜_sub, h𝒜_max⟩ := hzorn
    refine ⟨𝒜, h𝒜_max.1, ?_, fun P hP hne ↦ ?_⟩
    · have hF_inj : Injective (fun z : ℕ → Bool ↦ (⟨F z, h𝒜_sub (mem_range_self z)⟩ : 𝒜)) := by
        intro z₁ z₂ h_eq
        have hF_eq : F z₁ = F z₂ := congrArg Subtype.val h_eq
        by_contra hz
        obtain ⟨x, hx⟩ := (hF z₁).2.2.1
        exact Set.disjoint_left.mp (hF_disj hz) hx (hF_eq ▸ hx)
      have hle : Cardinal.lift.{_, 0} #(ℕ → Bool) ≤ Cardinal.lift.{0, _} #𝒜 :=
        Cardinal.lift_mk_le'.mpr ⟨⟨fun z ↦ ⟨F z, h𝒜_sub (mem_range_self z)⟩, hF_inj⟩⟩
      simpa using hle
    · by_contra! h_cnt
      have h_ins : IsPerfAntichain (insert P 𝒜) := by
        refine ⟨?_, ?_⟩
        · rintro R (rfl | hR)
          · exact ⟨hP, hne⟩
          · exact h𝒜_max.1.1 R hR
        · refine h𝒜_max.1.2.insert fun Q hQ _ ↦ ⟨h_cnt Q hQ, ?_⟩
          rw [inter_comm]
          exact h_cnt Q hQ
      have h_eq : insert P 𝒜 = 𝒜 :=
        (h𝒜_max.2 h_ins (subset_insert P 𝒜)).antisymm (subset_insert P 𝒜)
      have hP𝒜 : P ∈ 𝒜 := h_eq ▸ mem_insert P 𝒜
      exact not_countable_of_perfect_nonempty hP hne (by simpa using h_cnt P hP𝒜)
  · refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun 𝒞 h𝒞 ↦ subset_sUnion_of_mem h𝒞⟩
    · rintro P ⟨𝒞, h𝒞c, hP𝒞⟩
      exact (hc_sub h𝒞c).1 P hP𝒞
    · rintro P ⟨𝒞₁, h𝒞₁c, hP𝒞₁⟩ Q ⟨𝒞₂, h𝒞₂c, hQ𝒞₂⟩ hPQ
      rcases hc_chain.total h𝒞₁c h𝒞₂c with h12 | h21
      · exact (hc_sub h𝒞₂c).2 (h12 hP𝒞₁) hQ𝒞₂ hPQ
      · exact (hc_sub h𝒞₁c).2 hP𝒞₁ (h21 hQ𝒞₂) hPQ

universe u

/-- **Continuum-Sized Marczewski Null Sets**: every nonempty Polish space without isolated points
contains a Marczewski null subset of cardinality $\mathfrak{c}$. -/
theorem exists_isMarczewskiNull_and_card_eq_continuum {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [PerfectSpace X] [Nonempty X] :
    ∃ Y : Set X, IsMarczewskiNull Y ∧ #Y = 𝔠 := by
  classical
  obtain ⟨𝒜, h𝒜_anti, h𝒜_ge, h𝒜_max⟩ := exists_maximal_isPerfAntichain (X := X)
  have h𝒜_le : #𝒜 ≤ 𝔠 := by
    have hinj : Injective (fun Q : 𝒜 ↦ (⟨Q.val, (h𝒜_anti.1 Q.val Q.property).1.isClosed⟩ :
        {F : Set X | IsClosed F})) :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun s : {F : Set X | IsClosed F} ↦ s.val) h)
    exact (Cardinal.mk_le_of_injective hinj).trans (card_isClosed_le_continuum X)
  have h𝒜_eq : #𝒜 = 𝔠 := le_antisymm h𝒜_le h𝒜_ge
  have hord_eq : #(Cardinal.continuum.{u}.ord.ToType) = #𝒜 := by
    rw [Cardinal.mk_ord_toType, h𝒜_eq]
  obtain ⟨e⟩ := Cardinal.eq.mp hord_eq
  let Q : Cardinal.continuum.{u}.ord.ToType → Set X := fun α ↦ (e α).val
  have hQ_perf (α : Cardinal.continuum.{u}.ord.ToType) : Perfect (Q α) :=
    (h𝒜_anti.1 (Q α) (e α).property).1
  have hQ_ne (α : Cardinal.continuum.{u}.ord.ToType) : (Q α).Nonempty :=
    (h𝒜_anti.1 (Q α) (e α).property).2
  have hQ_cnt {α β : Cardinal.continuum.{u}.ord.ToType} (h : α ≠ β) :
      (Q α ∩ Q β).Countable :=
    h𝒜_anti.2 (e α).property (e β).property fun h_eq ↦ h (e.injective (Subtype.ext h_eq))
  have hex_y (α : Cardinal.continuum.{u}.ord.ToType) :
      ∃ y ∈ Q α, ∀ β < α, y ∉ Q β := by
    let ι := {β : Cardinal.continuum.{u}.ord.ToType // β < α}
    let U : Set X := ⋃ β : ι, (Q β.val ∩ Q α)
    have hι_lt : #ι < 𝔠 :=
      (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
        (Cardinal.mk_ord_toType _)
    have hU_lt : #U < 𝔠 := by
      have h_le : #U ≤ #(Σ β : ι, (Q β.val ∩ Q α : Set X)) := by
        refine Cardinal.mk_le_of_surjective
          (f := fun p : (Σ β : ι, (Q β.val ∩ Q α : Set X)) ↦
            (⟨p.2.val, mem_iUnion.mpr ⟨p.1, p.2.property⟩⟩ : U)) ?_
        rintro ⟨x, hx⟩
        obtain ⟨β, hβ⟩ := mem_iUnion.mp hx
        exact ⟨⟨β, ⟨x, hβ⟩⟩, rfl⟩
      have h_sigma : #(Σ β : ι, (Q β.val ∩ Q α : Set X)) ≤ #ι * ℵ₀ := by
        rw [Cardinal.mk_sigma]
        calc
          Cardinal.sum (fun β : ι ↦ #(Q β.val ∩ Q α : Set X)) ≤ Cardinal.sum (fun _ : ι ↦ ℵ₀) :=
            Cardinal.sum_le_sum _ _ fun β ↦ (hQ_cnt β.property.ne).le_aleph0
          _ = #ι * ℵ₀ := Cardinal.sum_const' ι ℵ₀
      exact (h_le.trans h_sigma).trans_lt
        (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hι_lt Cardinal.aleph0_lt_continuum)
    have hdiff_ne : (Q α \ U).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h_empty
      have hsub : Q α ⊆ U := sdiff_eq_empty.mp h_empty
      exact not_lt_of_ge ((hQ_perf α).continuum_le_mk (hQ_ne α))
        ((Cardinal.mk_le_mk_of_subset hsub).trans_lt hU_lt)
    obtain ⟨y, hyQ, hyU⟩ := hdiff_ne
    refine ⟨y, hyQ, fun β hβα hyβ ↦ hyU (mem_iUnion.mpr ⟨⟨β, hβα⟩, hyβ, hyQ⟩)⟩
  choose y hyQ hy_prev using hex_y
  have hy_inj : Injective y := by
    intro α β h
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (hy_prev β α hlt (h ▸ hyQ α))
    · rfl
    · exact False.elim (hy_prev α β hgt (h.symm ▸ hyQ β))
  refine ⟨range y, ?_, ?_⟩
  · rw [isMarczewskiNull_iff_forall_perfect_exists_card_lt_continuum]
    intro P hP hne
    obtain ⟨Q', hQ'𝒜, hQ'_nc⟩ := h𝒜_max P hP hne
    obtain ⟨α, hα⟩ := e.surjective ⟨Q', hQ'𝒜⟩
    have hQα_eq : Q α = Q' := congrArg Subtype.val hα
    obtain ⟨R, hR_perf, hR_ne, hR_sub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
      (hP.isClosed.inter (hQ_perf α).isClosed) (hQα_eq ▸ hQ'_nc)
    refine ⟨R, hR_sub.trans inter_subset_left, hR_perf, hR_ne, ?_⟩
    let J : Set Cardinal.continuum.{u}.ord.ToType := {β | β ≤ α}
    have hJ_lt : #J < 𝔠 := by
      have h_sub : J ⊆ insert α {β : Cardinal.continuum.{u}.ord.ToType | β < α} :=
        fun β (hβ : β ≤ α) ↦ by
          rcases eq_or_lt_of_le hβ with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr hlt
      have hι_lt : #{β : Cardinal.continuum.{u}.ord.ToType // β < α} < 𝔠 :=
        (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
          (Cardinal.mk_ord_toType _)
      have h_ins_lt : #(insert α {β : Cardinal.continuum.{u}.ord.ToType | β < α} :
          Set Cardinal.continuum.{u}.ord.ToType) < 𝔠 :=
        (Cardinal.mk_insert_le).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hι_lt
            (by simpa using (Cardinal.nat_lt_continuum 1)))
      exact (Cardinal.mk_le_mk_of_subset h_sub).trans_lt h_ins_lt
    have hRY_sub : R ∩ range y ⊆ range (fun β : J ↦ y β.val) := by
      rintro x ⟨hxR, ⟨β, rfl⟩⟩
      refine ⟨⟨β, mem_ofPred.mpr (le_of_not_gt fun hlt ↦ ?_)⟩, rfl⟩
      exact hy_prev β α hlt (hR_sub hxR).2
    exact (Cardinal.mk_le_mk_of_subset hRY_sub).trans_lt
      (Cardinal.mk_range_le.trans_lt hJ_lt)
  · have hle_range : #(range y : Set X) = #(Cardinal.continuum.{u}.ord.ToType) := by
      simpa using Cardinal.mk_range_eq_of_injective hy_inj
    rwa [Cardinal.mk_ord_toType] at hle_range

end SmallSetsAndSigmaIdeal

section Witnesses

open Set Cardinal
open scoped Cardinal

/-- The canonical Bernstein set `bernsteinSetReal ⊆ ℝ` is totally imperfect yet not Marczewski
null. -/
theorem not_isMarczewskiNull_bernsteinSetReal : ¬ IsMarczewskiNull bernsteinSetReal :=
  isBernsteinSet_bernsteinSetReal.not_isMarczewskiNull

/-- Positive non-vacuity witness for `IsMarczewskiNull` on a nontrivial topological space (`ℝ`). -/
theorem exists_nontrivial_isMarczewskiNull :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Y : Set X),
      IsMarczewskiNull Y :=
  ⟨ℝ, inferInstance, inferInstance, range ((↑) : ℚ → ℝ),
    Set.Countable.isMarczewskiNull (Set.countable_range ((↑) : ℚ → ℝ))⟩

/-- Negative non-tautology witness for `IsMarczewskiNull` on a nontrivial space (`ℝ`). -/
theorem exists_nontrivial_not_isMarczewskiNull :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Y : Set X),
      ¬ IsMarczewskiNull Y :=
  ⟨ℝ, inferInstance, inferInstance, univ, not_isMarczewskiNull_univ⟩

/-- Positive non-vacuity witness for `IsMarczewskiNull` on Cantor space `ℕ → Bool`. -/
theorem exists_nontrivial_isMarczewskiNull_cantor :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Y : Set X),
      IsMarczewskiNull Y :=
  ⟨ℕ → Bool, inferInstance, inferInstance, {fun _ ↦ false}, isMarczewskiNull_singleton _⟩

/-- Negative non-tautology witness for `IsMarczewskiNull` on Cantor space `ℕ → Bool` via a closed
nowhere dense perfect subset. -/
theorem exists_nontrivial_not_isMarczewskiNull_cantor :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Y : Set X),
      ¬ IsMarczewskiNull Y :=
  let ⟨F, _, _, _, _, _, hF⟩ := exists_isClosed_isNowhereDense_not_isMarczewskiNull
  ⟨ℕ → Bool, inferInstance, inferInstance, F, hF⟩

/-- Existence of a continuum-sized Marczewski null subset on a nontrivial Polish space (`ℝ`). -/
theorem exists_nontrivial_isMarczewskiNull_and_card_eq_continuum :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Y : Set X),
      IsMarczewskiNull Y ∧ #Y = 𝔠 :=
  let ⟨Y, hY_null, hY_card⟩ := exists_isMarczewskiNull_and_card_eq_continuum (X := ℝ)
  ⟨ℝ, inferInstance, inferInstance, Y, hY_null, hY_card⟩

end Witnesses

end Descriptive
