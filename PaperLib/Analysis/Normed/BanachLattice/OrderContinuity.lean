module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Order-Continuous Norms, Monotone Completeness, and KB-Spaces

This module develops the core theory of order-continuous norms, monotonically complete Banach
lattices, Kantorovich–Banach (`KB`-) spaces, reflexive KB-spaces, and monotone completeness of
strong duals on Mathlib's canonical normed-lattice (`HasSolidNorm`) and weak-topology
(`WeakSpace ℝ E`) carriers:

1. **Core classes and equivalences**:
   - `IsMonotonicallyComplete`: every nonempty upward-directed norm-bounded subset of the positive
     cone has a least upper bound, together with the monotone-net equivalence
     `isMonotonicallyComplete_iff_net`.
   - `IsKBSpace`: every nonempty upward-directed norm-bounded subset of the positive cone converges
     in norm along its natural order filter, together with the increasing-sequence characterization
     `isKBSpace_iff_forall_monotone_norm_bdd` and the decomposition
     `isKBSpace_iff_hasOrderContinuousNorm_and_isMonotonicallyComplete`.
   - `HasOrderContinuousNorm`: every nonempty order-bounded upward-directed subset of the positive
     cone converges in norm, together with the increasing-sequence characterization
     `hasOrderContinuousNorm_iff_forall_monotone_bddAbove` and the downward-directed infimum
     characterization `hasOrderContinuousNorm_iff_forall_isGLB_zero`.
2. **Reflexive Banach lattices**:
   - `isKBSpace_of_surjective_inclusionInDoubleDual`: every reflexive real Banach lattice is a
     KB-space (via Dini-type weak-to-norm convergence for directed subsets).
3. **Monotone completeness of strong duals**:
   - `StrongDual.directedSup`, `StrongDual.directedSup_apply`,
     `StrongDual.directedSup_apply_of_nonneg`, `StrongDual.exists_isLUB_of_directedOn_norm_bdd`:
     every nonempty upward-directed norm-bounded family of positive functionals in `StrongDual ℝ E`
     admits an explicit least upper bound in `StrongDual ℝ E` given by
     `x ↦ sSup_φ φ(x⁺) - sSup_φ φ(x⁻)`.

Weak compactness of order intervals in order-continuous Banach lattices is developed in
`PaperLib.Analysis.Normed.BanachLattice.WeakCompactness`, and concrete witnesses
(`Lp ℝ p μ` for `1 ≤ p < ∞` and `C₀(ℕ, ℝ)`) are developed in
`PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples`.

## Main declarations

- `IsMonotonicallyComplete`, `isMonotonicallyComplete_iff`, `isMonotonicallyComplete_iff_net`
- `IsKBSpace`, `isKBSpace_iff`, `IsKBSpace.hasOrderContinuousNorm`,
  `IsKBSpace.isMonotonicallyComplete`,
  `isKBSpace_iff_hasOrderContinuousNorm_and_isMonotonicallyComplete`
- `HasOrderContinuousNorm`, `hasOrderContinuousNorm_iff`,
  `tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm`,
  `hasOrderContinuousNorm_of_forall_monotone_bddAbove`,
  `hasOrderContinuousNorm_iff_forall_monotone_bddAbove`,
  `hasOrderContinuousNorm_iff_forall_isGLB_zero`,
  `tendsto_of_monotone_norm_bdd_of_isKBSpace`,
  `isKBSpace_of_forall_monotone_norm_bdd`,
  `isKBSpace_iff_forall_monotone_norm_bdd`
- `isKBSpace_of_surjective_inclusionInDoubleDual`
- `StrongDual.directedSup`, `StrongDual.directedSup_apply`,
  `StrongDual.directedSup_apply_of_nonneg`, `StrongDual.exists_isLUB_of_directedOn_norm_bdd`

## References

* Etienne Bernard, *Loskot-Rudnicki's inequality and General Relative Entropy inequality for
  Cauchy problems preserving positivity*, arXiv:2206.12249 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Bornology Filter Metric Set Topology

/-! ### Core Definitions: Monotone Completeness, KB-Spaces, and Order-Continuous Norms -/

section CoreDefs

/-- A seminormed partially ordered group `E` is *monotonically complete* if every nonempty
upward-directed norm-bounded subset of the positive cone `{x : E | 0 ≤ x}` admits a least upper
bound in `E`. -/
class IsMonotonicallyComplete (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Prop where
  /-- Every nonempty upward-directed norm-bounded subset of `{x : E | 0 ≤ x}` has a supremum. -/
  exists_isLUB : ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
    DirectedOn (· ≤ ·) S → Bornology.IsBounded S → ∃ u : E, IsLUB S u

/-- Defining equivalence for `IsMonotonicallyComplete`. -/
@[simp, grind =]
theorem isMonotonicallyComplete_iff (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    IsMonotonicallyComplete E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → Bornology.IsBounded S → ∃ u : E, IsLUB S u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- A seminormed partially ordered group `E` is a *Kantorovich–Banach space* (`KB`-space) if every
nonempty upward-directed norm-bounded subset `S ⊆ {x : E | 0 ≤ x}` converges in norm along the
upward filter `atTop` on `S`. -/
class IsKBSpace (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Prop where
  /-- Every nonempty upward-directed norm-bounded subset of `{x : E | 0 ≤ x}` converges in norm. -/
  exists_tendsto : ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
    DirectedOn (· ≤ ·) S → Bornology.IsBounded S →
      ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u)

/-- Defining equivalence for `IsKBSpace`. -/
@[simp, grind =]
theorem isKBSpace_iff (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    IsKBSpace E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → Bornology.IsBounded S →
          ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u) :=
  ⟨fun h ↦ h.exists_tendsto, fun h ↦ ⟨h⟩⟩

/-- A seminormed partially ordered group `E` has *order-continuous norm* if every nonempty
order-bounded upward-directed subset `S ⊆ {x : E | 0 ≤ x}` converges in norm along the upward
filter `atTop` on `S`. -/
class HasOrderContinuousNorm (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Prop where
  /-- Every nonempty order-bounded upward-directed subset of `{x : E | 0 ≤ x}` converges in norm.
-/
  exists_tendsto : ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
    DirectedOn (· ≤ ·) S → BddAbove S →
      ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u)

/-- Defining equivalence for `HasOrderContinuousNorm`. -/
@[simp, grind =]
theorem hasOrderContinuousNorm_iff (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    HasOrderContinuousNorm E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → BddAbove S →
          ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u) :=
  ⟨fun h ↦ h.exists_tendsto, fun h ↦ ⟨h⟩⟩

end CoreDefs

/-! ### Net Formulation of Monotone Completeness and Basic Implication Bridges -/

section NetAndBasicBridges

/-- Helper turning a `DirectedOn (· ≤ ·) S` proof into an `IsDirectedOrder S` instance. -/
private lemma isDirectedOrder_of_directedOn {α : Type*} [PartialOrder α] {S : Set α}
    (hdir : DirectedOn (· ≤ ·) S) : IsDirectedOrder S where
  directed a b := by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩

/-- Monotone completeness is equivalent to the net formulation: every monotone norm-bounded net
`x : ι → E` in the positive cone indexed by a nonempty directed preorder `ι` (in the same universe
as `E`) admits a least upper bound in `E`. -/
theorem isMonotonicallyComplete_iff_net.{u} {E : Type u} [SeminormedAddCommGroup E]
    [PartialOrder E] :
    IsMonotonicallyComplete E ↔
      ∀ (ι : Type u) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (x : ι → E),
        Monotone x → (∀ i, 0 ≤ x i) → Bornology.IsBounded (range x) →
          ∃ u : E, IsLUB (range x) u := by
  constructor
  · intro hMC ι _ _ _ x hx_mono hx0 hbdd
    have hne : (range x).Nonempty := range_nonempty x
    have hnonneg : ∀ y ∈ range x, 0 ≤ y := by rintro _ ⟨i, rfl⟩; exact hx0 i
    have hdir : DirectedOn (· ≤ ·) (range x) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      exact ⟨x k, ⟨k, rfl⟩, hx_mono hik, hx_mono hjk⟩
    exact hMC.exists_isLUB hne hnonneg hdir hbdd
  · intro hnet
    refine ⟨fun S hne hnonneg hdir hbdd ↦ ?_⟩
    have : Nonempty S := hne.to_subtype
    have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    have hrange : range (Subtype.val : S → E) = S := Subtype.range_coe
    obtain ⟨u, hu⟩ := hnet S Subtype.val (fun _ _ h ↦ h) (fun a ↦ hnonneg a.val a.property)
      (by rwa [hrange])
    exact ⟨u, hrange ▸ hu⟩

/-- Order-bounded subsets of the positive cone in a normed lattice with solid norm are
norm-bounded. -/
private lemma isBounded_of_nonneg_of_bddAbove {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] {S : Set E}
    (hnonneg : ∀ x ∈ S, 0 ≤ x) (hbdd : BddAbove S) : Bornology.IsBounded S := by
  obtain ⟨b, hb⟩ := hbdd
  exact isBounded_iff_forall_norm_le.mpr ⟨‖b‖, fun x hx ↦
    norm_le_norm_of_nonneg_of_le (hnonneg x hx) (hb hx)⟩

/-- Every KB-space normed lattice has order-continuous norm. -/
theorem IsKBSpace.hasOrderContinuousNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [hKB : IsKBSpace E] : HasOrderContinuousNorm E where
  exists_tendsto _ hne hnonneg hdir hbdd :=
    hKB.exists_tendsto hne hnonneg hdir (isBounded_of_nonneg_of_bddAbove hnonneg hbdd)

/-- Every KB-space with order-closed topology (in particular, every normed lattice with solid norm)
is monotonically complete. -/
theorem IsKBSpace.isMonotonicallyComplete {E : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [OrderClosedTopology E] [hKB : IsKBSpace E] : IsMonotonicallyComplete E where
  exists_isLUB S hne hnonneg hdir hbdd := by
    obtain ⟨u, hu⟩ := hKB.exists_tendsto hne hnonneg hdir hbdd
    have : Nonempty S := hne.to_subtype
    have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    have hlub := isLUB_of_tendsto_atTop (f := (Subtype.val : S → E)) (fun _ _ h ↦ h) hu
    rw [Subtype.range_coe] at hlub
    exact ⟨u, hlub⟩

/-- A normed lattice with solid norm is a KB-space if and only if it has order-continuous norm and
is monotonically complete. -/
theorem isKBSpace_iff_hasOrderContinuousNorm_and_isMonotonicallyComplete {E : Type*}
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] :
    IsKBSpace E ↔ HasOrderContinuousNorm E ∧ IsMonotonicallyComplete E := by
  refine ⟨fun h ↦ ⟨h.hasOrderContinuousNorm, h.isMonotonicallyComplete⟩, fun ⟨hOC, hMC⟩ ↦ ⟨?_⟩⟩
  intro S hne hnonneg hdir hbdd
  obtain ⟨u, hu⟩ := hMC.exists_isLUB hne hnonneg hdir hbdd
  exact hOC.exists_tendsto hne hnonneg hdir ⟨u, hu.1⟩

end NetAndBasicBridges

/-! ### Sequential and Infimum Characterizations of Order-Continuous Norms and KB-Spaces -/

section SequentialCharacterizations

/-- If `x : ℕ → E` is a monotone sequence in `E` and `S = range x` converges along its order filter
`atTop` to `u`, then `x n → u` in norm. -/
private lemma tendsto_nat_of_tendsto_range_val {E : Type*} [TopologicalSpace E] [PartialOrder E]
    {x : ℕ → E} {u : E} (hx : Monotone x)
    (hlim : Tendsto (Subtype.val : range x → E) atTop (𝓝 u)) :
    Tendsto x atTop (𝓝 u) := by
  have hcomp : Tendsto (fun n : ℕ ↦ (⟨x n, mem_range_self n⟩ : range x)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun ⟨y, m, hm⟩ ↦ ⟨m, fun n hn ↦ by
      change y ≤ x n
      exact hm ▸ hx hn⟩
  exact hlim.comp hcomp

/-- If a nonempty upward-directed set `S` is not Cauchy along `atTop`, then it contains a monotone
sequence `(x n)` in `S` with consecutive jumps bounded below by some `ε > 0`. -/
private lemma exists_monotone_seq_not_cauchy_of_not_cauchy {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] {S : Set E} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S)
    (hnc : ¬ Cauchy (Filter.map (Subtype.val : S → E) atTop)) :
    ∃ x : ℕ → E, (∀ n, x n ∈ S) ∧ Monotone x ∧
      ∃ ε > 0, ∀ n, ε ≤ ‖x (n + 1) - x n‖ := by
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
  have hnot_eps : ∃ ε > 0, ∀ a : S, ∃ b ≥ a, ∃ c ≥ a, ε ≤ ‖(b : E) - (c : E)‖ := by
    by_contra hall
    push Not at hall
    apply hnc
    refine cauchy_map_iff'.mpr ?_
    rw [Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    obtain ⟨a, ha⟩ := hall ε hε
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.eventually_ge_atTop a) (Filter.eventually_ge_atTop a)) ?_
    rintro ⟨b, c⟩ ⟨hb, hc⟩
    simpa [dist_eq_norm] using ha b hb c hc
  obtain ⟨ε, hε, hjump⟩ := hnot_eps
  have hstep : ∀ a ∈ S, ∃ b ∈ S, a ≤ b ∧ ε / 2 ≤ ‖b - a‖ := fun a ha ↦ by
    obtain ⟨⟨x, hxS⟩, hax, ⟨y, hyS⟩, hay, hxy⟩ := hjump ⟨a, ha⟩
    change a ≤ x at hax
    change a ≤ y at hay
    have htri : ε ≤ ‖x - a‖ + ‖y - a‖ := calc
      ε ≤ ‖x - y‖ := hxy
      _ = ‖(x - a) - (y - a)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - a‖ + ‖y - a‖ := norm_sub_le _ _
    by_cases hx_big : ε / 2 ≤ ‖x - a‖
    · exact ⟨x, hxS, hax, hx_big⟩
    · exact ⟨y, hyS, hay, by linarith⟩
  choose nxt hnxtS hnxt_le hnxt_norm using hstep
  obtain ⟨x₀, hx₀S⟩ := hne
  let seq : ℕ → S :=
    Nat.rec ⟨x₀, hx₀S⟩ fun _ prev ↦ ⟨nxt prev.val prev.property, hnxtS prev.val prev.property⟩
  refine ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property,
    monotone_nat_of_le_succ fun n ↦ hnxt_le _ _,
    ε / 2, half_pos hε, fun n ↦ hnxt_norm _ _⟩

/-- In a normed ordered group with order-continuous norm, every order-bounded increasing sequence
converges in norm (with no positivity assumption on the sequence). -/
theorem tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] [IsOrderedAddMonoid E] [hOC : HasOrderContinuousNorm E]
    {x : ℕ → E} (hx_mono : Monotone x) (hx_bdd : BddAbove (range x)) :
    ∃ u : E, Tendsto x atTop (𝓝 u) := by
  let y : ℕ → E := fun n ↦ x n - x 0
  have hy_mono : Monotone y := fun _ _ h ↦ sub_le_sub_right (hx_mono h) (x 0)
  have hy_nonneg : ∀ z ∈ range y, 0 ≤ z := by
    rintro _ ⟨n, rfl⟩
    exact sub_nonneg.mpr (hx_mono (Nat.zero_le n))
  have hy_dir : DirectedOn (· ≤ ·) (range y) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨y (max m n), ⟨max m n, rfl⟩, hy_mono (le_max_left m n), hy_mono (le_max_right m n)⟩
  have hy_bdd : BddAbove (range y) := by
    obtain ⟨b, hb⟩ := hx_bdd
    exact ⟨b - x 0, by rintro _ ⟨n, rfl⟩; exact sub_le_sub_right (hb ⟨n, rfl⟩) (x 0)⟩
  obtain ⟨v, hv⟩ := hOC.exists_tendsto (range_nonempty y) hy_nonneg hy_dir hy_bdd
  refine ⟨v + x 0, ?_⟩
  have hy_lim : Tendsto y atTop (𝓝 v) := tendsto_nat_of_tendsto_range_val hy_mono hv
  simpa [y, sub_add_cancel] using hy_lim.add_const (x 0)

/-- In a complete normed partially ordered group, if every order-bounded increasing sequence in the
positive cone converges in norm, then the norm is order-continuous. -/
theorem hasOrderContinuousNorm_of_forall_monotone_bddAbove {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] [CompleteSpace E]
    (hseq : ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → BddAbove (range x) →
      ∃ u : E, Tendsto x atTop (𝓝 u)) : HasOrderContinuousNorm E where
  exists_tendsto S hne hnonneg hdir hbdd := by
    have : Nonempty S := hne.to_subtype
    have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    suffices hcauchy : Cauchy (Filter.map (Subtype.val : S → E) atTop) from
      CompleteSpace.complete hcauchy
    by_contra hnc
    obtain ⟨x, hxS, hx_mono, ε, hε, hjump⟩ := exists_monotone_seq_not_cauchy_of_not_cauchy
      hne hdir hnc
    have hx_bdd : BddAbove (range x) := hbdd.mono (range_subset_iff.mpr hxS)
    obtain ⟨u, hu⟩ := hseq x hx_mono (fun n ↦ hnonneg (x n) (hxS n)) hx_bdd
    have hdiff : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
      have hsub := (hu.comp (tendsto_add_atTop_nat 1)).sub hu
      simpa [sub_self] using hsub.norm
    have hge : ε ≤ 0 := ge_of_tendsto' hdiff hjump
    linarith

/-- A complete normed ordered group has order-continuous norm if and only if every order-bounded
increasing sequence in the positive cone converges in norm. -/
theorem hasOrderContinuousNorm_iff_forall_monotone_bddAbove {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] [IsOrderedAddMonoid E] [CompleteSpace E] :
    HasOrderContinuousNorm E ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → BddAbove (range x) →
        ∃ u : E, Tendsto x atTop (𝓝 u) :=
  ⟨fun _ _ hx_mono _ hx_bdd ↦ tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hx_mono hx_bdd,
    hasOrderContinuousNorm_of_forall_monotone_bddAbove⟩

/-- **Downward-directed infimum characterization of order-continuous norm**: a real Banach lattice
has order-continuous norm if and only if every nonempty downward-directed subset `S` with
`IsGLB S 0` satisfies `sInf {‖x‖ | x ∈ S} = 0`. -/
theorem hasOrderContinuousNorm_iff_forall_isGLB_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [CompleteSpace E] :
    HasOrderContinuousNorm E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → DirectedOn (· ≥ ·) S → IsGLB S 0 →
        sInf ((fun x : E ↦ ‖x‖) '' S) = 0 := by
  constructor
  · intro hOC S hne hdir hglb
    have hnonneg : ∀ x ∈ S, 0 ≤ x := fun x hx ↦ hglb.1 hx
    obtain ⟨x₀, hx₀S⟩ := hne
    let S' : Set E := {y ∈ S | y ≤ x₀}
    have hS'ne : S'.Nonempty := ⟨x₀, hx₀S, le_rfl⟩
    have hS'dir : DirectedOn (· ≥ ·) S' := fun a ha b hb ↦ by
      obtain ⟨c, hcS, hca, hcb⟩ := hdir a ha.1 b hb.1
      exact ⟨c, ⟨hcS, hca.trans ha.2⟩, hca, hcb⟩
    have hS'glb : IsGLB S' 0 := by
      refine ⟨fun x hx ↦ hglb.1 hx.1, fun b hb ↦ hglb.2 fun x hx ↦ ?_⟩
      obtain ⟨c, hcS, hcx, hcx₀⟩ := hdir x hx x₀ hx₀S
      exact (hb ⟨hcS, hcx₀⟩).trans hcx
    let T : Set E := (fun y ↦ x₀ - y) '' S'
    have hTne : T.Nonempty := hS'ne.image _
    have hTnonneg : ∀ z ∈ T, 0 ≤ z := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_nonneg.mpr hy.2
    have hTdir : DirectedOn (· ≤ ·) T := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hca, hcb⟩ := hS'dir a ha b hb
      exact ⟨x₀ - c, ⟨c, hc, rfl⟩, sub_le_sub_left hca x₀, sub_le_sub_left hcb x₀⟩
    have hTbdd : BddAbove T := ⟨x₀, by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_le_self x₀ (hnonneg y hy.1)⟩
    obtain ⟨u, hu⟩ := hOC.exists_tendsto hTne hTnonneg hTdir hTbdd
    have : Nonempty T := hTne.to_subtype
    have : IsDirectedOrder T := isDirectedOrder_of_directedOn hTdir
    have hTlub : IsLUB T u := by
      have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : T → E)) (fun _ _ h ↦ h) hu
      rwa [Subtype.range_coe] at h1
    have hu_eq : u = x₀ := by
      refine le_antisymm (hTlub.2 fun _ ⟨y, hy, hz⟩ ↦ hz ▸ sub_le_self x₀ (hnonneg y hy.1)) ?_
      have h0 : x₀ - u ≤ 0 := hS'glb.2 fun y hy ↦ by
        have hyu : x₀ - y ≤ u := hTlub.1 ⟨y, hy, rfl⟩
        exact sub_le_iff_le_add.mpr (add_comm u y ▸ sub_le_iff_le_add.mp hyu)
      exact sub_nonpos.mp h0
    rw [hu_eq] at hu
    have hne_img : ((fun x : E ↦ ‖x‖) '' S).Nonempty := ⟨‖x₀‖, x₀, hx₀S, rfl⟩
    have hbdd_below : BddBelow ((fun x : E ↦ ‖x‖) '' S) :=
      ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf hne_img (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x))
    rw [zero_add]
    have hev : ∀ᶠ z : T in atTop, dist (z : E) x₀ < ε :=
      (Metric.tendsto_nhds.mp hu) ε hε
    obtain ⟨⟨z, y, hyS', rfl⟩, hz⟩ := Filter.eventually_atTop.mp hev
    have hdist : ‖y‖ < ε := by
      have h1 := hz ⟨x₀ - y, ⟨y, hyS', rfl⟩⟩ le_rfl
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h1
      exact h1
    exact (csInf_le hbdd_below ⟨y, hyS'.1, rfl⟩).trans hdist.le
  · intro hinf
    refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun x hx_mono _ hx_bdd ↦ ?_
    suffices hcauchy : CauchySeq x from CompleteSpace.complete hcauchy
    by_contra hnc
    rw [Metric.cauchySeq_iff] at hnc
    push Not at hnc
    obtain ⟨ε, hε, hjump⟩ := hnc
    have hstep : ∀ n : ℕ, ∃ m ≥ n, ε / 2 ≤ ‖x m - x n‖ := fun n ↦ by
      obtain ⟨p, hpn, q, hqn, hpq⟩ := hjump n
      rw [dist_eq_norm] at hpq
      have htri : ε ≤ ‖x p - x n‖ + ‖x q - x n‖ := calc
        ε ≤ ‖x p - x q‖ := hpq
        _ = ‖(x p - x n) - (x q - x n)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x p - x n‖ + ‖x q - x n‖ := norm_sub_le _ _
      by_cases hp : ε / 2 ≤ ‖x p - x n‖
      · exact ⟨p, hpn, hp⟩
      · exact ⟨q, hqn, by linarith⟩
    choose nxt hnxt_ge hnxt_norm using hstep
    let φ : ℕ → ℕ := Nat.rec 0 fun _ m ↦ nxt m
    have hφ_mono : Monotone φ := monotone_nat_of_le_succ fun k ↦ hnxt_ge (φ k)
    let y : ℕ → E := fun k ↦ x (φ k)
    have hy_mono : Monotone y := hx_mono.comp hφ_mono
    have hy_jump : ∀ k, ε / 2 ≤ ‖y (k + 1) - y k‖ := fun k ↦ hnxt_norm (φ k)
    obtain ⟨b, hb⟩ := hx_bdd
    have hy_le_b : ∀ k, y k ≤ b := fun k ↦ hb ⟨φ k, rfl⟩
    let U : Set E := {u : E | ∀ k, y k ≤ u}
    let D : Set E := {w : E | ∃ u ∈ U, ∃ k : ℕ, w = u - y k}
    have hDne : D.Nonempty := ⟨b - y 0, b, hy_le_b, 0, rfl⟩
    have hDdir : DirectedOn (· ≥ ·) D := by
      rintro _ ⟨u₁, hu₁, k₁, rfl⟩ _ ⟨u₂, hu₂, k₂, rfl⟩
      refine ⟨(u₁ ⊓ u₂) - y (max k₁ k₂), ⟨u₁ ⊓ u₂, fun k ↦ le_inf (hu₁ k) (hu₂ k), max k₁ k₂, rfl⟩,
        sub_le_sub inf_le_left (hy_mono (le_max_left k₁ k₂)),
        sub_le_sub inf_le_right (hy_mono (le_max_right k₁ k₂))⟩
    have hDglb : IsGLB D 0 := by
      refine ⟨by rintro _ ⟨u, hu, k, rfl⟩; exact sub_nonneg.mpr (hu k), fun z hz ↦ ?_⟩
      have hzp_le : ∀ u ∈ U, ∀ k : ℕ, z⁺ ≤ u - y k := fun u hu k ↦
        sup_le (hz ⟨u, hu, k, rfl⟩) (sub_nonneg.mpr (hu k))
      have hiter : ∀ n : ℕ, b - n • z⁺ ∈ U := fun n ↦ by
        induction n with
        | zero =>
          intro k
          simpa using hy_le_b k
        | succ n ih =>
          intro k
          have h1 : z⁺ + y k ≤ b - n • z⁺ := le_sub_iff_add_le.mp (hzp_le (b - n • z⁺) ih k)
          rw [succ_nsmul, sub_add_eq_sub_sub]
          exact le_sub_iff_add_le'.mpr h1
      have hnsmul : ∀ n : ℕ, n • z⁺ ≤ b - y 0 := fun n ↦ by
        have h1 : y 0 + n • z⁺ ≤ b := le_sub_iff_add_le.mp (hiter n 0)
        exact le_sub_iff_add_le'.mpr h1
      have hzp_zero : z⁺ = 0 := by
        by_contra hne0
        have hpos : 0 < ‖z⁺‖ := norm_pos_iff.mpr hne0
        obtain ⟨n, hn⟩ := exists_nat_gt (‖b - y 0‖ / ‖z⁺‖)
        have hle : ‖n • z⁺‖ ≤ ‖b - y 0‖ :=
          norm_le_norm_of_nonneg_of_le (nsmul_nonneg (posPart_nonneg z) n) (hnsmul n)
        rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hle
        have hgt : ‖b - y 0‖ < (n : ℝ) * ‖z⁺‖ := (div_lt_iff₀ hpos).mp hn
        linarith
      exact posPart_eq_zero.mp hzp_zero
    have hDinf := hinf hDne hDdir hDglb
    have hlt : sInf ((fun w : E ↦ ‖w‖) '' D) < ε / 2 := by rw [hDinf]; exact half_pos hε
    obtain ⟨_, ⟨w, ⟨u, hu, k, rfl⟩, rfl⟩, hwnorm⟩ := exists_lt_of_csInf_lt (hDne.image _) hlt
    have hle_diff : y (k + 1) - y k ≤ u - y k := sub_le_sub_right (hu (k + 1)) (y k)
    have hnorm_le : ‖y (k + 1) - y k‖ ≤ ‖u - y k‖ :=
      norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hy_mono (Nat.le_succ k))) hle_diff
    linarith [hy_jump k]

/-- In a KB-space normed ordered group, every norm-bounded increasing sequence converges in norm.
-/
theorem tendsto_of_monotone_norm_bdd_of_isKBSpace {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] [IsOrderedAddMonoid E] [hKB : IsKBSpace E] {x : ℕ → E}
    (hx_mono : Monotone x) (hx_bdd : Bornology.IsBounded (range x)) :
    ∃ u : E, Tendsto x atTop (𝓝 u) := by
  let y : ℕ → E := fun n ↦ x n - x 0
  have hy_mono : Monotone y := fun _ _ h ↦ sub_le_sub_right (hx_mono h) (x 0)
  have hy_nonneg : ∀ z ∈ range y, 0 ≤ z := by
    rintro _ ⟨n, rfl⟩
    exact sub_nonneg.mpr (hx_mono (Nat.zero_le n))
  have hy_dir : DirectedOn (· ≤ ·) (range y) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨y (max m n), ⟨max m n, rfl⟩, hy_mono (le_max_left m n), hy_mono (le_max_right m n)⟩
  have hy_bdd : Bornology.IsBounded (range y) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
    refine isBounded_iff_forall_norm_le.mpr ⟨C + ‖x 0‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm_sub_le (x n) (x 0)).trans (add_le_add_left (hC (x n) ⟨n, rfl⟩) _)
  obtain ⟨v, hv⟩ := hKB.exists_tendsto (range_nonempty y) hy_nonneg hy_dir hy_bdd
  refine ⟨v + x 0, ?_⟩
  have hy_lim : Tendsto y atTop (𝓝 v) := tendsto_nat_of_tendsto_range_val hy_mono hv
  simpa [y, sub_add_cancel] using hy_lim.add_const (x 0)

/-- In a complete normed partially ordered group, if every norm-bounded increasing sequence in the
positive cone converges in norm, then the space is a KB-space. -/
theorem isKBSpace_of_forall_monotone_norm_bdd {E : Type*} [NormedAddCommGroup E] [PartialOrder E]
    [CompleteSpace E]
    (hseq : ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (range x) →
      ∃ u : E, Tendsto x atTop (𝓝 u)) : IsKBSpace E where
  exists_tendsto S hne hnonneg hdir hbdd := by
    have : Nonempty S := hne.to_subtype
    have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    suffices hcauchy : Cauchy (Filter.map (Subtype.val : S → E) atTop) from
      CompleteSpace.complete hcauchy
    by_contra hnc
    obtain ⟨x, hxS, hx_mono, ε, hε, hjump⟩ := exists_monotone_seq_not_cauchy_of_not_cauchy
      hne hdir hnc
    have hx_bdd : Bornology.IsBounded (range x) := hbdd.subset (range_subset_iff.mpr hxS)
    obtain ⟨u, hu⟩ := hseq x hx_mono (fun n ↦ hnonneg (x n) (hxS n)) hx_bdd
    have hdiff : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
      have hsub := (hu.comp (tendsto_add_atTop_nat 1)).sub hu
      simpa [sub_self] using hsub.norm
    have hge : ε ≤ 0 := ge_of_tendsto' hdiff hjump
    linarith

/-- A complete normed ordered group is a KB-space if and only if every norm-bounded increasing
sequence in the positive cone converges in norm. -/
theorem isKBSpace_iff_forall_monotone_norm_bdd {E : Type*} [NormedAddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [CompleteSpace E] :
    IsKBSpace E ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (range x) →
        ∃ u : E, Tendsto x atTop (𝓝 u) :=
  ⟨fun _ _ hx_mono _ hx_bdd ↦ tendsto_of_monotone_norm_bdd_of_isKBSpace hx_mono hx_bdd,
    isKBSpace_of_forall_monotone_norm_bdd⟩

end SequentialCharacterizations

/-! ### Monotone Completeness of Strong Duals of Banach Lattices -/

section StrongDualMonotoneComplete

namespace StrongDual

private lemma bddAbove_eval_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (StrongDual ℝ E)} (hbdd : Bornology.IsBounded S)
    (u : E) : BddAbove ((fun φ : StrongDual ℝ E ↦ φ u) '' S) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨max C 0 * ‖u‖, ?_⟩
  rintro _ ⟨φ, hφS, rfl⟩
  exact (Real.le_norm_self (φ u)).trans ((φ.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((hC φ hφS).trans (le_max_left C 0)) (norm_nonneg u)))

/-- Extend an additive, positively homogeneous cone functional `σ : E → ℝ` to a linear functional
`E →ₗ[ℝ] ℝ` via `x ↦ σ x⁺ - σ x⁻`. -/
private def extendConeLinear {E : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] (σ : E → ℝ)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c * σ u) : E →ₗ[ℝ] ℝ where
  toFun x := σ x⁺ - σ x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hσ := congrArg σ h
    rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      hadd (negPart_nonneg x) (negPart_nonneg y),
      hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      hadd (posPart_nonneg x) (posPart_nonneg y)] at hσ
    linarith
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
      ring

private lemma sSup_eval_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    {S : Set (StrongDual ℝ E)} (hne : S.Nonempty)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x)
    (hbdd : Bornology.IsBounded S) {u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sSup ((fun φ : StrongDual ℝ E ↦ φ (u + v)) '' S) =
      sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) +
        sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφS, rfl⟩
    change φ (u + v) ≤ _
    rw [map_add]
    exact add_le_add (le_csSup (bddAbove_eval_image hbdd u) ⟨φ, hφS, rfl⟩)
      (le_csSup (bddAbove_eval_image hbdd v) ⟨φ, hφS, rfl⟩)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨φ, hφS, rfl⟩, hφ⟩ := exists_lt_of_lt_csSup (hne.image _)
      (show sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) - ε / 2 <
        sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) by linarith [half_pos hε])
    obtain ⟨_, ⟨ψ, hψS, rfl⟩, hψ⟩ := exists_lt_of_lt_csSup (hne.image _)
      (show sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) - ε / 2 <
        sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) by linarith [half_pos hε])
    obtain ⟨χ, hχS, hφχ, hψχ⟩ := hdir φ hφS ψ hψS
    have hχ : χ (u + v) ≤ sSup ((fun φ : StrongDual ℝ E ↦ φ (u + v)) '' S) :=
      le_csSup (bddAbove_eval_image hbdd (u + v)) ⟨χ, hχS, rfl⟩
    rw [map_add] at hχ
    linarith [hφχ hu, hψχ hv]

private lemma sSup_eval_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (StrongDual ℝ E)} (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    sSup ((fun φ : StrongDual ℝ E ↦ φ (c • u)) '' S) =
      c * sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · obtain ⟨φ₀, hφ₀S⟩ := hne
    have hset : (fun φ : StrongDual ℝ E ↦ φ ((0 : ℝ) • u)) '' S = {0} := by
      ext r; simp only [zero_smul, map_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨φ₀, hφ₀S, hr.symm⟩⟩
    rw [hset, csSup_singleton, zero_mul]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨φ, hφS, rfl⟩
      change φ (c • u) ≤ _
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_eval_image hbdd u) ⟨φ, hφS, rfl⟩) hcpos.le
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨φ, hφS, rfl⟩
      change φ u ≤ _
      rw [le_div_iff₀' hcpos]
      have hle : φ (c • u) ≤ sSup ((fun φ : StrongDual ℝ E ↦ φ (c • u)) '' S) :=
        le_csSup (bddAbove_eval_image hbdd (c • u)) ⟨φ, hφS, rfl⟩
      rwa [map_smul, smul_eq_mul] at hle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Given a nonempty norm-bounded family `S ⊆ StrongDual ℝ E` of positive continuous linear
functionals directed upward under the cone order, `StrongDual.directedSup` constructs its explicit
least upper bound in `StrongDual ℝ E`, given by `x ↦ sSup_{φ ∈ S} φ(x⁺) - sSup_{φ ∈ S} φ(x⁻)`. -/
noncomputable def directedSup {S : Set (StrongDual ℝ E)} (hne : S.Nonempty)
    (hnonneg : ∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x)
    (hbdd : Bornology.IsBounded S) : StrongDual ℝ E :=
  let L : E →ₗ[ℝ] ℝ := extendConeLinear
    (fun u : E ↦ sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S))
    (fun _ _ hu hv ↦ sSup_eval_add hne hdir hbdd hu hv)
    (fun _ hc _ _ ↦ sSup_eval_smul hne hbdd hc _)
  let C : ℝ := max (Classical.choose (isBounded_iff_forall_norm_le.mp hbdd)) 0
  have hC : ∀ φ ∈ S, ‖φ‖ ≤ C := fun φ hφS ↦
    (Classical.choose_spec (isBounded_iff_forall_norm_le.mp hbdd) φ hφS).trans (le_max_left _ 0)
  L.mkContinuous C fun x ↦ by
    have hσ_nonneg : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) :=
      fun u hu ↦ by
        obtain ⟨φ₀, hφ₀S⟩ := hne
        exact (hnonneg φ₀ hφ₀S hu).trans
          (le_csSup (bddAbove_eval_image hbdd u) ⟨φ₀, hφ₀S, rfl⟩)
    have hσ_le : ∀ ⦃u : E⦄, 0 ≤ u →
        sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) ≤ C * ‖u‖ := fun u _ ↦
      csSup_le (hne.image _) fun _ ⟨φ, hφS, hr⟩ ↦ hr ▸
        (Real.le_norm_self (φ u)).trans ((φ.le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hC φ hφS) (norm_nonneg u)))
    have hp := hσ_nonneg (posPart_nonneg x)
    have hn := hσ_nonneg (negPart_nonneg x)
    change ‖sSup ((fun φ : StrongDual ℝ E ↦ φ x⁺) '' S) -
      sSup ((fun φ : StrongDual ℝ E ↦ φ x⁻) '' S)‖ ≤ C * ‖x‖
    rw [Real.norm_eq_abs]
    calc |sSup ((fun φ : StrongDual ℝ E ↦ φ x⁺) '' S) -
            sSup ((fun φ : StrongDual ℝ E ↦ φ x⁻) '' S)|
        ≤ sSup ((fun φ : StrongDual ℝ E ↦ φ x⁺) '' S) +
            sSup ((fun φ : StrongDual ℝ E ↦ φ x⁻) '' S) := by
          rw [abs_le]; constructor <;> linarith
      _ = sSup ((fun φ : StrongDual ℝ E ↦ φ |x|) '' S) := by
          rw [← sSup_eval_add hne hdir hbdd (posPart_nonneg x) (negPart_nonneg x),
            posPart_add_negPart]
      _ ≤ C * ‖|x|‖ := hσ_le (abs_nonneg x)
      _ = C * ‖x‖ := by rw [norm_abs_eq_norm]

@[simp, grind =]
theorem directedSup_apply {S : Set (StrongDual ℝ E)} (hne : S.Nonempty)
    (hnonneg : ∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x)
    (hbdd : Bornology.IsBounded S) (x : E) :
    directedSup hne hnonneg hdir hbdd x =
      sSup ((fun φ : StrongDual ℝ E ↦ φ x⁺) '' S) -
        sSup ((fun φ : StrongDual ℝ E ↦ φ x⁻) '' S) := by
  rfl

/-- On nonnegative vectors `0 ≤ u`, `StrongDual.directedSup` equals the pointwise supremum
`sSup {φ u | φ ∈ S}`. -/
theorem directedSup_apply_of_nonneg {S : Set (StrongDual ℝ E)} (hne : S.Nonempty)
    (hnonneg : ∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x)
    (hbdd : Bornology.IsBounded S) {u : E} (hu : 0 ≤ u) :
    directedSup hne hnonneg hdir hbdd u =
      sSup ((fun φ : StrongDual ℝ E ↦ φ u) '' S) := by
  rw [directedSup_apply, posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu]
  obtain ⟨φ₀, hφ₀S⟩ := hne
  have hzero : (fun φ : StrongDual ℝ E ↦ φ (0 : E)) '' S = {0} := by
    ext r; simp only [map_zero, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨φ₀, hφ₀S, hr.symm⟩⟩
  rw [hzero, csSup_singleton, sub_zero]

/-- **Monotone completeness of the strong dual of a normed Riesz space**: every nonempty
norm-bounded family `S ⊆ StrongDual ℝ E` of positive continuous linear functionals that is
upward-directed in the cone order admits a least upper bound `ψ : StrongDual ℝ E` in the cone
order (realized explicitly by `StrongDual.directedSup`). -/
theorem exists_isLUB_of_directedOn_norm_bdd {S : Set (StrongDual ℝ E)} (hne : S.Nonempty)
    (hnonneg : ∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x)
    (hbdd : Bornology.IsBounded S) :
    ∃ ψ : StrongDual ℝ E,
      (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) ∧
      (∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ ψ x) ∧
      ∀ θ : StrongDual ℝ E, (∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ θ x) →
        ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ θ x := by
  refine ⟨directedSup hne hnonneg hdir hbdd, ?_, ?_, ?_⟩
  · intro x hx
    rw [directedSup_apply_of_nonneg hne hnonneg hdir hbdd hx]
    obtain ⟨φ₀, hφ₀S⟩ := hne
    exact (hnonneg φ₀ hφ₀S hx).trans (le_csSup (bddAbove_eval_image hbdd x) ⟨φ₀, hφ₀S, rfl⟩)
  · intro φ hφS x hx
    rw [directedSup_apply_of_nonneg hne hnonneg hdir hbdd hx]
    exact le_csSup (bddAbove_eval_image hbdd x) ⟨φ, hφS, rfl⟩
  · intro θ hθ x hx
    rw [directedSup_apply_of_nonneg hne hnonneg hdir hbdd hx]
    exact csSup_le (hne.image _) fun _ ⟨φ, hφS, hr⟩ ↦ hr ▸ hθ φ hφS hx

end StrongDual

end StrongDualMonotoneComplete

/-! ### Reflexive Banach Lattices Are KB-Spaces -/

section ReflexiveKB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- **Dini-type weak-to-norm convergence for monotone nets**: in a real normed lattice with solid
norm, if a nonempty upward-directed subset `S` has a weak cluster point `u` along its order filter
`atTop`, then `S` converges to `u` in norm. -/
private lemma tendsto_of_mapClusterPt_toWeakSpace_directed {S : Set E} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) {u : E}
    (hcl : MapClusterPt (toWeakSpace ℝ E u) (atTop : Filter S)
      (fun a : S ↦ toWeakSpace ℝ E (a : E))) :
    Tendsto (Subtype.val : S → E) atTop (𝓝 u) := by
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
  have hle : ∀ a : S, (a : E) ≤ u := fun a ↦ by
    have hclosed : IsClosed (toWeakSpace ℝ E '' Ici (a : E)) := by
      rw [← (isClosed_Ici (a := (a : E))).closure_eq, (convex_Ici (a : E)).toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem : toWeakSpace ℝ E u ∈ closure (toWeakSpace ℝ E '' Ici (a : E)) := by
      rw [mem_closure_iff_clusterPt]
      refine ClusterPt.mono hcl (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      exact Filter.mem_of_superset (Filter.eventually_ge_atTop a) fun b hb ↦
        mem_image_of_mem (toWeakSpace ℝ E) hb
    rw [hclosed.closure_eq] at hmem
    exact (toWeakSpace ℝ E).injective.mem_set_image.mp hmem
  have hu_mem : u ∈ closure (convexHull ℝ S) := by
    have hmem : toWeakSpace ℝ E u ∈ closure (toWeakSpace ℝ E '' convexHull ℝ S) := by
      rw [mem_closure_iff_clusterPt]
      refine ClusterPt.mono hcl (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      exact Filter.Eventually.of_forall fun (a : S) ↦
        mem_image_of_mem (toWeakSpace ℝ E) (subset_convexHull ℝ S a.property)
    rw [← (convex_convexHull ℝ S).toWeakSpace_closure ℝ] at hmem
    exact (toWeakSpace ℝ E).injective.mem_set_image.mp hmem
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hyu⟩ := Metric.mem_closure_iff.mp hu_mem ε hε
  rw [convexHull_eq] at hy
  obtain ⟨ι, s, w, z, hw, hsum, hzS, rfl⟩ := hy
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  have hex : ∀ (t : Finset ι), t.Nonempty → (∀ i ∈ t, z i ∈ S) →
      ∃ a₀ ∈ S, ∀ i ∈ t, z i ≤ a₀ := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => intro h; exact (h.ne_empty rfl).elim
    | insert i t hit ih =>
      intro _ htS
      by_cases ht : t.Nonempty
      · obtain ⟨b, hbS, hbt⟩ := ih ht (fun j hj ↦ htS j (Finset.mem_insert_of_mem hj))
        obtain ⟨c, hcS, hic, hbc⟩ := hdir (z i) (htS i (Finset.mem_insert_self i t)) b hbS
        refine ⟨c, hcS, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact hic
        · exact (hbt j hjt).trans hbc
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        refine ⟨z i, htS i (Finset.mem_insert_self i ∅), fun j hj ↦ ?_⟩
        rw [Finset.mem_singleton.mp hj]
  obtain ⟨a₀, ha₀S, ha₀⟩ := hex s hs_ne hzS
  have hy_le_a₀ : s.centerMass w z ≤ a₀ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    have hsmul : ∑ i ∈ s, w i • z i ≤ ∑ i ∈ s, w i • a₀ :=
      Finset.sum_le_sum fun i hi ↦ smul_le_smul_of_nonneg_left (ha₀ i hi) (hw i hi)
    rwa [← Finset.sum_smul, hsum, one_smul] at hsmul
  refine Filter.eventually_atTop.mpr ⟨⟨a₀, ha₀S⟩, fun b hb ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : 0 ≤ u - (b : E) := sub_nonneg.mpr (hle b)
  have h2 : u - (b : E) ≤ u - s.centerMass w z :=
    sub_le_sub_left (hy_le_a₀.trans hb) u
  have hnorm : ‖u - (b : E)‖ ≤ ‖u - s.centerMass w z‖ :=
    norm_le_norm_of_nonneg_of_le h1 h2
  rw [dist_eq_norm] at hyu
  exact hnorm.trans_lt hyu

/-- **Reflexive Banach lattices are KB-spaces**: if the canonical embedding
`NormedSpace.inclusionInDoubleDual ℝ E` into the bidual is surjective, then `E` is a KB-space. -/
theorem isKBSpace_of_surjective_inclusionInDoubleDual
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) : IsKBSpace E where
  exists_tendsto S hne _ hdir hbdd := by
    have : Nonempty S := hne.to_subtype
    have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hcpt : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) R) :=
      TauCeti.isCompact_toWeakSpace_closedBall hE 0 R
    have hmap : Filter.map (fun a : S ↦ toWeakSpace ℝ E (a : E)) atTop ≤
        Filter.principal (toWeakSpace ℝ E '' Metric.closedBall (0 : E) R) := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall fun (a : S) ↦
        mem_image_of_mem (toWeakSpace ℝ E) (mem_closedBall_zero_iff.mpr (hR a.val a.property))
    obtain ⟨_, ⟨u, _, rfl⟩, hcl⟩ := hcpt.exists_mapClusterPt hmap
    exact ⟨u, tendsto_of_mapClusterPt_toWeakSpace_directed hne hdir hcl⟩

end ReflexiveKB

end
