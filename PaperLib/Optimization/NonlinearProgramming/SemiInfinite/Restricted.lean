/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.Ekeland

/-!
# Convex Semi-Infinite Optimization: Feasible Sets, Strict Feasibility, and Minimization

This module develops foundational set-theoretic, topological, convexity, and attainment results for
parametric convex semi-infinite optimization problems of the form
$$\min_{x \in X} f(x) \quad \text{subject to} \quad g_i(x, y) \le 0
  \quad (\forall y \in Y^*, \forall i \in \iota)$$
together with their $\varepsilon$-restricted inner approximations:

1. **Restricted and strict feasible sets (`PaperLib.Optimization.sipFeasibleSet`,
   `PaperLib.Optimization.sipStrictFeasibleSet`)**: membership API, ambient inclusion, monotonicity
   in $X$, antitonicity in $\varepsilon$ and $Y^*$, and exact characterization of the strict
   feasible set as the union $\bigcup_{\varepsilon > 0} F(\varepsilon)$ when $Y^*$ is compact,
   $\iota$ is finite, and each $y \mapsto g_i(x, y)$ is continuous on $Y^*$.
2. **Closedness, compactness, and convexity (`PaperLib.Optimization.isClosed_sipFeasibleSet`,
   `PaperLib.Optimization.isCompact_sipFeasibleSet`,
   `PaperLib.Optimization.convex_sipFeasibleSet`)**: closedness and compactness without requiring
   Hausdorff separation of the ambient space, and convexity under pointwise convex constraints.
3. **Exact, unique, and approximate minimization
   (`PaperLib.Optimization.exists_isMinOn_sipFeasibleSet`,
   `PaperLib.Optimization.existsUnique_isMinOn_sipFeasibleSet`,
   `PaperLib.Optimization.exists_isApproxMinOn_sipFeasibleSet`)**: compact attainment, uniqueness
   for strictly convex objectives on arbitrary real topological vector spaces, and approximate
   minimizers via `TauCeti.IsApproxMinOn`.
4. **Compact-domain characterization of `TauCeti.IsApproxMinOn`
   (`PaperLib.Optimization.isApproxMinOn_iff_forall_le_of_isCompact`,
   `PaperLib.Optimization.isApproxMinOn_neg_iff_forall_le_of_isCompact`,
   `PaperLib.Optimization.exists_isApproxMinOn_of_isCompact`)**: pointwise optimality and
   inner-maximization equivalences on nonempty compact sets, plus attainment for all tolerances
   $\delta \ge 0$.

## Main declarations

- `PaperLib.Optimization.sipFeasibleSet`, `PaperLib.Optimization.sipFeasibleSet_def`,
  `PaperLib.Optimization.mem_sipFeasibleSet_iff`.
- `PaperLib.Optimization.sipStrictFeasibleSet`, `PaperLib.Optimization.sipStrictFeasibleSet_def`,
  `PaperLib.Optimization.mem_sipStrictFeasibleSet_iff`.
- `PaperLib.Optimization.sipFeasibleSet_subset`,
  `PaperLib.Optimization.sipStrictFeasibleSet_subset`,
  `PaperLib.Optimization.sipFeasibleSet_mono`, `PaperLib.Optimization.sipFeasibleSet_anti`,
  `PaperLib.Optimization.sipFeasibleSet_anti_indexSet`,
  `PaperLib.Optimization.sipStrictFeasibleSet_subset_sipFeasibleSet`,
  `PaperLib.Optimization.sipFeasibleSet_pos_subset_sipStrictFeasibleSet`,
  `PaperLib.Optimization.sipStrictFeasibleSet_eq_iUnion_sipFeasibleSet`,
  `PaperLib.Optimization.exists_pos_nonempty_sipFeasibleSet_of_strict`.
- `PaperLib.Optimization.isClosed_sipFeasibleSet`,
  `PaperLib.Optimization.isCompact_sipFeasibleSet`,
  `PaperLib.Optimization.convex_sipFeasibleSet`.
- `PaperLib.Optimization.exists_isMinOn_sipFeasibleSet`,
  `PaperLib.Optimization.existsUnique_isMinOn_sipFeasibleSet`,
  `PaperLib.Optimization.exists_isApproxMinOn_sipFeasibleSet`.
- `PaperLib.Optimization.isApproxMinOn_iff_forall_le_of_isCompact`,
  `PaperLib.Optimization.isApproxMinOn_neg_iff_forall_le_of_isCompact`,
  `PaperLib.Optimization.isApproxMinOn_of_isMinOn`,
  `PaperLib.Optimization.exists_isApproxMinOn_of_isCompact`.

## References

* Jochen Schmid, Miltiadis Poursanidis, *Approximate solutions of convex semi-infinite
  optimization problems in finitely many iterations*, arXiv:2105.08417 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Optimization

/-! ### 1. Semi-Infinite Feasible Sets and Strict Feasibility -/

section FeasibleSets

variable {E Y ι : Type*}

/-- The `ε`-restricted semi-infinite feasible set
`{x ∈ X | ∀ y ∈ Ystar, ∀ i, g i x y ≤ -ε}`. -/
def sipFeasibleSet (X : Set E) (g : ι → E → Y → ℝ) (ε : ℝ) (Ystar : Set Y) : Set E :=
  {x ∈ X | ∀ y ∈ Ystar, ∀ i, g i x y ≤ -ε}

/-- Definitional expansion of `PaperLib.Optimization.sipFeasibleSet`. -/
theorem sipFeasibleSet_def (X : Set E) (g : ι → E → Y → ℝ) (ε : ℝ) (Ystar : Set Y) :
    sipFeasibleSet X g ε Ystar = {x ∈ X | ∀ y ∈ Ystar, ∀ i, g i x y ≤ -ε} := by rfl

/-- Membership characterization for `PaperLib.Optimization.sipFeasibleSet`. -/
@[grind =]
theorem mem_sipFeasibleSet_iff {X : Set E} {g : ι → E → Y → ℝ} {ε : ℝ} {Ystar : Set Y}
    {x : E} :
    x ∈ sipFeasibleSet X g ε Ystar ↔ x ∈ X ∧ ∀ y ∈ Ystar, ∀ i, g i x y ≤ -ε := by rfl

/-- The strictly feasible (Slater) semi-infinite set `{x ∈ X | ∀ y ∈ Ystar, ∀ i, g i x y < 0}`. -/
def sipStrictFeasibleSet (X : Set E) (g : ι → E → Y → ℝ) (Ystar : Set Y) : Set E :=
  {x ∈ X | ∀ y ∈ Ystar, ∀ i, g i x y < 0}

/-- Definitional expansion of `PaperLib.Optimization.sipStrictFeasibleSet`. -/
theorem sipStrictFeasibleSet_def (X : Set E) (g : ι → E → Y → ℝ) (Ystar : Set Y) :
    sipStrictFeasibleSet X g Ystar = {x ∈ X | ∀ y ∈ Ystar, ∀ i, g i x y < 0} := by rfl

/-- Membership characterization for `PaperLib.Optimization.sipStrictFeasibleSet`. -/
@[grind =]
theorem mem_sipStrictFeasibleSet_iff {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y}
    {x : E} :
    x ∈ sipStrictFeasibleSet X g Ystar ↔ x ∈ X ∧ ∀ y ∈ Ystar, ∀ i, g i x y < 0 := by rfl

/-- Every point of `PaperLib.Optimization.sipFeasibleSet X g ε Ystar` belongs to `X`. -/
theorem sipFeasibleSet_subset {X : Set E} {g : ι → E → Y → ℝ} {ε : ℝ} {Ystar : Set Y} :
    sipFeasibleSet X g ε Ystar ⊆ X := fun _ hx ↦ hx.1

/-- Every point of `PaperLib.Optimization.sipStrictFeasibleSet X g Ystar` belongs to `X`. -/
theorem sipStrictFeasibleSet_subset {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} :
    sipStrictFeasibleSet X g Ystar ⊆ X := fun _ hx ↦ hx.1

/-- Enlarging the ground set `X` enlarges `PaperLib.Optimization.sipFeasibleSet`. -/
theorem sipFeasibleSet_mono {X₁ X₂ : Set E} {g : ι → E → Y → ℝ} {ε : ℝ} {Ystar : Set Y}
    (hX : X₁ ⊆ X₂) :
    sipFeasibleSet X₁ g ε Ystar ⊆ sipFeasibleSet X₂ g ε Ystar :=
  fun _ hx ↦ ⟨hX hx.1, hx.2⟩

/-- Increasing the restriction margin `ε` shrinks `PaperLib.Optimization.sipFeasibleSet`. -/
theorem sipFeasibleSet_anti {X : Set E} {g : ι → E → Y → ℝ} {ε₁ ε₂ : ℝ} {Ystar : Set Y}
    (hε : ε₁ ≤ ε₂) :
    sipFeasibleSet X g ε₂ Ystar ⊆ sipFeasibleSet X g ε₁ Ystar :=
  fun _ hx ↦ ⟨hx.1, fun y hy i ↦ (hx.2 y hy i).trans (neg_le_neg hε)⟩

/-- Enlarging the index parameter set `Ystar` shrinks `PaperLib.Optimization.sipFeasibleSet`. -/
theorem sipFeasibleSet_anti_indexSet {X : Set E} {g : ι → E → Y → ℝ} {ε : ℝ}
    {Y₁ Y₂ : Set Y} (hY : Y₁ ⊆ Y₂) :
    sipFeasibleSet X g ε Y₂ ⊆ sipFeasibleSet X g ε Y₁ :=
  fun _ hx ↦ ⟨hx.1, fun y hy i ↦ hx.2 y (hY hy) i⟩

/-- Every strictly feasible point lies in the unperturbed feasible set
`sipFeasibleSet X g 0 Ystar`. -/
theorem sipStrictFeasibleSet_subset_sipFeasibleSet {X : Set E} {g : ι → E → Y → ℝ}
    {Ystar : Set Y} :
    sipStrictFeasibleSet X g Ystar ⊆ sipFeasibleSet X g 0 Ystar :=
  fun _ hx ↦ ⟨hx.1, fun y hy i ↦ by simpa only [neg_zero] using (hx.2 y hy i).le⟩

/-- For any `ε > 0`, every `ε`-restricted feasible point is strictly feasible. -/
theorem sipFeasibleSet_pos_subset_sipStrictFeasibleSet {X : Set E} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} (hε : 0 < ε) :
    sipFeasibleSet X g ε Ystar ⊆ sipStrictFeasibleSet X g Ystar :=
  fun _ hx ↦ ⟨hx.1, fun y hy i ↦ (hx.2 y hy i).trans_lt (neg_lt_zero.mpr hε)⟩

/-- When `Ystar` is compact, `ι` is finite, and each constraint `y ↦ g i x y` is continuous on
`Ystar`, the strict feasible set equals the union of `sipFeasibleSet X g ε Ystar` over `ε > 0`. -/
theorem sipStrictFeasibleSet_eq_iUnion_sipFeasibleSet [TopologicalSpace Y] [Finite ι]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} (hY : IsCompact Ystar)
    (hg : ∀ x ∈ X, ∀ i, ContinuousOn (fun y ↦ g i x y) Ystar) :
    sipStrictFeasibleSet X g Ystar = ⋃ (ε : ℝ) (_ : 0 < ε), sipFeasibleSet X g ε Ystar := by
  ext x
  simp only [mem_sipStrictFeasibleSet_iff, mem_iUnion, exists_prop, mem_sipFeasibleSet_iff]
  constructor
  · rintro ⟨hxX, hlt⟩
    rcases Ystar.eq_empty_or_nonempty with rfl | hYne
    · exact ⟨1, one_pos, hxX, fun _ hy ↦ hy.elim⟩
    · rcases isEmpty_or_nonempty ι with hEmpty | hIne
      · exact ⟨1, one_pos, hxX, fun _ _ i ↦ IsEmpty.elim hEmpty i⟩
      · have hmax : ∀ i : ι, ∃ y ∈ Ystar, IsMaxOn (fun z ↦ g i x z) Ystar y := fun i ↦
          hY.exists_isMaxOn hYne (hg x hxX i)
        choose yMax hyMax_mem hyMax_max using hmax
        let _ : Fintype ι := Fintype.ofFinite ι
        obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ
          (fun i : ι ↦ g i x (yMax i)) Finset.univ_nonempty
        let ε : ℝ := -(g i₀ x (yMax i₀))
        have hε_pos : 0 < ε := neg_pos.mpr (hlt (yMax i₀) (hyMax_mem i₀) i₀)
        refine ⟨ε, hε_pos, hxX, fun y hy i ↦ ?_⟩
        have hle_i : g i x y ≤ g i x (yMax i) := hyMax_max i hy
        have hle_i₀ : g i x (yMax i) ≤ g i₀ x (yMax i₀) := hi₀_max i (Finset.mem_univ i)
        linarith [show ε = -(g i₀ x (yMax i₀)) from rfl]
  · rintro ⟨ε, hε, hxX, hle⟩
    exact ⟨hxX, fun y hy i ↦ (hle y hy i).trans_lt (neg_lt_zero.mpr hε)⟩

/-- Strict feasibility under compact `Ystar`, finite `ι`, and continuity in `y` yields some
`ε > 0` for which `PaperLib.Optimization.sipFeasibleSet X g ε Ystar` is nonempty. -/
theorem exists_pos_nonempty_sipFeasibleSet_of_strict [TopologicalSpace Y] [Finite ι]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} (hY : IsCompact Ystar)
    (hg : ∀ x ∈ X, ∀ i, ContinuousOn (fun y ↦ g i x y) Ystar)
    (hstrict : (sipStrictFeasibleSet X g Ystar).Nonempty) :
    ∃ ε > 0, (sipFeasibleSet X g ε Ystar).Nonempty := by
  obtain ⟨x, hx⟩ := hstrict
  rw [sipStrictFeasibleSet_eq_iUnion_sipFeasibleSet hY hg] at hx
  obtain ⟨ε, hε, hx_mem⟩ := by simpa only [mem_iUnion, exists_prop] using hx
  exact ⟨ε, hε, x, hx_mem⟩

end FeasibleSets

/-! ### 2. Closedness, Compactness, and Convexity -/

section TopologicalAndConvex

variable {E Y ι : Type*}

/-- If `X` is closed and each `x ↦ g i x y` (`y ∈ Ystar`) is continuous on `X`, then
`PaperLib.Optimization.sipFeasibleSet X g ε Ystar` is closed. -/
theorem isClosed_sipFeasibleSet [TopologicalSpace E] {X : Set E} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} (hX : IsClosed X)
    (hg : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X) :
    IsClosed (sipFeasibleSet X g ε Ystar) := by
  have heq : sipFeasibleSet X g ε Ystar =
      Subtype.val '' {x : ↥X | ∀ y ∈ Ystar, ∀ i, g i x.val y ≤ -ε} := by
    ext x
    simp only [mem_sipFeasibleSet_iff, mem_image, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, hx, h, rfl⟩ ↦ ⟨hx, h⟩⟩
  rw [heq]
  refine hX.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  have hsub : {x : ↥X | ∀ y ∈ Ystar, ∀ i, g i x.val y ≤ -ε} =
      ⋂ (y ∈ Ystar) (i : ι), {x : ↥X | g i x.val y ≤ -ε} := by
    ext x; simp
  rw [hsub]
  exact isClosed_biInter fun y hy ↦ isClosed_iInter fun i ↦
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp (hg i y hy)) continuous_const

/-- If `X` is compact and each `x ↦ g i x y` (`y ∈ Ystar`) is continuous on `X`, then
`PaperLib.Optimization.sipFeasibleSet X g ε Ystar` is compact (without requiring `T2Space E`). -/
theorem isCompact_sipFeasibleSet [TopologicalSpace E] {X : Set E} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} (hX : IsCompact X)
    (hg : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X) :
    IsCompact (sipFeasibleSet X g ε Ystar) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  have heq : sipFeasibleSet X g ε Ystar =
      Subtype.val '' {x : ↥X | ∀ y ∈ Ystar, ∀ i, g i x.val y ≤ -ε} := by
    ext x
    simp only [mem_sipFeasibleSet_iff, mem_image, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, hx, h, rfl⟩ ↦ ⟨hx, h⟩⟩
  rw [heq]
  have hsub : {x : ↥X | ∀ y ∈ Ystar, ∀ i, g i x.val y ≤ -ε} =
      ⋂ (y ∈ Ystar) (i : ι), {x : ↥X | g i x.val y ≤ -ε} := by
    ext x; simp
  have hclosed_sub : IsClosed {x : ↥X | ∀ y ∈ Ystar, ∀ i, g i x.val y ≤ -ε} := by
    rw [hsub]
    exact isClosed_biInter fun y hy ↦ isClosed_iInter fun i ↦
      isClosed_le (continuousOn_iff_continuous_domRestrict.mp (hg i y hy)) continuous_const
  exact hclosed_sub.isCompact.image continuous_subtypeVal

/-- If `X` is convex and each `x ↦ g i x y` (`y ∈ Ystar`) is convex on `X`, then
`PaperLib.Optimization.sipFeasibleSet X g ε Ystar` is convex. -/
theorem convex_sipFeasibleSet [AddCommMonoid E] [Module ℝ E] {X : Set E} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} (hX : Convex ℝ X)
    (hg : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y)) :
    Convex ℝ (sipFeasibleSet X g ε Ystar) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hX hx₁.1 hx₂.1 ha hb hab, fun y hy i ↦ ?_⟩
  have hconv := (hg i y hy).2 hx₁.1 hx₂.1 ha hb hab
  simp only [smul_eq_mul] at hconv
  calc g i (a • x₁ + b • x₂) y
      ≤ a * g i x₁ y + b * g i x₂ y := hconv
    _ ≤ a * (-ε) + b * (-ε) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 y hy i) ha)
        (mul_le_mul_of_nonneg_left (hx₂.2 y hy i) hb)
    _ = -ε := by rw [← add_mul, hab, one_mul]

end TopologicalAndConvex

/-! ### 3. Compact-Domain Characterization of `TauCeti.IsApproxMinOn` and SIP Attainment -/

section AttainmentAndApproxMin

/-- On a nonempty compact domain `C` with `ContinuousOn φ C`, `x₀` is a `δ`-minimizer in the
sense of `TauCeti.IsApproxMinOn φ C δ x₀` if and only if `x₀ ∈ C` and `φ x₀ ≤ φ x + δ` for every
`x ∈ C`. -/
theorem isApproxMinOn_iff_forall_le_of_isCompact {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ} {C : Set X} (hC : IsCompact C) (hne : C.Nonempty) (hφ : ContinuousOn φ C)
    {δ : ℝ} {x₀ : X} :
    TauCeti.IsApproxMinOn φ C δ x₀ ↔ x₀ ∈ C ∧ ∀ x ∈ C, φ x₀ ≤ φ x + δ := by
  rw [TauCeti.isApproxMinOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun hle x hx ↦ ?_, fun hall ↦ ?_⟩
  · have hbdd : BddBelow (φ '' C) := (hC.image_of_continuousOn hφ).bddBelow
    linarith [csInf_le hbdd (mem_image_of_mem φ hx)]
  · have hsub : φ x₀ - δ ≤ sInf (φ '' C) := by
      refine le_csInf (hne.image φ) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hall x hx]
    linarith

/-- Dual maximization characterization of `TauCeti.IsApproxMinOn` on a nonempty compact domain `S`
for continuous `ψ`: `y₀` is a `δ`-minimizer of `-ψ` on `S` if and only if `y₀ ∈ S` and
`ψ y ≤ ψ y₀ + δ` for all `y ∈ S`. -/
theorem isApproxMinOn_neg_iff_forall_le_of_isCompact {Y : Type*} [TopologicalSpace Y]
    {ψ : Y → ℝ} {S : Set Y} (hS : IsCompact S) (hne : S.Nonempty) (hψ : ContinuousOn ψ S)
    {δ : ℝ} {y₀ : Y} :
    TauCeti.IsApproxMinOn (fun y ↦ -ψ y) S δ y₀ ↔ y₀ ∈ S ∧ ∀ y ∈ S, ψ y ≤ ψ y₀ + δ := by
  rw [isApproxMinOn_iff_forall_le_of_isCompact (φ := fun y ↦ -ψ y) hS hne hψ.neg]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ by
    constructor <;> intro h <;> linarith

/-- Every exact constrained minimizer `x₀ ∈ C` of `φ` on `C` is a `δ`-minimizer for all `δ ≥ 0`. -/
theorem isApproxMinOn_of_isMinOn {X : Type*} {φ : X → ℝ} {C : Set X} {δ : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ C) (hmin : IsMinOn φ C x₀) (hδ : 0 ≤ δ) :
    TauCeti.IsApproxMinOn φ C δ x₀ := by
  refine TauCeti.isApproxMinOn_iff.mpr ⟨hx₀, ?_⟩
  have hle : φ x₀ ≤ sInf (φ '' C) := by
    refine le_csInf ⟨φ x₀, mem_image_of_mem φ hx₀⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  linarith

/-- On a nonempty compact domain `C` with `ContinuousOn φ C` and `0 ≤ δ`, an exact minimizer
provides a `δ`-minimizer `TauCeti.IsApproxMinOn φ C δ x₀`. -/
theorem exists_isApproxMinOn_of_isCompact {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ} {C : Set X} (hC : IsCompact C) (hne : C.Nonempty) (hφ : ContinuousOn φ C)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ x₀, TauCeti.IsApproxMinOn φ C δ x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne hφ
  exact ⟨x₀, isApproxMinOn_of_isMinOn hx₀ hmin hδ⟩

section SIPAttainment

variable {E Y ι : Type*}

/-- Existence of a global minimizer on a nonempty restricted semi-infinite feasible set
`PaperLib.Optimization.sipFeasibleSet X g ε Ystar` when `X` is compact and `f`, `g i · y` are
continuous on `X`. -/
theorem exists_isMinOn_sipFeasibleSet [TopologicalSpace E] {X : Set E}
    {g : ι → E → Y → ℝ} {ε : ℝ} {Ystar : Set Y} {f : E → ℝ} (hX : IsCompact X)
    (hne : (sipFeasibleSet X g ε Ystar).Nonempty) (hf : ContinuousOn f X)
    (hg : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X) :
    ∃ x₀ ∈ sipFeasibleSet X g ε Ystar, IsMinOn f (sipFeasibleSet X g ε Ystar) x₀ :=
  (isCompact_sipFeasibleSet hX hg).exists_isMinOn hne (hf.mono sipFeasibleSet_subset)

/-- Existence and uniqueness of the constrained minimizer on a nonempty restricted semi-infinite
feasible set when `X` is compact, `f` is continuous and strictly convex on `X`, and each
`x ↦ g i x y` is continuous and convex on `X` (valid in any real topological vector space, in
particular any normed vector space). -/
theorem existsUnique_isMinOn_sipFeasibleSet [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {g : ι → E → Y → ℝ} {ε : ℝ} {Ystar : Set Y} {f : E → ℝ}
    (hX : IsCompact X) (hne : (sipFeasibleSet X g ε Ystar).Nonempty)
    (hf_cont : ContinuousOn f X) (hf_sconv : StrictConvexOn ℝ X f)
    (hg_cont : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X)
    (hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y)) :
    ∃! x₀, x₀ ∈ sipFeasibleSet X g ε Ystar ∧ IsMinOn f (sipFeasibleSet X g ε Ystar) x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMinOn_sipFeasibleSet hX hne hf_cont hg_cont
  refine ⟨x₀, ⟨hx₀, hmin⟩, fun z ⟨hz, hz_min⟩ ↦ ?_⟩
  by_contra hzx
  have hconv := convex_sipFeasibleSet (ε := ε) hf_sconv.1 hg_conv
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm_mem := hconv hz hx₀ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hm_lt := hf_sconv.2 (sipFeasibleSet_subset hz) (sipFeasibleSet_subset hx₀)
    hzx hhalf_pos hhalf_pos hhalf_sum
  have hmin_m : f x₀ ≤ f ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • x₀) := hmin hm_mem
  have hz_eq : f z = f x₀ := le_antisymm (hz_min hx₀) (hmin hz)
  simp only [smul_eq_mul] at hm_lt
  linarith

/-- Existence of a `δ`-approximate minimizer (`TauCeti.IsApproxMinOn`) on a nonempty restricted
semi-infinite feasible set for every tolerance `δ ≥ 0`. -/
theorem exists_isApproxMinOn_sipFeasibleSet [TopologicalSpace E] {X : Set E}
    {g : ι → E → Y → ℝ} {ε δ : ℝ} {Ystar : Set Y} {f : E → ℝ} (hX : IsCompact X)
    (hne : (sipFeasibleSet X g ε Ystar).Nonempty) (hf : ContinuousOn f X)
    (hg : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X) (hδ : 0 ≤ δ) :
    ∃ x₀, TauCeti.IsApproxMinOn f (sipFeasibleSet X g ε Ystar) δ x₀ :=
  exists_isApproxMinOn_of_isCompact (isCompact_sipFeasibleSet hX hg) hne
    (hf.mono sipFeasibleSet_subset) hδ

end SIPAttainment

end AttainmentAndApproxMin

end PaperLib.Optimization
