module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Compactness.Compact

/-!
# Simple Bilevel Programming and Sublevel Approximation

Reusable optimization infrastructure for simple bilevel programs (SBPs), in which an upper-level
objective `f : X → ℝ` is minimized over the optimal solution set of a lower-level objective
`g : X → ℝ` constrained to a feasible set `C : Set X`.

## Main declarations

- **Lower-level optimal solution set**: `Optimization.lowerLevelArgminSet`,
  `Optimization.lowerLevelArgminSet_def`, `Optimization.mem_lowerLevelArgminSet_iff`,
  `Optimization.lowerLevelArgminSet_subset`, `Optimization.lowerLevelArgminSet_eq_sublevel_of_mem`,
  `Optimization.isClosed_lowerLevelArgminSet`, `Optimization.convex_lowerLevelArgminSet`,
  `Optimization.nonempty_lowerLevelArgminSet_of_isCompact`.
- **Simple bilevel solution sets**: `Optimization.simpleBilevelSolSet`,
  `Optimization.simpleBilevelSolSet_def`, `Optimization.mem_simpleBilevelSolSet_iff`,
  `Optimization.simpleBilevelSolSet_subset_lowerLevelArgminSet`,
  `Optimization.nonempty_simpleBilevelSolSet_of_isCompact`,
  `Optimization.subsingleton_simpleBilevelSolSet_of_strictConvexOn`,
  `Optimization.simpleBilevelEpsSolSet`, `Optimization.simpleBilevelEpsSolSet_def`,
  `Optimization.mem_simpleBilevelEpsSolSet_iff`,
  `Optimization.simpleBilevelSolSet_subset_simpleBilevelEpsSolSet`,
  `Optimization.simpleBilevelSolSet_eq_simpleBilevelEpsSolSet_zero`.
- **Sublevel approximation and convergence**: `Optimization.sublevelMinSet`,
  `Optimization.sublevelMinSet_def`, `Optimization.mem_sublevelMinSet_iff`,
  `Optimization.IsSublevelApproxMin`, `Optimization.isSublevelApproxMin_def`,
  `Optimization.isSublevelApproxMin_iff`, `Optimization.nonempty_sublevelMinSet_of_isCompact`,
  `Optimization.nonempty_isSublevelApproxMin_of_strictlyFeasible`,
  `Optimization.clusterPoint_mem_simpleBilevelSolSet_of_sublevelMinSet`,
  `Optimization.tendsto_unique_simpleBilevelSol_of_sublevelMinSet`.
- **Coercivity of joint sublevel sets**:
  `Optimization.isBounded_inter_sublevel_of_isBounded_simpleBilevelSolSet`.

## References

* Stephan Dempe, Joydeep Dutta, Tanushree Pandit, K. S. Mallikarjuna Rao, *A simple algorithm
  for the simple bilevel programming (SBP) problem*, arXiv:2504.12168 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

section BasicSets

variable {X : Type*}

/-- The set of lower-level optimal solutions of `g : X → ℝ` over the feasible set `C : Set X`. -/
def lowerLevelArgminSet (C : Set X) (g : X → ℝ) : Set X :=
  {x ∈ C | IsMinOn g C x}

@[simp, grind =]
theorem mem_lowerLevelArgminSet_iff {C : Set X} {g : X → ℝ} {x : X} :
    x ∈ lowerLevelArgminSet C g ↔ x ∈ C ∧ IsMinOn g C x := Iff.rfl

/-- Definitional unfolding of `lowerLevelArgminSet`. -/
theorem lowerLevelArgminSet_def (C : Set X) (g : X → ℝ) :
    lowerLevelArgminSet C g = {x ∈ C | IsMinOn g C x} := by
  ext x
  exact mem_lowerLevelArgminSet_iff

/-- Every lower-level optimal solution belongs to the feasible set `C`. -/
theorem lowerLevelArgminSet_subset (C : Set X) (g : X → ℝ) :
    lowerLevelArgminSet C g ⊆ C :=
  fun _ hx ↦ hx.1

/-- Given any reference minimizer `xStar ∈ lowerLevelArgminSet C g`, the lower-level optimal set
coincides with the lower-level sublevel set `{x ∈ C | g x ≤ g xStar}`. -/
theorem lowerLevelArgminSet_eq_sublevel_of_mem {C : Set X} {g : X → ℝ} {xStar : X}
    (hxStar : xStar ∈ lowerLevelArgminSet C g) :
    lowerLevelArgminSet C g = C ∩ {x : X | g x ≤ g xStar} := by
  ext x
  simp only [mem_lowerLevelArgminSet_iff, mem_inter_iff, mem_ofPred_eq, IsMinOn]
  refine ⟨fun ⟨hxC, hmin⟩ ↦ ⟨hxC, hmin hxStar.1⟩, fun ⟨hxC, hle⟩ ↦ ⟨hxC, fun y hyC ↦ ?_⟩⟩
  exact hle.trans (hxStar.2 hyC)

/-- The lower-level optimal solution set of a continuous function on a closed set is closed. -/
theorem isClosed_lowerLevelArgminSet [TopologicalSpace X] {C : Set X} {g : X → ℝ}
    (hC : IsClosed C) (hg : ContinuousOn g C) :
    IsClosed (lowerLevelArgminSet C g) := by
  by_cases hne : (lowerLevelArgminSet C g).Nonempty
  · obtain ⟨xStar, hxStar⟩ := hne
    rw [lowerLevelArgminSet_eq_sublevel_of_mem hxStar]
    exact hg.preimage_isClosed_of_isClosed hC isClosed_Iic
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isClosed_empty

/-- The lower-level optimal solution set of a convex function is convex. -/
theorem convex_lowerLevelArgminSet [AddCommMonoid X] [Module ℝ X] {C : Set X} {g : X → ℝ}
    (hg : ConvexOn ℝ C g) :
    Convex ℝ (lowerLevelArgminSet C g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hg.1 hx.1 hy.1 ha hb hab, fun z hzC ↦ ?_⟩
  calc
    g (a • x + b • y) ≤ a * g x + b * g y := hg.2 hx.1 hy.1 ha hb hab
    _ ≤ a * g z + b * g z := by
      gcongr
      · exact hx.2 hzC
      · exact hy.2 hzC
    _ = (a + b) * g z := by ring
    _ = g z := by rw [hab, one_mul]

/-- A continuous function on a nonempty compact set attains its lower-level minimum. -/
theorem nonempty_lowerLevelArgminSet_of_isCompact [TopologicalSpace X] {C : Set X} {g : X → ℝ}
    (hC : IsCompact C) (hC_ne : C.Nonempty) (hg : ContinuousOn g C) :
    (lowerLevelArgminSet C g).Nonempty := by
  obtain ⟨x, hxC, hmin⟩ := hC.exists_isMinOn hC_ne hg
  exact ⟨x, hxC, hmin⟩

/-- The set of optimal solutions to the simple bilevel problem minimizing `f` over
`lowerLevelArgminSet C g`. -/
def simpleBilevelSolSet (C : Set X) (f g : X → ℝ) : Set X :=
  {x ∈ lowerLevelArgminSet C g | IsMinOn f (lowerLevelArgminSet C g) x}

@[simp, grind =]
theorem mem_simpleBilevelSolSet_iff {C : Set X} {f g : X → ℝ} {x : X} :
    x ∈ simpleBilevelSolSet C f g ↔
      x ∈ lowerLevelArgminSet C g ∧ IsMinOn f (lowerLevelArgminSet C g) x := Iff.rfl

/-- Definitional unfolding of `simpleBilevelSolSet`. -/
theorem simpleBilevelSolSet_def (C : Set X) (f g : X → ℝ) :
    simpleBilevelSolSet C f g =
      {x ∈ lowerLevelArgminSet C g | IsMinOn f (lowerLevelArgminSet C g) x} := by
  ext x
  exact mem_simpleBilevelSolSet_iff

/-- Every simple bilevel optimal solution is a lower-level optimal solution. -/
theorem simpleBilevelSolSet_subset_lowerLevelArgminSet (C : Set X) (f g : X → ℝ) :
    simpleBilevelSolSet C f g ⊆ lowerLevelArgminSet C g :=
  fun _ hx ↦ hx.1

private lemma isCompact_sublevel_inter [TopologicalSpace X] {C : Set X} {g : X → ℝ}
    (hC : IsCompact C) (hg : ContinuousOn g C) (α : ℝ) :
    IsCompact (C ∩ {x : X | g x ≤ α}) := by
  have hcomp : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hclosed_sub : IsClosed {y : C | g y ≤ α} := isClosed_le hg.domRestrict continuous_const
  have himg : ((↑) : C → X) '' {y : C | g y ≤ α} = C ∩ {x : X | g x ≤ α} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      mem_inter_iff]
    tauto
  rw [← himg]
  exact hclosed_sub.isCompact.image continuous_subtypeVal

/-- If `C` is nonempty and compact and both `f` and `g` are continuous on `C`, then the simple
bilevel solution set is nonempty. -/
theorem nonempty_simpleBilevelSolSet_of_isCompact [TopologicalSpace X] {C : Set X} {f g : X → ℝ}
    (hC : IsCompact C) (hC_ne : C.Nonempty) (hf : ContinuousOn f C) (hg : ContinuousOn g C) :
    (simpleBilevelSolSet C f g).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := nonempty_lowerLevelArgminSet_of_isCompact hC hC_ne hg
  have hS_comp : IsCompact (lowerLevelArgminSet C g) := by
    rw [lowerLevelArgminSet_eq_sublevel_of_mem hxStar]
    exact isCompact_sublevel_inter hC hg (g xStar)
  obtain ⟨x, hxS, hmin⟩ :=
    hS_comp.exists_isMinOn ⟨xStar, hxStar⟩ (hf.mono (lowerLevelArgminSet_subset C g))
  exact ⟨x, hxS, hmin⟩

/-- If `f` is strictly convex on `C` and `g` is convex on `C`, then the simple bilevel problem has
at most one optimal solution. -/
theorem subsingleton_simpleBilevelSolSet_of_strictConvexOn [AddCommMonoid X] [Module ℝ X]
    {C : Set X} {f g : X → ℝ} (hf : StrictConvexOn ℝ C f) (hg : ConvexOn ℝ C g) :
    (simpleBilevelSolSet C f g).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hS_conv : Convex ℝ (lowerLevelArgminSet C g) := convex_lowerLevelArgminSet hg
  have hmid_S : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ lowerLevelArgminSet C g :=
    hS_conv hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hfx_eq_fy : f x = f y := le_antisymm (hx.2 hy.1) (hy.2 hx.1)
  have hlt : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y :=
    hf.2 hx.1.1 hy.1.1 hne (by norm_num) (by norm_num) (by norm_num)
  have hle : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hx.2 hmid_S
  linarith

/-- The set of `ε`-approximate simple bilevel solutions: lower-level minimizers `x` whose
upper-level value `f x` is within `ε` of the optimal upper-level value over
`lowerLevelArgminSet C g`. -/
def simpleBilevelEpsSolSet (C : Set X) (f g : X → ℝ) (ε : ℝ) : Set X :=
  {x ∈ lowerLevelArgminSet C g | ∀ y ∈ lowerLevelArgminSet C g, f x ≤ f y + ε}

theorem mem_simpleBilevelEpsSolSet_iff {C : Set X} {f g : X → ℝ} {ε : ℝ} {x : X} :
    x ∈ simpleBilevelEpsSolSet C f g ε ↔
      x ∈ lowerLevelArgminSet C g ∧ ∀ y ∈ lowerLevelArgminSet C g, f x ≤ f y + ε := Iff.rfl

/-- Definitional unfolding of `simpleBilevelEpsSolSet`. -/
theorem simpleBilevelEpsSolSet_def (C : Set X) (f g : X → ℝ) (ε : ℝ) :
    simpleBilevelEpsSolSet C f g ε =
      {x ∈ lowerLevelArgminSet C g | ∀ y ∈ lowerLevelArgminSet C g, f x ≤ f y + ε} := by
  ext x
  exact mem_simpleBilevelEpsSolSet_iff

/-- For `0 ≤ ε`, every exact simple bilevel optimal solution is an `ε`-approximate simple bilevel
solution. -/
theorem simpleBilevelSolSet_subset_simpleBilevelEpsSolSet (C : Set X) (f g : X → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    simpleBilevelSolSet C f g ⊆ simpleBilevelEpsSolSet C f g ε := by
  intro x hx
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  have hle : f x ≤ f y := hx.2 hy
  linarith

/-- At tolerance `ε = 0`, the `ε`-approximate simple bilevel solution set coincides with the exact
simple bilevel solution set. -/
theorem simpleBilevelSolSet_eq_simpleBilevelEpsSolSet_zero (C : Set X) (f g : X → ℝ) :
    simpleBilevelSolSet C f g = simpleBilevelEpsSolSet C f g 0 := by
  ext x
  refine ⟨fun h ↦ ⟨h.1, fun y hy ↦ ?_⟩, fun h ↦ ⟨h.1, fun y hy ↦ ?_⟩⟩
  · simpa using h.2 hy
  · simpa using h.2 y hy

/-- The set of minimizers of `f` over the `α`-sublevel restriction `{x ∈ C | g x ≤ α}`. -/
def sublevelMinSet (C : Set X) (f g : X → ℝ) (α : ℝ) : Set X :=
  {x ∈ C | g x ≤ α ∧ ∀ y ∈ C, g y ≤ α → f x ≤ f y}

theorem mem_sublevelMinSet_iff {C : Set X} {f g : X → ℝ} {α : ℝ} {x : X} :
    x ∈ sublevelMinSet C f g α ↔
      x ∈ C ∧ g x ≤ α ∧ ∀ y ∈ C, g y ≤ α → f x ≤ f y := Iff.rfl

/-- Definitional unfolding of `sublevelMinSet`. -/
theorem sublevelMinSet_def (C : Set X) (f g : X → ℝ) (α : ℝ) :
    sublevelMinSet C f g α = {x ∈ C | g x ≤ α ∧ ∀ y ∈ C, g y ≤ α → f x ≤ f y} := by
  ext x
  exact mem_sublevelMinSet_iff

/-- Predicate stating that `x ∈ C` satisfies `g x ≤ α` and is an `ε`-approximate minimizer of `f`
over `{y ∈ C | g y ≤ α}`. -/
def IsSublevelApproxMin (C : Set X) (f g : X → ℝ) (α ε : ℝ) (x : X) : Prop :=
  x ∈ C ∧ g x ≤ α ∧ ∀ y ∈ C, g y ≤ α → f x ≤ f y + ε

theorem isSublevelApproxMin_iff {C : Set X} {f g : X → ℝ} {α ε : ℝ} {x : X} :
    IsSublevelApproxMin C f g α ε x ↔
      x ∈ C ∧ g x ≤ α ∧ ∀ y ∈ C, g y ≤ α → f x ≤ f y + ε := Iff.rfl

/-- Definitional unfolding of `IsSublevelApproxMin`. -/
theorem isSublevelApproxMin_def (C : Set X) (f g : X → ℝ) (α ε : ℝ) (x : X) :
    IsSublevelApproxMin C f g α ε x =
      (x ∈ C ∧ g x ≤ α ∧ ∀ y ∈ C, g y ≤ α → f x ≤ f y + ε) := by
  exact propext isSublevelApproxMin_iff

/-- When `C` is compact, `f` and `g` are continuous on `C`, and `{x ∈ C | g x ≤ α}` is nonempty,
the `α`-sublevel minimization set `sublevelMinSet C f g α` is nonempty. -/
theorem nonempty_sublevelMinSet_of_isCompact [TopologicalSpace X] {C : Set X} {f g : X → ℝ}
    {α : ℝ} (hC : IsCompact C) (hg : ContinuousOn g C) (hf : ContinuousOn f C)
    (hfeas : ∃ x₀ ∈ C, g x₀ ≤ α) :
    (sublevelMinSet C f g α).Nonempty := by
  obtain ⟨x₀, hx₀C, hx₀g⟩ := hfeas
  have hF_comp : IsCompact (C ∩ {x : X | g x ≤ α}) := isCompact_sublevel_inter hC hg α
  obtain ⟨x, ⟨hxC, hxg⟩, hmin⟩ :=
    hF_comp.exists_isMinOn ⟨x₀, hx₀C, hx₀g⟩ (hf.mono (fun _ h ↦ h.1))
  exact ⟨x, hxC, hxg, fun y hyC hyg ↦ hmin ⟨hyC, hyg⟩⟩

/-- When `0 < ε`, `{x ∈ C | g x ≤ α}` is nonempty, and `f` is bounded below on `{x ∈ C | g x ≤ α}`,
there exists an `ε`-approximate sublevel minimizer `x` satisfying
`IsSublevelApproxMin C f g α ε x`. -/
theorem nonempty_isSublevelApproxMin_of_strictlyFeasible {C : Set X} {f g : X → ℝ} {α ε : ℝ}
    (hε : 0 < ε) (hfeas : ∃ x₀ ∈ C, g x₀ ≤ α) (hbdd : BddBelow (f '' {x ∈ C | g x ≤ α})) :
    ∃ x : X, IsSublevelApproxMin C f g α ε x := by
  obtain ⟨x₀, hx₀C, hx₀g⟩ := hfeas
  have hS_ne : (f '' {x ∈ C | g x ≤ α}).Nonempty := ⟨f x₀, x₀, ⟨hx₀C, hx₀g⟩, rfl⟩
  obtain ⟨v, ⟨x, ⟨hxC, hxg⟩, rfl⟩, hv⟩ := Real.lt_sInf_add_pos hS_ne hε
  refine ⟨x, hxC, hxg, fun y hyC hyg ↦ ?_⟩
  have hle : sInf (f '' {x ∈ C | g x ≤ α}) ≤ f y := csInf_le hbdd ⟨y, ⟨hyC, hyg⟩, rfl⟩
  linarith

end BasicSets

section SublevelConvergence

variable {X : Type*} [MetricSpace X]

private lemma tendsto_on_seq_of_continuousOn {C : Set X} {h : X → ℝ} {u : ℕ → X} {xBar : X}
    (hh : ContinuousOn h C) (huC : ∀ k : ℕ, u k ∈ C) (hxBarC : xBar ∈ C)
    (hulim : Tendsto u atTop (nhds xBar)) :
    Tendsto (fun k ↦ h (u k)) atTop (nhds (h xBar)) := by
  have hu_within : Tendsto u atTop (nhdsWithin xBar C) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hulim (Eventually.of_forall huC)
  exact (hh xBar hxBarC).tendsto.comp hu_within

/-- Every cluster point of a sequence of `α k`-sublevel minimizers, where `g xStar < α k` and
`α k → g xStar` for a lower-level minimizer `xStar`, belongs to `simpleBilevelSolSet C f g`. -/
theorem clusterPoint_mem_simpleBilevelSolSet_of_sublevelMinSet {C : Set X} {f g : X → ℝ}
    {xStar xBar : X} {α : ℕ → ℝ} {x : ℕ → X}
    (hC : IsClosed C) (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (hxStar : xStar ∈ lowerLevelArgminSet C g) (hα_gt : ∀ k : ℕ, g xStar < α k)
    (hα_lim : Tendsto α atTop (nhds (g xStar)))
    (hx : ∀ k : ℕ, x k ∈ sublevelMinSet C f g (α k))
    (hclust : MapClusterPt xBar atTop x) :
    xBar ∈ simpleBilevelSolSet C f g := by
  obtain ⟨φ, hφ_mono, hxφ_lim⟩ := subseq_tendsto_of_neBot hclust
  have hxφC : ∀ k : ℕ, x (φ k) ∈ C := fun k ↦ (hx (φ k)).1
  have hxBarC : xBar ∈ C := hC.mem_of_tendsto hxφ_lim (Eventually.of_forall hxφC)
  have hgφ_lim : Tendsto (fun k ↦ g (x (φ k))) atTop (nhds (g xBar)) :=
    tendsto_on_seq_of_continuousOn hg hxφC hxBarC hxφ_lim
  have hg_le : g xBar ≤ g xStar :=
    le_of_tendsto_of_tendsto hgφ_lim (hα_lim.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ (hx (φ k)).2.1)
  have hxBar_low : xBar ∈ lowerLevelArgminSet C g := by
    rw [lowerLevelArgminSet_eq_sublevel_of_mem hxStar]
    exact ⟨hxBarC, hg_le⟩
  refine ⟨hxBar_low, fun y hy_low ↦ ?_⟩
  have hy_sub : y ∈ C ∩ {z : X | g z ≤ g xStar} := by
    rwa [← lowerLevelArgminSet_eq_sublevel_of_mem hxStar]
  have hfφ_lim : Tendsto (fun k ↦ f (x (φ k))) atTop (nhds (f xBar)) :=
    tendsto_on_seq_of_continuousOn hf hxφC hxBarC hxφ_lim
  refine le_of_tendsto' hfφ_lim fun k ↦ ?_
  have hy_le_α : g y ≤ α (φ k) := le_of_lt (lt_of_le_of_lt hy_sub.2 (hα_gt (φ k)))
  exact (hx (φ k)).2.2 y hy_sub.1 hy_le_α

/-- When `C` is compact and `simpleBilevelSolSet C f g = {xBar}` is a singleton, any sequence of
`α k`-sublevel minimizers with `g xStar < α k` and `α k → g xStar` converges to `xBar`. -/
theorem tendsto_unique_simpleBilevelSol_of_sublevelMinSet {C : Set X} {f g : X → ℝ}
    {xStar xBar : X} {α : ℕ → ℝ} {x : ℕ → X}
    (hC : IsCompact C) (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (hxStar : xStar ∈ lowerLevelArgminSet C g) (hα_gt : ∀ k : ℕ, g xStar < α k)
    (hα_lim : Tendsto α atTop (nhds (g xStar)))
    (hx : ∀ k : ℕ, x k ∈ sublevelMinSet C f g (α k))
    (huniq : simpleBilevelSolSet C f g = {xBar}) :
    Tendsto x atTop (nhds xBar) := by
  rw [tendsto_nhds]
  intro U hU_open hxBarU
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, x k ∉ U := Filter.not_eventually.mp hnot
  obtain ⟨ψ, hψ_mono, hψ_notU⟩ := extraction_of_frequently_atTop hfreq
  have hψ_mem : ∀ k : ℕ, x (ψ k) ∈ C \ U := fun k ↦ ⟨(hx (ψ k)).1, hψ_notU k⟩
  obtain ⟨z, hz_mem, θ, hθ_mono, hz_lim⟩ := (hC.diff hU_open).tendsto_subseq hψ_mem
  have hclust : MapClusterPt z atTop x :=
    hz_lim.mapClusterPt.of_comp (hψ_mono.comp hθ_mono).tendsto_atTop
  have hz_sol : z ∈ simpleBilevelSolSet C f g :=
    clusterPoint_mem_simpleBilevelSolSet_of_sublevelMinSet hC.isClosed hf hg hxStar hα_gt
      hα_lim hx hclust
  rw [huniq, mem_singleton_iff] at hz_sol
  exact hz_mem.2 (hz_sol ▸ hxBarU)

end SublevelConvergence

section FiniteDimensionalCoercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if `f` and `g` are globally convex, `C` is closed
and convex, and `simpleBilevelSolSet C f g` is nonempty and bounded, then every joint sublevel set
`C ∩ {x | g x ≤ M₁} ∩ {x | f x ≤ M₂}` is bounded. -/
theorem isBounded_inter_sublevel_of_isBounded_simpleBilevelSolSet {C : Set E} {f g : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hS_ne : (simpleBilevelSolSet C f g).Nonempty)
    (hS_bdd : Bornology.IsBounded (simpleBilevelSolSet C f g)) :
    ∀ M₁ M₂ : ℝ, Bornology.IsBounded (C ∩ {x : E | g x ≤ M₁} ∩ {x : E | f x ≤ M₂}) := by
  intro M₁ M₂
  obtain ⟨x₀, hx₀⟩ := hS_ne
  by_contra hunbdd
  rw [isBounded_iff_forall_norm_le] at hunbdd
  push Not at hunbdd
  choose x hxK hxnorm using fun n : ℕ ↦ hunbdd (‖x₀‖ + (n : ℝ) + 1)
  let r : ℕ → ℝ := fun n ↦ ‖x n - x₀‖
  let u : ℕ → E := fun n ↦ (r n)⁻¹ • (x n - x₀)
  have hr_gt : ∀ n : ℕ, (n : ℝ) + 1 < r n := fun n ↦ by
    have htri : ‖x n‖ ≤ r n + ‖x₀‖ := by
      simpa [r, sub_add_cancel] using norm_add_le (x n - x₀) x₀
    linarith [hxnorm n]
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact hn.trans (hr_gt n)
  have hu_sphere : ∀ n : ℕ, u n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le)]
    exact inv_mul_cancel₀ (hr_pos n).ne'
  obtain ⟨uBar, huBar_sphere, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
  have huBar_norm : ‖uBar‖ = 1 := mem_sphere_zero_iff_norm.mp huBar_sphere
  have hf_cont : Continuous f := hf.locallyLipschitz.continuous
  have hg_cont : Continuous g := hg.locallyLipschitz.continuous
  have hray : ∀ s : ℝ, 0 ≤ s → x₀ + s • uBar ∈ simpleBilevelSolSet C f g := by
    intro s hs
    let N : ℕ := ⌈s⌉₊
    have ht_mem : ∀ n : ℕ, N ≤ n → 0 ≤ s / r (φ n) ∧ s / r (φ n) ≤ 1 := by
      intro n hn
      have hsN : s ≤ (N : ℝ) := Nat.le_ceil s
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hnφ : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
      have hsr : s < r (φ n) := by linarith [hr_gt (φ n)]
      exact ⟨div_nonneg hs (hr_pos (φ n)).le, (div_le_one (hr_pos (φ n))).mpr hsr.le⟩
    have hcombo : ∀ n : ℕ,
        (1 - s / r (φ n)) • x₀ + (s / r (φ n)) • x (φ n) = x₀ + s • u (φ n) := by
      intro n
      calc
        (1 - s / r (φ n)) • x₀ + (s / r (φ n)) • x (φ n)
            = x₀ + (s / r (φ n)) • (x (φ n) - x₀) := by module
        _ = x₀ + (s * (r (φ n))⁻¹) • (x (φ n) - x₀) := by rw [div_eq_mul_inv]
        _ = x₀ + s • ((r (φ n))⁻¹ • (x (φ n) - x₀)) := by rw [mul_smul]
        _ = x₀ + s • u (φ n) := rfl
    have hlim_ray : Tendsto (fun n ↦ x₀ + s • u (φ n)) atTop (nhds (x₀ + s • uBar)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul hu_lim)
    have hray_C : x₀ + s • uBar ∈ C := by
      refine hC_closed.mem_of_tendsto hlim_ray ?_
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [← hcombo n]
      obtain ⟨ht0, ht1⟩ := ht_mem n hn
      exact hC_conv hx₀.1.1 (hxK (φ n)).1.1 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
    have hrφ_atTop : Tendsto (fun n ↦ r (φ n)) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
      have hnφ : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
      linarith [hr_gt (φ n)]
    have ht_lim : Tendsto (fun n ↦ s / r (φ n)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hrφ_atTop
    have hray_g : g (x₀ + s • uBar) ≤ g x₀ := by
      have hg_lim_seq : Tendsto (fun n ↦ g (x₀ + s • u (φ n))) atTop (nhds (g (x₀ + s • uBar))) :=
        (hg_cont.tendsto _).comp hlim_ray
      have hrhs_lim :
          Tendsto (fun n ↦ (1 - s / r (φ n)) * g x₀ + (s / r (φ n)) * M₁) atTop (nhds (g x₀)) := by
        have h1 : Tendsto (fun n ↦ (1 - s / r (φ n)) * g x₀) atTop (nhds ((1 - 0) * g x₀)) :=
          (tendsto_const_nhds.sub ht_lim).mul_const (g x₀)
        have h2 : Tendsto (fun n ↦ (s / r (φ n)) * M₁) atTop (nhds (0 * M₁)) :=
          ht_lim.mul_const M₁
        simpa using h1.add h2
      refine le_of_tendsto_of_tendsto hg_lim_seq hrhs_lim (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only
      rw [← hcombo n]
      obtain ⟨ht0, ht1⟩ := ht_mem n hn
      calc
        g ((1 - s / r (φ n)) • x₀ + (s / r (φ n)) • x (φ n))
            ≤ (1 - s / r (φ n)) * g x₀ + (s / r (φ n)) * g (x (φ n)) :=
              hg.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
        _ ≤ (1 - s / r (φ n)) * g x₀ + (s / r (φ n)) * M₁ := by
              gcongr
              exact (hxK (φ n)).1.2
    have hray_f : f (x₀ + s • uBar) ≤ f x₀ := by
      have hf_lim_seq : Tendsto (fun n ↦ f (x₀ + s • u (φ n))) atTop (nhds (f (x₀ + s • uBar))) :=
        (hf_cont.tendsto _).comp hlim_ray
      have hrhs_lim :
          Tendsto (fun n ↦ (1 - s / r (φ n)) * f x₀ + (s / r (φ n)) * M₂) atTop (nhds (f x₀)) := by
        have h1 : Tendsto (fun n ↦ (1 - s / r (φ n)) * f x₀) atTop (nhds ((1 - 0) * f x₀)) :=
          (tendsto_const_nhds.sub ht_lim).mul_const (f x₀)
        have h2 : Tendsto (fun n ↦ (s / r (φ n)) * M₂) atTop (nhds (0 * M₂)) :=
          ht_lim.mul_const M₂
        simpa using h1.add h2
      refine le_of_tendsto_of_tendsto hf_lim_seq hrhs_lim (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only
      rw [← hcombo n]
      obtain ⟨ht0, ht1⟩ := ht_mem n hn
      calc
        f ((1 - s / r (φ n)) • x₀ + (s / r (φ n)) • x (φ n))
            ≤ (1 - s / r (φ n)) * f x₀ + (s / r (φ n)) * f (x (φ n)) :=
              hf.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
        _ ≤ (1 - s / r (φ n)) * f x₀ + (s / r (φ n)) * M₂ := by
              gcongr
              exact (hxK (φ n)).2
    have hray_low : x₀ + s • uBar ∈ lowerLevelArgminSet C g := by
      rw [lowerLevelArgminSet_eq_sublevel_of_mem hx₀.1]
      exact ⟨hray_C, hray_g⟩
    exact ⟨hray_low, fun y hy ↦ hray_f.trans (hx₀.2 hy)⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hS_bdd
  let s : ℝ := max (B + ‖x₀‖) 0 + 1
  have hs_nonneg : 0 ≤ s := by
    have : 0 ≤ max (B + ‖x₀‖) 0 := le_max_right _ _
    linarith
  have hnorm_le : ‖x₀ + s • uBar‖ ≤ B := hB _ (hray s hs_nonneg)
  have hnorm_ge : s ≤ ‖x₀ + s • uBar‖ + ‖x₀‖ := by
    have hsnorm : ‖s • uBar‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs_nonneg, huBar_norm, mul_one]
    have htri : ‖s • uBar‖ ≤ ‖x₀ + s • uBar‖ + ‖x₀‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x₀ + s • uBar) x₀
    linarith
  have hs_gt : B + ‖x₀‖ < s := by
    have : B + ‖x₀‖ ≤ max (B + ‖x₀‖) 0 := le_max_left _ _
    linarith
  linarith

end FiniteDimensionalCoercivity

end Optimization
