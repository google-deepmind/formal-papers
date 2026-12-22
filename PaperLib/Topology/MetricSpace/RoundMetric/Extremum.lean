module

public import PaperLib.Topology.MetricSpace.RoundMetric.Defs
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Extremum Characterizations, Obstructions, and Permanence for Round and Sleek Spaces

This module develops:
1. **Singh--Narang open-set extremum characterizations**: non-roundness via attaining a minimum of
   $\mathrm{dist}(x, \cdot)$ on an open set $U$ with $x \notin U$
   (`Metric.not_isRoundMetricSpace_iff`),
   and non-sleekness via attaining a maximum of $\mathrm{dist}(x, \cdot)$ on an open set $U$ with
   $x \in U$ (`Metric.not_isSleekMetricSpace_iff`).
2. **Topological and metric obstructions**: isolated-point obstructions, compactness obstructions to
   sleekness and external convexity, and compact-open obstructions to roundness.
3. **Subspace permanence**: open subsets, dense subsets, and connected components of locally
   connected round and sleek metric and topological spaces.

## Main declarations

- `Metric.not_isRoundMetricSpace_iff`, `Metric.not_isRoundMetricSpace_iff_isMinOn`,
  `Metric.not_isSleekMetricSpace_iff`, `Metric.not_isSleekMetricSpace_iff_isMaxOn`.
- `Metric.not_isRoundMetricSpace_of_isOpen_singleton`,
  `Metric.not_isSleekMetricSpace_of_isOpen_singleton`,
  `Metric.not_isSleekMetricSpace_of_compactSpace`,
  `Metric.not_isExternallyConvex_of_compactSpace`,
  `Metric.not_isRoundMetricSpace_of_isOpen_isCompact`.
- `TopologicalSpace.not_isRoundSpace_of_isOpen_singleton`,
  `TopologicalSpace.not_isSleekSpace_of_isOpen_singleton`,
  `TopologicalSpace.not_isSleekSpace_of_compactSpace`,
  `TopologicalSpace.not_isRoundSpace_of_isOpen_isCompact`.
- `Metric.isRoundMetricSpace_of_isOpen`, `TopologicalSpace.isRoundSpace_of_isOpen`,
  `Metric.isSleekMetricSpace_of_isOpen`, `TopologicalSpace.isSleekSpace_of_isOpen`,
  `Metric.isRoundMetricSpace_of_dense`, `TopologicalSpace.isRoundSpace_of_dense`,
  `Metric.isSleekMetricSpace_of_dense`, `TopologicalSpace.isSleekSpace_of_dense`,
  `Metric.instIsRoundMetricSpaceConnectedComponent`,
  `Metric.instIsSleekMetricSpaceConnectedComponent`,
  `TopologicalSpace.instIsRoundSpaceConnectedComponent`,
  `TopologicalSpace.instIsSleekSpaceConnectedComponent`.

## References

* Jitender Singh, T. D. Narang, *Round and sleek subspaces of linear metric spaces and metric
  spaces*, arXiv:2209.03101 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

/-! ### 1. Singh--Narang Open-Set Extremum Characterizations and Obstructions -/

namespace Metric

section ExtremumRound

variable {X : Type*} [PseudoMetricSpace X]

/-- A pseudometric space fails to be round iff some open set $U \subseteq X$ and point
$x \in U^{\mathrm{c}}$ admit a point $y \in U$ minimizing $\mathrm{dist}(x, \cdot)$ on $U$. -/
theorem not_isRoundMetricSpace_iff :
    ¬ IsRoundMetricSpace X ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ Uᶜ, ∃ y ∈ U, ∀ u ∈ U, dist x y ≤ dist x u := by
  rw [isRoundMetricSpace_iff]; push Not
  constructor
  · rintro ⟨x, r, hr, hne⟩
    obtain ⟨y, hy_cb, hy_cl⟩ := not_subset.mp fun hsub ↦
      hne (Subset.antisymm closure_ball_subset_closedBall hsub)
    refine ⟨(closure (ball x r))ᶜ, isClosed_closure.isOpen_compl, x, ?_, y, hy_cl, fun u hu ↦ ?_⟩
    · rw [compl_compl]; exact subset_closure (mem_ball_self hr)
    · have hu_nb : u ∉ ball x r := fun hub ↦ hu (subset_closure hub)
      rw [mem_ball, dist_comm, not_lt] at hu_nb
      rw [mem_closedBall, dist_comm] at hy_cb
      exact hy_cb.trans hu_nb
  · rintro ⟨U, hU, x, hx, y, hy, hmin⟩
    obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU y hy
    have hr : 0 < dist x y := by
      by_contra! hle; exact hx (hballU (mem_ball.mpr (hle.trans_lt hε)))
    refine ⟨x, dist x y, hr, fun hcl ↦ ?_⟩
    have hy_cl : y ∈ closure (ball x (dist x y)) := by rw [hcl, mem_closedBall, dist_comm]
    obtain ⟨u, huU, hub⟩ := _root_.mem_closure_iff.mp hy_cl U hU hy
    rw [mem_ball, dist_comm] at hub
    exact (hmin u huU).not_gt hub

/-- `IsMinOn` formulation of `Metric.not_isRoundMetricSpace_iff`. -/
theorem not_isRoundMetricSpace_iff_isMinOn :
    ¬ IsRoundMetricSpace X ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ Uᶜ, ∃ y ∈ U, IsMinOn (dist x) U y := by
  simp only [not_isRoundMetricSpace_iff, isMinOn_iff]

end ExtremumRound

section ExtremumSleekAndObstructions

variable {X : Type*} [MetricSpace X]

/-- A nontrivial metric space fails to be sleek if and only if there exist an open set
$U \subseteq X$ and points $x, y \in U$ such that $y$ maximizes $\mathrm{dist}(x, \cdot)$ on $U$. -/
theorem not_isSleekMetricSpace_iff [Nontrivial X] :
    ¬ IsSleekMetricSpace X ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ U, ∃ y ∈ U, ∀ u ∈ U, dist x u ≤ dist x y := by
  rw [isSleekMetricSpace_iff]; push Not; constructor
  · rintro ⟨x, r, hr, hne⟩
    obtain ⟨y, hy_int, hy_nb⟩ := not_subset.mp fun hsub ↦
      hne (Subset.antisymm hsub ball_subset_interior_closedBall)
    have hy_cb : y ∈ closedBall x r := interior_subset hy_int
    rw [mem_closedBall, dist_comm] at hy_cb
    rw [mem_ball, dist_comm, not_lt] at hy_nb
    refine ⟨interior (closedBall x r), isOpen_interior, x,
      ball_subset_interior_closedBall (mem_ball_self hr), y, hy_int, fun u hu ↦ ?_⟩
    have hu_cb : u ∈ closedBall x r := interior_subset hu
    rw [mem_closedBall, dist_comm] at hu_cb
    exact hu_cb.trans_eq (le_antisymm hy_cb hy_nb).symm
  · rintro ⟨U, hU, x, hx, y, hy, hmax⟩
    by_cases hxy : y = x
    · subst hxy
      have hU_eq : U = {y} := by
        ext u; simp only [mem_singleton_iff]
        exact ⟨fun hu ↦ (dist_le_zero.mp (by simpa only [dist_self] using hmax u hu)).symm,
          fun h ↦ h ▸ hx⟩
      obtain ⟨z, hzy⟩ := exists_ne y
      refine ⟨z, dist z y, dist_pos.mpr hzy, fun hint ↦ ?_⟩
      have hy_int : y ∈ interior (closedBall z (dist z y)) := mem_interior.mpr ⟨U, by
        rw [hU_eq, singleton_subset_iff, mem_closedBall, dist_comm], hU, hx⟩
      rw [hint, mem_ball, dist_comm] at hy_int; exact lt_irrefl _ hy_int
    · refine ⟨x, dist x y, dist_pos.mpr (Ne.symm hxy), fun hint ↦ ?_⟩
      have hy_int : y ∈ interior (closedBall x (dist x y)) := mem_interior.mpr
        ⟨U, fun u hu ↦ by rw [mem_closedBall, dist_comm]; exact hmax u hu, hU, hy⟩
      rw [hint, mem_ball, dist_comm] at hy_int; exact lt_irrefl _ hy_int

/-- `IsMaxOn` formulation of `Metric.not_isSleekMetricSpace_iff`. -/
theorem not_isSleekMetricSpace_iff_isMaxOn [Nontrivial X] :
    ¬ IsSleekMetricSpace X ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ U, ∃ y ∈ U, IsMaxOn (dist x) U y := by
  simp only [not_isSleekMetricSpace_iff, isMaxOn_iff]

/-- A nontrivial metric space containing an isolated point is not round. -/
theorem not_isRoundMetricSpace_of_isOpen_singleton [Nontrivial X] {x : X}
    (hx : IsOpen ({x} : Set X)) : ¬ IsRoundMetricSpace X := by
  obtain ⟨z, hzx⟩ := exists_ne x
  exact not_isRoundMetricSpace_iff.mpr
    ⟨{x}, hx, z, hzx, x, rfl, fun u hu ↦ by rw [mem_singleton_iff.mp hu]⟩

/-- A nontrivial metric space containing an isolated point is not sleek. -/
theorem not_isSleekMetricSpace_of_isOpen_singleton [Nontrivial X] {x : X}
    (hx : IsOpen ({x} : Set X)) : ¬ IsSleekMetricSpace X :=
  not_isSleekMetricSpace_iff.mpr
    ⟨{x}, hx, x, rfl, x, rfl, fun u hu ↦ by rw [mem_singleton_iff.mp hu]⟩

/-- No nontrivial compact metric space is sleek. -/
theorem not_isSleekMetricSpace_of_compactSpace [CompactSpace X] [Nontrivial X] :
    ¬ IsSleekMetricSpace X := by
  obtain ⟨x, -, -⟩ := exists_pair_ne X
  obtain ⟨y, -, hy_max⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := X))
    (continuous_const.dist continuous_id).continuousOn
  exact not_isSleekMetricSpace_iff_isMaxOn.mpr ⟨univ, isOpen_univ, x, trivial, y, trivial, hy_max⟩

/-- No nontrivial compact metric space is externally convex. -/
theorem not_isExternallyConvex_of_compactSpace [CompactSpace X] [Nontrivial X] :
    ¬ IsExternallyConvex X := by
  intro hExt; obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨⟨x, y⟩, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn (univ_nonempty (α := X × X)) continuous_dist.continuousOn
  obtain ⟨z, -, hzy, hsum⟩ :=
    hExt.exists_external (dist_pos.mp ((dist_pos.mpr hab).trans_le (hmax (mem_univ (a, b)))))
  have hxz_le : dist x z ≤ dist x y := hmax (mem_univ (x, z))
  have hyz_pos : 0 < dist y z := dist_pos.mpr hzy.symm; linarith

/-- A metric space admitting a proper nonempty compact open subset is not round. -/
theorem not_isRoundMetricSpace_of_isOpen_isCompact {K : Set X} (hK_open : IsOpen K)
    (hK_cpt : IsCompact K) (hK_ne : K.Nonempty) (hK_ne_univ : K ≠ univ) :
    ¬ IsRoundMetricSpace X := by
  obtain ⟨x, hx⟩ := nonempty_compl.mpr hK_ne_univ
  obtain ⟨y, hy, hy_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  exact not_isRoundMetricSpace_iff_isMinOn.mpr ⟨K, hK_open, x, hx, y, hy, hy_min⟩

end ExtremumSleekAndObstructions

end Metric

namespace TopologicalSpace

section TopologicalObstructions

variable {X : Type*} [TopologicalSpace X]

/-- A nontrivial topological space containing an isolated point is not a round space. -/
theorem not_isRoundSpace_of_isOpen_singleton [Nontrivial X] {x : X}
    (hx : IsOpen ({x} : Set X)) : ¬ IsRoundSpace X := fun ⟨m, ht, hR⟩ ↦ by
  subst ht; let _ : MetricSpace X := m
  exact Metric.not_isRoundMetricSpace_of_isOpen_singleton hx hR

/-- A nontrivial topological space containing an isolated point is not a sleek space. -/
theorem not_isSleekSpace_of_isOpen_singleton [Nontrivial X] {x : X}
    (hx : IsOpen ({x} : Set X)) : ¬ IsSleekSpace X := fun ⟨m, ht, hS⟩ ↦ by
  subst ht; let _ : MetricSpace X := m
  exact Metric.not_isSleekMetricSpace_of_isOpen_singleton hx hS

/-- No nontrivial compact topological space is a sleek space. -/
theorem not_isSleekSpace_of_compactSpace [CompactSpace X] [Nontrivial X] :
    ¬ IsSleekSpace X := fun ⟨m, ht, hS⟩ ↦ by
  subst ht; let _ : MetricSpace X := m; exact Metric.not_isSleekMetricSpace_of_compactSpace hS

/-- A topological space admitting a proper nonempty compact open subset is not a round space. -/
theorem not_isRoundSpace_of_isOpen_isCompact {K : Set X} (hK_open : IsOpen K)
    (hK_cpt : IsCompact K) (hK_ne : K.Nonempty) (hK_ne_univ : K ≠ univ) :
    ¬ IsRoundSpace X := fun ⟨m, ht, hR⟩ ↦ by
  subst ht; let _ : MetricSpace X := m
  exact Metric.not_isRoundMetricSpace_of_isOpen_isCompact hK_open hK_cpt hK_ne hK_ne_univ hR

end TopologicalObstructions

end TopologicalSpace

/-! ### 2. Open, Dense, and Connected-Component Permanence -/

namespace Metric

/-- Every open subset of a round pseudometric space is round in the induced pseudometric. -/
theorem isRoundMetricSpace_of_isOpen {X : Type*} [PseudoMetricSpace X] [IsRoundMetricSpace X]
    {O : Set X} (hO : IsOpen O) : IsRoundMetricSpace O where
  closure_ball_eq_closedBall x r hr := by
    refine Subset.antisymm closure_ball_subset_closedBall fun y hy ↦ ?_
    have hy_cl : (y : X) ∈ closure (ball (x : X) r) := by
      rw [closure_ball_eq_closedBall (x : X) hr]; exact hy
    rw [_root_.mem_closure_iff]; intro V hV hyV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨z, ⟨hzW, hzO⟩, hzb⟩ :=
      _root_.mem_closure_iff.mp hy_cl (W ∩ O) (hW.inter hO) ⟨hyV, y.property⟩
    exact ⟨⟨z, hzO⟩, hzW, hzb⟩

/-- Every open subset of a sleek pseudometric space is sleek in the induced pseudometric. -/
theorem isSleekMetricSpace_of_isOpen {X : Type*} [PseudoMetricSpace X] [IsSleekMetricSpace X]
    {O : Set X} (hO : IsOpen O) : IsSleekMetricSpace O where
  interior_closedBall_eq_ball x r hr := by
    refine Subset.antisymm (fun y hy ↦ ?_) ball_subset_interior_closedBall
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_interior.mp hy
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV_open
    have hy_int : (y : X) ∈ interior (closedBall (x : X) r) :=
      mem_interior.mpr ⟨W ∩ O, fun z ⟨hzW, hzO⟩ ↦ hV_sub (show (⟨z, hzO⟩ : O) ∈ (↑) ⁻¹' W from hzW),
        hW.inter hO, ⟨hyV, y.property⟩⟩
    rwa [interior_closedBall_eq_ball (x : X) hr] at hy_int

/-- Every dense subset of a round pseudometric space is round in the induced pseudometric. -/
theorem isRoundMetricSpace_of_dense {X : Type*} [PseudoMetricSpace X] [IsRoundMetricSpace X]
    {D : Set X} (hD : Dense D) : IsRoundMetricSpace D where
  closure_ball_eq_closedBall x r hr := by
    refine Subset.antisymm closure_ball_subset_closedBall fun y hy ↦ ?_
    have hy_cl : (y : X) ∈ closure (ball (x : X) r) := by
      rw [closure_ball_eq_closedBall (x : X) hr]; exact hy
    rw [_root_.mem_closure_iff]; intro V hV hyV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨w, hwW, hwb⟩ := _root_.mem_closure_iff.mp hy_cl W hW hyV
    obtain ⟨z, ⟨hzW, hzb⟩, hzD⟩ := _root_.mem_closure_iff.mp (hD w)
      (W ∩ ball (x : X) r) (hW.inter isOpen_ball) ⟨hwW, hwb⟩
    exact ⟨⟨z, hzD⟩, hzW, hzb⟩

/-- Every dense subset of a sleek pseudometric space is sleek in the induced pseudometric. -/
theorem isSleekMetricSpace_of_dense {X : Type*} [PseudoMetricSpace X] [IsSleekMetricSpace X]
    {D : Set X} (hD : Dense D) : IsSleekMetricSpace D where
  interior_closedBall_eq_ball x r hr := by
    refine Subset.antisymm (fun y hy ↦ ?_) ball_subset_interior_closedBall
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_interior.mp hy
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV_open
    have hWD_sub : W ∩ D ⊆ closedBall (x : X) r := fun z hz ↦
      hV_sub (show (⟨z, hz.2⟩ : D) ∈ (↑) ⁻¹' W from hz.1)
    have hW_sub : W ⊆ closedBall (x : X) r := fun w hwW ↦ by
      refine closure_minimal hWD_sub isClosed_closedBall (_root_.mem_closure_iff.mpr ?_)
      intro U hU hwU
      obtain ⟨z, ⟨hzU, hzW⟩, hzD⟩ :=
        _root_.mem_closure_iff.mp (hD w) (U ∩ W) (hU.inter hW) ⟨hwU, hwW⟩
      exact ⟨z, hzU, hzW, hzD⟩
    have hy_int : (y : X) ∈ interior (closedBall (x : X) r) :=
      mem_interior.mpr ⟨W, hW_sub, hW, hyV⟩
    rwa [interior_closedBall_eq_ball (x : X) hr] at hy_int

/-- Every connected component of a locally connected round pseudometric space is round. -/
instance (priority := 100) instIsRoundMetricSpaceConnectedComponent {X : Type*}
    [PseudoMetricSpace X] [LocallyConnectedSpace X] [IsRoundMetricSpace X] (x : X) :
    IsRoundMetricSpace (connectedComponent x) :=
  isRoundMetricSpace_of_isOpen isOpen_connectedComponent

/-- Every connected component of a locally connected sleek pseudometric space is sleek. -/
instance (priority := 100) instIsSleekMetricSpaceConnectedComponent {X : Type*}
    [PseudoMetricSpace X] [LocallyConnectedSpace X] [IsSleekMetricSpace X] (x : X) :
    IsSleekMetricSpace (connectedComponent x) :=
  isSleekMetricSpace_of_isOpen isOpen_connectedComponent

end Metric

namespace TopologicalSpace

/-- Every open subset of a round topological space is a round topological space. -/
theorem isRoundSpace_of_isOpen {X : Type*} [TopologicalSpace X]
    [h : IsRoundSpace X] {O : Set X} (hO : IsOpen O) : IsRoundSpace O := by
  obtain ⟨m, rfl, hR⟩ := h.exists_round_metric; let _ : MetricSpace X := m
  exact ⟨⟨inferInstance, rfl,
    @Metric.isRoundMetricSpace_of_isOpen X m.toPseudoMetricSpace hR O hO⟩⟩

/-- Every open subset of a sleek topological space is a sleek topological space. -/
theorem isSleekSpace_of_isOpen {X : Type*} [TopologicalSpace X]
    [h : IsSleekSpace X] {O : Set X} (hO : IsOpen O) : IsSleekSpace O := by
  obtain ⟨m, rfl, hS⟩ := h.exists_sleek_metric; let _ : MetricSpace X := m
  exact ⟨⟨inferInstance, rfl,
    @Metric.isSleekMetricSpace_of_isOpen X m.toPseudoMetricSpace hS O hO⟩⟩

/-- Every dense subset of a round topological space is a round topological space. -/
theorem isRoundSpace_of_dense {X : Type*} [TopologicalSpace X]
    [h : IsRoundSpace X] {D : Set X} (hD : Dense D) : IsRoundSpace D := by
  obtain ⟨m, rfl, hR⟩ := h.exists_round_metric; let _ : MetricSpace X := m
  exact ⟨⟨inferInstance, rfl,
    @Metric.isRoundMetricSpace_of_dense X m.toPseudoMetricSpace hR D hD⟩⟩

/-- Every dense subset of a sleek topological space is a sleek topological space. -/
theorem isSleekSpace_of_dense {X : Type*} [TopologicalSpace X]
    [h : IsSleekSpace X] {D : Set X} (hD : Dense D) : IsSleekSpace D := by
  obtain ⟨m, rfl, hS⟩ := h.exists_sleek_metric; let _ : MetricSpace X := m
  exact ⟨⟨inferInstance, rfl,
    @Metric.isSleekMetricSpace_of_dense X m.toPseudoMetricSpace hS D hD⟩⟩

/-- Every connected component of a locally connected round space is a round space. -/
instance (priority := 100) instIsRoundSpaceConnectedComponent {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [IsRoundSpace X] (x : X) :
    IsRoundSpace (connectedComponent x) := isRoundSpace_of_isOpen isOpen_connectedComponent

/-- Every connected component of a locally connected sleek space is a sleek space. -/
instance (priority := 100) instIsSleekSpaceConnectedComponent {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [IsSleekSpace X] (x : X) :
    IsSleekSpace (connectedComponent x) := isSleekSpace_of_isOpen isOpen_connectedComponent

end TopologicalSpace
