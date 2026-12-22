module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.QuasiVariationalInequality
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Optimization.GameTheory.InverseVariationalInequality

/-!
# Quasi-Variational Inequalities, Projection Complements, and the Noor–Oettli Theorem

This module develops Hilbert-space nearest-point projection complements, quasi-variational
inequalities, Noor's projected fixed-point characterization, parametric forward-backward step-size
windows, and the Noor–Oettli unique-solvability theorem in `namespace Optimization`:

1. **Hilbert nearest-point projections and complement firm nonexpansiveness**: bridges the
   totalized metric projection `Metric.nearestPointProj C` onto nonempty complete (and, in a real
   Hilbert space, nonempty closed) convex subsets `C ⊆ H` with `GameTheory.hilbertProjection`,
   proves both obtuse-angle variational characterizations (`0 ≤ ⟪x - p, p - y⟫_ℝ` and
   `⟪x - p, y - p⟫_ℝ ≤ 0`), and establishes firm nonexpansiveness and `1`-Lipschitz continuity of
   both `Metric.nearestPointProj C` and its orthogonal-type complement
   `fun x ↦ x - Metric.nearestPointProj C x`.
2. **Quasi-variational inequalities and Noor's projected fixed-point characterization**: defines
   solutions `Optimization.IsQuasiVariationalInequalitySol K A xStar` of $\mathrm{QVI}(K, A)$, the
   solution locus `Optimization.qviSolSet K A`, reduction to `GameTheory.IsVariationalInequalitySol`
   under frozen or constant constraint maps, the parametric forward-backward operator
   `Optimization.qviForwardBackward K A γ`, and Noor's equivalence
   `IsQuasiVariationalInequalitySol K A xStar ↔ xStar = qviForwardBackward K A γ xStar` for `0 < γ`
   on nonempty complete or closed convex constraint fibers.
3. **Parametric contraction calculus and the Noor–Oettli unique-solvability theorem**: derives the
   forward-backward Lipschitz bound `(lam + √(1 - 2 * μ * γ + γ ^ 2 * L ^ 2)) * ‖x - y‖` without
   ambient nontriviality assumptions, characterizes the exact step-size contraction window
   `|γ - μ / L ^ 2| < √(μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2`, and proves unique existence of
   solutions to $\mathrm{QVI}(K, A)$ in any real Hilbert space under
   `lam + √(1 - μ ^ 2 / L ^ 2) < 1`.
4. **Planar contraction and threshold-sharpness witnesses**: constructs a non-constant contraction
   shift `planarContractionShift` (`lam = 1 / 2 < 1`) with unique solution `(2, 0)` on
   `EuclideanSpace ℝ (Fin 2)` and a boundary unit shift `planarUnitShift` (`lam = 1`) with empty
   solution set, demonstrating that `lam + √(1 - μ ^ 2 / L ^ 2) < 1` cannot be relaxed to `≤ 1`.

## Main declarations

- `Optimization.nearestPointProj_singleton`, `Optimization.nearestPointProj_eq_hilbertProjection`,
  `Optimization.nearestPointProj_mem_of_isComplete_convex`,
  `Optimization.nearestPointProj_mem_of_isClosed_convex`,
  `Optimization.norm_sub_nearestPointProj_le_of_isComplete_convex`,
  `Optimization.norm_sub_nearestPointProj_le_of_isClosed_convex`,
  `Optimization.nearestPointProj_idem_of_isComplete_convex`,
  `Optimization.nearestPointProj_idem_of_isClosed_convex`,
  `Optimization.eq_nearestPointProj_iff_inner_le_zero_of_isComplete_convex`,
  `Optimization.eq_nearestPointProj_iff_inner_ge_zero_of_isComplete_convex`,
  `Optimization.eq_nearestPointProj_iff_inner_le_zero`,
  `Optimization.eq_nearestPointProj_iff_inner_ge_zero`,
  `Optimization.inner_nearestPointProj_le_zero_of_isClosed_convex`,
  `Optimization.inner_nearestPointProj_ge_zero_of_isClosed_convex`,
  `Optimization.isFirmlyNonexpansive_nearestPointProj_of_isComplete_convex`,
  `Optimization.isFirmlyNonexpansive_id_sub_nearestPointProj_of_isComplete_convex`,
  `Optimization.isFirmlyNonexpansive_nearestPointProj_of_isClosed_convex`,
  `Optimization.isFirmlyNonexpansive_id_sub_nearestPointProj_of_isClosed_convex`,
  `Optimization.lipschitzWith_one_nearestPointProj_of_isComplete_convex`,
  `Optimization.lipschitzWith_one_id_sub_nearestPointProj_of_isComplete_convex`,
  `Optimization.lipschitzWith_one_nearestPointProj_of_isClosed_convex`,
  `Optimization.lipschitzWith_one_id_sub_nearestPointProj_of_isClosed_convex`,
  `Optimization.norm_nearestPointProj_sub_le_of_isClosed_convex`,
  `Optimization.norm_id_sub_nearestPointProj_sub_le_of_isClosed_convex`.
  `Optimization.qviSolSet`, `Optimization.qviSolSet_def`, `Optimization.mem_qviSolSet_iff`,
  `Optimization.qviSolSet_const`, `Optimization.qviForwardBackward`,
  `Optimization.qviForwardBackward_def`, `Optimization.qviForwardBackward_apply`,
  `Optimization.qviForwardBackward_mem_of_isComplete_convex`,
  `Optimization.qviForwardBackward_mem_of_isClosed_convex`,
  `Optimization.isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward_of_isComplete_convex`,
  `Optimization.isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward`,
  `Optimization.isQuasiVariationalInequalitySol_iff_forall_pos_eq_qviForwardBackward`.
- `Optimization.norm_qviForwardBackward_sub_le`, `Optimization.one_sub_sq_div_sq_nonneg`,
  `Optimization.lt_one_of_add_sqrt_lt_one`, `Optimization.qviStepDiscriminant_pos`,
  `Optimization.qviQuadFactor_nonneg`, `Optimization.qviStepWindow_iff`,
  `Optimization.pos_of_qviStepWindow`, `Optimization.contractingWith_qviForwardBackward`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one`.
- `Optimization.isStronglyMonotoneOperator_one_id`,
  `Optimization.planarContractionShift`, `Optimization.planarContractionShift_def`,
  `Optimization.mem_planarContractionShift_iff`,
  `Optimization.nearestPointProj_planarContractionShift`,
  `Optimization.norm_nearestPointProj_planarContractionShift_sub`,
  `Optimization.isQuasiVariationalInequalitySol_planarContractionShift_iff`,
  `Optimization.qviSolSet_planarContractionShift`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_planarContractionShift`,
  `Optimization.planarUnitShift`, `Optimization.planarUnitShift_def`,
  `Optimization.mem_planarUnitShift_iff`, `Optimization.nearestPointProj_planarUnitShift`,
  `Optimization.norm_nearestPointProj_planarUnitShift_sub`,
  `Optimization.not_isQuasiVariationalInequalitySol_planarUnitShift`,
  `Optimization.qviSolSet_planarUnitShift`,
  `Optimization.exists_qviSolSet_eq_empty_at_threshold_one`.

## References

* Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, *Linear Convergence Results for Inertial Type
  Projection Algorithm for Quasi-Variational Inequalities*, arXiv:2404.13912 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### 1. Hilbert nearest-point projections and complement firm nonexpansiveness -/

section PseudoMetricSingleton

variable {X : Type*} [PseudoMetricSpace X]

/-- Projecting any point `x` onto a singleton `{p}` in a pseudometric space returns `p`. -/
@[simp]
theorem nearestPointProj_singleton (p x : X) :
    Metric.nearestPointProj ({p} : Set X) x = p := by
  have hne : (Metric.metricProjSet ({p} : Set X) x).Nonempty := by
    rw [Metric.metricProjSet_singleton]
    exact singleton_nonempty p
  have hmem := Metric.nearestPointProj_mem_metricProjSet hne
  rwa [Metric.metricProjSet_singleton, mem_singleton_iff] at hmem

end PseudoMetricSingleton

section HilbertNearestPointProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On any nonempty complete convex subset `C` of a real inner product space,
`Metric.nearestPointProj C` coincides pointwise with `GameTheory.hilbertProjection`. -/
theorem nearestPointProj_eq_hilbertProjection {C : Set H} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x = GameTheory.hilbertProjection C hC_ne hC_comp hC_conv x := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isComplete_convex hC_ne hC_comp hC_conv]
    exact mem_univ x
  have hp : GameTheory.hilbertProjection C hC_ne hC_comp hC_conv x ∈
      Metric.metricProjSet C x :=
    (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mpr
      ⟨GameTheory.hilbertProjection_mem C hC_ne hC_comp hC_conv x, fun q hq ↦
        GameTheory.inner_hilbertProjection_le_zero hC_ne hC_comp hC_conv x hq⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp).symm

/-- For a nonempty complete convex subset `C` of a real inner product space,
`Metric.nearestPointProj C x` belongs to `C`. -/
theorem nearestPointProj_mem_of_isComplete_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_comp hC_conv x]
  exact GameTheory.hilbertProjection_mem C hC_ne hC_comp hC_conv x

/-- Best-approximation norm inequality for `Metric.nearestPointProj` onto a nonempty complete convex
subset `C` of a real inner product space. -/
theorem norm_sub_nearestPointProj_le_of_isComplete_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ‖x - Metric.nearestPointProj C x‖ ≤ ‖x - y‖ := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isComplete_convex hC_ne hC_comp hC_conv]
    exact mem_univ x
  obtain ⟨p, hp, _⟩ := Metric.hasUniqueNearestPoint_iff.mp (Metric.mem_unpSet_iff.mp hunp)
  have hmem := Metric.nearestPointProj_mem_metricProjSet ⟨p, hp⟩
  exact (Metric.mem_metricProjSet_iff_norm.mp hmem).2 y hy

/-- Idempotence of `Metric.nearestPointProj` onto a nonempty complete convex subset `C`. -/
theorem nearestPointProj_idem_of_isComplete_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C (Metric.nearestPointProj C x) = Metric.nearestPointProj C x :=
  Metric.nearestPointProj_of_mem (nearestPointProj_mem_of_isComplete_convex hC_ne hC_comp hC_conv x)

/-- Obtuse-angle variational characterization (`≤ 0` form) of `Metric.nearestPointProj` onto a
nonempty complete convex subset `C` of a real inner product space. -/
theorem eq_nearestPointProj_iff_inner_le_zero_of_isComplete_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_comp hC_conv x]
  exact GameTheory.eq_hilbertProjection_iff hC_ne hC_comp hC_conv

/-- Obtuse-angle variational characterization (`≥ 0` form) of `Metric.nearestPointProj` onto a
nonempty complete convex subset `C` of a real inner product space:
`p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪x - p, p - y⟫_ℝ`. -/
theorem eq_nearestPointProj_iff_inner_ge_zero_of_isComplete_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪x - p, p - y⟫_ℝ := by
  rw [eq_nearestPointProj_iff_inner_le_zero_of_isComplete_convex hC_ne hC_comp hC_conv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hneg : p - y = -(y - p) := by abel
  rw [hneg, inner_neg_right, le_neg, neg_zero]

/-- On any nonempty complete convex subset `C` of a real inner product space,
`Metric.nearestPointProj C` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_nearestPointProj_of_isComplete_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (Metric.nearestPointProj C) := by
  have heq : Metric.nearestPointProj C = GameTheory.hilbertProjection C hC_ne hC_comp hC_conv :=
    funext (nearestPointProj_eq_hilbertProjection hC_ne hC_comp hC_conv)
  rw [heq]
  exact GameTheory.isFirmlyNonexpansive_hilbertProjection C hC_ne hC_comp hC_conv

/-- On any nonempty complete convex subset `C` of a real inner product space, the complement
`fun x ↦ x - Metric.nearestPointProj C x` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_id_sub_nearestPointProj_of_isComplete_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (fun x ↦ x - Metric.nearestPointProj C x) :=
  isFirmlyNonexpansive_sub_id_iff.mpr
    (isFirmlyNonexpansive_nearestPointProj_of_isComplete_convex hC_ne hC_comp hC_conv)

/-- On any nonempty complete convex subset `C` of a real inner product space,
`Metric.nearestPointProj C` is `1`-Lipschitz. -/
theorem lipschitzWith_one_nearestPointProj_of_isComplete_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) :=
  (isFirmlyNonexpansive_nearestPointProj_of_isComplete_convex hC_ne hC_comp hC_conv)
    |>.lipschitzWith_one

/-- On any nonempty complete convex subset `C` of a real inner product space, the complement
`fun x ↦ x - Metric.nearestPointProj C x` is `1`-Lipschitz. -/
theorem lipschitzWith_one_id_sub_nearestPointProj_of_isComplete_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (fun x ↦ x - Metric.nearestPointProj C x) :=
  (isFirmlyNonexpansive_id_sub_nearestPointProj_of_isComplete_convex hC_ne hC_comp hC_conv)
    |>.lipschitzWith_one

section CompleteSpace

variable [CompleteSpace H]

/-- In a real Hilbert space, `Metric.nearestPointProj C x` belongs to `C` whenever `C` is nonempty,
closed, and convex. -/
theorem nearestPointProj_mem_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C :=
  nearestPointProj_mem_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv x

/-- In a real Hilbert space, `Metric.nearestPointProj C x` minimizes `‖x - y‖` over `y ∈ C`
whenever `C` is nonempty, closed, and convex. -/
theorem norm_sub_nearestPointProj_le_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ‖x - Metric.nearestPointProj C x‖ ≤ ‖x - y‖ :=
  norm_sub_nearestPointProj_le_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv x hy

/-- Idempotence of `Metric.nearestPointProj` onto a nonempty closed convex subset `C` of a real
Hilbert space. -/
theorem nearestPointProj_idem_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C (Metric.nearestPointProj C x) = Metric.nearestPointProj C x :=
  nearestPointProj_idem_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv x

/-- Obtuse-angle variational characterization (`≤ 0` form) of `Metric.nearestPointProj` onto a
nonempty closed convex subset `C` of a real Hilbert space:
`p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫_ℝ ≤ 0`. -/
theorem eq_nearestPointProj_iff_inner_le_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫_ℝ ≤ 0 :=
  eq_nearestPointProj_iff_inner_le_zero_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv

/-- Obtuse-angle variational characterization (`≥ 0` form) of `Metric.nearestPointProj` onto a
nonempty closed convex subset `C` of a real Hilbert space:
`p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪x - p, p - y⟫_ℝ`. -/
theorem eq_nearestPointProj_iff_inner_ge_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪x - p, p - y⟫_ℝ :=
  eq_nearestPointProj_iff_inner_ge_zero_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv

/-- Direct obtuse-angle inequality `⟪x - P_C(x), y - P_C(x)⟫_ℝ ≤ 0` for `y ∈ C` on a nonempty
closed convex subset `C` of a real Hilbert space. -/
theorem inner_nearestPointProj_le_zero_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ⟪x - Metric.nearestPointProj C x, y - Metric.nearestPointProj C x⟫_ℝ ≤ 0 :=
  ((eq_nearestPointProj_iff_inner_le_zero hC_ne hC_closed hC_conv).mp rfl).2 y hy

/-- Direct obtuse-angle inequality `0 ≤ ⟪x - P_C(x), P_C(x) - y⟫_ℝ` for `y ∈ C` on a nonempty
closed convex subset `C` of a real Hilbert space. -/
theorem inner_nearestPointProj_ge_zero_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    0 ≤ ⟪x - Metric.nearestPointProj C x, Metric.nearestPointProj C x - y⟫_ℝ :=
  ((eq_nearestPointProj_iff_inner_ge_zero hC_ne hC_closed hC_conv).mp rfl).2 y hy

/-- In a real Hilbert space, `Metric.nearestPointProj C` is firmly nonexpansive for every nonempty
closed convex subset `C`. -/
theorem isFirmlyNonexpansive_nearestPointProj_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (Metric.nearestPointProj C) :=
  isFirmlyNonexpansive_nearestPointProj_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv

/-- In a real Hilbert space, the complement `fun x ↦ x - Metric.nearestPointProj C x` is firmly
nonexpansive for every nonempty closed convex subset `C`. -/
theorem isFirmlyNonexpansive_id_sub_nearestPointProj_of_isClosed_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (fun x ↦ x - Metric.nearestPointProj C x) :=
  isFirmlyNonexpansive_id_sub_nearestPointProj_of_isComplete_convex hC_ne hC_closed.isComplete
    hC_conv

/-- In a real Hilbert space, `Metric.nearestPointProj C` is `1`-Lipschitz for every nonempty closed
convex subset `C`. -/
theorem lipschitzWith_one_nearestPointProj_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) :=
  lipschitzWith_one_nearestPointProj_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv

/-- In a real Hilbert space, the complement `fun x ↦ x - Metric.nearestPointProj C x` is
`1`-Lipschitz for every nonempty closed convex subset `C`. -/
theorem lipschitzWith_one_id_sub_nearestPointProj_of_isClosed_convex {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (fun x ↦ x - Metric.nearestPointProj C x) :=
  lipschitzWith_one_id_sub_nearestPointProj_of_isComplete_convex hC_ne hC_closed.isComplete
    hC_conv

/-- Norm nonexpansiveness inequality `‖P_C(x) - P_C(y)‖ ≤ ‖x - y‖` for `Metric.nearestPointProj`
onto a nonempty closed convex subset `C` of a real Hilbert space. -/
theorem norm_nearestPointProj_sub_le_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ≤ ‖x - y‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (lipschitzWith_one_nearestPointProj_of_isClosed_convex hC_ne hC_closed hC_conv).dist_le_mul x y

/-- Norm nonexpansiveness inequality `‖(x - P_C(x)) - (y - P_C(y))‖ ≤ ‖x - y‖` for the projection
complement onto a nonempty closed convex subset `C` of a real Hilbert space. -/
theorem norm_id_sub_nearestPointProj_sub_le_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : H) :
    ‖(x - Metric.nearestPointProj C x) - (y - Metric.nearestPointProj C y)‖ ≤ ‖x - y‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (lipschitzWith_one_id_sub_nearestPointProj_of_isClosed_convex hC_ne hC_closed
      hC_conv).dist_le_mul x y

end CompleteSpace

end HilbertNearestPointProj

/-! ### 2. Quasi-variational inequalities and Noor's projected fixed-point characterization -/

section QuasiVariationalInequalityDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The solution set `{xStar : H | IsQuasiVariationalInequalitySol K A xStar}` of the
quasi-variational inequality $\mathrm{QVI}(K, A)$. -/
def qviSolSet (K : H → Set H) (A : H → H) : Set H :=
  {xStar | IsQuasiVariationalInequalitySol K A xStar}

/-- Definitional unfolding of `Optimization.qviSolSet`. -/
theorem qviSolSet_def (K : H → Set H) (A : H → H) :
    qviSolSet K A = {xStar | IsQuasiVariationalInequalitySol K A xStar} :=
  rfl

/-- Membership characterization for `Optimization.qviSolSet`. -/
@[simp, grind =]
theorem mem_qviSolSet_iff {K : H → Set H} {A : H → H} {xStar : H} :
    xStar ∈ qviSolSet K A ↔ IsQuasiVariationalInequalitySol K A xStar :=
  Iff.rfl

/-- For a constant constraint multifunction `fun _ ↦ C`, `qviSolSet` equals the Stampacchia
variational inequality solution set `{xStar | GameTheory.IsVariationalInequalitySol C A xStar}`. -/
theorem qviSolSet_const (C : Set H) (A : H → H) :
    qviSolSet (fun _ ↦ C) A = {xStar | GameTheory.IsVariationalInequalitySol C A xStar} := by
  ext xStar
  exact isQuasiVariationalInequalitySol_const_iff

/-- The quasi-variational forward-backward (projected residual) operator
`x ↦ Metric.nearestPointProj (K x) (x - γ • A x)` with step size `γ : ℝ`. -/
noncomputable def qviForwardBackward (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) : H :=
  Metric.nearestPointProj (K x) (x - γ • A x)

/-- Function-level definitional unfolding of `Optimization.qviForwardBackward`. -/
theorem qviForwardBackward_def (K : H → Set H) (A : H → H) (γ : ℝ) :
    qviForwardBackward K A γ = fun x ↦ Metric.nearestPointProj (K x) (x - γ • A x) :=
  rfl

/-- Pointwise evaluation of `Optimization.qviForwardBackward`. -/
@[simp, grind =]
theorem qviForwardBackward_apply (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) :
    qviForwardBackward K A γ x = Metric.nearestPointProj (K x) (x - γ • A x) :=
  rfl

/-- Whenever `K x` is nonempty, complete, and convex, `qviForwardBackward K A γ x` lies in `K x`. -/
theorem qviForwardBackward_mem_of_isComplete_convex {K : H → Set H} (A : H → H) (γ : ℝ) {x : H}
    (hK_ne : (K x).Nonempty) (hK_comp : IsComplete (K x)) (hK_conv : Convex ℝ (K x)) :
    qviForwardBackward K A γ x ∈ K x :=
  nearestPointProj_mem_of_isComplete_convex hK_ne hK_comp hK_conv (x - γ • A x)

/-- **Noor's projected fixed-point characterization** (complete-fiber form): if `K xStar` is a
nonempty complete convex subset of a real inner product space `H` and `0 < γ`, then `xStar` solves
$\mathrm{QVI}(K, A)$ if and only if `xStar = qviForwardBackward K A γ xStar`. -/
theorem isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward_of_isComplete_convex
    {K : H → Set H} {A : H → H} {xStar : H}
    (hK_ne : (K xStar).Nonempty) (hK_comp : IsComplete (K xStar)) (hK_conv : Convex ℝ (K xStar))
    {γ : ℝ} (hγ : 0 < γ) :
    IsQuasiVariationalInequalitySol K A xStar ↔ xStar = qviForwardBackward K A γ xStar := by
  rw [isQuasiVariationalInequalitySol_iff, qviForwardBackward_apply,
    eq_nearestPointProj_iff_inner_le_zero_of_isComplete_convex hK_ne hK_comp hK_conv]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact (mul_nonneg_iff_of_pos_left hγ).symm

section CompleteSpace

variable [CompleteSpace H]

/-- In a real Hilbert space, whenever `K x` is nonempty, closed, and convex,
`qviForwardBackward K A γ x` belongs to `K x`. -/
theorem qviForwardBackward_mem_of_isClosed_convex {K : H → Set H} (A : H → H) (γ : ℝ) {x : H}
    (hK_ne : (K x).Nonempty) (hK_closed : IsClosed (K x)) (hK_conv : Convex ℝ (K x)) :
    qviForwardBackward K A γ x ∈ K x :=
  qviForwardBackward_mem_of_isComplete_convex A γ hK_ne hK_closed.isComplete hK_conv

/-- **Noor's projected fixed-point characterization**: in a real Hilbert space `H`, if `K xStar` is
nonempty, closed, and convex and `0 < γ`, then `xStar` solves $\mathrm{QVI}(K, A)$ if and only if
`xStar = qviForwardBackward K A γ xStar`. -/
theorem isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward {K : H → Set H} {A : H → H}
    {xStar : H} (hK_ne : (K xStar).Nonempty) (hK_closed : IsClosed (K xStar))
    (hK_conv : Convex ℝ (K xStar)) {γ : ℝ} (hγ : 0 < γ) :
    IsQuasiVariationalInequalitySol K A xStar ↔ xStar = qviForwardBackward K A γ xStar :=
  isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward_of_isComplete_convex
    hK_ne hK_closed.isComplete hK_conv hγ

/-- All-step-size form of Noor's projected fixed-point characterization: in a real Hilbert space,
if `K xStar` is nonempty, closed, and convex, then `xStar` solves $\mathrm{QVI}(K, A)$ if and only
if `xStar = qviForwardBackward K A γ xStar` for every `γ > 0`. -/
theorem isQuasiVariationalInequalitySol_iff_forall_pos_eq_qviForwardBackward {K : H → Set H}
    {A : H → H} {xStar : H} (hK_ne : (K xStar).Nonempty) (hK_closed : IsClosed (K xStar))
    (hK_conv : Convex ℝ (K xStar)) :
    IsQuasiVariationalInequalitySol K A xStar ↔
      ∀ γ > 0, xStar = qviForwardBackward K A γ xStar :=
  ⟨fun h _ hγ ↦ (isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
    hK_ne hK_closed hK_conv hγ).mp h,
   fun h ↦ (isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
    hK_ne hK_closed hK_conv one_pos).mpr (h 1 one_pos)⟩

end CompleteSpace

end QuasiVariationalInequalityDefs

/-! ### 3. Parametric projection stability, step-size window, and Noor–Oettli theorem -/

section StepSizeWindowCalculus

/-- If `0 ≤ μ` and `μ ≤ L`, then `0 ≤ 1 - μ ^ 2 / L ^ 2`. -/
theorem one_sub_sq_div_sq_nonneg {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    0 ≤ 1 - μ ^ 2 / L ^ 2 := by
  rcases eq_or_lt_of_le (hμ.trans hμL) with hL0 | hL_pos
  · simp [← hL0]
  · have hsq : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ hμL 2
    exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hL_pos)).mpr hsq)

/-- Any real number `lam` satisfying `lam + Real.sqrt x < 1` satisfies `lam < 1`. -/
theorem lt_one_of_add_sqrt_lt_one {lam x : ℝ} (h : lam + Real.sqrt x < 1) : lam < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg x)) h

/-- Positivity of the Noor–Oettli step-size discriminant: if `0 < μ ≤ L` and
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, then `0 < μ ^ 2 - L ^ 2 * lam * (2 - lam)`. -/
theorem qviStepDiscriminant_pos {μ L lam : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1) :
    0 < μ ^ 2 - L ^ 2 * lam * (2 - lam) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hrad : 0 ≤ 1 - μ ^ 2 / L ^ 2 := one_sub_sq_div_sq_nonneg hμ.le hμL
  have hlt : Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1 - lam := by linarith
  have hsq : 1 - μ ^ 2 / L ^ 2 < (1 - lam) ^ 2 := by
    have hpow : Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ 2 < (1 - lam) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hrad] at hpow
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hmul : L ^ 2 * (1 - μ ^ 2 / L ^ 2) < L ^ 2 * (1 - lam) ^ 2 :=
    mul_lt_mul_of_pos_left hsq hL2
  have hlhs : L ^ 2 * (1 - μ ^ 2 / L ^ 2) = L ^ 2 - μ ^ 2 := by
    have hne : L ^ 2 ≠ 0 := hL2.ne'
    field_simp
  linarith [hmul, hlhs]

/-- Nonnegativity of the Zarantonello quadratic factor `1 - 2 * μ * γ + γ ^ 2 * L ^ 2` for every
`γ : ℝ` whenever `0 ≤ μ` and `μ ≤ L`. -/
theorem qviQuadFactor_nonneg {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (γ : ℝ) :
    0 ≤ 1 - 2 * μ * γ + γ ^ 2 * L ^ 2 := by
  have hsq : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ hμL 2
  have hid : 1 - 2 * μ * γ + γ ^ 2 * L ^ 2 =
      (1 - μ * γ) ^ 2 + γ ^ 2 * (L ^ 2 - μ ^ 2) := by ring
  rw [hid]
  nlinarith [sq_nonneg (1 - μ * γ), sq_nonneg γ]

/-- Exact equivalence between the Noor–Oettli step-size window
`|γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2` and strict contraction
`lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1` under `0 < μ ≤ L` and
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`. -/
theorem qviStepWindow_iff {μ L lam γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1) :
    |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2 ↔
      lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  set Δ : ℝ := μ ^ 2 - L ^ 2 * lam * (2 - lam)
  set q : ℝ := 1 - 2 * μ * γ + γ ^ 2 * L ^ 2
  have hΔ : 0 < Δ := qviStepDiscriminant_pos hμ hμL hSmall
  have hq : 0 ≤ q := qviQuadFactor_nonneg hμ.le hμL γ
  have hlam : 0 < 1 - lam := sub_pos.mpr (lt_one_of_add_sqrt_lt_one hSmall)
  have habs_mul : |γ - μ / L ^ 2| * L ^ 2 = |γ * L ^ 2 - μ| := by
    calc |γ - μ / L ^ 2| * L ^ 2
        = |γ - μ / L ^ 2| * |L ^ 2| := by rw [abs_of_pos hL2]
      _ = |(γ - μ / L ^ 2) * L ^ 2| := (abs_mul _ _).symm
      _ = |γ * L ^ 2 - μ| := by
            congr 1
            have hne : L ^ 2 ≠ 0 := hL2.ne'
            field_simp
  have hpoly : (γ * L ^ 2 - μ) ^ 2 - Δ = L ^ 2 * (q - (1 - lam) ^ 2) := by
    dsimp only [Δ, q]
    ring
  constructor
  · intro hwin
    have h1 : |γ * L ^ 2 - μ| < Real.sqrt Δ := by
      rw [← habs_mul]
      exact (lt_div_iff₀ hL2).mp hwin
    have h2 : (γ * L ^ 2 - μ) ^ 2 < Δ := by
      have hpow : |γ * L ^ 2 - μ| ^ 2 < Real.sqrt Δ ^ 2 :=
        pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
      rwa [sq_abs, Real.sq_sqrt hΔ.le] at hpow
    have h3 : q < (1 - lam) ^ 2 := by
      have hneg : L ^ 2 * (q - (1 - lam) ^ 2) < 0 := by linarith [hpoly]
      have hsub : q - (1 - lam) ^ 2 < 0 := neg_of_mul_neg_right hneg hL2.le
      linarith
    have h4 : Real.sqrt q < 1 - lam := by
      calc Real.sqrt q < Real.sqrt ((1 - lam) ^ 2) := Real.sqrt_lt_sqrt hq h3
        _ = 1 - lam := Real.sqrt_sq hlam.le
    linarith
  · intro hcon
    have h1 : Real.sqrt q < 1 - lam := by linarith
    have h2 : q < (1 - lam) ^ 2 := by
      have hpow : Real.sqrt q ^ 2 < (1 - lam) ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hq] at hpow
    have h3 : (γ * L ^ 2 - μ) ^ 2 < Δ := by
      have hneg : L ^ 2 * (q - (1 - lam) ^ 2) < 0 := mul_neg_of_pos_of_neg hL2 (by linarith)
      linarith [hpoly]
    have h4 : |γ * L ^ 2 - μ| < Real.sqrt Δ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h3
    rw [lt_div_iff₀ hL2, habs_mul]
    exact h4

/-- Every step size `γ` in the Noor–Oettli step-size window
`|γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2` is strictly positive
whenever `0 < μ`, `0 < L`, `0 ≤ lam`, and `lam ≤ 2`. -/
theorem pos_of_qviStepWindow {μ L lam γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hγ : |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2) :
    0 < γ := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hmul : |γ - μ / L ^ 2| * L ^ 2 < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) :=
    (lt_div_iff₀ hL2).mp hγ
  have hprod_nonneg : 0 ≤ L ^ 2 * lam * (2 - lam) :=
    mul_nonneg (mul_nonneg hL2.le hlam0) (sub_nonneg.mpr hlam2)
  have hsqrt_le : Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) ≤ μ := by
    calc Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam))
        ≤ Real.sqrt (μ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = μ := Real.sqrt_sq hμ.le
  have hneg_le : -(γ - μ / L ^ 2) ≤ |γ - μ / L ^ 2| := neg_le_abs _
  have hlow : (μ / L ^ 2 - γ) * L ^ 2 < μ := by
    calc (μ / L ^ 2 - γ) * L ^ 2
        = -(γ - μ / L ^ 2) * L ^ 2 := by ring
      _ ≤ |γ - μ / L ^ 2| * L ^ 2 := mul_le_mul_of_nonneg_right hneg_le hL2.le
      _ < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) := hmul
      _ ≤ μ := hsqrt_le
  have hsimp : (μ / L ^ 2 - γ) * L ^ 2 = μ - γ * L ^ 2 := by
    have hne : L ^ 2 ≠ 0 := hL2.ne'
    field_simp
  have hγL2 : 0 < γ * L ^ 2 := by linarith [hlow, hsimp]
  exact pos_of_mul_pos_left hγL2 hL2.le

end StepSizeWindowCalculus

section NoorOettliContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quantitative Lipschitz estimate for the quasi-variational forward-backward operator: in a real
Hilbert space, if each `K x` is nonempty, closed, and convex, `A` is `μ`-strongly monotone and
`L`-Lipschitz in norm, `0 ≤ γ`, and `x ↦ Metric.nearestPointProj (K x) z` is `lam`-Lipschitz
uniformly in `z`, then
`‖qviForwardBackward K A γ x - qviForwardBackward K A γ y‖ ≤
(lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)) * ‖x - y‖`. -/
theorem norm_qviForwardBackward_sub_le {K : H → Set H} {A : H → H} {μ L lam γ : ℝ}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hγ : 0 ≤ γ)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (x y : H) :
    ‖qviForwardBackward K A γ x - qviForwardBackward K A γ y‖ ≤
      (lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)) * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · set u : H := x - γ • A x
    set v : H := y - γ • A y
    set r : ℝ := 1 - 2 * μ * γ + γ ^ 2 * L ^ 2
    have htri : ‖qviForwardBackward K A γ x - qviForwardBackward K A γ y‖ ≤
        ‖Metric.nearestPointProj (K x) u - Metric.nearestPointProj (K x) v‖ +
          ‖Metric.nearestPointProj (K x) v - Metric.nearestPointProj (K y) v‖ := by
      simp only [qviForwardBackward_apply]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1 : ‖Metric.nearestPointProj (K x) u - Metric.nearestPointProj (K x) v‖ ≤ ‖u - v‖ :=
      norm_nearestPointProj_sub_le_of_isClosed_convex (hK_ne x) (hK_closed x) (hK_conv x) u v
    have h2 : ‖Metric.nearestPointProj (K x) v - Metric.nearestPointProj (K y) v‖ ≤
        lam * ‖x - y‖ := hProj x y v
    have huv_sq : ‖u - v‖ ^ 2 ≤ r * ‖x - y‖ ^ 2 := by
      have hsq := hStrong.norm_sub_smul_sub_sq_le hLip hγ 0 x y
      simp only [sub_zero] at hsq
      have hr : 1 - 2 * γ * μ + γ ^ 2 * L ^ 2 = r := by
        dsimp only [r]
        ring
      rwa [hr] at hsq
    have hx_sq_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hr_nonneg : 0 ≤ r :=
      nonneg_of_mul_nonneg_left ((sq_nonneg ‖u - v‖).trans huv_sq) hx_sq_pos
    have hrhs_sq : (Real.sqrt r * ‖x - y‖) ^ 2 = r * ‖x - y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr_nonneg]
    have hrhs_nonneg : 0 ≤ Real.sqrt r * ‖x - y‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have huv : ‖u - v‖ ≤ Real.sqrt r * ‖x - y‖ := by
      nlinarith [norm_nonneg (u - v)]
    calc ‖qviForwardBackward K A γ x - qviForwardBackward K A γ y‖
        ≤ ‖u - v‖ + lam * ‖x - y‖ := by linarith
      _ ≤ Real.sqrt r * ‖x - y‖ + lam * ‖x - y‖ := by linarith
      _ = (lam + Real.sqrt r) * ‖x - y‖ := by ring

/-- Strict contraction of `qviForwardBackward K A γ` whenever `0 ≤ lam`, `0 ≤ γ`, and
`lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1`. -/
theorem contractingWith_qviForwardBackward {K : H → Set H} {A : H → H} {μ L lam γ : ℝ}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hSmallγ : lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1) :
    ContractingWith (Real.toNNReal (lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)))
      (qviForwardBackward K A γ) := by
  set θ : ℝ := lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)
  have hθ_nonneg : 0 ≤ θ := add_nonneg hlam (Real.sqrt_nonneg _)
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · change ((Real.toNNReal θ : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal θ hθ_nonneg]
    exact hSmallγ
  · rw [Real.coe_toNNReal θ hθ_nonneg, dist_eq_norm, dist_eq_norm]
    exact norm_qviForwardBackward_sub_le hK_ne hK_closed hK_conv hStrong hLip hγ hProj x y

/-- **Noor–Oettli unique-solvability theorem**: in a real Hilbert space `H`, if `A : H → H` is
`μ`-strongly monotone (`0 < μ`) and `L`-Lipschitz (`0 < L`), each constraint set `K x` is
nonempty, closed, and convex, the parametric projection `x ↦ Metric.nearestPointProj (K x) z` is
`lam`-Lipschitz (`0 ≤ lam`) uniformly in `z`, and `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, then
$\mathrm{QVI}(K, A)$ admits a unique solution `xStar : H`. -/
theorem existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one
    {K : H → Set H} {A : H → H} {μ L lam : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hK_ne : ∀ x, (K x).Nonempty)
    (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1) :
    ∃! xStar, IsQuasiVariationalInequalitySol K A xStar := by
  set γ : ℝ := μ / L ^ 2
  have hγ : 0 < γ := div_pos hμ (sq_pos_of_pos hL)
  have hquad : 1 - 2 * μ * γ + γ ^ 2 * L ^ 2 = 1 - μ ^ 2 / L ^ 2 := by
    have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
    dsimp only [γ]
    field_simp
    ring
  have hSmallγ : lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1 := by
    rwa [hquad]
  have hContract :=
    contractingWith_qviForwardBackward hK_ne hK_closed hK_conv hStrong hLip hlam hγ.le hProj
      hSmallγ
  obtain ⟨xStar, hxFix, -⟩ := hContract.exists_fixedPoint 0 (edist_ne_top 0 _)
  have hxSol : IsQuasiVariationalInequalitySol K A xStar :=
    (isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
      (hK_ne xStar) (hK_closed xStar) (hK_conv xStar) hγ).mpr hxFix.symm
  refine ⟨xStar, hxSol, fun y hySol ↦ ?_⟩
  have hyFix : qviForwardBackward K A γ y = y :=
    ((isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward
      (hK_ne y) (hK_closed y) (hK_conv y) hγ).mp hySol).symm
  have hdist : dist y xStar ≤
      (Real.toNNReal (lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)) : ℝ) * dist y xStar := by
    calc dist y xStar
        = dist (qviForwardBackward K A γ y) (qviForwardBackward K A γ xStar) := by
            rw [hyFix, hxFix]
      _ ≤ _ := hContract.2.dist_le_mul y xStar
  have hlt_one : (Real.toNNReal (lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)) : ℝ) < 1 :=
    hContract.1
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := y) (y := xStar)])

end NoorOettliContraction

/-! ### 4. Concrete planar positive and threshold-sharpness witnesses -/

section PlanarWitnesses

/-- The identity map on any real inner product space is `1`-strongly monotone. -/
theorem isStronglyMonotoneOperator_one_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsStronglyMonotoneOperator 1 (id : H → H) :=
  fun x y ↦ by simp

/-- Planar non-constant contraction constraint multifunction
`x ↦ {(1 / 2) • x + e₀}` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarContractionShift (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {(1 / 2 : ℝ) • x + EuclideanSpace.single 0 1}

/-- Definitional unfolding of `Optimization.planarContractionShift`. -/
theorem planarContractionShift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarContractionShift x = {(1 / 2 : ℝ) • x + EuclideanSpace.single 0 1} :=
  rfl

/-- Membership characterization for `Optimization.planarContractionShift`. -/
@[simp, grind =]
theorem mem_planarContractionShift_iff {x w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarContractionShift x ↔ w = (1 / 2 : ℝ) • x + EuclideanSpace.single 0 1 :=
  Iff.rfl

/-- Nearest-point projection onto `planarContractionShift x` evaluates to
`(1 / 2) • x + EuclideanSpace.single 0 1`. -/
@[simp]
theorem nearestPointProj_planarContractionShift (x z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (planarContractionShift x) z =
      (1 / 2 : ℝ) • x + EuclideanSpace.single 0 1 := by
  rw [planarContractionShift_def, nearestPointProj_singleton]

/-- Exact `(1 / 2)`-Lipschitz parametric projection sensitivity of `planarContractionShift`. -/
theorem norm_nearestPointProj_planarContractionShift_sub
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖Metric.nearestPointProj (planarContractionShift x) z -
        Metric.nearestPointProj (planarContractionShift y) z‖ =
      (1 / 2 : ℝ) * ‖x - y‖ := by
  rw [nearestPointProj_planarContractionShift, nearestPointProj_planarContractionShift,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
  norm_num

/-- Solution characterization for $\mathrm{QVI}(\text{planarContractionShift}, \mathrm{id})$:
`xStar` is a solution if and only if `xStar = 2 • e₀`. -/
theorem isQuasiVariationalInequalitySol_planarContractionShift_iff
    {xStar : EuclideanSpace ℝ (Fin 2)} :
    IsQuasiVariationalInequalitySol planarContractionShift id xStar ↔
      xStar = (2 : ℝ) • EuclideanSpace.single 0 1 := by
  rw [isQuasiVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hmem, -⟩
    rw [mem_planarContractionShift_iff] at hmem
    have hsmul : (2 : ℝ) • xStar =
        (2 : ℝ) • ((1 / 2 : ℝ) • xStar + EuclideanSpace.single 0 1) :=
      congrArg ((2 : ℝ) • ·) hmem
    have htwo : (2 : ℝ) • xStar = xStar + xStar := two_smul ℝ xStar
    have hrhs : (2 : ℝ) • ((1 / 2 : ℝ) • xStar + EuclideanSpace.single 0 1) =
        xStar + (2 : ℝ) • EuclideanSpace.single 0 1 := by
      rw [smul_add, smul_smul]
      norm_num
    rw [htwo, hrhs] at hsmul
    exact add_left_cancel hsmul
  · rintro rfl
    have heq : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        (1 / 2 : ℝ) • (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [smul_smul]
      norm_num
      exact two_smul ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    refine ⟨heq, fun x hx ↦ ?_⟩
    rw [mem_planarContractionShift_iff, ← heq] at hx
    rw [hx, sub_self, inner_zero_right]

/-- The solution set of $\mathrm{QVI}(\text{planarContractionShift}, \mathrm{id})$ is the
singleton `{2 • e₀}`. -/
theorem qviSolSet_planarContractionShift :
    qviSolSet planarContractionShift id = {(2 : ℝ) • EuclideanSpace.single 0 1} := by
  ext xStar
  rw [mem_qviSolSet_iff, isQuasiVariationalInequalitySol_planarContractionShift_iff,
    mem_singleton_iff]

/-- Joint non-vacuity witness instantiating
`existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one` on
`EuclideanSpace ℝ (Fin 2)` with `planarContractionShift` (`lam = 1 / 2 < 1`, `μ = L = 1`). -/
theorem existsUnique_isQuasiVariationalInequalitySol_planarContractionShift :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsQuasiVariationalInequalitySol planarContractionShift id xStar :=
  existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one
    (μ := 1) (L := 1) (lam := 1 / 2)
    one_pos one_pos isStronglyMonotoneOperator_one_id
    (fun x y ↦ by simp)
    (fun x ↦ ⟨(1 / 2 : ℝ) • x + EuclideanSpace.single 0 1, rfl⟩)
    (fun x ↦ isClosed_singleton)
    (fun x ↦ convex_singleton _)
    (by norm_num)
    (fun x y z ↦ (norm_nearestPointProj_planarContractionShift_sub x y z).le)
    (by norm_num)

/-- Planar critical unit-translation constraint multifunction
`x ↦ {x + e₀}` on `EuclideanSpace ℝ (Fin 2)` (`lam = 1`). -/
noncomputable def planarUnitShift (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x + EuclideanSpace.single 0 1}

/-- Definitional unfolding of `Optimization.planarUnitShift`. -/
theorem planarUnitShift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarUnitShift x = {x + EuclideanSpace.single 0 1} :=
  rfl

/-- Membership characterization for `Optimization.planarUnitShift`. -/
@[simp, grind =]
theorem mem_planarUnitShift_iff {x w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarUnitShift x ↔ w = x + EuclideanSpace.single 0 1 :=
  Iff.rfl

/-- Nearest-point projection onto `planarUnitShift x` evaluates to
`x + EuclideanSpace.single 0 1`. -/
@[simp]
theorem nearestPointProj_planarUnitShift (x z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (planarUnitShift x) z = x + EuclideanSpace.single 0 1 := by
  rw [planarUnitShift_def, nearestPointProj_singleton]

/-- Exact `1`-Lipschitz parametric projection sensitivity of `planarUnitShift`. -/
theorem norm_nearestPointProj_planarUnitShift_sub (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖Metric.nearestPointProj (planarUnitShift x) z -
        Metric.nearestPointProj (planarUnitShift y) z‖ =
      1 * ‖x - y‖ := by
  rw [nearestPointProj_planarUnitShift, nearestPointProj_planarUnitShift,
    add_sub_add_right_eq_sub, one_mul]

/-- No point in `EuclideanSpace ℝ (Fin 2)` solves
$\mathrm{QVI}(\text{planarUnitShift}, \mathrm{id})$. -/
theorem not_isQuasiVariationalInequalitySol_planarUnitShift (xStar : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsQuasiVariationalInequalitySol planarUnitShift id xStar := by
  rintro ⟨hmem, -⟩
  rw [mem_planarUnitShift_iff] at hmem
  have hsub : xStar + EuclideanSpace.single 0 1 - xStar = xStar - xStar :=
    congrArg (· - xStar) hmem.symm
  simp only [add_sub_cancel_left, sub_self] at hsub
  have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v ↦ v 0) hsub
  simp at h0

/-- The solution set of $\mathrm{QVI}(\text{planarUnitShift}, \mathrm{id})$ is empty. -/
@[simp]
theorem qviSolSet_planarUnitShift :
    qviSolSet planarUnitShift id = ∅ := by
  ext xStar
  simp only [mem_qviSolSet_iff, mem_empty_iff_false, iff_false]
  exact not_isQuasiVariationalInequalitySol_planarUnitShift xStar

/-- Sharpness of the strict inequality `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1` in the
Noor–Oettli theorem: on `EuclideanSpace ℝ (Fin 2)` with `A = id`, `μ = 1`, `L = 1`, and `lam = 1`,
`planarUnitShift` satisfies every hypothesis of
`existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one`
except strictness at the boundary `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) = 1`, and its solution set
`qviSolSet planarUnitShift id` is empty. -/
theorem exists_qviSolSet_eq_empty_at_threshold_one :
    IsStronglyMonotoneOperator 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖id x - id y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x, (planarUnitShift x).Nonempty) ∧
      (∀ x, IsClosed (planarUnitShift x)) ∧
      (∀ x, Convex ℝ (planarUnitShift x)) ∧
      (∀ x y z,
        ‖Metric.nearestPointProj (planarUnitShift x) z -
            Metric.nearestPointProj (planarUnitShift y) z‖ ≤ 1 * ‖x - y‖) ∧
      (1 : ℝ) + Real.sqrt (1 - (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) = 1 ∧
      qviSolSet planarUnitShift id = ∅ :=
  ⟨isStronglyMonotoneOperator_one_id,
   fun _ _ ↦ by simp,
   fun x ↦ ⟨x + EuclideanSpace.single 0 1, rfl⟩,
   fun _ ↦ isClosed_singleton,
   fun _ ↦ convex_singleton _,
   fun x y z ↦ (norm_nearestPointProj_planarUnitShift_sub x y z).le,
   by norm_num,
   qviSolSet_planarUnitShift⟩

end PlanarWitnesses

end Optimization
