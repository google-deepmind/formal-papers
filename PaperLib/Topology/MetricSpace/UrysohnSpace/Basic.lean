module

public import PaperLib.Topology.MetricSpace.Urysohn.Uniqueness
public import PaperLib.Topology.MetricSpace.UrysohnSpace.Katetov
import Mathlib.Tactic.NormNum

/-!
# The Universal Urysohn Metric Space and Katětov's Extension Theorem

This module unifies `Metric.UrysohnSpace` with the canonical complete separable universal Urysohn
metric space `Metric.CompleteUrysohn` (`UniformSpace.Completion Metric.RationalUrysohn`) from
`PaperLib.Topology.MetricSpace.Urysohn.Uniqueness` and re-exports `Metric.IsKatetov` from
`PaperLib.Topology.MetricSpace.Urysohn.Basic`:

1. **Real Katětov functions (`Metric.IsKatetov`)**:
   re-exported from `PaperLib.Topology.MetricSpace.Urysohn.Basic`.
2. **Complete separable Urysohn space (`Metric.UrysohnSpace`)**:
   unified with `Metric.CompleteUrysohn` (`UniformSpace.Completion Metric.UrysohnSpaceQ`),
   inheriting `MetricSpace`, `CompleteSpace`, `SeparableSpace`, `Nonempty`, and `Infinite`
   instances together with the dense isometric embedding
   `Metric.urysohnSpaceQToUrysohn : UrysohnSpaceQ → UrysohnSpace` (`= CompleteUrysohn.coeRat`).
3. **Real one-point Katětov extension (`Metric.exists_katetov_extension_urysohnSpace`)**:
   delegates directly to `Metric.CompleteUrysohn.exists_katetov_ext`.
4. **Isometric universality for all separable metric spaces**:
   delegates directly to `Metric.CompleteUrysohn.exists_isometry_of_separable` and
   `Metric.CompleteUrysohn.exists_isometry_of_separable_pointed`.
5. **Non-vacuity and sharpness witnesses**:
   realization of every nonnegative real distance in `UrysohnSpace` and triangle-violation
   obstructions.

## Main declarations

- `Metric.UrysohnSpace`, `Metric.urysohnSpaceQToUrysohn`, `Metric.isometry_urysohnSpaceQToUrysohn`,
  `Metric.dist_urysohnSpaceQToUrysohn`, `Metric.denseRange_urysohnSpaceQToUrysohn`,
  `Metric.instMetricSpaceUrysohnSpace`, `Metric.instCompleteSpaceUrysohnSpace`,
  `Metric.instSeparableSpaceUrysohnSpace`, `Metric.instNonemptyUrysohnSpace`,
  `Metric.instInfiniteUrysohnSpace`.
- `Metric.exists_katetov_extension_urysohnSpace`.
- `Metric.exists_isometry_urysohnSpace_pointed`, `Metric.exists_isometry_urysohnSpace`.
- `Metric.exists_two_points_dist_urysohnSpace`,
  `Metric.not_exists_katetov_extension_of_triangle_gt`,
  `Metric.exists_triangle_obstruction_urysohnSpace`.

## References

* Jerzy Dydak, Michael Levin, Jeremy Siegert, *Mardesic factorization theorem for asymptotic
  dimension*, arXiv:2203.03274 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Metric

/-! ### The Complete Separable Urysohn Space -/

section UrysohnDefinition

/-- The universal *Urysohn metric space*, unified with the canonical carrier
`Metric.CompleteUrysohn` (`UniformSpace.Completion Metric.UrysohnSpaceQ`). -/
abbrev UrysohnSpace : Type :=
  CompleteUrysohn

/-- Canonical metric space structure on `UrysohnSpace`, inherited from `CompleteUrysohn`. -/
noncomputable abbrev instMetricSpaceUrysohnSpace : MetricSpace UrysohnSpace :=
  UniformSpace.Completion.instMetricSpace

/-- `UrysohnSpace` is a complete metric space. -/
theorem instCompleteSpaceUrysohnSpace : CompleteSpace UrysohnSpace :=
  UniformSpace.Completion.completeSpace UrysohnSpaceQ

/-- Canonical inclusion of the countable rational Urysohn space `UrysohnSpaceQ` into its
completion `UrysohnSpace`, unified with `Metric.CompleteUrysohn.coeRat`. -/
noncomputable abbrev urysohnSpaceQToUrysohn : UrysohnSpaceQ → UrysohnSpace :=
  CompleteUrysohn.coeRat

/-- `urysohnSpaceQToUrysohn` is an isometry. -/
theorem isometry_urysohnSpaceQToUrysohn : Isometry urysohnSpaceQToUrysohn :=
  CompleteUrysohn.isometry_coeRat

/-- Distance between images of `urysohnSpaceQToUrysohn` equals distance in `UrysohnSpaceQ`. -/
theorem dist_urysohnSpaceQToUrysohn (x y : UrysohnSpaceQ) :
    dist (urysohnSpaceQToUrysohn x) (urysohnSpaceQToUrysohn y) = dist x y :=
  CompleteUrysohn.dist_coeRat x y

/-- `urysohnSpaceQToUrysohn` has dense range in `UrysohnSpace`. -/
theorem denseRange_urysohnSpaceQToUrysohn : DenseRange urysohnSpaceQToUrysohn :=
  CompleteUrysohn.denseRange_coeRat

/-- `UrysohnSpace` is a separable topological space. -/
theorem instSeparableSpaceUrysohnSpace : TopologicalSpace.SeparableSpace UrysohnSpace :=
  CompleteUrysohn.instSeparableSpace

/-- `UrysohnSpace` is nonempty. -/
theorem instNonemptyUrysohnSpace : Nonempty UrysohnSpace :=
  CompleteUrysohn.instNonempty

/-- `UrysohnSpace` is infinite. -/
theorem instInfiniteUrysohnSpace : Infinite UrysohnSpace :=
  CompleteUrysohn.instInfinite

end UrysohnDefinition

/-! ### Real One-Point Katětov Extension Property -/

section KatetovExtension

/-- **Katětov's one-point extension theorem for `UrysohnSpace`**: every function
`g : UrysohnSpace → ℝ` satisfying the Katětov inequalities on a finite subset `S ⊆ UrysohnSpace`
is realized as exact distances `dist u s = g s` (`s ∈ S`) by a point `u : UrysohnSpace`. -/
theorem exists_katetov_extension_urysohnSpace (S : Finset UrysohnSpace) (g : UrysohnSpace → ℝ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y ∧ dist x y ≤ g x + g y) :
    ∃ u : UrysohnSpace, ∀ s ∈ S, dist u s = g s :=
  CompleteUrysohn.exists_katetov_ext S g hg

end KatetovExtension

/-! ### Isometric Universality for All Separable Metric Spaces -/

section SeparableUniversality

/-- **Pointed isometric universality of `UrysohnSpace`**: every separable metric space `X` embeds
isometrically into `UrysohnSpace`, sending any chosen basepoint `b : X` to any prescribed target
point `u₀ : UrysohnSpace`. -/
theorem exists_isometry_urysohnSpace_pointed {X : Type u} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (b : X) (u₀ : UrysohnSpace) :
    ∃ ψ : X → UrysohnSpace, Isometry ψ ∧ ψ b = u₀ :=
  CompleteUrysohn.exists_isometry_of_separable_pointed b u₀

/-- **Isometric universality of `UrysohnSpace`**: every separable metric space `X` embeds
isometrically into `UrysohnSpace`. -/
theorem exists_isometry_urysohnSpace {X : Type u} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ ψ : X → UrysohnSpace, Isometry ψ :=
  CompleteUrysohn.exists_isometry_of_separable X

end SeparableUniversality

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every nonnegative real number is realized as the distance between two points of
`UrysohnSpace`. -/
theorem exists_two_points_dist_urysohnSpace {r : ℝ} (hr : 0 ≤ r) :
    ∃ x y : UrysohnSpace, dist x y = r := by
  let x : UrysohnSpace := Classical.arbitrary UrysohnSpace
  have hg : ∀ u ∈ ({x} : Finset UrysohnSpace), ∀ v ∈ ({x} : Finset UrysohnSpace),
      |(fun _ ↦ r) u - (fun _ ↦ r) v| ≤ dist u v ∧ dist u v ≤ (fun _ ↦ r) u + (fun _ ↦ r) v := by
    intro u hu v hv
    rw [Finset.mem_singleton] at hu hv
    subst hu hv
    rw [sub_self, abs_zero, dist_self]
    exact ⟨le_rfl, add_nonneg hr hr⟩
  obtain ⟨y, hy⟩ := exists_katetov_extension_urysohnSpace {x} (fun _ ↦ r) hg
  exact ⟨x, y, by rw [dist_comm, hy x (Finset.mem_singleton_self x)]⟩

/-- Negative sharpness witness: if `dist x y > a + b`, no point `u : UrysohnSpace` can
simultaneously satisfy `dist u x = a` and `dist u y = b`. -/
theorem not_exists_katetov_extension_of_triangle_gt {x y : UrysohnSpace} {a b : ℝ}
    (h : a + b < dist x y) :
    ¬ ∃ u : UrysohnSpace, dist u x = a ∧ dist u y = b := by
  rintro ⟨u, hux, huy⟩
  have htri : dist x y ≤ dist x u + dist u y := dist_triangle x u y
  rw [dist_comm x u, hux, huy] at htri
  exact not_le_of_gt h htri

/-- Concrete obstruction witness: `UrysohnSpace` contains points at distance `3`, and no point lies
at distance `1` from both. -/
theorem exists_triangle_obstruction_urysohnSpace :
    ∃ x y : UrysohnSpace, dist x y = (3 : ℝ) ∧
      ¬ ∃ u : UrysohnSpace, dist u x = (1 : ℝ) ∧ dist u y = (1 : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_two_points_dist_urysohnSpace (r := 3) (by norm_num)
  refine ⟨x, y, hxy, not_exists_katetov_extension_of_triangle_gt ?_⟩
  rw [hxy]
  norm_num

-- Concrete positive and negative `Metric.IsKatetov` witnesses on `ℝ`.
example :
    IsKatetov (fun x : ℝ ↦ |x|) ∧
      ¬ IsKatetov (fun x : ℝ ↦ 2 * |x|) ∧
      ¬ IsKatetov (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨⟨fun x y ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y,
      fun x y ↦ by
        rw [Real.dist_eq]
        calc |x - y| = |x + -y| := by rw [sub_eq_add_neg]
          _ ≤ |x| + |-y| := abs_add_le x (-y)
          _ = |x| + |y| := by rw [abs_neg]⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.1 1 0
    simp at h1
  · have h2 := h.2 1 0
    simp at h2
    norm_num at h2

end Witnesses

end Metric
