module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Geometry.Euclidean.MedialAxis

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hilbert Metric Projections and Bauschke–Borwein Bounded Regularity

This module develops the Hilbert-space variational and firmly nonexpansive calculus of
`Metric.nearestPointProj` onto nonempty closed convex sets and the Bauschke–Borwein theory of
boundedly regular set families in real normed and proper metric spaces:

- **Hilbert-space `Metric.nearestPointProj` API** (`namespace Metric`): specialization of
  `Metric.nearestPointProj` to nonempty closed convex subsets of complete real inner product spaces,
  providing set membership, distance and norm attainment, the variational inequality, firm
  nonexpansiveness (`IsFirmlyNonexpansive`), $1$-Lipschitz nonexpansiveness, the three-point
  Pythagorean inequality, and the closed-interval clamping formula `max a (min b x)` on `ℝ`.
- **Bauschke–Borwein bounded regularity** (`namespace Optimization`): boundedly regular set
  families (`Optimization.IsBoundedlyRegularFamily`), transfer of individual set-distance
  convergence `d(y_k, C_i) → 0` to intersection-distance convergence `d(y_k, ⋂_i C_i) → 0` along
  bounded sequences over finite index types, unconditional bounded regularity of closed families
  with nonempty intersection in proper metric spaces and finite-dimensional real normed spaces,
  infinite-dimensional bounded regularity for singleton-indexed and constant families, and a
  sharpness witness showing closedness cannot be omitted.

## Main declarations

- `Metric.nearestPointProj_mem_of_isClosed_convex`,
  `Metric.dist_nearestPointProj_of_isClosed_convex`,
  `Metric.norm_sub_nearestPointProj_eq_infDist`,
  `Metric.inner_sub_nearestPointProj_le_zero`,
  `Metric.eq_nearestPointProj_iff_inner_le_zero`,
  `Metric.isFirmlyNonexpansive_nearestPointProj`,
  `Metric.lipschitzWith_one_nearestPointProj`,
  `Metric.norm_nearestPointProj_sub_le`,
  `Metric.norm_nearestPointProj_sub_sq_le`,
  `Metric.nearestPointProj_Icc`.
- `Optimization.IsBoundedlyRegularFamily`, `Optimization.isBoundedlyRegularFamily_def`,
  `Optimization.isBoundedlyRegularFamily_iff`,
  `Optimization.isBoundedlyRegularFamily_iff_le`,
  `Optimization.IsBoundedlyRegularFamily.tendsto_infDist_iInter_zero`,
  `Optimization.IsBoundedlyRegularFamily.tendsto_infEDist_iInter_zero`,
  `Optimization.isBoundedlyRegularFamily_of_unique`,
  `Optimization.isBoundedlyRegularFamily_const`,
  `Optimization.isBoundedlyRegularFamily_of_properSpace`,
  `Optimization.isBoundedlyRegularFamily_finiteDimensional`,
  `Optimization.exists_not_isBoundedlyRegularFamily_of_not_isClosed`.

## References

* Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz, *A necessary condition
  for the guarantee of the superiorization method*, arXiv:2502.03867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Bornology
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Hilbert-Space Metric Projection (`Metric.nearestPointProj`) -/

namespace Metric

section HilbertProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma mem_unpSet_of_isClosed_convex {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : X) : x ∈ unpSet S := by
  rw [unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]
  exact mem_univ x

/-- For a nonempty closed convex subset `S` of a complete real inner product space, the
nearest-point projection `Metric.nearestPointProj S x` lies in `S` for every `x`. -/
theorem nearestPointProj_mem_of_isClosed_convex {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : X) :
    nearestPointProj S x ∈ S :=
  nearestPointProj_mem_of_mem_unpSet (mem_unpSet_of_isClosed_convex hS_ne hS_closed hS_conv x)

/-- For a nonempty closed convex subset `S` of a complete real inner product space,
`Metric.nearestPointProj S x` attains the metric infimum distance `Metric.infDist x S`. -/
theorem dist_nearestPointProj_of_isClosed_convex {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : X) :
    dist x (nearestPointProj S x) = infDist x S :=
  dist_nearestPointProj_of_mem_unpSet (mem_unpSet_of_isClosed_convex hS_ne hS_closed hS_conv x)

/-- Norm form of distance attainment for `Metric.nearestPointProj` onto a nonempty closed convex
subset `S` of a complete real inner product space:
`‖x - nearestPointProj S x‖ = infDist x S`. -/
theorem norm_sub_nearestPointProj_eq_infDist {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : X) :
    ‖x - nearestPointProj S x‖ = infDist x S := by
  rw [← dist_eq_norm]
  exact dist_nearestPointProj_of_isClosed_convex hS_ne hS_closed hS_conv x

/-- Variational inequality for `Metric.nearestPointProj` onto a nonempty closed convex subset `S`
of a complete real inner product space: `⟪x - nearestPointProj S x, z - nearestPointProj S x⟫_ℝ ≤ 0`
for all `z ∈ S`. -/
theorem inner_sub_nearestPointProj_le_zero {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : X) {z : X} (hz : z ∈ S) :
    ⟪x - nearestPointProj S x, z - nearestPointProj S x⟫_ℝ ≤ 0 := by
  have hmem := nearestPointProj_mem_metricProjSet_of_mem_unpSet
    (mem_unpSet_of_isClosed_convex hS_ne hS_closed hS_conv x)
  exact ((mem_metricProjSet_iff_inner_le_zero hS_conv).mp hmem).2 z hz

/-- Variational inequality characterization of `Metric.nearestPointProj` onto a nonempty closed
convex subset `S` of a complete real inner product space: `p = nearestPointProj S x` if and only
if `p ∈ S` and `⟪x - p, z - p⟫_ℝ ≤ 0` for all `z ∈ S`. -/
theorem eq_nearestPointProj_iff_inner_le_zero {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x p : X} :
    p = nearestPointProj S x ↔ p ∈ S ∧ ∀ z ∈ S, ⟪x - p, z - p⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨nearestPointProj_mem_of_isClosed_convex hS_ne hS_closed hS_conv x,
      fun z hz ↦ inner_sub_nearestPointProj_le_zero hS_ne hS_closed hS_conv x hz⟩
  · intro hp
    exact eq_nearestPointProj_of_mem_unpSet
      (mem_unpSet_of_isClosed_convex hS_ne hS_closed hS_conv x)
      ((mem_metricProjSet_iff_inner_le_zero hS_conv).mpr hp)

/-- On a complete real inner product space, `Metric.nearestPointProj S` onto a nonempty closed
convex set `S` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_nearestPointProj {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    IsFirmlyNonexpansive (nearestPointProj S) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  set p := nearestPointProj S x
  set q := nearestPointProj S y
  have hp : p ∈ S := nearestPointProj_mem_of_isClosed_convex hS_ne hS_closed hS_conv x
  have hq : q ∈ S := nearestPointProj_mem_of_isClosed_convex hS_ne hS_closed hS_conv y
  have h1 : ⟪x - p, q - p⟫_ℝ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero hS_ne hS_closed hS_conv x hq
  have h2 : ⟪y - q, p - q⟫_ℝ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero hS_ne hS_closed hS_conv y hp
  have hdiff : ⟪p - q, x - y⟫_ℝ - ‖p - q‖ ^ 2 = -⟪x - p, q - p⟫_ℝ - ⟪y - q, p - q⟫_ℝ := by
    have h_left : ⟪p - q, x - p⟫_ℝ = -⟪x - p, q - p⟫_ℝ := by
      rw [show p - q = -(q - p) by abel, inner_neg_left, real_inner_comm]
    have h_right : ⟪p - q, y - q⟫_ℝ = ⟪y - q, p - q⟫_ℝ := real_inner_comm (y - q) (p - q)
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right,
      show (x - y) - (p - q) = (x - p) - (y - q) by abel, inner_sub_right, h_left, h_right]
  linarith

/-- On a complete real inner product space, `Metric.nearestPointProj S` onto a nonempty closed
convex set `S` is $1$-Lipschitz. -/
theorem lipschitzWith_one_nearestPointProj {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    LipschitzWith 1 (nearestPointProj S) :=
  (isFirmlyNonexpansive_nearestPointProj hS_ne hS_closed hS_conv).lipschitzWith_one

/-- Norm nonexpansiveness of `Metric.nearestPointProj` onto a nonempty closed convex subset `S` of
a complete real inner product space:
`‖nearestPointProj S x - nearestPointProj S y‖ ≤ ‖x - y‖`. -/
theorem norm_nearestPointProj_sub_le {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x y : X) :
    ‖nearestPointProj S x - nearestPointProj S y‖ ≤ ‖x - y‖ := by
  have h := (lipschitzWith_one_nearestPointProj hS_ne hS_closed hS_conv).dist_le_mul x y
  simpa [dist_eq_norm] using h

/-- Three-point Pythagorean inequality for `Metric.nearestPointProj` onto a nonempty closed convex
subset `S` of a complete real inner product space: for every `x : X` and `z ∈ S`,
`‖nearestPointProj S x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - ‖x - nearestPointProj S x‖ ^ 2`. -/
theorem norm_nearestPointProj_sub_sq_le {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : X) {z : X} (hz : z ∈ S) :
    ‖nearestPointProj S x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - ‖x - nearestPointProj S x‖ ^ 2 := by
  have hfne :=
    isFirmlyNonexpansive_iff.mp (isFirmlyNonexpansive_nearestPointProj hS_ne hS_closed hS_conv) x z
  rw [nearestPointProj_of_mem hz, sub_self, sub_zero] at hfne
  linarith

end HilbertProjection

/-- On `ℝ`, the nearest-point projection onto a nonempty closed interval `Set.Icc a b` (`a ≤ b`)
is given by the clamping formula `max a (min b x)`. -/
theorem nearestPointProj_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    nearestPointProj (Set.Icc a b) x = max a (min b x) := by
  have hunp : x ∈ unpSet (Set.Icc a b) :=
    mem_unpSet_of_isClosed_convex (nonempty_Icc.mpr hab) isClosed_Icc (convex_Icc a b) x
  symm
  refine eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [mem_metricProjSet_iff_norm]
  refine ⟨⟨le_max_left a (min b x), max_le hab (min_le_left b x)⟩, fun q hq ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases lt_or_ge x a with hxa | hax
  · have hmin : min b x = x := min_eq_right (hxa.le.trans hab)
    have hmax : max a (min b x) = a := by rw [hmin]; exact max_eq_left hxa.le
    rw [hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hq.1])]
    linarith [hq.1]
  · rcases lt_or_ge b x with hbx | hxb
    · have hmin : min b x = b := min_eq_left hbx.le
      have hmax : max a (min b x) = b := by rw [hmin]; exact max_eq_right hab
      rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hq.2])]
      linarith [hq.2]
    · have hmin : min b x = x := min_eq_right hxb
      have hmax : max a (min b x) = x := by rw [hmin]; exact max_eq_right hax
      rw [hmax, sub_self, abs_zero]
      exact abs_nonneg _

end Metric

/-! ### Bauschke–Borwein Bounded Regularity -/

namespace Optimization

section BoundedRegularityDefs

variable {X : Type*} [SeminormedAddCommGroup X] {ι : Type*}

/-- A family of subsets `Cfam : ι → Set X` is *boundedly regular* (in the sense of
Bauschke–Borwein) if on every open norm ball `{x | ‖x‖ < M}`, uniform proximity to all individual
sets `Cfam i` implies proximity to their intersection `⋂ i, Cfam i`:
`∀ ε > 0, ∀ M > 0, ∃ δ > 0, ∀ x, ‖x‖ < M → (∀ i, infDist x (Cfam i) < δ) →
infDist x (⋂ i, Cfam i) < ε`. -/
def IsBoundedlyRegularFamily (Cfam : ι → Set X) : Prop :=
  ∀ ε > 0, ∀ M > 0, ∃ δ > 0, ∀ x : X, ‖x‖ < M →
    (∀ i : ι, Metric.infDist x (Cfam i) < δ) → Metric.infDist x (⋂ i : ι, Cfam i) < ε

/-- Definitional equality for `Optimization.IsBoundedlyRegularFamily`. -/
theorem isBoundedlyRegularFamily_def (Cfam : ι → Set X) :
    IsBoundedlyRegularFamily Cfam =
      (∀ ε > 0, ∀ M > 0, ∃ δ > 0, ∀ x : X, ‖x‖ < M →
        (∀ i : ι, Metric.infDist x (Cfam i) < δ) → Metric.infDist x (⋂ i : ι, Cfam i) < ε) :=
  rfl

/-- Characterization of `Optimization.IsBoundedlyRegularFamily`. -/
@[simp, grind =]
theorem isBoundedlyRegularFamily_iff {Cfam : ι → Set X} :
    IsBoundedlyRegularFamily Cfam ↔
      ∀ ε > 0, ∀ M > 0, ∃ δ > 0, ∀ x : X, ‖x‖ < M →
        (∀ i : ι, Metric.infDist x (Cfam i) < δ) → Metric.infDist x (⋂ i : ι, Cfam i) < ε :=
  Iff.rfl

/-- Equivalent closed-ball non-strict formulation of `Optimization.IsBoundedlyRegularFamily`:
for every radius `R : ℝ` and tolerance `ε > 0`, there exists `δ > 0` such that `‖x‖ ≤ R` and
`∀ i, infDist x (Cfam i) ≤ δ` imply `infDist x (⋂ i, Cfam i) ≤ ε`. -/
theorem isBoundedlyRegularFamily_iff_le {Cfam : ι → Set X} :
    IsBoundedlyRegularFamily Cfam ↔
      ∀ (R ε : ℝ), 0 < ε → ∃ δ > 0, ∀ x : X, ‖x‖ ≤ R →
        (∀ i : ι, Metric.infDist x (Cfam i) ≤ δ) → Metric.infDist x (⋂ i : ι, Cfam i) ≤ ε := by
  constructor
  · intro hreg R ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hreg ε hε (max R 0 + 1) (by positivity)
    refine ⟨δ / 2, half_pos hδ_pos, fun x hx hci ↦ ?_⟩
    have hx_lt : ‖x‖ < max R 0 + 1 := by linarith [le_max_left R 0]
    exact (hδ x hx_lt fun i ↦ (hci i).trans_lt (half_lt_self hδ_pos)).le
  · intro hle ε hε M _
    obtain ⟨δ, hδ_pos, hδ⟩ := hle M (ε / 2) (half_pos hε)
    exact ⟨δ, hδ_pos, fun x hx hci ↦
      (hδ x hx.le fun i ↦ (hci i).le).trans_lt (half_lt_self hε)⟩

/-- Along any norm-bounded sequence `y : ℕ → X`, if a finite family `Cfam : ι → Set X` is boundedly
regular and `Metric.infDist (y k) (Cfam i) → 0` for each `i : ι`, then
`Metric.infDist (y k) (⋂ i, Cfam i) → 0`. -/
theorem IsBoundedlyRegularFamily.tendsto_infDist_iInter_zero [Finite ι] {Cfam : ι → Set X}
    (hreg : IsBoundedlyRegularFamily Cfam) {y : ℕ → X}
    (hy_bdd : Bornology.IsBounded (Set.range y))
    (hy_dist : ∀ i : ι, Filter.Tendsto (fun k ↦ Metric.infDist (y k) (Cfam i))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ Metric.infDist (y k) (⋂ i : ι, Cfam i)) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hy_lt : ∀ k : ℕ, ‖y k‖ < M := fun k ↦ by
    have hle : ‖y k‖ ≤ max C 0 := (hC (y k) (mem_range_self k)).trans (le_max_left C 0)
    dsimp [M]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hreg ε hε M hM_pos
  have hev : ∀ᶠ k in atTop, ∀ i : ι, Metric.infDist (y k) (Cfam i) < δ := by
    rw [eventually_all]
    intro i
    filter_upwards [(tendsto_order.mp (hy_dist i)).2 δ hδ_pos] with k hk
    exact hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hδ (y k) (hy_lt k) (hN k hk)

/-- Extended-distance version of `IsBoundedlyRegularFamily.tendsto_infDist_iInter_zero` guarding
against `Metric.infEDist · ∅ = ⊤`: when `(⋂ i, Cfam i).Nonempty`, individual set-distance
convergence along a bounded sequence implies `Metric.infEDist (y k) (⋂ i, Cfam i) → 0`. -/
theorem IsBoundedlyRegularFamily.tendsto_infEDist_iInter_zero [Finite ι] {Cfam : ι → Set X}
    (hreg : IsBoundedlyRegularFamily Cfam) (hInter : (⋂ i : ι, Cfam i).Nonempty) {y : ℕ → X}
    (hy_bdd : Bornology.IsBounded (Set.range y))
    (hy_dist : ∀ i : ι, Filter.Tendsto (fun k ↦ Metric.infDist (y k) (Cfam i))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ Metric.infEDist (y k) (⋂ i : ι, Cfam i)) Filter.atTop (nhds 0) := by
  have hreal := hreg.tendsto_infDist_iInter_zero hy_bdd hy_dist
  have hofReal : Tendsto (fun k ↦ ENNReal.ofReal (Metric.infDist (y k) (⋂ i : ι, Cfam i)))
      atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr fun k ↦ ?_
  exact ENNReal.ofReal_toReal (Metric.infEDist_ne_top hInter)

/-- Unconditional bounded regularity for any singleton-indexed family `[Unique ι]` in an arbitrary
(possibly infinite-dimensional) seminormed additive commutative group. -/
theorem isBoundedlyRegularFamily_of_unique [Unique ι] (Cfam : ι → Set X) :
    IsBoundedlyRegularFamily Cfam := by
  have hiInter : (⋂ i : ι, Cfam i) = Cfam default :=
    Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_iInter.mp hz default,
      fun hz ↦ Set.mem_iInter.mpr fun i ↦ Unique.eq_default i ▸ hz⟩
  intro ε hε _ _
  refine ⟨ε, hε, fun x _ hx ↦ ?_⟩
  rw [hiInter]
  exact hx default

/-- Unconditional bounded regularity for any constant family `fun _ : ι ↦ S` over a nonempty index
type `[Nonempty ι]` in an arbitrary (possibly infinite-dimensional) seminormed additive commutative
group. -/
theorem isBoundedlyRegularFamily_const [Nonempty ι] (S : Set X) :
    IsBoundedlyRegularFamily (fun _ : ι ↦ S) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro ε hε _ _
  refine ⟨ε, hε, fun x _ hx ↦ ?_⟩
  rw [Set.iInter_const]
  exact hx i₀

end BoundedRegularityDefs

section ProperAndFiniteDimensional

/-- **Bauschke–Borwein proper-space bounded regularity**: in a proper normed additive commutative
group, every family of closed sets with nonempty intersection is boundedly regular. -/
theorem isBoundedlyRegularFamily_of_properSpace {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] {ι : Type*} {Cfam : ι → Set X} (hC_closed : ∀ i : ι, IsClosed (Cfam i))
    (hInter : (⋂ i : ι, Cfam i).Nonempty) :
    IsBoundedlyRegularFamily Cfam := by
  by_contra hnot
  rw [isBoundedlyRegularFamily_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, M, hM, hbad⟩ := hnot
  have hex : ∀ n : ℕ, ∃ x : X, ‖x‖ < M ∧
      (∀ i : ι, Metric.infDist x (Cfam i) < 1 / ((n : ℝ) + 1)) ∧
        ε ≤ Metric.infDist x (⋂ i : ι, Cfam i) := fun n ↦
    hbad (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx_norm hx_dist hx_ge using hex
  have hx_mem : ∀ n : ℕ, x n ∈ Metric.closedBall (0 : X) M := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hx_norm n).le
  obtain ⟨xStar, _, φ, hφ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : X) M).tendsto_subseq hx_mem
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact (h1.comp hφ_mono.tendsto_atTop).congr fun _ ↦ by simp [one_div]
  have hxStar_mem : xStar ∈ ⋂ i : ι, Cfam i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    have hCi_ne : (Cfam i).Nonempty := hInter.mono (Set.iInter_subset Cfam i)
    refine ((hC_closed i).mem_iff_infDist_zero hCi_ne).mpr ?_
    have hcont : Tendsto (fun n ↦ Metric.infDist (x (φ n)) (Cfam i)) atTop
        (𝓝 (Metric.infDist xStar (Cfam i))) :=
      ((Metric.continuous_infDist_pt (Cfam i)).tendsto xStar).comp hx_lim
    have hzero : Tendsto (fun n ↦ Metric.infDist (x (φ n)) (Cfam i)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ (hx_dist (φ n) i).le) hinv_zero
    exact tendsto_nhds_unique hcont hzero
  have hdist_lim : Tendsto (fun n ↦ dist (x (φ n)) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx_lim
  have hle_dist : ∀ n : ℕ, ε ≤ dist (x (φ n)) xStar := fun n ↦
    (hx_ge (φ n)).trans (Metric.infDist_le_dist_of_mem hxStar_mem)
  have hε_le : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall hle_dist)
  linarith

/-- In a finite-dimensional real normed space, every family of closed sets with nonempty
intersection is boundedly regular. -/
theorem isBoundedlyRegularFamily_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type*} {Cfam : ι → Set X}
    (hC_closed : ∀ i : ι, IsClosed (Cfam i)) (hInter : (⋂ i : ι, Cfam i).Nonempty) :
    IsBoundedlyRegularFamily Cfam :=
  isBoundedlyRegularFamily_of_properSpace hC_closed hInter

/-- Hypothesis-sharpness witness on `ℝ`: closedness of the sets cannot be omitted in
`isBoundedlyRegularFamily_of_properSpace`, even for two subsets of `ℝ` with nonempty
intersection. -/
theorem exists_not_isBoundedlyRegularFamily_of_not_isClosed :
    ∃ Cfam : Bool → Set ℝ,
      (⋂ b : Bool, Cfam b).Nonempty ∧ ¬ IsBoundedlyRegularFamily Cfam := by
  let Cfam : Bool → Set ℝ := fun b ↦
    if b then Set.Ioo (0 : ℝ) 1 ∪ {2} else Set.Ioo (-1 : ℝ) 0 ∪ {2}
  have hInter_eq : (⋂ b : Bool, Cfam b) = {2} := by
    ext t
    simp only [Set.mem_iInter, Bool.forall_bool, Cfam, ↓reduceIte, Bool.false_eq_true,
      mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, ht0⟩ | h2, ⟨ht0', _⟩ | h2'⟩
      · linarith
      · exact h2'
      · exact h2
      · exact h2
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inr rfl⟩
  refine ⟨Cfam, hInter_eq ▸ singleton_nonempty 2, fun hreg ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hreg 1 zero_lt_one 1 zero_lt_one
  have hdist_zero : ∀ b : Bool, Metric.infDist (0 : ℝ) (Cfam b) < δ := by
    intro b
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := by positivity
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hr_lt_one : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    cases b with
    | true =>
      have hmem : r ∈ Cfam true := Or.inl ⟨hr_pos, hr_lt_one⟩
      calc Metric.infDist (0 : ℝ) (Cfam true) ≤ dist (0 : ℝ) r := Metric.infDist_le_dist_of_mem hmem
        _ = r := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr_pos]
        _ < δ := hr_lt_δ
    | false =>
      have hmem : -r ∈ Cfam false := Or.inl ⟨by linarith, by linarith⟩
      calc Metric.infDist (0 : ℝ) (Cfam false) ≤ dist (0 : ℝ) (-r) :=
            Metric.infDist_le_dist_of_mem hmem
        _ = r := by rw [Real.dist_eq, sub_neg_eq_add, zero_add, abs_of_pos hr_pos]
        _ < δ := hr_lt_δ
  have hlt := hδ 0 (by norm_num) hdist_zero
  rw [hInter_eq, Metric.infDist_singleton, Real.dist_eq] at hlt
  norm_num at hlt

end ProperAndFiniteDimensional

end Optimization
