/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InnerTangentCone
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Outer Second-Order Tangent Sets and Polyhedral Calculus

This module develops the outer (contingent / parabolic) second-order tangent set `T²(S; x, u)` in
the sense of Cominetti and Bonnans–Shapiro, together with its structural calculus, convex
radial-cone upper bounds, exact iterated-tangent calculus on convex polyhedra, and curvature and
inner-versus-outer separation witnesses:

1. **Definition and sequential / curve characterizations
   (`VariationalAnalysis.secondOrderTangentSet`)**:
   defined in real topological vector spaces as
   `{v | ∃ (t : ℕ → ℝ) (w : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 v) ∧ ∀ k, x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S}`.
   We establish equivalence with strictly decreasing step sequences `t_k ↓ 0`
   (`StrictAnti t`), equivalence with eventual membership along `atTop`, and the right-hand
   parabolic curve secant criterion along `𝓝[>] 0`.
2. **Structural calculus, zero-direction collapse, closedness, and inner inclusion**:
   emptiness on `∅`, origin membership and nonemptiness at `u = 0` for `x ∈ S`, base-point closure
   membership `x ∈ closure S`, first-order compatibility `u ∈ posTangentConeAt S x`, isotonicity,
   translation invariance, continuous linear image inclusion, continuous linear equivalence
   preimage invariance, unconditional collapse `secondOrderTangentSet S x 0 = posTangentConeAt S x`,
   quadratic scaling `(c ^ 2) • v ∈ secondOrderTangentSet S x (c • u)` for `0 ≤ c`, closedness of
   `secondOrderTangentSet S x u`, and
   `innerSecondOrderTangentSet S x u ⊆ secondOrderTangentSet S x u`.
3. **Second-order radial-cone bounds and polyhedral exactness**:
   inclusion in the closure of the shifted second-order ray cone and in
   `closure (PointedCone.hull ℝ (PointedCone.hull ℝ ((· - x) '' S) - {u}))`, coincidence of both
   cones when `S` is convex and nonempty, the convex upper bound
   `secondOrderTangentSet S x u ⊆ posTangentConeAt (posTangentConeAt S x) u` for `x ∈ S`, and
   exact polyhedral characterizations culminating in the unconditional identity
   `secondOrderTangentSet P x u = posTangentConeAt (posTangentConeAt P x) u` and parabolic
   derivability `innerSecondOrderTangentSet P x u = secondOrderTangentSet P x u`.
4. **Concrete curvature and separation witnesses**:
   emptiness in the outward normal direction and nonemptiness (`-e₁ ∈ ...`) in the unit tangent
   direction on the Euclidean unit circle `{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}` at `e₁`, and
   a strict separation `∅ ⊂ innerSecondOrderTangentSet ⊂ secondOrderTangentSet` at a nonzero
   first-order inner tangent direction in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `VariationalAnalysis.secondOrderTangentSet`, `VariationalAnalysis.secondOrderTangentSet_def`,
  `VariationalAnalysis.mem_secondOrderTangentSet_iff`,
  `VariationalAnalysis.mem_secondOrderTangentSet_iff_strictAnti`,
  `VariationalAnalysis.mem_secondOrderTangentSet_iff_eventually`,
  `VariationalAnalysis.mem_secondOrderTangentSet_of_tendsto_nhdsWithin_Ioi`.
- `VariationalAnalysis.secondOrderTangentSet_empty`,
  `VariationalAnalysis.zero_mem_secondOrderTangentSet_zero_of_mem`,
  `VariationalAnalysis.nonempty_secondOrderTangentSet_zero_of_mem`,
  `VariationalAnalysis.mem_closure_of_mem_secondOrderTangentSet`,
  `VariationalAnalysis.secondOrderTangentSet_of_notMem_closure`,
  `VariationalAnalysis.mem_posTangentConeAt_of_mem_secondOrderTangentSet`,
  `VariationalAnalysis.secondOrderTangentSet_of_notMem_posTangentConeAt`,
  `VariationalAnalysis.secondOrderTangentSet_mono`,
  `VariationalAnalysis.secondOrderTangentSet_translate`,
  `VariationalAnalysis.secondOrderTangentSet_add_left`,
  `VariationalAnalysis.image_secondOrderTangentSet_subset`,
  `VariationalAnalysis.secondOrderTangentSet_preimage_continuousLinearEquiv`,
  `VariationalAnalysis.secondOrderTangentSet_zero_eq_posTangentConeAt`,
  `VariationalAnalysis.zero_mem_secondOrderTangentSet_zero_iff`,
  `VariationalAnalysis.smul_sq_mem_secondOrderTangentSet_smul`,
  `VariationalAnalysis.isClosed_secondOrderTangentSet`,
  `VariationalAnalysis.innerSecondOrderTangentSet_subset_secondOrderTangentSet`.
- `VariationalAnalysis.secondOrderTangentSet_subset_closure_rayCone`,
  `VariationalAnalysis.secondOrderTangentSet_subset_closure_cone`,
  `VariationalAnalysis.pointedCone_hull_sub_eq_rayCone_of_convex`,
  `VariationalAnalysis.pointedCone_hull_secondOrder_eq_rayCone_of_convex`,
  `VariationalAnalysis.secondOrderTangentSet_subset_posTangentConeAt_of_convex`,
  `VariationalAnalysis.posTangentConeAt_polyhedron_eq`,
  `VariationalAnalysis.mem_secondOrderTangentSet_polyhedron_iff`,
  `VariationalAnalysis.secondOrderTangentSet_polyhedron_eq_posTangentConeAt`,
  `VariationalAnalysis.secondOrderTangentSet_eq_posTangentConeAt_of_isConvexPolyhedron`,
  `VariationalAnalysis.innerSecondOrderTangentSet_polyhedron_eq_secondOrderTangentSet`.
- `VariationalAnalysis.secondOrderTangentSet_unitCircle_outward_eq_empty`,
  `VariationalAnalysis.neg_euclideanSingle_one_mem_secondOrderTangentSet_unitCircle`,
  `VariationalAnalysis.nonempty_secondOrderTangentSet_unitCircle_tangent`,
  `VariationalAnalysis.parabolaDyadicSet`,
  `VariationalAnalysis.innerSecondOrderTangentSet_parabolaDyadicSet_ssubset_secondOrderTangentSet`.

## References

* Nguyen Quang Huy, Do Sang Kim, Nguyen Van Tuyen, *Strong Second-Order Karush--Kuhn--Tucker
  Optimality Conditions for Vector Optimization*, arXiv:1612.00142 (2016) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace VariationalAnalysis

/-! ### Definition and sequential / curve characterizations -/

section Definitions

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The outer (contingent / parabolic) second-order tangent set `T²(S; x, u)` to `S` at `x` with
respect to direction `u`: vectors `v` approached by sequences `w k → v` along positive step sizes
`t k > 0` with `t k → 0` such that `x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S` for all `k`. -/
def secondOrderTangentSet (S : Set E) (x u : E) : Set E :=
  {v | ∃ (t : ℕ → ℝ) (w : ℕ → E),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
    ∀ k, x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S}

/-- Definitional unfolding of `VariationalAnalysis.secondOrderTangentSet`. -/
lemma secondOrderTangentSet_def (S : Set E) (x u : E) :
    secondOrderTangentSet S x u =
      {v | ∃ (t : ℕ → ℝ) (w : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
        ∀ k, x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S} :=
  rfl

@[simp, grind =]
lemma mem_secondOrderTangentSet_iff {S : Set E} {x u v : E} :
    v ∈ secondOrderTangentSet S x u ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
        ∀ k, x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S :=
  Iff.rfl

/-- Equivalence between `v ∈ secondOrderTangentSet S x u` and existence of a strictly decreasing
positive step sequence `t_k ↓ 0` (`StrictAnti t`). -/
theorem mem_secondOrderTangentSet_iff_strictAnti {S : Set E} {x u v : E} :
    v ∈ secondOrderTangentSet S x u ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E),
        StrictAnti t ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
        ∀ k, x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S := by
  constructor
  · rintro ⟨t, w, ht_pos, ht₀, hw, hmem⟩
    have hex : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ t m < t n := fun n ↦ by
      rcases eventually_atTop.mp (ht₀.eventually (Iio_mem_nhds (ht_pos n))) with ⟨M, hM⟩
      exact ⟨max M (n + 1), Nat.lt_of_succ_le (le_max_right M (n + 1)),
        hM (max M (n + 1)) (le_max_left M (n + 1))⟩
    choose next hnext_gt hnext_lt using hex
    let φ : ℕ → ℕ := fun k ↦ Nat.recOn k 0 fun _ prev ↦ next prev
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k)
    have ht_anti : StrictAnti (t ∘ φ) := strictAnti_nat_of_succ_lt fun k ↦ hnext_lt (φ k)
    exact ⟨t ∘ φ, w ∘ φ, ht_anti, fun k ↦ ht_pos (φ k), ht₀.comp hφ_mono.tendsto_atTop,
      hw.comp hφ_mono.tendsto_atTop, fun k ↦ hmem (φ k)⟩
  · rintro ⟨t, w, -, ht_pos, ht₀, hw, hmem⟩
    exact ⟨t, w, ht_pos, ht₀, hw, hmem⟩

/-- Equivalence between `v ∈ secondOrderTangentSet S x u` and eventual membership along `atTop`. -/
theorem mem_secondOrderTangentSet_iff_eventually {S : Set E} {x u v : E} :
    v ∈ secondOrderTangentSet S x u ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
        ∀ᶠ k in atTop, x + t k • u + (1 / 2 * (t k) ^ 2) • w k ∈ S := by
  constructor
  · rintro ⟨t, w, ht_pos, ht₀, hw, hmem⟩
    exact ⟨t, w, ht_pos, ht₀, hw, Eventually.of_forall hmem⟩
  · rintro ⟨t, w, ht_pos, ht₀, hw, hmem⟩
    rcases eventually_atTop.mp hmem with ⟨N, hN⟩
    exact ⟨fun k ↦ t (k + N), fun k ↦ w (k + N), fun k ↦ ht_pos (k + N),
      ht₀.comp (tendsto_add_atTop_nat N), hw.comp (tendsto_add_atTop_nat N),
      fun k ↦ hN (k + N) (Nat.le_add_left N k)⟩

/-- Parabolic curve criterion: if `ξ t ∈ S` eventually along `𝓝[>] 0` and
`(2 / t ^ 2) • (ξ t - x - t • u) → v` along `𝓝[>] 0`, then `v ∈ secondOrderTangentSet S x u`. -/
theorem mem_secondOrderTangentSet_of_tendsto_nhdsWithin_Ioi {S : Set E} {x u v : E} {ξ : ℝ → E}
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), ξ t ∈ S)
    (hv : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (ξ t - x - t • u)) (𝓝[>] 0) (𝓝 v)) :
    v ∈ secondOrderTangentSet S x u := by
  rw [mem_secondOrderTangentSet_iff_eventually]
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht₀ : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀, Eventually.of_forall ht_pos⟩
  refine ⟨t, fun k ↦ (2 / (t k) ^ 2) • (ξ (t k) - x - t k • u), ht_pos, ht₀,
    hv.comp ht_nhds, ?_⟩
  filter_upwards [ht_nhds.eventually hS] with k hk
  have htk : t k ≠ 0 := (ht_pos k).ne'
  have hmul : (1 / 2 * (t k) ^ 2) * (2 / (t k) ^ 2) = 1 := by field_simp [htk]
  have hpt : x + t k • u + (1 / 2 * (t k) ^ 2) • ((2 / (t k) ^ 2) • (ξ (t k) - x - t k • u)) =
      ξ (t k) := by
    rw [smul_smul, hmul, one_smul]
    abel
  rwa [hpt]

/-! ### Base-point properties, monotonicity, translation, and linear maps -/

/-- The outer second-order tangent set to the empty set is empty. -/
@[simp]
theorem secondOrderTangentSet_empty (x u : E) :
    secondOrderTangentSet (∅ : Set E) x u = ∅ := by
  ext v
  simp only [mem_secondOrderTangentSet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨_, _, -, -, -, hmem⟩
  exact hmem 0

/-- At any point `x ∈ S`, `0` belongs to `secondOrderTangentSet S x 0`. -/
theorem zero_mem_secondOrderTangentSet_zero_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    (0 : E) ∈ secondOrderTangentSet S x 0 := by
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0, fun k ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun k ↦ ?_⟩
  simpa using hx

/-- At any point `x ∈ S`, `secondOrderTangentSet S x 0` is nonempty. -/
theorem nonempty_secondOrderTangentSet_zero_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    (secondOrderTangentSet S x 0).Nonempty :=
  ⟨0, zero_mem_secondOrderTangentSet_zero_of_mem hx⟩

/-- The outer second-order tangent set is monotone (isotone) with respect to set inclusion. -/
theorem secondOrderTangentSet_mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (x u : E) :
    secondOrderTangentSet S₁ x u ⊆ secondOrderTangentSet S₂ x u := by
  rintro v ⟨t, w, ht_pos, ht₀, hw, hmem⟩
  exact ⟨t, w, ht_pos, ht₀, hw, fun k ↦ hS (hmem k)⟩

/-- Simultaneous translation of the set and base point leaves `secondOrderTangentSet` unchanged. -/
theorem secondOrderTangentSet_translate (S : Set E) (x a u : E) :
    secondOrderTangentSet ((· + a) '' S) (x + a) u = secondOrderTangentSet S x u := by
  ext v
  have hmem_eq : ∀ (t : ℝ) (w : E),
      x + a + t • u + (1 / 2 * t ^ 2) • w ∈ (· + a) '' S ↔
        x + t • u + (1 / 2 * t ^ 2) • w ∈ S := fun t w ↦ by
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, hya⟩
      have hy_eq : y = x + t • u + (1 / 2 * t ^ 2) • w := by
        apply add_right_cancel (b := a)
        rw [hya]
        abel
      rwa [← hy_eq]
    · intro h
      exact ⟨x + t • u + (1 / 2 * t ^ 2) • w, h, by abel⟩
  simp only [mem_secondOrderTangentSet_iff, hmem_eq]

/-- Left-translating `S` by `x` shifts `secondOrderTangentSet` from `0` to `x`. -/
theorem secondOrderTangentSet_add_left (S : Set E) (x u : E) :
    secondOrderTangentSet ((x + ·) '' S) x u = secondOrderTangentSet S 0 u := by
  have hfun : (fun y : E ↦ x + y) = (· + x) := funext fun y ↦ add_comm x y
  simpa only [hfun, zero_add] using secondOrderTangentSet_translate S 0 x u

/-- A continuous linear map sends `secondOrderTangentSet S x u` into
`secondOrderTangentSet (L '' S) (L x) (L u)`. -/
theorem image_secondOrderTangentSet_subset (L : E →L[ℝ] F) (S : Set E) (x u : E) :
    L '' secondOrderTangentSet S x u ⊆ secondOrderTangentSet (L '' S) (L x) (L u) := by
  rintro _ ⟨v, ⟨t, w, ht_pos, ht₀, hw, hmem⟩, rfl⟩
  refine ⟨t, fun k ↦ L (w k), ht_pos, ht₀, (L.continuous.tendsto v).comp hw, fun k ↦ ?_⟩
  refine ⟨x + t k • u + (1 / 2 * (t k) ^ 2) • w k, hmem k, ?_⟩
  simp [L.map_add, L.map_smul]

/-- Continuous linear equivalences preserve `secondOrderTangentSet` under preimages. -/
theorem secondOrderTangentSet_preimage_continuousLinearEquiv (e : E ≃L[ℝ] F) (S : Set F)
    (x u : E) :
    secondOrderTangentSet (e ⁻¹' S) x u = e ⁻¹' secondOrderTangentSet S (e x) (e u) := by
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have h1 : e v ∈ secondOrderTangentSet ((e : E →L[ℝ] F) '' (e ⁻¹' S)) (e x) (e u) :=
      image_secondOrderTangentSet_subset (e : E →L[ℝ] F) (e ⁻¹' S) x u (mem_image_of_mem _ hv)
    exact secondOrderTangentSet_mono (image_preimage_subset e S) (e x) (e u) h1
  · have h1 : e.symm (e v) ∈
        secondOrderTangentSet ((e.symm : F →L[ℝ] E) '' S) (e.symm (e x)) (e.symm (e u)) :=
      image_secondOrderTangentSet_subset (e.symm : F →L[ℝ] E) S (e x) (e u)
        (mem_image_of_mem _ hv)
    have himg : (e.symm : F →L[ℝ] E) '' S = e ⁻¹' S :=
      congr_fun (Set.image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply) S
    simpa only [ContinuousLinearEquiv.symm_apply_apply, himg] using h1

end Definitions

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Membership in `secondOrderTangentSet S x u` implies `x ∈ closure S`. -/
theorem mem_closure_of_mem_secondOrderTangentSet {S : Set E} {x u v : E}
    (hv : v ∈ secondOrderTangentSet S x u) : x ∈ closure S := by
  rcases hv with ⟨t, w, -, ht₀, hw, hmem⟩
  have hcoef : Tendsto (fun k ↦ 1 / 2 * (t k) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (ht₀.pow 2).const_mul (1 / 2 : ℝ)
  have htu : Tendsto (fun k ↦ t k • u) atTop (𝓝 (0 : E)) := by
    simpa using ht₀.smul_const u
  have htw : Tendsto (fun k ↦ (1 / 2 * (t k) ^ 2) • w k) atTop (𝓝 (0 : E)) := by
    simpa using hcoef.smul hw
  have hpt : Tendsto (fun k ↦ x + t k • u + (1 / 2 * (t k) ^ 2) • w k) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds.add htu).add htw
  exact mem_closure_of_tendsto hpt (Eventually.of_forall hmem)

/-- If `x ∉ closure S`, then `secondOrderTangentSet S x u` is empty. -/
theorem secondOrderTangentSet_of_notMem_closure {S : Set E} {x u : E} (hx : x ∉ closure S) :
    secondOrderTangentSet S x u = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun _ hv ↦ hx (mem_closure_of_mem_secondOrderTangentSet hv)

/-- First-order compatibility: if `v ∈ secondOrderTangentSet S x u`, then
`u ∈ posTangentConeAt S x`. -/
theorem mem_posTangentConeAt_of_mem_secondOrderTangentSet {S : Set E} {x u v : E}
    (hv : v ∈ secondOrderTangentSet S x u) : u ∈ posTangentConeAt S x := by
  rcases hv with ⟨t, w, ht_pos, ht₀, hw, hmem⟩
  have hcoef : Tendsto (fun k ↦ 1 / 2 * (t k) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (ht₀.pow 2).const_mul (1 / 2 : ℝ)
  have hd₀ : Tendsto (fun k ↦ t k • u + (1 / 2 * (t k) ^ 2) • w k) atTop (𝓝 (0 : E)) := by
    have htu : Tendsto (fun k ↦ t k • u) atTop (𝓝 (0 : E)) := by simpa using ht₀.smul_const u
    have htw : Tendsto (fun k ↦ (1 / 2 * (t k) ^ 2) • w k) atTop (𝓝 (0 : E)) := by
      simpa using hcoef.smul hw
    simpa using htu.add htw
  refine mem_tangentConeAt_of_seq atTop
    (fun k ↦ (⟨(t k)⁻¹, inv_nonneg.mpr (ht_pos k).le⟩ : ℝ≥0))
    (fun k ↦ t k • u + (1 / 2 * (t k) ^ 2) • w k) hd₀ ?_ ?_
  · exact Eventually.of_forall fun k ↦ by simpa only [← add_assoc] using hmem k
  · have hlim : Tendsto (fun k ↦ u + (1 / 2 * t k) • w k) atTop (𝓝 u) := by
      have hhalf : Tendsto (fun k ↦ 1 / 2 * t k) atTop (𝓝 (0 : ℝ)) := by
        simpa using ht₀.const_mul (1 / 2 : ℝ)
      simpa using tendsto_const_nhds.add (hhalf.smul hw)
    refine hlim.congr fun k ↦ ?_
    have htk : t k ≠ 0 := (ht_pos k).ne'
    change u + (1 / 2 * t k) • w k =
      (t k)⁻¹ • (t k • u + (1 / 2 * (t k) ^ 2) • w k)
    rw [smul_add, smul_smul, inv_mul_cancel₀ htk, one_smul, smul_smul]
    congr 2
    field_simp [htk]

/-- If `u ∉ posTangentConeAt S x`, then `secondOrderTangentSet S x u` is empty. -/
theorem secondOrderTangentSet_of_notMem_posTangentConeAt {S : Set E} {x u : E}
    (hu : u ∉ posTangentConeAt S x) : secondOrderTangentSet S x u = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun _ hv ↦ hu (mem_posTangentConeAt_of_mem_secondOrderTangentSet hv)

end TopologicalVectorSpace

/-! ### Zero-direction collapse, quadratic scaling, closedness, and inner inclusion -/

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional zero-direction collapse: `T²(S; x, 0)` coincides with the Bouligand positive
tangent cone `posTangentConeAt S x`. -/
@[simp]
theorem secondOrderTangentSet_zero_eq_posTangentConeAt (S : Set E) (x : E) :
    secondOrderTangentSet S x 0 = posTangentConeAt S x := by
  ext v
  rw [mem_secondOrderTangentSet_iff, mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨t, w, ht_pos, ht₀, hw, hmem⟩
    refine ⟨fun k ↦ 1 / 2 * (t k) ^ 2, w, fun k ↦ by have := ht_pos k; positivity, ?_, hw, ?_⟩
    · simpa using (ht₀.pow 2).const_mul (1 / 2 : ℝ)
    · intro k
      simpa using hmem k
  · rintro ⟨s, w, hs_pos, hs₀, hw, hmem⟩
    let t : ℕ → ℝ := fun k ↦ Real.sqrt (2 * s k)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ Real.sqrt_pos.mpr (by linarith [hs_pos k])
    have ht₀ : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have h2s : Tendsto (fun k ↦ 2 * s k) atTop (𝓝 (0 : ℝ)) := by
        simpa using hs₀.const_mul (2 : ℝ)
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2s
      rwa [Real.sqrt_zero] at hcomp
    refine ⟨t, w, ht_pos, ht₀, hw, fun k ↦ ?_⟩
    have hsq : 1 / 2 * (t k) ^ 2 = s k := by
      dsimp only [t]
      rw [Real.sq_sqrt (by linarith [hs_pos k])]
      ring
    rw [smul_zero, add_zero, hsq]
    exact hmem k

/-- Zero belongs to `secondOrderTangentSet S x 0` iff `x ∈ closure S`. -/
theorem zero_mem_secondOrderTangentSet_zero_iff {S : Set E} {x : E} :
    (0 : E) ∈ secondOrderTangentSet S x 0 ↔ x ∈ closure S := by
  rw [secondOrderTangentSet_zero_eq_posTangentConeAt, zero_mem_tangentConeAt_iff]

/-- Quadratic homogeneity under nonnegative dilation of the first-order direction: if
`v ∈ secondOrderTangentSet S x u` and `0 ≤ c`, then
`(c ^ 2) • v ∈ secondOrderTangentSet S x (c • u)`. -/
theorem smul_sq_mem_secondOrderTangentSet_smul {S : Set E} {x u v : E}
    (hv : v ∈ secondOrderTangentSet S x u) {c : ℝ} (hc : 0 ≤ c) :
    (c ^ 2) • v ∈ secondOrderTangentSet S x (c • u) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [sq, mul_zero, zero_smul, secondOrderTangentSet_zero_eq_posTangentConeAt]
    exact zero_mem_tangentConeAt (mem_closure_of_mem_secondOrderTangentSet hv)
  · rcases hv with ⟨t, w, ht_pos, ht₀, hw, hmem⟩
    refine ⟨fun k ↦ t k / c, fun k ↦ (c ^ 2) • w k, fun k ↦ div_pos (ht_pos k) hc_pos, ?_,
      hw.const_smul (c ^ 2), fun k ↦ ?_⟩
    · simpa using ht₀.div_const c
    · have hc_ne : c ≠ 0 := hc_pos.ne'
      have h1 : (t k / c) • (c • u) = t k • u := by
        rw [smul_smul, div_mul_cancel₀ _ hc_ne]
      have h2 : (1 / 2 * (t k / c) ^ 2) • ((c ^ 2) • w k) = (1 / 2 * (t k) ^ 2) • w k := by
        rw [smul_smul]
        congr 1
        field_simp [hc_ne]
      rw [h1, h2]
      exact hmem k

/-- The outer second-order tangent set `secondOrderTangentSet S x u` is closed in any real
seminormed vector space. -/
theorem isClosed_secondOrderTangentSet (S : Set E) (x u : E) :
    IsClosed (secondOrderTangentSet S x u) := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex_vk : ∀ k : ℕ, ∃ vk ∈ secondOrderTangentSet S x u, ‖vk - v‖ < δ k / 2 := fun k ↦ by
    rcases Metric.mem_closure_iff.mp hv (δ k / 2) (half_pos (hδ_pos k)) with ⟨vk, hvk, hdist⟩
    exact ⟨vk, hvk, by simpa only [dist_eq_norm'] using hdist⟩
  choose vk hvk_mem hvk_dist using hex_vk
  choose tk wk htk_pos htk₀ hwk hmem using fun k ↦ (mem_secondOrderTangentSet_iff.mp (hvk_mem k))
  have hex_mk : ∀ k : ℕ, ∃ m : ℕ, tk k m < δ k ∧ ‖wk k m - vk k‖ < δ k / 2 := fun k ↦ by
    have ev1 : ∀ᶠ m in atTop, tk k m < δ k := (htk₀ k).eventually (Iio_mem_nhds (hδ_pos k))
    have ev2 : ∀ᶠ m in atTop, ‖wk k m - vk k‖ < δ k / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (hwk k)).eventually
        (Iio_mem_nhds (half_pos (hδ_pos k)))
    exact (ev1.and ev2).exists
  choose mk hmk_t hmk_w using hex_mk
  refine ⟨fun k ↦ tk k (mk k), fun k ↦ wk k (mk k), fun k ↦ htk_pos k (mk k), ?_, ?_,
    fun k ↦ hmem k (mk k)⟩
  · exact squeeze_zero (fun k ↦ (htk_pos k (mk k)).le) (fun k ↦ (hmk_t k).le) hδ₀
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ₀
    calc
      ‖wk k (mk k) - v‖
        = ‖(wk k (mk k) - vk k) + (vk k - v)‖ := by abel_nf
      _ ≤ ‖wk k (mk k) - vk k‖ + ‖vk k - v‖ := norm_add_le _ _
      _ ≤ δ k / 2 + δ k / 2 := add_le_add (hmk_w k).le (hvk_dist k).le
      _ = δ k := add_halves (δ k)

/-- Every inner second-order tangent vector lies in the outer second-order tangent set:
`innerSecondOrderTangentSet S x u ⊆ secondOrderTangentSet S x u`. -/
theorem innerSecondOrderTangentSet_subset_secondOrderTangentSet (S : Set E) (x u : E) :
    innerSecondOrderTangentSet S x u ⊆ secondOrderTangentSet S x u := by
  intro v hv
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ k : ℕ, ∃ t : ℝ, (0 < t ∧ t < δ k) ∧
      ∃ r ∈ S, ‖x + t • u + (t ^ 2 / 2) • v - r‖ < (δ k / 2) * t ^ 2 := fun k ↦ by
    have ev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have ev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ k :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hδ_pos k))
    have ev_r := eventually_exists_mem_dist_lt_of_mem_innerSecondOrderTangentSet hv
      (half_pos (hδ_pos k))
    exact ((ev_pos.and ev_lt).and ev_r).exists
  choose t ht hr using hex
  choose r hr_mem hr_dist using hr
  let w : ℕ → E := fun k ↦ v + (2 / (t k) ^ 2) • (r k - (x + t k • u + ((t k) ^ 2 / 2) • v))
  refine ⟨t, w, fun k ↦ (ht k).1,
    squeeze_zero (fun k ↦ (ht k).1.le) (fun k ↦ (ht k).2.le) hδ₀, ?_, fun k ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ₀
    have htk_pos : 0 < t k := (ht k).1
    have htk_ne : t k ≠ 0 := htk_pos.ne'
    have hsub : w k - v = (2 / (t k) ^ 2) • (r k - (x + t k • u + ((t k) ^ 2 / 2) • v)) :=
      add_sub_cancel_left _ _
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    calc
      2 / (t k) ^ 2 * ‖x + t k • u + ((t k) ^ 2 / 2) • v - r k‖
        ≤ 2 / (t k) ^ 2 * ((δ k / 2) * (t k) ^ 2) := by
          gcongr
          exact (hr_dist k).le
      _ = δ k := by field_simp [htk_ne]
  · have htk_ne : t k ≠ 0 := (ht k).1.ne'
    have hpt : x + t k • u + (1 / 2 * (t k) ^ 2) • w k = r k := by
      dsimp only [w]
      rw [smul_add, smul_smul]
      have h1 : (1 / 2 * (t k) ^ 2) * (2 / (t k) ^ 2) = 1 := by field_simp [htk_ne]
      have h2 : 1 / 2 * (t k) ^ 2 = (t k) ^ 2 / 2 := by ring
      rw [h1, h2, one_smul]
      abel
    rw [hpt]
    exact hr_mem k

end SeminormedSpace

/-! ### Convex second-order radial-cone bounds -/

section RadialConeBounds

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Second-order ray-cone upper bound: every element of `secondOrderTangentSet S x u` lies in the
closure of the nonnegative ray cone generated by `{β • (c - x) | β ≥ 0, c ∈ S} - {u}`. -/
theorem secondOrderTangentSet_subset_closure_rayCone [TopologicalSpace E]
    (S : Set E) (x u : E) :
    secondOrderTangentSet S x u ⊆
      closure {y | ∃ r ≥ (0 : ℝ),
        ∃ z ∈ {d | ∃ β ≥ (0 : ℝ), ∃ c ∈ S, d = β • (c - x)} - {u}, y = r • z} := by
  rintro v ⟨t, w, ht_pos, -, hw, hmem⟩
  refine mem_closure_of_tendsto hw (Eventually.of_forall fun k ↦ ?_)
  have htk_pos : 0 < t k := ht_pos k
  have htk_ne : t k ≠ 0 := htk_pos.ne'
  refine ⟨2 / t k, by positivity, (1 / 2 * t k) • w k, ?_, ?_⟩
  · refine Set.mem_sub.mpr ⟨u + (1 / 2 * t k) • w k, ?_, u, rfl, add_sub_cancel_left _ _⟩
    refine ⟨(t k)⁻¹, inv_nonneg.mpr htk_pos.le,
      x + t k • u + (1 / 2 * (t k) ^ 2) • w k, hmem k, ?_⟩
    have hsub : x + t k • u + (1 / 2 * (t k) ^ 2) • w k - x =
        t k • u + (1 / 2 * (t k) ^ 2) • w k := by abel
    rw [hsub, smul_add, smul_smul, inv_mul_cancel₀ htk_ne, one_smul, smul_smul]
    congr 2
    field_simp [htk_ne]
  · rw [smul_smul]
    have hmul : (2 / t k) * (1 / 2 * t k) = 1 := by field_simp [htk_ne]
    rw [hmul, one_smul]

/-- Second-order pointed-cone upper bound (`T²(S; x, u) ⊆ cl cone[cone(S - x) - u]`):
`secondOrderTangentSet S x u` is contained in the closure of the pointed conic hull of
`(PointedCone.hull ℝ ((· - x) '' S) : Set E) - {u}`. -/
theorem secondOrderTangentSet_subset_closure_cone [TopologicalSpace E]
    (S : Set E) (x u : E) :
    secondOrderTangentSet S x u ⊆
      closure ((PointedCone.hull ℝ
        (((PointedCone.hull ℝ ((· - x) '' S) : Set E)) - {u})) : Set E) := by
  refine (secondOrderTangentSet_subset_closure_rayCone S x u).trans (closure_mono ?_)
  rintro _ ⟨r, hr, z, hz, rfl⟩
  rcases Set.mem_sub.mp hz with ⟨d, ⟨β, hβ, c, hcS, rfl⟩, u', hu', rfl⟩
  have hcx : c - x ∈ (PointedCone.hull ℝ ((· - x) '' S) : Set E) :=
    PointedCone.subset_hull (mem_image_of_mem (· - x) hcS)
  have hd : β • (c - x) ∈ (PointedCone.hull ℝ ((· - x) '' S) : Set E) :=
    (PointedCone.hull ℝ ((· - x) '' S)).smul_mem hβ hcx
  have hz_mem : β • (c - x) - u' ∈
      (PointedCone.hull ℝ (((PointedCone.hull ℝ ((· - x) '' S) : Set E)) - {u}) : Set E) :=
    PointedCone.subset_hull (Set.mem_sub.mpr ⟨β • (c - x), hd, u', hu', rfl⟩)
  exact (PointedCone.hull ℝ _).smul_mem hr hz_mem

private lemma convex_image_add_const {T : Set E} (hT : Convex ℝ T) (z : E) :
    Convex ℝ ((· + z) '' T) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
  refine ⟨a • y₁ + b • y₂, hT hy₁ hy₂ ha hb hab, ?_⟩
  have hz : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
  rw [smul_add, smul_add]
  calc
    a • y₁ + b • y₂ + z = a • y₁ + b • y₂ + (a • z + b • z) := by rw [hz]
    _ = a • y₁ + a • z + (b • y₂ + b • z) := by abel

private lemma pointedCone_hull_eq_rayCone_of_convex {T : Set E} (hT : Convex ℝ T)
    (hTne : T.Nonempty) :
    (PointedCone.hull ℝ T : Set E) = {d | ∃ β ≥ (0 : ℝ), ∃ y ∈ T, d = β • y} := by
  rcases hTne with ⟨y₀, hy₀⟩
  let C : PointedCone ℝ E := PointedCone.ofConeComb
    {d | ∃ β ≥ (0 : ℝ), ∃ y ∈ T, d = β • y}
    ⟨0, 0, le_rfl, y₀, hy₀, (zero_smul ℝ y₀).symm⟩
    (by
      rintro _ ⟨a, ha, y₁, hy₁, rfl⟩ _ ⟨b, hb, y₂, hy₂, rfl⟩ p hp q hq
      rw [smul_smul, smul_smul]
      by_cases hsum : p * a + q * b = 0
      · have hpa : p * a = 0 := le_antisymm (by linarith [mul_nonneg hq hb]) (mul_nonneg hp ha)
        have hqb : q * b = 0 := le_antisymm (by linarith [mul_nonneg hp ha]) (mul_nonneg hq hb)
        exact ⟨0, le_rfl, y₀, hy₀, by simp [hpa, hqb]⟩
      · have hpos : 0 < p * a + q * b :=
          lt_of_le_of_ne (add_nonneg (mul_nonneg hp ha) (mul_nonneg hq hb)) (Ne.symm hsum)
        let α : ℝ := (p * a) / (p * a + q * b)
        let γ : ℝ := (q * b) / (p * a + q * b)
        refine ⟨p * a + q * b, hpos.le, α • y₁ + γ • y₂,
          hT hy₁ hy₂ (div_nonneg (mul_nonneg hp ha) hpos.le)
            (div_nonneg (mul_nonneg hq hb) hpos.le) (by dsimp [α, γ]; field_simp [hpos.ne']), ?_⟩
        dsimp only [α, γ]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne'])
  have hle : PointedCone.hull ℝ T ≤ C :=
    Submodule.span_le.mpr fun y hy ↦ ⟨1, zero_le_one, y, hy, (one_smul ℝ y).symm⟩
  refine Subset.antisymm hle ?_
  rintro _ ⟨β, hβ, y, hy, rfl⟩
  exact (PointedCone.hull ℝ T).smul_mem hβ (PointedCone.subset_hull hy)

/-- For a nonempty convex set `S`, the pointed conic hull of `(· - x) '' S` equals the single-ray
cone `{β • (c - x) | β ≥ 0, c ∈ S}`. -/
theorem pointedCone_hull_sub_eq_rayCone_of_convex {S : Set E} (hS : Convex ℝ S)
    (hSne : S.Nonempty) (x : E) :
    (PointedCone.hull ℝ ((· - x) '' S) : Set E) =
      {d | ∃ β ≥ (0 : ℝ), ∃ c ∈ S, d = β • (c - x)} := by
  have hconv : Convex ℝ ((· - x) '' S) := by
    have heq : (· - x) '' S = (· + (-x)) '' S := by ext y; simp [sub_eq_add_neg]
    exact heq ▸ convex_image_add_const hS (-x)
  rw [pointedCone_hull_eq_rayCone_of_convex hconv (hSne.image (· - x))]
  ext d
  simp only [mem_ofPred_eq, mem_image, exists_exists_and_eq_and]

/-- For a nonempty convex set `S`, the nested pointed conic hull
`PointedCone.hull ℝ (PointedCone.hull ℝ ((· - x) '' S) - {u})` coincides with the single-ray
second-order cone `{r • z | r ≥ 0, z ∈ {β • (c - x) | β ≥ 0, c ∈ S} - {u}}`. -/
theorem pointedCone_hull_secondOrder_eq_rayCone_of_convex {S : Set E} (hS : Convex ℝ S)
    (hSne : S.Nonempty) (x u : E) :
    (PointedCone.hull ℝ
        (((PointedCone.hull ℝ ((· - x) '' S) : Set E)) - {u}) : Set E) =
      {y | ∃ r ≥ (0 : ℝ),
        ∃ z ∈ {d | ∃ β ≥ (0 : ℝ), ∃ c ∈ S, d = β • (c - x)} - {u}, y = r • z} := by
  let K : PointedCone ℝ E := PointedCone.hull ℝ ((· - x) '' S)
  have hK_conv : Convex ℝ ((K : Set E) - {u}) := by
    have heq : (K : Set E) - {u} = (· + (-u)) '' (K : Set E) := by
      ext z; simp [sub_eq_add_neg]
    exact heq ▸ convex_image_add_const K.convex (-u)
  have hK_ne : ((K : Set E) - {u}).Nonempty :=
    ⟨0 - u, Set.mem_sub.mpr ⟨0, K.zero_mem, u, rfl, rfl⟩⟩
  rw [show (PointedCone.hull ℝ ((· - x) '' S) : Set E) = (K : Set E) from rfl,
    pointedCone_hull_eq_rayCone_of_convex hK_conv hK_ne,
    show (K : Set E) = (PointedCone.hull ℝ ((· - x) '' S) : Set E) from rfl,
    pointedCone_hull_sub_eq_rayCone_of_convex hS hSne x]

/-- For any convex set `S` and `x ∈ S`, the outer second-order tangent set is contained in the
iterated Bouligand tangent cone `posTangentConeAt (posTangentConeAt S x) u`. -/
theorem secondOrderTangentSet_subset_posTangentConeAt_of_convex [TopologicalSpace E]
    [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) (u : E) :
    secondOrderTangentSet S x u ⊆ posTangentConeAt (posTangentConeAt S x) u := by
  rintro v ⟨t, w, ht_pos, ht₀, hw, hmem⟩
  have hd₀ : Tendsto (fun k ↦ (1 / 2 * t k) • w k) atTop (𝓝 (0 : E)) := by
    have hhalf : Tendsto (fun k ↦ 1 / 2 * t k) atTop (𝓝 (0 : ℝ)) := by
      simpa using ht₀.const_mul (1 / 2 : ℝ)
    simpa using hhalf.smul hw
  refine mem_tangentConeAt_of_seq atTop
    (fun k ↦ (⟨2 / t k, by have := ht_pos k; positivity⟩ : ℝ≥0))
    (fun k ↦ (1 / 2 * t k) • w k) hd₀ ?_ ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have htk_pos : 0 < t k := ht_pos k
    have htk_ne : t k ≠ 0 := htk_pos.ne'
    have hchord : (x + t k • u + (1 / 2 * (t k) ^ 2) • w k) - x ∈ posTangentConeAt S x :=
      sub_mem_posTangentConeAt_of_convex hS hx (hmem k)
    have hscaled : (t k)⁻¹ • ((x + t k • u + (1 / 2 * (t k) ^ 2) • w k) - x) ∈
        posTangentConeAt S x :=
      smul_mem_posTangentConeAt hchord (inv_nonneg.mpr htk_pos.le)
    have heq : (t k)⁻¹ • ((x + t k • u + (1 / 2 * (t k) ^ 2) • w k) - x) =
        u + (1 / 2 * t k) • w k := by
      have hsub : (x + t k • u + (1 / 2 * (t k) ^ 2) • w k) - x =
          t k • u + (1 / 2 * (t k) ^ 2) • w k := by abel
      rw [hsub, smul_add, smul_smul, inv_mul_cancel₀ htk_ne, one_smul, smul_smul]
      congr 2
      field_simp [htk_ne]
    rwa [heq] at hscaled
  · refine hw.congr fun k ↦ ?_
    have htk_ne : t k ≠ 0 := (ht_pos k).ne'
    change w k = (2 / t k) • ((1 / 2 * t k) • w k)
    rw [smul_smul]
    have hmul : (2 / t k) * (1 / 2 * t k) = 1 := by field_simp [htk_ne]
    rw [hmul, one_smul]

end RadialConeBounds

/-! ### Exact first- and second-order tangent calculus on convex polyhedra -/

section PolyhedronCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- First-order tangent cone to a convex polyhedron `{y : E | ∀ i, L i y ≤ b i}` cut out by
finitely many continuous linear inequalities at `x`: active inequalities `L i x = b i` become
homogeneous linear inequalities `L i d ≤ 0`. -/
theorem posTangentConeAt_polyhedron_eq [ContinuousSMul ℝ E] {ι : Type*} [Finite ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x : E} (hx : x ∈ {y : E | ∀ i, L i y ≤ b i}) :
    posTangentConeAt {y : E | ∀ i, L i y ≤ b i} x =
      {d : E | ∀ i, L i x = b i → L i d ≤ 0} := by
  ext d
  constructor
  · intro hd i hactive
    rcases exists_fun_of_mem_tangentConeAt hd with ⟨_, l, hl, c, z, -, hz_mem, hcz⟩
    have hlim : Tendsto (fun n ↦ L i (c n • z n)) l (𝓝 (L i d)) :=
      ((L i).continuous.tendsto d).comp hcz
    refine isClosed_Iic.mem_of_tendsto hlim (hz_mem.mono fun n hn ↦ ?_)
    have hle : L i (x + z n) ≤ b i := hn i
    rw [(L i).map_add, hactive] at hle
    have hzn : L i (z n) ≤ 0 := by linarith
    simp only [NNReal.smul_def, (L i).map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (c n).coe_nonneg hzn
  · intro hd
    have := Fintype.ofFinite ι
    have hcoord : ∀ i : ι, ∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) ε, L i (x + t • d) ≤ b i := by
      intro i
      by_cases hact : L i x = b i
      · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
        rw [(L i).map_add, (L i).map_smul, smul_eq_mul, hact]
        nlinarith [hd i hact, ht.1]
      · have hlt : L i x < b i := lt_of_le_of_ne (hx i) hact
        by_cases hpos : 0 < L i d
        · refine ⟨(b i - L i x) / L i d, div_pos (sub_pos.mpr hlt) hpos, fun t ht ↦ ?_⟩
          have hmul : t * L i d ≤ b i - L i x := (le_div_iff₀ hpos).mp ht.2
          rw [(L i).map_add, (L i).map_smul, smul_eq_mul]
          linarith
        · push Not at hpos
          refine ⟨1, one_pos, fun t ht ↦ ?_⟩
          rw [(L i).map_add, (L i).map_smul, smul_eq_mul]
          nlinarith [hx i, ht.1]
    choose ε hε_pos hε using hcoord
    have hex_unif : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ,
        x + t • d ∈ {y : E | ∀ i, L i y ≤ b i} := by
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hε_pos i,
          fun t ht i ↦ hε i t ⟨ht.1, ht.2.trans (Finset.inf'_le ε (Finset.mem_univ i))⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun _ _ i ↦ absurd (Finset.mem_univ i) (by simp [hne])⟩
    rcases hex_unif with ⟨δ, hδ, hmem⟩
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ≥0)) (c := id)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < ⟨δ, hδ.le⟩ from hδ)] with t ht
    exact hmem (t : ℝ) ⟨t.coe_nonneg, ht.2.le⟩

private lemma exists_pos_Ioo_secondOrder_polyhedron {ι : Type*} [Finite ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x u v : E}
    (hx : x ∈ {y : E | ∀ i, L i y ≤ b i})
    (hu : ∀ i, L i x = b i → L i u ≤ 0)
    (hv : ∀ i, L i x = b i → L i u = 0 → L i v ≤ 0) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      x + t • u + (1 / 2 * t ^ 2) • v ∈ {y : E | ∀ i, L i y ≤ b i} := by
  have := Fintype.ofFinite ι
  have hcoord : ∀ i : ι, ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      L i (x + t • u + (1 / 2 * t ^ 2) • v) ≤ b i := by
    intro i
    by_cases hact : L i x = b i
    · by_cases hu0 : L i u = 0
      · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
        have hvi : L i v ≤ 0 := hv i hact hu0
        simp only [(L i).map_add, (L i).map_smul, smul_eq_mul, hact, hu0, mul_zero, add_zero]
        nlinarith [sq_nonneg t]
      · have hult : L i u < 0 := lt_of_le_of_ne (hu i hact) hu0
        let den : ℝ := |L i v| + 1
        have hden : 0 < den := by dsimp [den]; positivity
        refine ⟨(-2 * L i u) / den, div_pos (by linarith) hden, fun t ht ↦ ?_⟩
        have hmul : t * den < -2 * L i u := (lt_div_iff₀ hden).mp ht.2
        have hv_le : L i v ≤ |L i v| := le_abs_self (L i v)
        have htv : t * L i v < -2 * L i u := by
          dsimp [den] at hmul
          nlinarith [ht.1]
        simp only [(L i).map_add, (L i).map_smul, smul_eq_mul, hact]
        nlinarith [ht.1]
    · have hlt : L i x < b i := lt_of_le_of_ne (hx i) hact
      let den : ℝ := |L i u| + |L i v| + 1
      have hden : 0 < den := by dsimp [den]; positivity
      refine ⟨min 1 ((b i - L i x) / den), lt_min one_pos (div_pos (sub_pos.mpr hlt) hden),
        fun t ht ↦ ?_⟩
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have ht_div : t < (b i - L i x) / den := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have hmul : t * den < b i - L i x := (lt_div_iff₀ hden).mp ht_div
      have hsq : 1 / 2 * t ^ 2 ≤ t := by nlinarith [ht.1]
      have hu_le : L i u ≤ |L i u| := le_abs_self (L i u)
      have hv_le : L i v ≤ |L i v| := le_abs_self (L i v)
      have hv_abs : 0 ≤ |L i v| := abs_nonneg (L i v)
      simp only [(L i).map_add, (L i).map_smul, smul_eq_mul]
      dsimp [den] at hmul
      nlinarith [ht.1]
  choose ε hε_pos hε using hcoord
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hε_pos i,
      fun t ht i ↦ hε i t ⟨ht.1, lt_of_lt_of_le ht.2 (Finset.inf'_le ε (Finset.mem_univ i))⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, fun _ _ i ↦ absurd (Finset.mem_univ i) (by simp [hne])⟩

private lemma tendsto_const_div_add_two_atTop (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul c
  rw [mul_zero] at hcomp
  refine hcomp.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  push_cast
  ring

/-- Second-order active-constraint characterization on a convex polyhedron: for `x ∈ P` and
`u ∈ posTangentConeAt P x`, `v ∈ secondOrderTangentSet P x u` iff `L i v ≤ 0` on all constraints
active at both first and zeroth order (`L i x = b i` and `L i u = 0`). -/
theorem mem_secondOrderTangentSet_polyhedron_iff [ContinuousSMul ℝ E] {ι : Type*} [Finite ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x u v : E}
    (hx : x ∈ {y : E | ∀ i, L i y ≤ b i})
    (hu : u ∈ posTangentConeAt {y : E | ∀ i, L i y ≤ b i} x) :
    v ∈ secondOrderTangentSet {y : E | ∀ i, L i y ≤ b i} x u ↔
      ∀ i, L i x = b i → L i u = 0 → L i v ≤ 0 := by
  have hu_act : ∀ i, L i x = b i → L i u ≤ 0 := by
    rwa [posTangentConeAt_polyhedron_eq L b hx] at hu
  constructor
  · rintro ⟨t, w, ht_pos, -, hw, hmem⟩ i hact hu0
    have hlim : Tendsto (fun k ↦ L i (w k)) atTop (𝓝 (L i v)) :=
      ((L i).continuous.tendsto v).comp hw
    refine isClosed_Iic.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hle : L i (x + t k • u + (1 / 2 * (t k) ^ 2) • w k) ≤ b i := hmem k i
    simp only [(L i).map_add, (L i).map_smul, smul_eq_mul, hact, hu0, mul_zero, add_zero] at hle
    have hc : 0 < 1 / 2 * (t k) ^ 2 := by have := ht_pos k; positivity
    exact nonpos_of_mul_nonpos_right (by linarith) hc
  · intro hv
    rcases exists_pos_Ioo_secondOrder_polyhedron L b hx hu_act hv with ⟨ε, hε, hmem⟩
    let t : ℕ → ℝ := fun k ↦ ε / ((k : ℝ) + 2)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos hε (by positivity)
    refine ⟨t, fun _ ↦ v, ht_pos, tendsto_const_div_add_two_atTop ε, tendsto_const_nhds,
      fun k ↦ hmem (t k) ⟨ht_pos k, ?_⟩⟩
    dsimp only [t]
    exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Unconditional polyhedral second-order exactness (`T²(P; x, u) = T(T(P; x); u)`): for a convex
polyhedron `P = {y : E | ∀ i, L i y ≤ b i}`, `x ∈ P`, and EVERY direction `u : E`, the outer
second-order tangent set equals the positive tangent cone to `posTangentConeAt P x` at `u`. -/
theorem secondOrderTangentSet_polyhedron_eq_posTangentConeAt [ContinuousAdd E]
    [ContinuousSMul ℝ E] {ι : Type*} [Finite ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x : E} (hx : x ∈ {y : E | ∀ i, L i y ≤ b i}) (u : E) :
    secondOrderTangentSet {y : E | ∀ i, L i y ≤ b i} x u =
      posTangentConeAt (posTangentConeAt {y : E | ∀ i, L i y ≤ b i} x) u := by
  let P : Set E := {y : E | ∀ i, L i y ≤ b i}
  by_cases hu : u ∈ posTangentConeAt P x
  · let ι' : Type _ := {i : ι // L i x = b i}
    have hTP : posTangentConeAt P x = {d : E | ∀ j : ι', L j.val d ≤ 0} := by
      rw [posTangentConeAt_polyhedron_eq L b hx]
      ext d
      simp only [mem_ofPred_eq, Subtype.forall, ι']
    have hu' : u ∈ {d : E | ∀ j : ι', L j.val d ≤ 0} := hTP ▸ hu
    ext v
    rw [show secondOrderTangentSet P x u =
        secondOrderTangentSet {y : E | ∀ i, L i y ≤ b i} x u from rfl,
      mem_secondOrderTangentSet_polyhedron_iff L b hx hu, hTP,
      posTangentConeAt_polyhedron_eq (fun j : ι' ↦ L j.val) (fun _ ↦ 0) hu']
    simp only [mem_ofPred_eq, Subtype.forall, ι']
  · have hlhs : secondOrderTangentSet P x u = ∅ :=
      secondOrderTangentSet_of_notMem_posTangentConeAt hu
    have hu_ncl : u ∉ closure (posTangentConeAt P x) := by
      rwa [(isClosed_posTangentConeAt P x).closure_eq]
    have hrhs : posTangentConeAt (posTangentConeAt P x) u = ∅ :=
      posTangentConeAt_of_notMem_closure hu_ncl
    exact hlhs.trans hrhs.symm

/-- Iterated-tangent exactness `T²(C; x, u) = T(T(C; x); u)` for any `TauCeti.IsConvexPolyhedron`
at a point `x ∈ C` and any direction `u : E`. -/
theorem secondOrderTangentSet_eq_posTangentConeAt_of_isConvexPolyhedron [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {C : Set E} (hC : TauCeti.IsConvexPolyhedron C) {x : E} (hx : x ∈ C)
    (u : E) :
    secondOrderTangentSet C x u = posTangentConeAt (posTangentConeAt C x) u := by
  rcases TauCeti.isConvexPolyhedron_iff.mp hC with ⟨n, g, rfl⟩
  have hrew : {y : E | ∀ i : Fin n, g i y ≤ 0} =
      {y : E | ∀ i : Fin n, (g i).contLinear y ≤ -(g i 0)} := by
    ext y
    refine forall_congr' fun i ↦ ?_
    have hlin : (g i).contLinear y = g i y - g i 0 := by
      simpa using (g i).contLinear_apply_vsub y 0
    rw [hlin]
    constructor <;> intro h <;> linarith
  rw [hrew] at hx ⊢
  exact secondOrderTangentSet_polyhedron_eq_posTangentConeAt
    (fun i ↦ (g i).contLinear) (fun i ↦ -(g i 0)) hx u

end PolyhedronCalculus

section PolyhedronSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex polyhedra are parabolically derivable: at every point `x ∈ P` and in every direction
`u : E`, the inner and outer second-order tangent sets of `P = {y : E | ∀ i, L i y ≤ b i}`
coincide. -/
theorem innerSecondOrderTangentSet_polyhedron_eq_secondOrderTangentSet {ι : Type*} [Finite ι]
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x : E} (hx : x ∈ {y : E | ∀ i, L i y ≤ b i}) (u : E) :
    innerSecondOrderTangentSet {y : E | ∀ i, L i y ≤ b i} x u =
      secondOrderTangentSet {y : E | ∀ i, L i y ≤ b i} x u := by
  let P : Set E := {y : E | ∀ i, L i y ≤ b i}
  refine Subset.antisymm (innerSecondOrderTangentSet_subset_secondOrderTangentSet P x u)
    (fun v hv ↦ ?_)
  have hu : u ∈ posTangentConeAt P x := mem_posTangentConeAt_of_mem_secondOrderTangentSet hv
  have hu_act : ∀ i, L i x = b i → L i u ≤ 0 := by
    rwa [posTangentConeAt_polyhedron_eq L b hx] at hu
  have hv_act : ∀ i, L i x = b i → L i u = 0 → L i v ≤ 0 :=
    (mem_secondOrderTangentSet_polyhedron_iff L b hx hu).mp hv
  rcases exists_pos_Ioo_secondOrder_polyhedron L b hx hu_act hv_act with ⟨ε, hε, hmem⟩
  refine (mem_innerSecondOrderTangentSet_of_curve
    (γ := fun t : ℝ ↦ x + t • u + (t ^ 2 / 2) • v) ?_ ?_).2
  · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have hhalf : (t ^ 2 / 2 : ℝ) = 1 / 2 * t ^ 2 := by ring
    rw [hhalf]
    exact hmem t ht
  · refine tendsto_const_nhds.congr fun t ↦ ?_
    simp

end PolyhedronSeminormed

/-! ### Concrete curvature and separation witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- On the Euclidean unit circle `{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}` at `e₁ = (0, 1)`, the
outer second-order tangent set in the outward normal direction `e₁ = (0, 1)` is empty. -/
theorem secondOrderTangentSet_unitCircle_outward_eq_empty :
    secondOrderTangentSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro v ⟨t, w, ht_pos, ht₀, hw, hmem⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hw1 : Tendsto (fun k ↦ w k 1) atTop (𝓝 (v 1)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto v).comp hw
  have hlim : Tendsto (fun k ↦ 1 + (1 / 2 * t k) * w k 1) atTop (𝓝 (1 : ℝ)) := by
    have hhalf : Tendsto (fun k ↦ 1 / 2 * t k) atTop (𝓝 (0 : ℝ)) := by
      simpa using ht₀.const_mul (1 / 2 : ℝ)
    simpa using tendsto_const_nhds.add (hhalf.mul hw1)
  have hle : ∀ k : ℕ, 1 + (1 / 2 * t k) * w k 1 ≤ 0 := fun k ↦ by
    let p : EuclideanSpace ℝ (Fin 2) := e₁ + t k • e₁ + (1 / 2 * (t k) ^ 2) • w k
    have hp_norm : ‖p‖ = 1 := hmem k
    have hp_coord : p 1 ≤ 1 := by
      have h1 := le_abs_self (p 1)
      have h2 : |p 1| ≤ ‖p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) p 1
      linarith
    have hp_val : p 1 = 1 + t k + 1 / 2 * (t k) ^ 2 * w k 1 := by
      simp [p, e₁]
    rw [hp_val] at hp_coord
    have hprod : t k * (1 + (1 / 2 * t k) * w k 1) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod (ht_pos k)
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto hlim (Eventually.of_forall hle)
  norm_num at h10

/-- On the Euclidean unit circle `{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}` at `e₁ = (0, 1)` in the
unit tangent direction `e₀ = (1, 0)`, the inward normal vector `-e₁ = (0, -1)` belongs to
`secondOrderTangentSet`. -/
theorem neg_euclideanSingle_one_mem_secondOrderTangentSet_unitCircle :
    -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      secondOrderTangentSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_le : ∀ k, t k ≤ 1 / 2 := fun k ↦ by
    dsimp only [t]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ht₀ : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa [t] using tendsto_const_div_add_two_atTop 1
  let c : ℕ → ℝ := fun k ↦ 2 * (Real.sqrt (1 - (t k) ^ 2) - 1) / (t k) ^ 2
  refine ⟨t, fun k ↦ c k • e₁, ht_pos, ht₀, ?_, fun k ↦ ?_⟩
  · have hc_eq : ∀ k, c k = -2 / (Real.sqrt (1 - (t k) ^ 2) + 1) := fun k ↦ by
      have h1 : 0 ≤ 1 - (t k) ^ 2 := by nlinarith [ht_pos k, ht_le k]
      have htk_ne : (t k) ^ 2 ≠ 0 := pow_ne_zero 2 (ht_pos k).ne'
      have hden_pos : 0 < Real.sqrt (1 - (t k) ^ 2) + 1 := by positivity
      have hprod : (Real.sqrt (1 - (t k) ^ 2) - 1) * (Real.sqrt (1 - (t k) ^ 2) + 1) =
          -(t k) ^ 2 := by nlinarith [Real.sq_sqrt h1]
      dsimp only [c]
      rw [div_eq_div_iff htk_ne hden_pos.ne']
      calc
        2 * (Real.sqrt (1 - (t k) ^ 2) - 1) * (Real.sqrt (1 - (t k) ^ 2) + 1)
          = 2 * ((Real.sqrt (1 - (t k) ^ 2) - 1) * (Real.sqrt (1 - (t k) ^ 2) + 1)) := by ring
        _ = 2 * (-(t k) ^ 2) := by rw [hprod]
        _ = -2 * (t k) ^ 2 := by ring
    have hc_lim : Tendsto c atTop (𝓝 (-1 : ℝ)) := by
      have hsub : Tendsto (fun k ↦ 1 - (t k) ^ 2) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub (ht₀.pow 2)
      have hsqrt : Tendsto (fun k ↦ Real.sqrt (1 - (t k) ^ 2) + 1) atTop (𝓝 (2 : ℝ)) := by
        have hs := (Real.continuous_sqrt.tendsto 1).comp hsub
        rw [Real.sqrt_one] at hs
        have hadd := hs.add (tendsto_const_nhds (x := (1 : ℝ)))
        norm_num at hadd
        exact hadd
      have hdiv : Tendsto (fun k ↦ (-2 : ℝ) / (Real.sqrt (1 - (t k) ^ 2) + 1))
          atTop (𝓝 ((-2 : ℝ) / 2)) :=
        tendsto_const_nhds.div hsqrt (by norm_num)
      norm_num at hdiv
      exact hdiv.congr fun k ↦ (hc_eq k).symm
    simpa only [neg_one_smul] using hc_lim.smul_const e₁
  · have h1 : 0 ≤ 1 - (t k) ^ 2 := by nlinarith [ht_pos k, ht_le k]
    have htk_ne : t k ≠ 0 := (ht_pos k).ne'
    let p : EuclideanSpace ℝ (Fin 2) := e₁ + t k • e₀ + (1 / 2 * (t k) ^ 2) • (c k • e₁)
    change ‖p‖ = 1
    have hp0 : p 0 = t k := by simp [p, e₀, e₁]
    have hp1 : p 1 = Real.sqrt (1 - (t k) ^ 2) := by
      have hmul : (1 / 2 * (t k) ^ 2) * c k = Real.sqrt (1 - (t k) ^ 2) - 1 := by
        dsimp only [c]
        field_simp [htk_ne]
      have hval : p 1 = 1 + (1 / 2 * (t k) ^ 2) * c k := by simp [p, e₀, e₁]
      linarith
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hp0, hp1, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h1]
      ring
    nlinarith [norm_nonneg p]

/-- On the Euclidean unit circle at `e₁ = (0, 1)`, `secondOrderTangentSet` in the tangent direction
`e₀ = (1, 0)` is nonempty. -/
theorem nonempty_secondOrderTangentSet_unitCircle_tangent :
    (secondOrderTangentSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).Nonempty :=
  ⟨-EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    neg_euclideanSingle_one_mem_secondOrderTangentSet_unitCircle⟩

/-- Planar union of the standard parabola `y = x²` and the dyadic sequence `{(2⁻ⁿ, 0) | n : ℕ}` in
`EuclideanSpace ℝ (Fin 2)`, separating `innerSecondOrderTangentSet` from `secondOrderTangentSet`
at a nonzero inner tangent direction. -/
def parabolaDyadicSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  parabolaSet ∪
    {p : EuclideanSpace ℝ (Fin 2) |
      ∃ n : ℕ, p = (1 / (2 : ℝ) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}

lemma parabolaDyadicSet_def :
    parabolaDyadicSet =
      parabolaSet ∪
        {p : EuclideanSpace ℝ (Fin 2) |
          ∃ n : ℕ, p = (1 / (2 : ℝ) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_parabolaDyadicSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ parabolaDyadicSet ↔
      p ∈ parabolaSet ∨
        ∃ n : ℕ, p = (1 / (2 : ℝ) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  Iff.rfl

/-- The nonzero horizontal vector `e₀ = (1, 0)` belongs to `innerTangentCone parabolaDyadicSet 0`.
-/
theorem euclideanSingle_zero_mem_innerTangentCone_parabolaDyadicSet :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ innerTangentCone parabolaDyadicSet 0 :=
  innerTangentCone_mono subset_union_left 0 euclideanSingle_zero_mem_innerTangentCone_parabolaSet

/-- The vector `(0, 2)` belongs to `innerSecondOrderTangentSet parabolaDyadicSet 0 e₀`, showing
`innerSecondOrderTangentSet parabolaDyadicSet 0 e₀` is nonempty. -/
theorem two_smul_euclideanSingle_one_mem_innerSecondOrderTangentSet_parabolaDyadicSet :
    (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      innerSecondOrderTangentSet parabolaDyadicSet 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  innerSecondOrderTangentSet_mono subset_union_left 0 _
    two_smul_euclideanSingle_one_mem_innerSecondOrderTangentSet_parabolaSet

/-- The zero vector belongs to `secondOrderTangentSet parabolaDyadicSet 0 e₀` via dyadic steps
`t_k = 2⁻ᵏ`. -/
theorem zero_mem_secondOrderTangentSet_parabolaDyadicSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      secondOrderTangentSet parabolaDyadicSet 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  refine ⟨fun k ↦ 1 / (2 : ℝ) ^ k, fun _ ↦ 0, fun k ↦ by positivity, ?_,
    tendsto_const_nhds, fun k ↦ ?_⟩
  · have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow] using hpow
  · right
    exact ⟨k, by simp⟩

/-- The zero vector does not belong to `innerSecondOrderTangentSet parabolaDyadicSet 0 e₀`. -/
theorem zero_notMem_innerSecondOrderTangentSet_parabolaDyadicSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      innerSecondOrderTangentSet parabolaDyadicSet 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  intro hw
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hne : parabolaDyadicSet.Nonempty := ⟨0, Or.inl (by simp)⟩
  let s : ℕ → ℝ := fun n ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_le : ∀ n, s n ≤ 3 / 4 := fun n ↦ by
    dsimp only [s]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hs_tend : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hs_pos⟩
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [s] using hpow.const_mul (3 / 4 : ℝ)
  have hcomp : Tendsto
      (fun n : ℕ ↦
        Metric.infDist (0 + s n • e₀ + ((s n) ^ 2 / 2) • (0 : EuclideanSpace ℝ (Fin 2)))
          parabolaDyadicSet / (s n) ^ 2)
      atTop (𝓝 (0 : ℝ)) :=
    (mem_innerSecondOrderTangentSet_iff.mp hw).2.comp hs_tend
  have hge : ∀ n : ℕ, (1 / 4 : ℝ) ≤
      Metric.infDist (0 + s n • e₀ + ((s n) ^ 2 / 2) • (0 : EuclideanSpace ℝ (Fin 2)))
        parabolaDyadicSet / (s n) ^ 2 := fun n ↦ by
    have hpt : (0 : EuclideanSpace ℝ (Fin 2)) + s n • e₀ +
        ((s n) ^ 2 / 2) • (0 : EuclideanSpace ℝ (Fin 2)) = s n • e₀ := by simp
    rw [hpt, le_div_iff₀ (sq_pos_of_pos (hs_pos n)), Metric.le_infDist hne]
    intro q hq
    rw [dist_eq_norm]
    have hcoord0 : |s n - q 0| ≤ ‖s n • e₀ - q‖ := by
      have h := PiLp.norm_apply_le (p := 2) (s n • e₀ - q) 0
      simpa [e₀, Real.norm_eq_abs] using h
    have hsn0 : 0 < s n := hs_pos n
    have hsn1 : s n ≤ 1 := by linarith [hs_le n]
    have hsq_le : (s n) ^ 2 ≤ s n := by nlinarith
    rcases mem_parabolaDyadicSet_iff.mp hq with hpar | ⟨m, rfl⟩
    · rw [mem_parabolaSet_iff] at hpar
      have hcoord1 : |q 1| ≤ ‖s n • e₀ - q‖ := by
        have h := PiLp.norm_apply_le (p := 2) (s n • e₀ - q) 1
        simpa [e₀, Real.norm_eq_abs] using h
      by_cases hcase : (1 / 4 : ℝ) * (s n) ^ 2 ≤ |s n - q 0|
      · exact hcase.trans hcoord0
      · push Not at hcase
        have hsub : s n - q 0 < (1 / 4 : ℝ) * (s n) ^ 2 := (le_abs_self _).trans_lt hcase
        have hq0_ge : s n / 2 ≤ q 0 := by linarith
        have hq1_ge : (1 / 4 : ℝ) * (s n) ^ 2 ≤ |q 1| := by
          rw [hpar, abs_of_nonneg (sq_nonneg (q 0))]
          nlinarith
        exact hq1_ge.trans hcoord1
    · have hq0 : ((1 / (2 : ℝ) ^ m) • e₀) 0 = (1 / 2 : ℝ) ^ m := by
        simp [e₀, one_div, inv_pow]
      rw [hq0] at hcoord0
      have hgap : (1 / 3 : ℝ) * s n ≤ |s n - (1 / 2 : ℝ) ^ m| := by
        by_cases hmn : m ≤ n
        · have hpow_ge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
          have h1 : (1 / 3 : ℝ) * s n ≤ (1 / 2 : ℝ) ^ m - s n := by
            dsimp only [s]
            linarith
          exact h1.trans (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
        · have hnm : n + 1 ≤ m := Nat.lt_of_not_ge hmn
          have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
          have hpow_half : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [pow_succ']
          have h1 : (1 / 3 : ℝ) * s n ≤ s n - (1 / 2 : ℝ) ^ m := by
            dsimp only [s]
            linarith
          exact h1.trans (le_abs_self _)
      calc
        (1 / 4 : ℝ) * (s n) ^ 2 ≤ (1 / 3 : ℝ) * s n := by linarith
        _ ≤ |s n - (1 / 2 : ℝ) ^ m| := hgap
        _ ≤ ‖s n • e₀ - (1 / (2 : ℝ) ^ m) • e₀‖ := hcoord0
  have hlim_ge : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto hcomp (Eventually.of_forall hge)
  norm_num at hlim_ge

/-- Strict inclusion witness at a nonzero derivable direction:
`innerSecondOrderTangentSet parabolaDyadicSet 0 e₀ ⊂ secondOrderTangentSet parabolaDyadicSet 0 e₀`.
-/
theorem innerSecondOrderTangentSet_parabolaDyadicSet_ssubset_secondOrderTangentSet :
    innerSecondOrderTangentSet parabolaDyadicSet 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⊂
      secondOrderTangentSet parabolaDyadicSet 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  ⟨innerSecondOrderTangentSet_subset_secondOrderTangentSet parabolaDyadicSet 0 _,
    fun hsub ↦ zero_notMem_innerSecondOrderTangentSet_parabolaDyadicSet
      (hsub zero_mem_secondOrderTangentSet_parabolaDyadicSet)⟩

end Witnesses

end VariationalAnalysis
