module

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extended-Real Multiobjective Merit Function `u₀` and Convex Criticality

This module develops the parameter-free multiobjective merit function `u₀` introduced by Tanabe,
Fukuda, and Yamashita for unconstrained and constrained multiobjective optimization, valued in the
extended real line `EReal` so that unbounded improvement gaps take the exact value `⊤` rather than
collapsing to real supremum junk defaults:

- **Pairwise objective improvement functional (`meritStepGap`)**:
  `meritStepGap J x z = min_{i ∈ ι} (J x i - J z i)`, coordinate upper bounds, order-level
  characterizations, equivalence of `0 < meritStepGap J x z` with strong dominance
  `StronglyDominates (J z) (J x)`, subadditive supremum difference bounds, and continuity in each
  argument under coordinatewise continuous objectives.
- **Extended-real `u₀` merit function (`meritU0`)**:
  `meritU0 S J x = ⨆ z ∈ S, (meritStepGap J x z : EReal)` over a feasible set `S : Set U`,
  nonnegativity on `S` (`0 ≤ meritU0 S J x` for `x ∈ S`) and non-bottomness on nonempty sets, and
  exact weak Pareto optimality characterization (`meritU0 S J x = 0 ↔ IsWeaklyEfficient S J x` for
  `x ∈ S`).
- **Lower semicontinuity, cluster-point optimality, and real `iSup` bridges**:
  pointwise supremum lower semicontinuity `lowerSemicontinuous_meritU0` under continuous
  coordinates, weak Pareto optimality of every iterate cluster point along sequences driving
  `meritU0 S J (x k) → 0` on closed feasible sets, and finite real upper-bound bridges between
  `meritU0 Set.univ J x ≤ (B : EReal)`, `BddAbove`, and real `⨆ z : U, meritStepGap J x z ≤ B`.
- **Smooth convex Pareto criticality equivalence (`P ⊆ P_w = P_c`)**:
  equivalence of unconstrained weak Pareto efficiency and first-order KKT Pareto criticality
  `IsWeaklyEfficient Set.univ J x ↔ IsParetoCritical J x` (hence
  `weakParetoSet Set.univ J = paretoCriticalSet J`) for Fréchet-differentiable convex objectives on
  real normed spaces, together with concrete benchmark and hypothesis-sharpness witnesses.

## Main declarations

- `Multiobjective.meritStepGap`, `Multiobjective.meritStepGap_def`,
  `Multiobjective.meritStepGap_apply`, `Multiobjective.meritStepGap_self`,
  `Multiobjective.zero_lt_meritStepGap_iff_stronglyDominates`,
  `Multiobjective.meritStepGap_sub_meritStepGap_le_sup'`,
  `Multiobjective.continuous_meritStepGap_left`.
- `Multiobjective.meritU0`, `Multiobjective.meritU0_def`, `Multiobjective.meritU0_apply`,
  `Multiobjective.meritU0_nonneg`, `Multiobjective.meritU0_univ_nonneg`,
  `Multiobjective.meritU0_ne_bot`, `Multiobjective.meritU0_eq_zero_iff_isWeaklyEfficient`,
  `Multiobjective.meritU0_univ_eq_zero_iff_isWeaklyEfficient`,
  `Multiobjective.zero_lt_meritU0_iff_not_isWeaklyEfficient`.
- `Multiobjective.lowerSemicontinuous_meritU0`,
  `Multiobjective.isWeaklyEfficient_of_tendsto_meritU0_zero_of_mapClusterPt`,
  `Multiobjective.isWeaklyEfficient_univ_of_tendsto_meritU0_zero_of_mapClusterPt`,
  `Multiobjective.meritU0_le_coe_iff`,
  `Multiobjective.bddAbove_and_iSup_le_of_meritU0_univ_le_coe`,
  `Multiobjective.meritU0_univ_le_coe_of_forall_le`.
- `Multiobjective.isWeaklyEfficient_univ_iff_isParetoCritical_of_convex`,
  `Multiobjective.weakParetoSet_univ_eq_paretoCriticalSet_of_convex`,
  `Multiobjective.paretoSet_univ_subset_paretoCriticalSet`.
- `Multiobjective.meritU0_univ_linear_fin_one_eq_top`,
  `Multiobjective.meritU0_univ_biobjective_quad_eq_zero_iff`,
  `Multiobjective.paretoCriticalSet_biobjective_quad`,
  `Multiobjective.exists_isParetoCritical_not_isWeaklyEfficient_nonconvex`.

## References

* Konstantin Sonntag, Sebastian Peitz, *Fast Multiobjective Gradient Methods with Nesterov
  Acceleration via Inertial Gradient-like Systems*, arXiv:2207.12707 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Multiobjective

open Filter Topology

/-! ### 1. Pairwise objective improvement functional (`meritStepGap`) -/

section MeritStepGap

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pairwise worst-case objective improvement gap `min_{i ∈ ι} (J x i - J z i)` attained by moving
from decision `x` to candidate decision `z`. -/
def meritStepGap (J : U → ι → ℝ) (x z : U) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ J x i - J z i

/-- Function-level definitional unfolding of `Multiobjective.meritStepGap`. -/
theorem meritStepGap_def (J : U → ι → ℝ) :
    meritStepGap J = fun x z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ J x i - J z i := by
  rfl

/-- Pointwise evaluation formula for `Multiobjective.meritStepGap`. -/
@[grind =]
theorem meritStepGap_apply (J : U → ι → ℝ) (x z : U) :
    meritStepGap J x z = Finset.univ.inf' Finset.univ_nonempty fun i ↦ J x i - J z i := by
  rfl

/-- At coinciding points `z = x`, the pairwise improvement gap vanishes. -/
@[simp, grind =]
theorem meritStepGap_self (J : U → ι → ℝ) (x : U) : meritStepGap J x x = 0 := by
  simp [meritStepGap_apply]

/-- Every coordinate difference `J x i - J z i` dominates `meritStepGap J x z`. -/
theorem meritStepGap_le (J : U → ι → ℝ) (x z : U) (i : ι) :
    meritStepGap J x z ≤ J x i - J z i :=
  Finset.inf'_le (fun j ↦ J x j - J z j) (Finset.mem_univ i)

/-- Lower-bound characterization of `meritStepGap J x z`. -/
theorem le_meritStepGap_iff {J : U → ι → ℝ} {x z : U} {c : ℝ} :
    c ≤ meritStepGap J x z ↔ ∀ i, c ≤ J x i - J z i := by
  simp only [meritStepGap_apply, Finset.le_inf'_iff, Finset.mem_univ, forall_const]

/-- Strict lower-bound characterization of `meritStepGap J x z`. -/
theorem lt_meritStepGap_iff {J : U → ι → ℝ} {x z : U} {c : ℝ} :
    c < meritStepGap J x z ↔ ∀ i, c < J x i - J z i := by
  simp only [meritStepGap_apply, Finset.lt_inf'_iff, Finset.mem_univ, forall_const]

/-- Strict positivity of `meritStepGap J x z` is equivalent to strong Pareto dominance of `J x` by
`J z`. -/
theorem zero_lt_meritStepGap_iff_stronglyDominates {J : U → ι → ℝ} {x z : U} :
    0 < meritStepGap J x z ↔ StronglyDominates (J z) (J x) := by
  rw [lt_meritStepGap_iff, stronglyDominates_iff]
  exact forall_congr' fun _ ↦ sub_pos

/-- Nonpositivity of `meritStepGap J x z` is equivalent to `J z` not strongly dominating `J x`. -/
theorem meritStepGap_nonpos_iff_not_stronglyDominates {J : U → ι → ℝ} {x z : U} :
    meritStepGap J x z ≤ 0 ↔ ¬ StronglyDominates (J z) (J x) := by
  rw [← not_lt, zero_lt_meritStepGap_iff_stronglyDominates]

/-- Difference of pairwise improvement gaps against a common reference `z` is bounded above by the
worst-case coordinate increment `max_{i ∈ ι} (J x i - J y i)`. -/
theorem meritStepGap_sub_meritStepGap_le_sup' (J : U → ι → ℝ) (x y z : U) :
    meritStepGap J x z - meritStepGap J y z ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ J x i - J y i := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ J y i - J z i
  have hle_x : meritStepGap J x z ≤ J x i₀ - J z i₀ := meritStepGap_le J x z i₀
  have hle_sup :
      J x i₀ - J y i₀ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ J x i - J y i :=
    Finset.le_sup' (fun i ↦ J x i - J y i) (Finset.mem_univ i₀)
  rw [meritStepGap_apply J y z, hi₀]
  linarith

/-- Continuity of `x ↦ meritStepGap J x z` when every coordinate objective `J · i` is continuous. -/
theorem continuous_meritStepGap_left [TopologicalSpace U] {J : U → ι → ℝ}
    (hJ : ∀ i, Continuous (fun x ↦ J x i)) (z : U) :
    Continuous (fun x ↦ meritStepGap J x z) := by
  exact Continuous.finset_inf'_apply (f := fun i x ↦ J x i - J z i) Finset.univ_nonempty
    fun i _ ↦ (hJ i).sub continuous_const

/-- Continuity of `z ↦ meritStepGap J x z` when every coordinate objective `J · i` is continuous. -/
theorem continuous_meritStepGap_right [TopologicalSpace U] {J : U → ι → ℝ}
    (hJ : ∀ i, Continuous (fun z ↦ J z i)) (x : U) :
    Continuous (fun z ↦ meritStepGap J x z) := by
  exact Continuous.finset_inf'_apply (f := fun i z ↦ J x i - J z i) Finset.univ_nonempty
    fun i _ ↦ continuous_const.sub (hJ i)

end MeritStepGap

/-! ### 2. Extended-real `u₀` merit function (`meritU0`) -/

section MeritU0

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Extended-real multiobjective merit function
`u₀(x) = sup_{z ∈ S} min_{i ∈ ι} (J x i - J z i)` valued in `EReal`. -/
noncomputable def meritU0 (S : Set U) (J : U → ι → ℝ) (x : U) : EReal :=
  ⨆ z ∈ S, (meritStepGap J x z : EReal)

/-- Function-level definitional unfolding of `Multiobjective.meritU0`. -/
theorem meritU0_def (S : Set U) (J : U → ι → ℝ) :
    meritU0 S J = fun x ↦ ⨆ z ∈ S, (meritStepGap J x z : EReal) := by
  rfl

/-- Pointwise evaluation formula for `Multiobjective.meritU0`. -/
@[grind =]
theorem meritU0_apply (S : Set U) (J : U → ι → ℝ) (x : U) :
    meritU0 S J x = ⨆ z ∈ S, (meritStepGap J x z : EReal) := by
  rfl

/-- Every feasible comparison point `z ∈ S` yields a lower bound on `meritU0 S J x`. -/
theorem le_meritU0_of_mem {S : Set U} {J : U → ι → ℝ} {x z : U} (hz : z ∈ S) :
    (meritStepGap J x z : EReal) ≤ meritU0 S J x := by
  rw [meritU0_apply]
  exact le_biSup (fun w ↦ (meritStepGap J x w : EReal)) hz

/-- Upper-bound characterization of `meritU0 S J x` in `EReal`. -/
theorem meritU0_le_iff {S : Set U} {J : U → ι → ℝ} {x : U} {c : EReal} :
    meritU0 S J x ≤ c ↔ ∀ z ∈ S, (meritStepGap J x z : EReal) ≤ c := by
  rw [meritU0_apply, iSup₂_le_iff]

/-- **Nonnegativity of the `u₀` merit function**: for every feasible `x ∈ S`, `0 ≤ meritU0 S J x`.
-/
theorem meritU0_nonneg {S : Set U} {J : U → ι → ℝ} {x : U} (hx : x ∈ S) :
    0 ≤ meritU0 S J x := by
  simpa only [meritStepGap_self, EReal.coe_zero] using le_meritU0_of_mem (J := J) (x := x) hx

/-- Unconstrained nonnegativity of `meritU0 Set.univ J x`. -/
@[simp]
theorem meritU0_univ_nonneg (J : U → ι → ℝ) (x : U) : 0 ≤ meritU0 Set.univ J x :=
  meritU0_nonneg (Set.mem_univ x)

/-- Whenever the feasible set `S` is nonempty, `meritU0 S J x` never takes the value `⊥`. -/
theorem meritU0_ne_bot {S : Set U} (hS : S.Nonempty) (J : U → ι → ℝ) (x : U) :
    meritU0 S J x ≠ ⊥ := by
  obtain ⟨z, hz⟩ := hS
  intro hbot
  have hle : (meritStepGap J x z : EReal) ≤ ⊥ := hbot ▸ le_meritU0_of_mem hz
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

/-- **Exact weak Pareto optimality characterization via `u₀`**: a feasible point `x ∈ S` satisfies
`meritU0 S J x = 0` if and only if `x` is weakly Pareto efficient for `J` on `S`. -/
theorem meritU0_eq_zero_iff_isWeaklyEfficient {S : Set U} {J : U → ι → ℝ} {x : U} (hx : x ∈ S) :
    meritU0 S J x = 0 ↔ IsWeaklyEfficient S J x := by
  rw [le_antisymm_iff, and_iff_left (meritU0_nonneg hx), meritU0_le_iff, isWeaklyEfficient_iff,
    and_iff_right hx]
  refine forall₂_congr fun z _ ↦ ?_
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, meritStepGap_nonpos_iff_not_stronglyDominates]

/-- Unconstrained characterization of `meritU0 Set.univ J x = 0` by weak Pareto efficiency. -/
@[simp, grind =]
theorem meritU0_univ_eq_zero_iff_isWeaklyEfficient {J : U → ι → ℝ} {x : U} :
    meritU0 Set.univ J x = 0 ↔ IsWeaklyEfficient Set.univ J x :=
  meritU0_eq_zero_iff_isWeaklyEfficient (Set.mem_univ x)

/-- Strict positivity `0 < meritU0 S J x` at a feasible point `x ∈ S` is equivalent to `x` not
being weakly Pareto efficient on `S`. -/
theorem zero_lt_meritU0_iff_not_isWeaklyEfficient {S : Set U} {J : U → ι → ℝ} {x : U}
    (hx : x ∈ S) : 0 < meritU0 S J x ↔ ¬ IsWeaklyEfficient S J x := by
  rw [(meritU0_nonneg hx).lt_iff_ne', Ne, meritU0_eq_zero_iff_isWeaklyEfficient hx]

/-- Finite real upper-bound characterization of `meritU0 S J x ≤ (B : EReal)`. -/
theorem meritU0_le_coe_iff {S : Set U} {J : U → ι → ℝ} {x : U} {B : ℝ} :
    meritU0 S J x ≤ (B : EReal) ↔ ∀ z ∈ S, meritStepGap J x z ≤ B := by
  simp only [meritU0_le_iff, EReal.coe_le_coe_iff]

/-- A finite real bound `meritU0 Set.univ J x ≤ (B : EReal)` guarantees both `BddAbove` of the real
range `Set.range (meritStepGap J x)` and the real supremum bound `(⨆ z : U, meritStepGap J x z) ≤ B`
without junk-value ambiguity. -/
theorem bddAbove_and_iSup_le_of_meritU0_univ_le_coe {J : U → ι → ℝ} {x : U} {B : ℝ}
    (h : meritU0 Set.univ J x ≤ (B : EReal)) :
    BddAbove (Set.range (meritStepGap J x)) ∧ (⨆ z : U, meritStepGap J x z) ≤ B := by
  have hle : ∀ z : U, meritStepGap J x z ≤ B := fun z ↦
    meritU0_le_coe_iff.mp h z (Set.mem_univ z)
  have hne : Nonempty U := ⟨x⟩
  exact ⟨⟨B, by rintro _ ⟨z, rfl⟩; exact hle z⟩, ciSup_le hle⟩

/-- Converse finite real upper-bound bridge from pointwise real inequalities to `meritU0 Set.univ`.
-/
theorem meritU0_univ_le_coe_of_forall_le {J : U → ι → ℝ} {x : U} {B : ℝ}
    (h : ∀ z : U, meritStepGap J x z ≤ B) : meritU0 Set.univ J x ≤ (B : EReal) :=
  meritU0_le_coe_iff.mpr fun z _ ↦ h z

/-! ### 3. Lower semicontinuity and cluster-point weak Pareto optimality -/

/-- **Lower semicontinuity of `meritU0`**: if every coordinate objective `J · i` is continuous on a
topological space `U`, then `meritU0 S J : U → EReal` is lower semicontinuous for any `S : Set U`.
-/
theorem lowerSemicontinuous_meritU0 [TopologicalSpace U] (S : Set U) {J : U → ι → ℝ}
    (hJ : ∀ i, Continuous (fun x ↦ J x i)) : LowerSemicontinuous (meritU0 S J) := by
  rw [meritU0_def]
  refine lowerSemicontinuous_iSup fun z ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  exact (continuous_coe_real_ereal.comp (continuous_meritStepGap_left hJ z)).lowerSemicontinuous

/-- **Cluster-point weak Pareto optimality**: if `S` is closed, each coordinate `J · i` is
continuous, `(x k)` is a sequence in `S` with `meritU0 S J (x k) → 0`, and `xStar` is a cluster
point of `(x k)`, then `xStar` is weakly Pareto efficient on `S`. -/
theorem isWeaklyEfficient_of_tendsto_meritU0_zero_of_mapClusterPt [TopologicalSpace U]
    {S : Set U} (hS : IsClosed S) {J : U → ι → ℝ} (hJ : ∀ i, Continuous (fun x ↦ J x i))
    {x : ℕ → U} {xStar : U} (hxS : ∀ k, x k ∈ S)
    (hlim : Tendsto (fun k ↦ meritU0 S J (x k)) atTop (𝓝 0))
    (hcluster : MapClusterPt xStar atTop x) : IsWeaklyEfficient S J xStar := by
  have hxStar : xStar ∈ S := hS.mem_of_mapClusterPt hcluster (Filter.Eventually.of_forall hxS)
  rw [← meritU0_eq_zero_iff_isWeaklyEfficient hxStar]
  refine le_antisymm ?_ (meritU0_nonneg hxStar)
  by_contra! hpos
  have hex : ∃ z ∈ S, (0 : EReal) < (meritStepGap J xStar z : EReal) := by
    by_contra! hle
    exact hpos.not_ge (meritU0_le_iff.mpr hle)
  obtain ⟨z, hz, hgap_pos⟩ := hex
  have hgap_real : 0 < meritStepGap J xStar z := EReal.coe_pos.mp hgap_pos
  set c : EReal := ((meritStepGap J xStar z / 2 : ℝ) : EReal)
  have hc_pos : (0 : EReal) < c := EReal.coe_pos.mpr (half_pos hgap_real)
  have hc_lt : c < meritU0 S J xStar := by
    refine lt_of_lt_of_le ?_ (le_meritU0_of_mem (J := J) (x := xStar) hz)
    exact EReal.coe_lt_coe_iff.mpr (half_lt_self hgap_real)
  have hnhds : {u : U | c < meritU0 S J u} ∈ 𝓝 xStar :=
    lowerSemicontinuous_meritU0 S hJ xStar c hc_lt
  have hfreq : ∃ᶠ k in atTop, c < meritU0 S J (x k) :=
    mapClusterPt_iff_frequently.mp hcluster _ hnhds
  have hev : ∀ᶠ k in atTop, meritU0 S J (x k) < c :=
    hlim.eventually (Iio_mem_nhds hc_pos)
  obtain ⟨k, hgt, hlt⟩ := (hfreq.and_eventually hev).exists
  exact lt_irrefl _ (hgt.trans hlt)

/-- Unconstrained cluster-point weak Pareto optimality when `meritU0 Set.univ J (x k) → 0`. -/
theorem isWeaklyEfficient_univ_of_tendsto_meritU0_zero_of_mapClusterPt [TopologicalSpace U]
    {J : U → ι → ℝ} (hJ : ∀ i, Continuous (fun x ↦ J x i)) {x : ℕ → U} {xStar : U}
    (hlim : Tendsto (fun k ↦ meritU0 Set.univ J (x k)) atTop (𝓝 0))
    (hcluster : MapClusterPt xStar atTop x) : IsWeaklyEfficient Set.univ J xStar :=
  isWeaklyEfficient_of_tendsto_meritU0_zero_of_mapClusterPt isClosed_univ hJ
    (fun _ ↦ Set.mem_univ _) hlim hcluster

end MeritU0

/-! ### 4. Smooth convex multiobjective Pareto-criticality equivalence (`P ⊆ P_w = P_c`) -/

section SmoothConvexCriticality

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Nonempty ι]

private lemma isMinOn_univ_of_convexOn_of_fderiv_eq_zero {φ : E → ℝ} {x : E}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : DifferentiableAt ℝ φ x)
    (hfderiv : fderiv ℝ φ x = 0) : IsMinOn φ Set.univ x := by
  intro y _
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) (fderiv ℝ φ x (y - x)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x + t • (y - x)) - φ x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [hfderiv, smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (x + t • (y - x)) - φ x) ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [hpt] at hle
    simp only [smul_eq_mul] at hle
    have hmul : t * (t⁻¹ * (φ (x + t • (y - x)) - φ x)) ≤ t * (φ y - φ x) := by
      rw [mul_inv_cancel_left₀ ht.1.ne']
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : (0 : ℝ) ≤ φ y - φ x := le_of_tendsto hslope hev
  change φ x ≤ φ y
  linarith

/-- **Smooth convex Pareto-criticality equivalence**: if every coordinate objective `J · i` is
convex on `Set.univ` and Fréchet differentiable at `x`, then unconstrained weak Pareto efficiency at
`x` is equivalent to first-order Pareto criticality `IsParetoCritical J x`. -/
theorem isWeaklyEfficient_univ_iff_isParetoCritical_of_convex {J : E → ι → ℝ} {x : E}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x) :
    IsWeaklyEfficient Set.univ J x ↔ IsParetoCritical J x := by
  refine ⟨fun hW ↦ hW.isParetoCritical hdiff, ?_⟩
  rintro ⟨w, hw_nn, hw_sum, hw_fderiv⟩
  have hw_pos : ∃ i₀, 0 < w i₀ := by
    by_contra! hnonpos
    have hzero : ∑ i, w i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnonpos i) (hw_nn i)
    linarith
  have hconv_w : ConvexOn ℝ Set.univ (weightedObj w J) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [weightedObj_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hconv i).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul] at hi
    nlinarith [hw_nn i]
  have hdiff_w : DifferentiableAt ℝ (weightedObj w J) x := by
    have hfun : weightedObj w J = fun y ↦ ∑ i, w i * J y i := by
      ext y; exact weightedObj_apply w J y
    rw [hfun]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hdiff i).const_mul (w i)
  have hfderiv_w : fderiv ℝ (weightedObj w J) x = 0 := by
    rw [fderiv_weightedObj hdiff, hw_fderiv]
  have hmin : IsMinOn (weightedObj w J) Set.univ x :=
    isMinOn_univ_of_convexOn_of_fderiv_eq_zero hconv_w hdiff_w hfderiv_w
  exact isWeaklyEfficient_of_isMinOn_weightedObj (Set.mem_univ x) hw_nn hw_pos hmin

/-- Equality of the unconstrained weak Pareto set and the Pareto-critical set (`P_w = P_c`) for
globally Fréchet-differentiable convex multiobjective problems. -/
theorem weakParetoSet_univ_eq_paretoCriticalSet_of_convex {J : E → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i)) :
    weakParetoSet Set.univ J = paretoCriticalSet J := by
  ext x
  simp only [mem_weakParetoSet_iff, mem_paretoCriticalSet_iff]
  exact isWeaklyEfficient_univ_iff_isParetoCritical_of_convex hconv
    fun i ↦ (hdiff i).differentiableAt

/-- Unconstrained Pareto-optimal decisions are Pareto critical (`P ⊆ P_c`) whenever all coordinate
objectives are Fréchet differentiable. -/
theorem paretoSet_univ_subset_paretoCriticalSet {J : E → ι → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i)) :
    paretoSet Set.univ J ⊆ paretoCriticalSet J := fun _ hx ↦
  hx.isParetoCritical fun i ↦ (hdiff i).differentiableAt

end SmoothConvexCriticality

/-! ### 5. Concrete benchmark and hypothesis-sharpness witnesses -/

section Witnesses

private lemma convexOn_univ_sub_sq (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y : ℝ ↦ (y - c) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff_sq : 0 ≤ a * (1 - a) * (u - v) ^ 2 :=
    mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith [show a * (u - c) ^ 2 + (1 - a) * (v - c) ^ 2 - (a * u + (1 - a) * v - c) ^ 2 =
      a * (1 - a) * (u - v) ^ 2 by ring]

/-- On the unbounded linear scalar objective `J x _ = x` over `ℝ`, the extended-real merit function
satisfies `meritU0 Set.univ J x = ⊤` at every `x : ℝ`, avoiding the `0` junk value of real `sSup`
when no weak Pareto optimum exists. -/
theorem meritU0_univ_linear_fin_one_eq_top (x : ℝ) :
    meritU0 Set.univ (fun (y : ℝ) (_ : Fin 1) ↦ y) x = ⊤ := by
  induction hM : meritU0 Set.univ (fun (y : ℝ) (_ : Fin 1) ↦ y) x using EReal.rec with
  | bot => exact False.elim (meritU0_ne_bot Set.univ_nonempty _ x hM)
  | coe B =>
    exfalso
    have hle := meritU0_le_coe_iff.mp hM.le (x - (B + 1)) (Set.mem_univ _)
    have hgap :
        meritStepGap (fun (y : ℝ) (_ : Fin 1) ↦ y) x (x - (B + 1)) = B + 1 := by
      simp [meritStepGap_apply]
    linarith
  | top => rfl

/-- For the convex biobjective quadratic benchmark `J x = ![x ^ 2, (x - 1) ^ 2]` on `ℝ`, weak
Pareto efficiency on `Set.univ` holds if and only if `x ∈ Set.Icc 0 1`. -/
theorem isWeaklyEfficient_univ_biobjective_quad_iff (x : ℝ) :
    IsWeaklyEfficient Set.univ (fun y : ℝ ↦ ![y ^ 2, (y - 1) ^ 2]) x ↔
      x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isWeaklyEfficient_univ_iff, Set.mem_Icc]
  refine ⟨fun hW ↦ ⟨?_, ?_⟩, fun ⟨hx0, hx1⟩ z hdom ↦ ?_⟩
  · by_contra! hx_neg
    refine hW 0 (stronglyDominates_fin_two.mpr ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith
  · by_contra! hx_gt
    refine hW 1 (stronglyDominates_fin_two.mpr ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith
  · obtain ⟨h0, h1⟩ := stronglyDominates_fin_two.mp hdom
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases le_total z x with hzx | hxz <;> nlinarith

/-- For the convex biobjective quadratic benchmark `J x = ![x ^ 2, (x - 1) ^ 2]` on `ℝ`,
`meritU0 Set.univ J x = 0` holds if and only if `x ∈ Set.Icc 0 1`. -/
theorem meritU0_univ_biobjective_quad_eq_zero_iff (x : ℝ) :
    meritU0 Set.univ (fun y : ℝ ↦ ![y ^ 2, (y - 1) ^ 2]) x = 0 ↔
      x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meritU0_univ_eq_zero_iff_isWeaklyEfficient, isWeaklyEfficient_univ_biobjective_quad_iff]

/-- The Pareto-critical set of the convex biobjective quadratic `J x = ![x ^ 2, (x - 1) ^ 2]` on `ℝ`
coincides with `Set.Icc 0 1`. -/
theorem paretoCriticalSet_biobjective_quad :
    paretoCriticalSet (fun y : ℝ ↦ ![y ^ 2, (y - 1) ^ 2]) = Set.Icc (0 : ℝ) 1 := by
  have hconv :
      ∀ i : Fin 2, ConvexOn ℝ Set.univ (fun y : ℝ ↦ (![y ^ 2, (y - 1) ^ 2] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i
    · simpa using convexOn_univ_sub_sq 0
    · simpa using convexOn_univ_sub_sq 1
  have hdiff :
      ∀ i : Fin 2, Differentiable ℝ (fun y : ℝ ↦ (![y ^ 2, (y - 1) ^ 2] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i <;> simp
  rw [← weakParetoSet_univ_eq_paretoCriticalSet_of_convex hconv hdiff]
  ext x
  simp only [mem_weakParetoSet_iff, isWeaklyEfficient_univ_biobjective_quad_iff]

/-- Non-convex cubic witness showing sharpness of convexity in
`isWeaklyEfficient_univ_iff_isParetoCritical_of_convex`: `J x _ = x ^ 3` on `ℝ` is smooth and
Pareto critical at `x = 0`, yet `0` is not weakly Pareto efficient and `meritU0 Set.univ J 0 = ⊤`.
-/
theorem exists_isParetoCritical_not_isWeaklyEfficient_nonconvex :
    ∃ (J : ℝ → Fin 1 → ℝ) (x : ℝ),
      (∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
      IsParetoCritical J x ∧
      ¬ IsWeaklyEfficient Set.univ J x ∧
      meritU0 Set.univ J x = ⊤ := by
  refine ⟨fun y _ ↦ y ^ 3, 0, fun _ ↦ by fun_prop, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, ?_⟩
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3) ((3 : ℝ) * (0 : ℝ) ^ 2) 0 :=
      hasDerivAt_pow 3 (0 : ℝ)
    have hf : fderiv ℝ (fun y : ℝ ↦ y ^ 3) 0 = 0 := by
      ext
      have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hd.hasFDerivAt.fderiv
      simp at h1 ⊢
    simp [hf]
  · rw [isWeaklyEfficient_univ_iff]
    intro hW
    refine hW (-1) fun _ ↦ ?_
    norm_num
  · induction hM : meritU0 Set.univ (fun (y : ℝ) (_ : Fin 1) ↦ y ^ 3) 0 using EReal.rec with
    | bot => exact False.elim (meritU0_ne_bot Set.univ_nonempty _ 0 hM)
    | coe B =>
      exfalso
      set R : ℝ := max 1 (|B| + 1)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hRB : |B| + 1 ≤ R := le_max_right _ _
      have hB_lt : B < R ^ 3 := by
        have hR2 : R ≤ R ^ 2 := by nlinarith
        have hR3 : R ≤ R ^ 3 := by nlinarith
        linarith [le_abs_self B]
      have hle := meritU0_le_coe_iff.mp hM.le (-R) (Set.mem_univ _)
      have hgap : meritStepGap (fun (y : ℝ) (_ : Fin 1) ↦ y ^ 3) 0 (-R) = R ^ 3 := by
        simp [meritStepGap_apply]
        ring
      linarith
    | top => rfl

end Witnesses

end Multiobjective
