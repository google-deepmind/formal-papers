/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.GeneralizedProjection.UniformConvexNorm

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Generalized Projections onto Closed Convex Sets in Banach Spaces

This module develops Alber's generalized projection operator `PaperLib.NormedSpace.generalizedProj`
onto nonempty closed convex subsets `C` of smooth, strictly convex, reflexive (and in particular,
smooth uniformly convex) real Banach spaces via minimization of the Lyapunov functional
$\phi(z, x) = \|z\|^2 - 2\langle z, Jx\rangle + \|x\|^2$.

Given a subset `C : Set E` and `x, z : E`, `PaperLib.NormedSpace.IsGeneralizedProj C x z` asserts
that `z ∈ C` and `lyapunovFunctional z x ≤ lyapunovFunctional y x` for every `y ∈ C`. On smooth,
strictly convex, reflexive real normed spaces, the generalized projection exists uniquely for every
nonempty closed convex set `C`, satisfies idempotence and the variational characterization
`z = generalizedProj C x ↔ z ∈ C ∧ ∀ y ∈ C, (dualityMap ℝ x - dualityMap ℝ z) (y - z) ≤ 0`, and
obeys Alber's Pythagorean inequality
`lyapunovFunctional y (generalizedProj C x) + lyapunovFunctional (generalizedProj C x) x ≤
  lyapunovFunctional y x`.
In real inner product spaces, `PaperLib.NormedSpace.generalizedProj C x` collapses to the metric
projection onto `C`, characterized by `⟪x - z, y - z⟫_ℝ ≤ 0` and nonexpansiveness
`‖generalizedProj C x₁ - generalizedProj C x₂‖ ≤ ‖x₁ - x₂‖`.

## Main declarations

* `PaperLib.NormedSpace.IsGeneralizedProj`, `PaperLib.NormedSpace.isGeneralizedProj_def`,
  `PaperLib.NormedSpace.isGeneralizedProj_iff`, `PaperLib.NormedSpace.IsGeneralizedProj.mem`,
  `PaperLib.NormedSpace.IsGeneralizedProj.le`, `PaperLib.NormedSpace.IsGeneralizedProj.self`:
  generalized projection predicate and basic API.
* `PaperLib.NormedSpace.generalizedProj`, `PaperLib.NormedSpace.generalizedProj_def`,
  `PaperLib.NormedSpace.generalizedProj_eq_of_not_exists`,
  `PaperLib.NormedSpace.isGeneralizedProj_generalizedProj_iff`: canonical generalized projection
  operator and choice specification.
* `PaperLib.NormedSpace.lyapunovFunctional_eq_zero_iff`,
  `PaperLib.NormedSpace.IsGeneralizedProj.subsingleton`,
  `PaperLib.NormedSpace.IsGeneralizedProj.eq_generalizedProj`,
  `PaperLib.NormedSpace.generalizedProj_eq_self`, `PaperLib.NormedSpace.generalizedProj_idem`:
  definiteness, uniqueness on convex sets, fixed-point law, and idempotence.
* `PaperLib.NormedSpace.existsUnique_isGeneralizedProj`,
  `PaperLib.NormedSpace.existsUnique_isGeneralizedProj_of_uniformConvex`,
  `PaperLib.NormedSpace.isGeneralizedProj_generalizedProj`,
  `PaperLib.NormedSpace.generalizedProj_mem`,
  `PaperLib.NormedSpace.lyapunovFunctional_generalizedProj_le`,
  `PaperLib.NormedSpace.isGeneralizedProj_generalizedProj_of_uniformConvex`,
  `PaperLib.NormedSpace.generalizedProj_mem_of_uniformConvex`,
  `PaperLib.NormedSpace.lyapunovFunctional_generalizedProj_le_of_uniformConvex`: existence and
  uniqueness of the generalized projection on closed convex nonempty subsets.
* `PaperLib.NormedSpace.isGeneralizedProj_iff_dualityMap_sub_apply_sub_le_zero`,
  `PaperLib.NormedSpace.eq_generalizedProj_iff`,
  `PaperLib.NormedSpace.eq_generalizedProj_iff_of_uniformConvex`,
  `PaperLib.NormedSpace.IsGeneralizedProj.lyapunovFunctional_add_le`,
  `PaperLib.NormedSpace.lyapunovFunctional_add_generalizedProj_le`,
  `PaperLib.NormedSpace.lyapunovFunctional_add_generalizedProj_le_of_uniformConvex`: variational
  inequality characterization and Alber's projection inequality.
* `PaperLib.InnerProductSpace.isGeneralizedProj_iff_norm_le`,
  `PaperLib.InnerProductSpace.inner_generalizedProj_le_zero`,
  `PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner`,
  `PaperLib.InnerProductSpace.norm_generalizedProj_sub_le`: Hilbert-space specializations and
  nonexpansiveness.
* `PaperLib.NormedSpace.generalizedProj_Ici_one_zero`,
  `PaperLib.NormedSpace.generalizedProj_closedBall_euclidean_fin_two`,
  `PaperLib.NormedSpace.not_exists_isGeneralizedProj_Ioo`: concrete evaluations on `ℝ` and
  `EuclideanSpace ℝ (Fin 2)` and sharpness counterexample showing closedness cannot be dropped.

## References

* Ya. I. Alber, *Metric and generalized projection operators in Banach spaces: properties and
  applications*, in *Theory and Applications of Nonlinear Operators of Accretive and Monotone Type*,
  Lecture Notes in Pure and Applied Mathematics, vol. 178, Marcel Dekker, 1996, pp. 15–50.
* S. Kamimura and W. Takahashi, *Strong convergence of a proximal-type algorithm in a Banach
  space*, SIAM J. Optim. **13** (2002), no. 3, 938–945.
* J. Li, *The generalized projection operator on reflexive Banach spaces and its applications*,
  J. Math. Anal. Appl. **306** (2005), no. 1, 55–71.
* T. Ibaraki, Y. Kimura, and W. Takahashi, *Convergence theorems for generalized projections and
  maximal monotone operators in Banach spaces*, Abstr. Appl. Anal. **2003** (2003), no. 10,
  621–629.
* I. Cioranescu, *Geometry of Banach Spaces, Duality Mappings and Nonlinear Problems*, Springer,
  1990.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, Mathematical Surveys and Monographs, vol. 49, AMS, 2013.
* Markjoe O. Uba, *A viscosity-Halpern hybrid scheme for countable families of equilibrium and
  variational inequality problems*, arXiv:2606.03088 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology
open _root_.NormedSpace

namespace PaperLib

namespace NormedSpace

/-! ### Generalized projection predicate and canonical operator -/

section Basic

variable {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]

/-- `IsGeneralizedProj C x z` asserts that `z` belongs to `C` and minimizes the Lyapunov
functional `y ↦ lyapunovFunctional y x` over `y ∈ C`. -/
def IsGeneralizedProj (C : Set E) (x z : E) : Prop :=
  z ∈ C ∧ ∀ y ∈ C, lyapunovFunctional z x ≤ lyapunovFunctional y x

/-- Defining formula for `PaperLib.NormedSpace.IsGeneralizedProj`. -/
theorem isGeneralizedProj_def (C : Set E) (x z : E) :
    IsGeneralizedProj C x z =
      (z ∈ C ∧ ∀ y ∈ C, lyapunovFunctional z x ≤ lyapunovFunctional y x) := by
  rfl

/-- Characterization of `PaperLib.NormedSpace.IsGeneralizedProj`. -/
@[grind =]
theorem isGeneralizedProj_iff {C : Set E} {x z : E} :
    IsGeneralizedProj C x z ↔
      z ∈ C ∧ ∀ y ∈ C, lyapunovFunctional z x ≤ lyapunovFunctional y x := by
  rfl

/-- A generalized projection belongs to the target set `C`. -/
theorem IsGeneralizedProj.mem {C : Set E} {x z : E} (h : IsGeneralizedProj C x z) : z ∈ C :=
  h.1

/-- A generalized projection minimizes `lyapunovFunctional · x` over the target set `C`. -/
theorem IsGeneralizedProj.le {C : Set E} {x z : E} (h : IsGeneralizedProj C x z) {y : E}
    (hy : y ∈ C) : lyapunovFunctional z x ≤ lyapunovFunctional y x :=
  h.2 y hy

/-- Every point `x ∈ C` is a generalized projection of itself onto `C`. -/
@[simp]
theorem IsGeneralizedProj.self {C : Set E} {x : E} (hx : x ∈ C) :
    IsGeneralizedProj C x x := by
  refine ⟨hx, fun y _ ↦ ?_⟩
  rw [lyapunovFunctional_self]
  exact lyapunovFunctional_nonneg y x

/-- The canonical **generalized projection** of `x` onto `C`, returning a chosen minimizer of
`y ↦ lyapunovFunctional y x` over `C` when one exists, and `0` otherwise. -/
noncomputable def generalizedProj (C : Set E) (x : E) : E :=
  by classical exact if h : ∃ z, IsGeneralizedProj C x z then h.choose else 0

/-- Defining choice formula for `PaperLib.NormedSpace.generalizedProj`. -/
theorem generalizedProj_def (C : Set E) (x : E) :
    generalizedProj C x =
      by classical exact if h : ∃ z, IsGeneralizedProj C x z then h.choose else 0 := by
  rfl

/-- Outside the existence locus, `generalizedProj` defaults to `0`. -/
theorem generalizedProj_eq_of_not_exists {C : Set E} {x : E}
    (h : ¬ ∃ z, IsGeneralizedProj C x z) : generalizedProj C x = 0 := by
  classical
  simp only [generalizedProj_def, h, ↓reduceDIte]

/-- `generalizedProj C x` is a generalized projection of `x` onto `C` if and only if at least one
generalized projection exists. -/
theorem isGeneralizedProj_generalizedProj_iff {C : Set E} {x : E} :
    IsGeneralizedProj C x (generalizedProj C x) ↔ ∃ z, IsGeneralizedProj C x z := by
  classical
  rw [generalizedProj_def]
  split_ifs with h
  · exact iff_of_true h.choose_spec h
  · exact iff_of_false (fun hz ↦ h ⟨_, hz⟩) h

end Basic

/-! ### Definiteness, uniqueness, fixed-point property, and idempotence -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- On a smooth strictly convex real normed space, `lyapunovFunctional x y = 0` if and only if
`x = y`. -/
@[simp]
theorem lyapunovFunctional_eq_zero_iff {x y : E} : lyapunovFunctional x y = 0 ↔ x = y := by
  rw [lyapunovFunctional_eq_two_mul_bregmanDist, mul_eq_zero, or_iff_right two_ne_zero,
    bregmanDist_eq_zero_iff one_lt_two]

/-- On a smooth strictly convex real normed space, the set of generalized projections of `x` onto
any convex set `C` is a subsingleton. -/
theorem IsGeneralizedProj.subsingleton {C : Set E} (hC : Convex ℝ C) (x : E) :
    {z : E | IsGeneralizedProj C x z}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  let m : E := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
  have hm_mem : m ∈ C := hC hz₁.mem hz₂.mem (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_bregmanDist_left (E := E) one_lt_two x).2
    (mem_univ z₁) (mem_univ z₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hm_lt : lyapunovFunctional m x <
      (1 / 2 : ℝ) * lyapunovFunctional z₁ x + (1 / 2 : ℝ) * lyapunovFunctional z₂ x := by
    rw [lyapunovFunctional_eq_two_mul_bregmanDist, lyapunovFunctional_eq_two_mul_bregmanDist,
      lyapunovFunctional_eq_two_mul_bregmanDist]
    dsimp only [m]
    linarith
  have h21 : lyapunovFunctional z₂ x ≤ lyapunovFunctional z₁ x := hz₂.le hz₁.mem
  have hm_ge : lyapunovFunctional z₁ x ≤ lyapunovFunctional m x := hz₁.le hm_mem
  linarith

/-- Any generalized projection `z` of `x` onto a convex set `C` equals `generalizedProj C x`. -/
theorem IsGeneralizedProj.eq_generalizedProj {C : Set E} (hC : Convex ℝ C) {x z : E}
    (hz : IsGeneralizedProj C x z) : z = generalizedProj C x :=
  IsGeneralizedProj.subsingleton hC x hz (isGeneralizedProj_generalizedProj_iff.mpr ⟨z, hz⟩)

/-- If `x ∈ C`, then `generalizedProj C x = x`, without requiring convexity of `C`. -/
@[simp]
theorem generalizedProj_eq_self {C : Set E} {x : E} (hx : x ∈ C) :
    generalizedProj C x = x := by
  have hgp : IsGeneralizedProj C x (generalizedProj C x) :=
    isGeneralizedProj_generalizedProj_iff.mpr ⟨x, IsGeneralizedProj.self hx⟩
  have hle : lyapunovFunctional (generalizedProj C x) x ≤ lyapunovFunctional x x := hgp.le hx
  rw [lyapunovFunctional_self] at hle
  exact lyapunovFunctional_eq_zero_iff.mp
    (le_antisymm hle (lyapunovFunctional_nonneg (generalizedProj C x) x))

/-- Idempotence of `generalizedProj` whenever a generalized projection exists. -/
theorem generalizedProj_idem {C : Set E} {x : E} (hex : ∃ z, IsGeneralizedProj C x z) :
    generalizedProj C (generalizedProj C x) = generalizedProj C x :=
  generalizedProj_eq_self (isGeneralizedProj_generalizedProj_iff.mpr hex).mem

end Uniqueness

/-! ### Existence and uniqueness on reflexive and uniformly convex spaces -/

section Existence

section Reflexive

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- **Existence and uniqueness of the generalized projection**: on a smooth, strictly convex,
reflexive real normed space, every nonempty closed convex subset `C` admits a unique generalized
projection `z` of any point `x : E`. -/
theorem existsUnique_isGeneralizedProj
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    ∃! z : E, IsGeneralizedProj C x z := by
  let Φ : E → ℝ := fun y ↦ lyapunovFunctional y x
  have hΦ_cont : Continuous Φ := continuous_lyapunovFunctional_left x
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := by
    have h := (convexOn_bregmanDist_left (E := E) one_lt_two x).smul (by norm_num : (0 : ℝ) ≤ 2)
    have heq : (fun y : E ↦ (2 : ℝ) • bregmanDist 2 y x) = Φ := by
      ext y
      simp only [smul_eq_mul, Φ, lyapunovFunctional_eq_two_mul_bregmanDist]
    rwa [heq] at h
  obtain ⟨y₀, hy₀⟩ := hne
  let S : Set E := C ∩ {y : E | Φ y ≤ Φ y₀}
  have hy₀S : y₀ ∈ S := ⟨hy₀, show Φ y₀ ≤ Φ y₀ from le_rfl⟩
  have hS_closed : IsClosed S := hclosed.inter (isClosed_le hΦ_cont continuous_const)
  have hS_conv : Convex ℝ S :=
    hconv.inter (by simpa only [mem_univ, true_and] using hΦ_conv.convex_le (Φ y₀))
  have hS_bdd : Bornology.IsBounded S := by
    refine (isBounded_sublevel_bregmanDist_left one_lt_two x (Φ y₀ / 2)).subset fun y hy ↦ ?_
    have hmem : Φ y ≤ Φ y₀ := hy.2
    have hmul : 2 * bregmanDist 2 y x ≤ Φ y₀ := by
      simpa only [Φ, lyapunovFunctional_eq_two_mul_bregmanDist] using hmem
    change bregmanDist 2 y x ≤ Φ y₀ / 2
    linarith
  have himg_ne : (Φ '' S).Nonempty := ⟨Φ y₀, y₀, hy₀S, rfl⟩
  have himg_bdd : BddBelow (Φ '' S) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact lyapunovFunctional_nonneg y x⟩
  let m : ℝ := sInf (Φ '' S)
  let T : ℕ → Set E := fun n ↦ S ∩ {y : E | Φ y ≤ m + 1 / ((n : ℝ) + 1)}
  have hT_ne : ∀ n : ℕ, (T n).Nonempty := fun n ↦ by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨_, ⟨y, hyS, rfl⟩, hylt⟩ := exists_lt_of_csInf_lt himg_ne hlt
    exact ⟨y, hyS, hylt.le⟩
  have hT_closed : ∀ n : ℕ, IsClosed (T n) := fun n ↦
    hS_closed.inter (isClosed_le hΦ_cont continuous_const)
  have hT_conv : ∀ n : ℕ, Convex ℝ (T n) := fun n ↦
    hS_conv.inter
      (by simpa only [mem_univ, true_and] using hΦ_conv.convex_le (m + 1 / ((n : ℝ) + 1)))
  have hT_bdd : ∀ n : ℕ, Bornology.IsBounded (T n) := fun n ↦
    hS_bdd.subset inter_subset_left
  let K : ℕ → Set (WeakSpace ℝ E) := fun n ↦ toWeakSpace ℝ E '' T n
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := fun n ↦ (hT_ne n).image _
  have hK_compact : ∀ n : ℕ, IsCompact (K n) := fun n ↦
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded h_refl
      (hT_closed n) (hT_conv n) (hT_bdd n)
  have hK_anti : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n ↦ by
    refine image_mono (inter_subset_inter_right S fun y hy ↦ ?_)
    have h1 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      omega
    exact hy.trans (add_le_add_right h1 m)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_compact 0) (fun n ↦ (hK_compact n).isClosed)
  let z : E := (toWeakSpace ℝ E).symm w
  have hz_mem : ∀ n : ℕ, z ∈ T n := fun n ↦ by
    obtain ⟨y, hy, hyw⟩ := mem_iInter.mp hw n
    have hyz : y = z := by
      dsimp only [z]
      rw [← hyw, LinearEquiv.symm_apply_apply]
    rwa [← hyz]
  have hz_le_m : Φ z ≤ m := by
    have hlim : Tendsto (fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hz_mem n).2)
  have hz_proj : IsGeneralizedProj C x z := by
    refine ⟨(hz_mem 0).1.1, fun y hy ↦ ?_⟩
    by_cases hyS : y ∈ S
    · exact hz_le_m.trans (csInf_le himg_bdd ⟨y, hyS, rfl⟩)
    · have hy_gt : Φ y₀ < Φ y := by
        by_contra hle
        push Not at hle
        exact hyS ⟨hy, hle⟩
      exact (hz_mem 0).1.2.trans hy_gt.le
  exact ⟨z, hz_proj, fun y hy ↦ IsGeneralizedProj.subsingleton hconv x hy hz_proj⟩

/-- On a smooth, strictly convex, reflexive real normed space, `generalizedProj C x` satisfies
`IsGeneralizedProj C x (generalizedProj C x)` for every nonempty closed convex set `C`. -/
theorem isGeneralizedProj_generalizedProj
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    IsGeneralizedProj C x (generalizedProj C x) := by
  obtain ⟨z, hz, _⟩ := existsUnique_isGeneralizedProj h_refl hne hclosed hconv x
  exact isGeneralizedProj_generalizedProj_iff.mpr ⟨z, hz⟩

/-- For every nonempty closed convex set `C` in a smooth, strictly convex, reflexive real normed
space, `generalizedProj C x ∈ C`. -/
theorem generalizedProj_mem
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    generalizedProj C x ∈ C :=
  (isGeneralizedProj_generalizedProj h_refl hne hclosed hconv x).mem

/-- On a smooth, strictly convex, reflexive real normed space, `generalizedProj C x` minimizes
`lyapunovFunctional · x` over any nonempty closed convex set `C`. -/
theorem lyapunovFunctional_generalizedProj_le
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E)
    {y : E} (hy : y ∈ C) :
    lyapunovFunctional (generalizedProj C x) x ≤ lyapunovFunctional y x :=
  (isGeneralizedProj_generalizedProj h_refl hne hclosed hconv x).le hy

end Reflexive

section UniformConvex

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [CompleteSpace E]
  [IsSmoothNorm E] [UniformConvexSpace E]

/-- On a smooth uniformly convex real Banach space, every nonempty closed convex set `C` admits a
unique generalized projection of any point `x : E`. -/
theorem existsUnique_isGeneralizedProj_of_uniformConvex
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    ∃! z : E, IsGeneralizedProj C x z :=
  existsUnique_isGeneralizedProj TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hne hclosed hconv x

/-- On a smooth uniformly convex real Banach space, `generalizedProj C x` satisfies
`IsGeneralizedProj C x (generalizedProj C x)` for every nonempty closed convex set `C`. -/
theorem isGeneralizedProj_generalizedProj_of_uniformConvex
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    IsGeneralizedProj C x (generalizedProj C x) :=
  isGeneralizedProj_generalizedProj TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hne hclosed hconv x

/-- On a smooth uniformly convex real Banach space, `generalizedProj C x ∈ C` for every nonempty
closed convex set `C`. -/
theorem generalizedProj_mem_of_uniformConvex
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    generalizedProj C x ∈ C :=
  generalizedProj_mem TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hne hclosed hconv x

/-- On a smooth uniformly convex real Banach space, `generalizedProj C x` minimizes
`lyapunovFunctional · x` over any nonempty closed convex set `C`. -/
theorem lyapunovFunctional_generalizedProj_le_of_uniformConvex
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E)
    {y : E} (hy : y ∈ C) :
    lyapunovFunctional (generalizedProj C x) x ≤ lyapunovFunctional y x :=
  lyapunovFunctional_generalizedProj_le
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hne hclosed hconv x hy

end UniformConvex

end Existence

/-! ### Variational characterization and Alber's projection inequality -/

section Variational

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]

/-- **Variational characterization of generalized projections**: on a smooth real seminormed space,
for any convex set `C`, `z` minimizes `lyapunovFunctional · x` over `C` if and only if `z ∈ C` and
`(dualityMap ℝ x - dualityMap ℝ z) (y - z) ≤ 0` for all `y ∈ C`. -/
theorem isGeneralizedProj_iff_dualityMap_sub_apply_sub_le_zero
    {C : Set E} (hC : Convex ℝ C) {x z : E} :
    IsGeneralizedProj C x z ↔
      z ∈ C ∧ ∀ y ∈ C, (dualityMap ℝ x - dualityMap ℝ z) (y - z) ≤ 0 := by
  constructor
  · intro hz
    refine ⟨hz.mem, fun y hy ↦ ?_⟩
    have hderiv := hasDerivAt_bregmanDist_left_add_smul (E := E) one_lt_two z x (y - z)
    have hslope : Tendsto
        (fun t : ℝ ↦ (bregmanDist 2 (z + t • (y - z)) x - bregmanDist 2 z x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ((dualityMap ℝ z - dualityMap ℝ x) (y - z))) := by
      have h0 := hderiv.tendsto_slope_zero_right
      simp only [dualityMapP_two] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      simp [div_eq_inv_mul]
    have hnonneg : 0 ≤ (dualityMap ℝ z - dualityMap ℝ x) (y - z) := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : z + t • (y - z) ∈ C := by
        have hcomb : z + t • (y - z) = (1 - t) • z + t • y := by
          rw [smul_sub, sub_smul, one_smul]
          abel
        rw [hcomb]
        exact hC hz.mem hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hle := hz.le hmem
      rw [lyapunovFunctional_eq_two_mul_bregmanDist,
        lyapunovFunctional_eq_two_mul_bregmanDist] at hle
      exact div_nonneg (by linarith) ht.1.le
    have hneg : (dualityMap ℝ x - dualityMap ℝ z) (y - z) =
        -((dualityMap ℝ z - dualityMap ℝ x) (y - z)) := by
      simp only [sub_apply]
      ring
    linarith
  · rintro ⟨hz, hineq⟩
    refine ⟨hz, fun y hy ↦ ?_⟩
    have h3 := lyapunovFunctional_three_point y z x
    have hphi_nn : 0 ≤ lyapunovFunctional y z := lyapunovFunctional_nonneg y z
    have hvar := hineq y hy
    linarith

/-- **Alber's projection inequality** (general form): if `z` is a generalized projection of `x` onto
a convex set `C`, then
`lyapunovFunctional y z + lyapunovFunctional z x ≤ lyapunovFunctional y x` for every `y ∈ C`. -/
theorem IsGeneralizedProj.lyapunovFunctional_add_le
    {C : Set E} (hC : Convex ℝ C) {x z : E} (hz : IsGeneralizedProj C x z) {y : E} (hy : y ∈ C) :
    lyapunovFunctional y z + lyapunovFunctional z x ≤ lyapunovFunctional y x := by
  have hvar := ((isGeneralizedProj_iff_dualityMap_sub_apply_sub_le_zero hC).mp hz).2 y hy
  have h3 := lyapunovFunctional_three_point y z x
  linarith

end Seminormed

section Reflexive

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- **Variational characterization of `generalizedProj`**: on a smooth, strictly convex, reflexive
real normed space, for any nonempty closed convex set `C`, `z = generalizedProj C x` if and only if
`z ∈ C` and `(dualityMap ℝ x - dualityMap ℝ z) (y - z) ≤ 0` for all `y ∈ C`. -/
theorem eq_generalizedProj_iff
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {x z : E} :
    z = generalizedProj C x ↔
      z ∈ C ∧ ∀ y ∈ C, (dualityMap ℝ x - dualityMap ℝ z) (y - z) ≤ 0 := by
  rw [← isGeneralizedProj_iff_dualityMap_sub_apply_sub_le_zero hconv]
  constructor
  · rintro rfl
    exact isGeneralizedProj_generalizedProj h_refl hne hclosed hconv x
  · intro hz
    exact hz.eq_generalizedProj hconv

/-- **Alber's projection inequality**: on a smooth, strictly convex, reflexive real normed space,
for any nonempty closed convex set `C` and any `y ∈ C`,
`lyapunovFunctional y (generalizedProj C x) + lyapunovFunctional (generalizedProj C x) x ≤
  lyapunovFunctional y x`. -/
theorem lyapunovFunctional_add_generalizedProj_le
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (x : E) {y : E} (hy : y ∈ C) :
    lyapunovFunctional y (generalizedProj C x) + lyapunovFunctional (generalizedProj C x) x ≤
      lyapunovFunctional y x :=
  (isGeneralizedProj_generalizedProj h_refl hne hclosed hconv x).lyapunovFunctional_add_le hconv hy

end Reflexive

section UniformConvex

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [CompleteSpace E]
  [IsSmoothNorm E] [UniformConvexSpace E]

/-- **Variational characterization of `generalizedProj`** on a smooth uniformly convex real Banach
space. -/
theorem eq_generalizedProj_iff_of_uniformConvex
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {x z : E} :
    z = generalizedProj C x ↔
      z ∈ C ∧ ∀ y ∈ C, (dualityMap ℝ x - dualityMap ℝ z) (y - z) ≤ 0 :=
  eq_generalizedProj_iff TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hne hclosed hconv

/-- **Alber's projection inequality** on a smooth uniformly convex real Banach space: for every
nonempty closed convex set `C` and `y ∈ C`,
`lyapunovFunctional y (generalizedProj C x) + lyapunovFunctional (generalizedProj C x) x ≤
  lyapunovFunctional y x`. -/
theorem lyapunovFunctional_add_generalizedProj_le_of_uniformConvex
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (x : E) {y : E} (hy : y ∈ C) :
    lyapunovFunctional y (generalizedProj C x) + lyapunovFunctional (generalizedProj C x) x ≤
      lyapunovFunctional y x :=
  lyapunovFunctional_add_generalizedProj_le
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hne hclosed hconv x hy

end UniformConvex

end Variational

end NormedSpace

/-! ### Inner product space specializations -/

namespace InnerProductSpace

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [_root_.InnerProductSpace ℝ H]

/-- In a real inner product space, `IsGeneralizedProj C x z` holds if and only if `z ∈ C` and `z`
is a metric best approximation to `x` from `C`. -/
theorem isGeneralizedProj_iff_norm_le {C : Set H} {x z : H} :
    NormedSpace.IsGeneralizedProj C x z ↔ z ∈ C ∧ ∀ y ∈ C, ‖x - z‖ ≤ ‖x - y‖ := by
  rw [NormedSpace.isGeneralizedProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [lyapunovFunctional_eq, lyapunovFunctional_eq, norm_sub_rev z x, norm_sub_rev y x]
  constructor
  · intro hsq
    calc
      ‖x - z‖ = √(‖x - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖x - y‖ := Real.sqrt_sq (norm_nonneg _)
  · intro hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end Seminormed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [_root_.InnerProductSpace ℝ H] [CompleteSpace H]

private lemma dualityMap_sub_apply_eq_inner (u v w : H) :
    (_root_.NormedSpace.dualityMap ℝ u - _root_.NormedSpace.dualityMap ℝ v) w = ⟪u - v, w⟫_ℝ := by
  rw [sub_apply, ← _root_.NormedSpace.dualityMapP_two,
    ← _root_.NormedSpace.dualityMapP_two, _root_.InnerProductSpace.dualityMapP_two_eq_toDual,
    _root_.InnerProductSpace.dualityMapP_two_eq_toDual,
    _root_.InnerProductSpace.toDual_apply_apply,
    _root_.InnerProductSpace.toDual_apply_apply, inner_sub_left]

/-- In a real Hilbert space, for any nonempty closed convex set `C`, the generalized projection
satisfies the obtuse-angle condition `⟪x - generalizedProj C x, y - generalizedProj C x⟫_ℝ ≤ 0`
for all `y ∈ C`. -/
theorem inner_generalizedProj_le_zero {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ⟪x - NormedSpace.generalizedProj C x, y - NormedSpace.generalizedProj C x⟫_ℝ ≤ 0 := by
  have hgp := NormedSpace.isGeneralizedProj_generalizedProj_of_uniformConvex hne hclosed hconv x
  have hvar := ((NormedSpace.isGeneralizedProj_iff_dualityMap_sub_apply_sub_le_zero hconv).mp hgp).2
    y hy
  rwa [dualityMap_sub_apply_eq_inner] at hvar

/-- In a real Hilbert space, for any nonempty closed convex set `C`, `z = generalizedProj C x` if
and only if `z ∈ C` and `⟪x - z, y - z⟫_ℝ ≤ 0` for all `y ∈ C`. -/
theorem eq_generalizedProj_iff_inner {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x z : H} :
    z = NormedSpace.generalizedProj C x ↔ z ∈ C ∧ ∀ y ∈ C, ⟪x - z, y - z⟫_ℝ ≤ 0 := by
  rw [NormedSpace.eq_generalizedProj_iff_of_uniformConvex hne hclosed hconv]
  simp only [dualityMap_sub_apply_eq_inner]

/-- In a real Hilbert space, `PaperLib.NormedSpace.generalizedProj C` is nonexpansive
(`1`-Lipschitz) on every nonempty closed convex set `C`. -/
theorem norm_generalizedProj_sub_le {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x₁ x₂ : H) :
    ‖NormedSpace.generalizedProj C x₁ - NormedSpace.generalizedProj C x₂‖ ≤ ‖x₁ - x₂‖ := by
  let p₁ : H := NormedSpace.generalizedProj C x₁
  let p₂ : H := NormedSpace.generalizedProj C x₂
  have hp₁ : p₁ ∈ C := NormedSpace.generalizedProj_mem_of_uniformConvex hne hclosed hconv x₁
  have hp₂ : p₂ ∈ C := NormedSpace.generalizedProj_mem_of_uniformConvex hne hclosed hconv x₂
  have h1 := inner_generalizedProj_le_zero hne hclosed hconv x₁ hp₂
  have h2 := inner_generalizedProj_le_zero hne hclosed hconv x₂ hp₁
  have hid : ⟪x₁ - p₁, p₂ - p₁⟫_ℝ + ⟪x₂ - p₂, p₁ - p₂⟫_ℝ =
      ‖p₁ - p₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫_ℝ := by
    have hneg : p₂ - p₁ = -(p₁ - p₂) := (neg_sub p₁ p₂).symm
    have hsub : (x₂ - p₂) - (x₁ - p₁) = (p₁ - p₂) - (x₁ - x₂) := by abel
    rw [hneg, inner_neg_right, add_comm, ← sub_eq_add_neg, ← inner_sub_left, hsub, inner_sub_left,
      real_inner_self_eq_norm_sq]
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ := by
    have hcs : ⟪x₁ - x₂, p₁ - p₂⟫_ℝ ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ := real_inner_le_norm _ _
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (p₁ - p₂)) with hp0 | hp_pos
  · rw [← hp0]
    exact norm_nonneg _
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hp_pos

end Hilbert

end InnerProductSpace

/-! ### Positive evaluations and non-closedness sharpness witness -/

namespace NormedSpace

/-- Positive evaluation on `ℝ`: the generalized projection of `0` onto `[1, ∞)` equals `1`. -/
theorem generalizedProj_Ici_one_zero : generalizedProj (Set.Ici (1 : ℝ)) 0 = 1 := by
  symm
  refine (eq_generalizedProj_iff_of_uniformConvex ⟨1, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici
    (convex_Ici 1)).mpr ⟨Set.mem_Ici.mpr le_rfl, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := hy
  change (dualityMap ℝ (0 : ℝ) - dualityMap ℝ (1 : ℝ)) (y - 1) ≤ 0
  rw [InnerProductSpace.dualityMap_sub_apply_eq_inner]
  simp only [zero_sub, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  linarith

/-- Positive evaluation on `EuclideanSpace ℝ (Fin 2)`: the generalized projection of `(2, 0)` onto
the closed unit ball equals `(1, 0)`. -/
theorem generalizedProj_closedBall_euclidean_fin_two :
    generalizedProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace.single (0 : Fin 2) 2) =
      EuclideanSpace.single (0 : Fin 2) 1 := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 2
  let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hz_norm : ‖z‖ = 1 := by
    simp [z]
  have hxz : x - z = z := by
    ext i
    fin_cases i <;> simp [x, z]
    norm_num
  symm
  refine (InnerProductSpace.eq_generalizedProj_iff_inner ⟨0, by simp⟩
    Metric.isClosed_closedBall (convex_closedBall 0 1)).mpr ⟨?_, fun y hy ↦ ?_⟩
  · simp
  · rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [hxz, inner_sub_right, real_inner_self_eq_norm_sq, hz_norm, one_pow]
    have hzy : ⟪z, y⟫_ℝ ≤ 1 := by
      calc
        ⟪z, y⟫_ℝ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
        _ ≤ 1 * 1 := mul_le_mul hz_norm.le hy (norm_nonneg y) zero_le_one
        _ = 1 := one_mul 1
    linarith

/-- Sharpness witness for closedness of `C`: the nonempty convex open interval `(0, 1) ⊆ ℝ`
admits no generalized projection of `2`. -/
theorem not_exists_isGeneralizedProj_Ioo :
    ¬ ∃ z : ℝ, IsGeneralizedProj (Set.Ioo (0 : ℝ) 1) 2 z := by
  rintro ⟨z, hz⟩
  have hz0 : 0 < z := hz.mem.1
  have hz1 : z < 1 := hz.mem.2
  let y : ℝ := (z + 1) / 2
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [y]
    exact ⟨by linarith, by linarith⟩
  have hle := hz.le hy
  rw [lyapunovFunctional_real, lyapunovFunctional_real] at hle
  have hlt : (y - 2) ^ 2 < (z - 2) ^ 2 := by
    dsimp only [y]
    nlinarith
  linarith

end NormedSpace

end PaperLib
