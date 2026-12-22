module

public import PaperLib.Analysis.Normed.LipschitzFreeP.PMetricSpace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# `p`-Convex Sets, `p`-Convex Hulls, and the Finite-Dimensional `p`-Carathéodory Ball Formula

This module develops the theory of `p`-convex sets and `p`-convex hulls (`0 < p ≤ 1`) in real
vector spaces and `p`-normed / `p`-Banach spaces:
1. **`p`-convex sets** (`PaperLib.Convex.IsPConvex`): subsets `A : Set X` closed under
   combinations `a • x + b • y` with `x, y ∈ A`, `a, b ≥ 0`, and `a ^ p + b ^ p = 1`, together with
   closure under intersections, linear images and preimages, radial contraction `a • x ∈ A`
   (`0 ≤ a ≤ 1`) when `0 ∈ A`, equivalence with `Convex ℝ A` at `p = 1`, exponent monotonicity
   when `0 ∈ A`, and inductive finite-sum closure (`IsPConvex.sum_smul_mem`,
   `IsPConvex.sum_smul_mem_of_le_one`).
2. **`p`-convex hulls** (`PaperLib.Convex.pConvexHull`): the smallest `p`-convex superset
   `⋂₀ {B | A ⊆ B ∧ IsPConvex p B}`, its closure-operator calculus (`subset_pConvexHull`,
   `isPConvex_pConvexHull`, `pConvexHull_min`, `pConvexHull_mono`, `pConvexHull_idem`,
   `pConvexHull_eq_self_iff_isPConvex`), linear-map functoriality, symmetry and `0 ∈ pConvexHull`
   for nonempty symmetric sets (`zero_mem_pConvexHull_of_symmetric_nonempty`), explicit finite-sum
   characterizations (`mem_pConvexHull_iff_exists_fin`, `mem_pConvexHull_iff_exists_finset`), and
   the equivalence between `p`-convex and absolutely `p`-convex hulls on nonempty symmetric sets
   (`mem_pConvexHull_iff_abs_of_symmetric_nonempty`).
3. **Closed and open ball `p`-convexity**
   (`PaperLib.Convex.isPConvex_closedBall_of_isPSubadditiveNorm`,
   `PaperLib.Convex.isPConvex_closedBall`, `PaperLib.Convex.isPConvex_ball`).
4. **Unit-sphere `p`-Carathéodory theorem and finite-dimensional `p`-convex-hull ball formula**:
   every norm-`1` point in `pConvexHull p Z` (`Z ⊆ {‖·‖ ≤ 1}`) is a `p`-convex combination of a
   linearly independent finite subset `F ⊆ Z`
   (`exists_linearIndependent_mem_pConvexHull_of_norm_eq_one`), and on any finite-dimensional real
   vector space with a faithful `ℝ`-homogeneous `p`-subadditive norm where
   `pConvexHull p Z = {y | ‖y‖ ≤ 1}`, every vector `x` attains its `p`-norm on an algebraic basis
   drawn from `Z` (`exists_basis_norm_rpow_eq_sum`, `isLeast_basis_norm_rpow`,
   `norm_rpow_eq_sInf_basis`, `isLeast_basis_norm`, `norm_eq_sInf_basis`).
5. **Positive and negative `[Nontrivial]` witnesses**: `[-1, 1]` and `{-1, 1}` in `ℝ`, failure of
   `p`-convexity on nonzero singletons for `0 < p < 1`, non-convexity (`p = 1`) vs `(1/2)`-convexity
   of the closed unit ball of `EllHalfTwo` ($\ell^{1/2}_2$), and exact evaluation
   `pConvexHull (1 / 2) {e₁, -e₁, e₂, -e₂} = {y : EllHalfTwo | ‖y‖ ≤ 1}` instantiating the basis
   infimum formula on a genuine non-normable `(1/2)`-Banach space.

## Main definitions

* `PaperLib.Convex.IsPConvex`
* `PaperLib.Convex.pConvexHull`
* `PaperLib.NormedSpace.EllHalfTwo.linearEquivProd`
* `PaperLib.Convex.ellHalfTwoCross`

## Main results

* `PaperLib.Convex.isPConvex_def`, `PaperLib.Convex.isPConvex_iff`,
  `PaperLib.Convex.IsPConvex.empty`, `PaperLib.Convex.IsPConvex.univ`,
  `PaperLib.Convex.IsPConvex.singleton_zero`, `PaperLib.Convex.IsPConvex.inter`,
  `PaperLib.Convex.IsPConvex.sInter`, `PaperLib.Convex.IsPConvex.iInter`,
  `PaperLib.Convex.IsPConvex.linear_image`, `PaperLib.Convex.IsPConvex.linear_preimage`,
  `PaperLib.Convex.isPConvex_submodule`, `PaperLib.Convex.isPConvex_one_iff_convex`,
  `PaperLib.Convex.IsPConvex.smul_mem_of_zero_mem`, `PaperLib.Convex.IsPConvex.sum_smul_mem`,
  `PaperLib.Convex.IsPConvex.sum_smul_mem_of_le_one`,
  `PaperLib.Convex.IsPConvex.mono_of_zero_mem`
* `PaperLib.Convex.pConvexHull_def`, `PaperLib.Convex.mem_pConvexHull_iff`,
  `PaperLib.Convex.subset_pConvexHull`, `PaperLib.Convex.isPConvex_pConvexHull`,
  `PaperLib.Convex.pConvexHull_min`, `PaperLib.Convex.pConvexHull_mono`,
  `PaperLib.Convex.pConvexHull_idem`, `PaperLib.Convex.IsPConvex.pConvexHull_eq`,
  `PaperLib.Convex.pConvexHull_eq_self_iff_isPConvex`,
  `PaperLib.Convex.pConvexHull_one_eq_convexHull`, `PaperLib.Convex.pConvexHull_subset_span`,
  `PaperLib.Convex.linear_image_pConvexHull`,
  `PaperLib.Convex.neg_mem_pConvexHull_of_symmetric`,
  `PaperLib.Convex.zero_mem_pConvexHull_of_symmetric_nonempty`,
  `PaperLib.Convex.mem_pConvexHull_iff_exists_fin`,
  `PaperLib.Convex.mem_pConvexHull_iff_exists_finset`,
  `PaperLib.Convex.mem_pConvexHull_iff_exists_finset_subset_of_zero_mem`,
  `PaperLib.Convex.mem_pConvexHull_iff_abs_of_symmetric_nonempty`,
  `PaperLib.Convex.mem_pConvexHull_iff_abs_of_symmetric_of_zero_mem`
* `PaperLib.Convex.isPConvex_closedBall_of_isPSubadditiveNorm`,
  `PaperLib.Convex.isPConvex_closedBall`,
  `PaperLib.Convex.isPConvex_ball_of_isPSubadditiveNorm`, `PaperLib.Convex.isPConvex_ball`
* `PaperLib.Convex.exists_linearIndependent_of_mem_pConvexHull_of_norm_eq_one`,
  `PaperLib.Convex.exists_linearIndependent_mem_pConvexHull_of_norm_eq_one`,
  `PaperLib.NormedSpace.IsPBanachSpace.exists_linearIndependent_mem_pConvexHull_of_norm_eq_one`,
  `PaperLib.Convex.span_eq_top_of_pConvexHull_eq_closedUnitBall`,
  `PaperLib.Convex.norm_rpow_le_sum_of_basis_subset`,
  `PaperLib.Convex.exists_basis_norm_rpow_eq_sum`,
  `PaperLib.NormedSpace.IsPBanachSpace.exists_basis_norm_rpow_eq_sum`,
  `PaperLib.Convex.isLeast_basis_norm_rpow`, `PaperLib.Convex.norm_rpow_eq_sInf_basis`,
  `PaperLib.NormedSpace.IsPBanachSpace.norm_rpow_eq_sInf_basis`,
  `PaperLib.Convex.isLeast_basis_norm`, `PaperLib.Convex.norm_eq_sInf_basis`,
  `PaperLib.NormedSpace.IsPBanachSpace.norm_eq_sInf_basis`
* `PaperLib.Convex.isPConvex_Icc_real`, `PaperLib.Convex.pConvexHull_pair_real`,
  `PaperLib.Convex.not_isPConvex_singleton_of_lt_one`,
  `PaperLib.Convex.not_isPConvex_singleton_one_real`,
  `PaperLib.NormedSpace.EllHalfTwo.finrank_eq_two`,
  `PaperLib.Convex.isPConvex_closedBall_ellHalfTwo`,
  `PaperLib.Convex.not_isPConvex_one_closedUnitBall_ellHalfTwo`,
  `PaperLib.Convex.not_convex_closedUnitBall_ellHalfTwo`,
  `PaperLib.Convex.pConvexHull_half_ellHalfTwoCross`,
  `PaperLib.Convex.pConvexHull_half_ssubset_pConvexHull_one_ellHalfTwoCross`,
  `PaperLib.Convex.norm_eq_sInf_basis_ellHalfTwo`

## References

* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Lipschitz free p-spaces for 0 < p < 1*,
  Israel J. Math. **240** (2020), no. 1, 65–98, DOI `10.1007/s11856-020-2061-5`.
* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Embeddability of `ℓ_p` and bases in
  Lipschitz free p-spaces for `0 < p ≤ 1`*, J. Funct. Anal. **278** (2020), no. 4, 108354,
  DOI `10.1016/j.jfa.2019.108354`.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
* Marek Cúth, Tomáš Raunig, *Canonical embedding of Lipschitz-free $p$-spaces*, arXiv:2311.02920
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set

/-! ### 1. `p`-Convex Sets (`PaperLib.Convex.IsPConvex`) -/

namespace PaperLib.Convex

section IsPConvex

/-- A subset `A` of a real vector space `X` is *`p`-convex* (`p : ℝ`) if `a • x + b • y ∈ A`
whenever `x ∈ A`, `y ∈ A`, `0 ≤ a`, `0 ≤ b`, and `a ^ p + b ^ p = 1`. -/
def IsPConvex (p : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ p + b ^ p = 1 → a • x + b • y ∈ A

theorem isPConvex_def (p : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X) :
    IsPConvex p A =
      (∀ x ∈ A, ∀ y ∈ A, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ p + b ^ p = 1 → a • x + b • y ∈ A) := by
  rfl

@[grind =]
theorem isPConvex_iff {p : ℝ} {X : Type*} [AddCommGroup X] [Module ℝ X] {A : Set X} :
    IsPConvex p A ↔
      ∀ x ∈ A, ∀ y ∈ A, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ p + b ^ p = 1 → a • x + b • y ∈ A := by
  rfl

variable {p q : ℝ} {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Binary `p`-convex combination closure for `IsPConvex p A`. -/
theorem IsPConvex.add_smul_mem {A : Set X} (hA : IsPConvex p A) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ p + b ^ p = 1) :
    a • x + b • y ∈ A :=
  hA x hx y hy ha hb hab

/-- The empty set is `p`-convex for every `p : ℝ`. -/
theorem IsPConvex.empty (p : ℝ) : IsPConvex p (∅ : Set X) := fun _ hx ↦ False.elim hx

/-- The ambient space `Set.univ` is `p`-convex for every `p : ℝ`. -/
theorem IsPConvex.univ (p : ℝ) : IsPConvex p (Set.univ : Set X) := fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- The origin singleton `{0}` is `p`-convex for every `p : ℝ`. -/
theorem IsPConvex.singleton_zero (p : ℝ) : IsPConvex p ({(0 : X)} : Set X) := by
  rintro x rfl y rfl a b _ _ _; simp

/-- Binary intersection of `p`-convex sets is `p`-convex. -/
theorem IsPConvex.inter {A B : Set X} (hA : IsPConvex p A) (hB : IsPConvex p B) :
    IsPConvex p (A ∩ B) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨hA.add_smul_mem hx.1 hy.1 ha hb hab,
    hB.add_smul_mem hx.2 hy.2 ha hb hab⟩

/-- Arbitrary set-family intersection `⋂₀ S` of `p`-convex sets is `p`-convex. -/
theorem IsPConvex.sInter {S : Set (Set X)} (hS : ∀ B ∈ S, IsPConvex p B) : IsPConvex p (⋂₀ S) :=
  fun _ hx _ hy _ _ ha hb hab B hB ↦ (hS B hB).add_smul_mem (hx B hB) (hy B hB) ha hb hab

/-- Arbitrary indexed intersection `⋂ i, f i` of `p`-convex sets is `p`-convex. -/
theorem IsPConvex.iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsPConvex p (f i)) :
    IsPConvex p (⋂ i, f i) :=
  sInter_range f ▸ IsPConvex.sInter (forall_mem_range.mpr hf)

/-- The image of a `p`-convex set under an `ℝ`-linear map is `p`-convex. -/
theorem IsPConvex.linear_image {A : Set X} (hA : IsPConvex p A) (f : X →ₗ[ℝ] Y) :
    IsPConvex p (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hA.add_smul_mem hx hy ha hb hab, by simp⟩

/-- The preimage of a `p`-convex set under an `ℝ`-linear map is `p`-convex. -/
theorem IsPConvex.linear_preimage {B : Set Y} (hB : IsPConvex p B) (f : X →ₗ[ℝ] Y) :
    IsPConvex p (f ⁻¹' B) := fun x hx y hy a b ha hb hab ↦ by
  change f (a • x + b • y) ∈ B
  rw [map_add, map_smul, map_smul]; exact hB.add_smul_mem hx hy ha hb hab

/-- Every `ℝ`-submodule `M : Submodule ℝ X` is `p`-convex for every `p : ℝ`. -/
theorem isPConvex_submodule (M : Submodule ℝ X) (p : ℝ) : IsPConvex p (M : Set X) :=
  fun _ hx _ hy a b _ _ _ ↦ M.add_mem (M.smul_mem a hx) (M.smul_mem b hy)

/-- At `p = 1`, `IsPConvex 1 A` coincides with ordinary convexity `Convex ℝ A`. -/
theorem isPConvex_one_iff_convex {A : Set X} : IsPConvex 1 A ↔ Convex ℝ A := by
  rw [isPConvex_iff, convex_iff_add_mem]; simp_rw [Real.rpow_one]

/-- Radial contraction into `0`: if `A` is `p`-convex with `0 < p` and `0 ∈ A`, then for every
`0 ≤ a ≤ 1` and `x ∈ A` one has `a • x ∈ A` (via `b = (1 - a ^ p) ^ (1 / p)`). -/
theorem IsPConvex.smul_mem_of_zero_mem {A : Set X} (hA : IsPConvex p A) (hp : 0 < p)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h0 : (0 : X) ∈ A) {x : X} (hx : x ∈ A) :
    a • x ∈ A := by
  have h1sub : 0 ≤ 1 - a ^ p :=
    sub_nonneg.mpr ((Real.rpow_le_rpow ha0 ha1 hp.le).trans_eq (Real.one_rpow p))
  let b : ℝ := (1 - a ^ p) ^ (1 / p)
  have hab : a ^ p + b ^ p = 1 := by
    dsimp only [b]
    rw [← Real.rpow_mul h1sub, one_div_mul_cancel hp.ne', Real.rpow_one, add_sub_cancel]
  simpa only [smul_zero, add_zero] using
    hA.add_smul_mem hx h0 ha0 (Real.rpow_nonneg h1sub (1 / p)) hab

/-- Inductive finite-sum `p`-convexity: if `A` is `p`-convex with `0 < p`, `x i ∈ A` and
`0 ≤ a i` for all `i ∈ s`, and `∑ i ∈ s, a i ^ p = 1`, then `∑ i ∈ s, a i • x i ∈ A`. -/
theorem IsPConvex.sum_smul_mem {ι : Type*} {A : Set X} (hA : IsPConvex p A) (hp : 0 < p)
    {s : Finset ι} {a : ι → ℝ} {x : ι → X} (hx : ∀ i ∈ s, x i ∈ A)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ^ p = 1) :
    ∑ i ∈ s, a i • x i ∈ A := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp only [Finset.sum_empty] at hsum; exact absurd hsum zero_ne_one
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt] at hsum ⊢
    have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    have hxj : x j ∈ A := hx j (Finset.mem_insert_self j t)
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hxt : ∀ i ∈ t, x i ∈ A := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    set S : ℝ := ∑ i ∈ t, a i ^ p
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hat i hi) p) with
      hS0 | hS_pos
    · have hai0 : ∀ i ∈ t, a i = 0 := fun i hi ↦
        (Real.rpow_eq_zero (hat i hi) hp.ne').mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ Real.rpow_nonneg (hat k hk) p)).mp
            hS0.symm i hi)
      have haj1 : a j = 1 := by
        have h1 : (a j ^ p) ^ (1 / p) = (1 : ℝ) ^ (1 / p) := by rw [show a j ^ p = 1 by linarith]
        rwa [← Real.rpow_mul haj, mul_one_div_cancel hp.ne', Real.rpow_one, Real.one_rpow] at h1
      rw [haj1, one_smul, Finset.sum_eq_zero fun i hi ↦ by rw [hai0 i hi, zero_smul], add_zero]
      exact hxj
    · let b : ℝ := S ^ (1 / p)
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hS_pos (1 / p)
      have hb_p : b ^ p = S := by
        dsimp only [b]; rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      let a' : ι → ℝ := fun i ↦ a i / b
      have ha'_sum : ∑ i ∈ t, a' i ^ p = 1 := by
        have hcongr : ∑ i ∈ t, a' i ^ p = S / S := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [a']; rw [Real.div_rpow (hat i hi) hb_pos.le, hb_p]
        rw [hcongr, div_self hS_pos.ne']
      have hy_mem : ∑ i ∈ t, a' i • x i ∈ A :=
        ih hxt (fun i hi ↦ div_nonneg (hat i hi) hb_pos.le) ha'_sum
      have hcomb := hA.add_smul_mem hxj hy_mem haj hb_pos.le (by rw [hb_p]; exact hsum)
      have hscale : b • ∑ i ∈ t, a' i • x i = ∑ i ∈ t, a i • x i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [a']; rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']
      rwa [hscale] at hcomb

/-- Sub-unit finite-sum `p`-convexity when `0 ∈ A`: if `A` is `p`-convex with `0 < p`, `0 ∈ A`,
`x i ∈ A` and `0 ≤ a i` for all `i ∈ s`, and `∑ i ∈ s, a i ^ p ≤ 1`, then
`∑ i ∈ s, a i • x i ∈ A`. -/
theorem IsPConvex.sum_smul_mem_of_le_one {ι : Type*} {A : Set X} (hA : IsPConvex p A)
    (hp : 0 < p) (h0 : (0 : X) ∈ A) {s : Finset ι} {a : ι → ℝ} {x : ι → X}
    (hx : ∀ i ∈ s, x i ∈ A) (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ^ p ≤ 1) :
    ∑ i ∈ s, a i • x i ∈ A := by
  set S : ℝ := ∑ i ∈ s, a i ^ p
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p) with
    hS0 | hS_pos
  · have hai0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      (Real.rpow_eq_zero (ha i hi) hp.ne').mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ Real.rpow_nonneg (ha k hk) p)).mp
          hS0.symm i hi)
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hai0 i hi, zero_smul]]; exact h0
  · let c : ℝ := S ^ (1 / p)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hS_pos (1 / p)
    have hc_le : c ≤ 1 :=
      (Real.rpow_le_rpow hS_pos.le hsum (one_div_pos.mpr hp).le).trans_eq (Real.one_rpow _)
    have hc_p : c ^ p = S := by
      dsimp only [c]; rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    let a' : ι → ℝ := fun i ↦ a i / c
    have ha'_sum : ∑ i ∈ s, a' i ^ p = 1 := by
      have hcongr : ∑ i ∈ s, a' i ^ p = S / S := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [a']; rw [Real.div_rpow (ha i hi) hc_pos.le, hc_p]
      rw [hcongr, div_self hS_pos.ne']
    have hc_mem := hA.smul_mem_of_zero_mem hp hc_pos.le hc_le h0
      (hA.sum_smul_mem hp hx (fun i hi ↦ div_nonneg (ha i hi) hc_pos.le) ha'_sum)
    have hscale : c • ∑ i ∈ s, a' i • x i = ∑ i ∈ s, a i • x i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [a']; rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']
    rwa [hscale] at hc_mem

/-- Exponent monotonicity for `p`-convex sets containing `0`: if `0 < p ≤ q`, `0 ∈ A`, and
`IsPConvex q A`, then `IsPConvex p A`. -/
theorem IsPConvex.mono_of_zero_mem {A : Set X} (hp : 0 < p) (hpq : p ≤ q)
    (h0 : (0 : X) ∈ A) (hA : IsPConvex q A) : IsPConvex p A := by
  intro x hx y hy a b ha hb hab
  have ha1 : a ≤ 1 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg ha p)
      (by linarith [Real.rpow_nonneg hb p] : a ^ p ≤ 1) (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one, Real.one_rpow] at h
  have hb1 : b ≤ 1 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hb p)
      (by linarith [Real.rpow_nonneg ha p] : b ^ p ≤ 1) (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul hb, mul_one_div_cancel hp.ne', Real.rpow_one, Real.one_rpow] at h
  have haq : a ^ q ≤ a ^ p := Real.rpow_le_rpow_of_exponent_ge' ha ha1 hp.le hpq
  have hbq : b ^ q ≤ b ^ p := Real.rpow_le_rpow_of_exponent_ge' hb hb1 hp.le hpq
  have hmem := hA.sum_smul_mem_of_le_one (hp.trans_le hpq) h0
    (s := (Finset.univ : Finset (Fin 2))) (a := ![a, b]) (x := ![x, y])
    (by intro i _; fin_cases i <;> assumption)
    (by intro i _; fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_two]; dsimp; linarith)
  simpa [Fin.sum_univ_two] using hmem

end IsPConvex

/-! ### 2. `p`-Convex Hull (`PaperLib.Convex.pConvexHull`) -/

section PConvexHull

/-- The *`p`-convex hull* of a subset `A` of a real vector space `X`, defined as the intersection
of all `p`-convex sets containing `A`. -/
def pConvexHull (p : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X) : Set X :=
  ⋂₀ {B : Set X | A ⊆ B ∧ IsPConvex p B}

theorem pConvexHull_def (p : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X) :
    pConvexHull p A = ⋂₀ {B : Set X | A ⊆ B ∧ IsPConvex p B} := by rfl

variable {p : ℝ} {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Membership in `pConvexHull p A` holds iff the point belongs to every `p`-convex superset of `A`.
-/
theorem mem_pConvexHull_iff {A : Set X} {x : X} :
    x ∈ pConvexHull p A ↔ ∀ B : Set X, A ⊆ B → IsPConvex p B → x ∈ B := by
  simp [pConvexHull_def]

/-- Every set `A` is contained in its `p`-convex hull. -/
theorem subset_pConvexHull (p : ℝ) (A : Set X) : A ⊆ pConvexHull p A := fun _ hx _ hB ↦ hB.1 hx

/-- The `p`-convex hull `pConvexHull p A` is always `p`-convex. -/
theorem isPConvex_pConvexHull (p : ℝ) (A : Set X) : IsPConvex p (pConvexHull p A) :=
  IsPConvex.sInter fun _ hB ↦ hB.2

/-- Minimality of `pConvexHull p A`: if `A ⊆ B` and `B` is `p`-convex, then `pConvexHull p A ⊆ B`.
-/
theorem pConvexHull_min {A B : Set X} (hAB : A ⊆ B) (hB : IsPConvex p B) : pConvexHull p A ⊆ B :=
  sInter_subset_of_mem ⟨hAB, hB⟩

/-- For any `p`-convex set `B`, `pConvexHull p A ⊆ B` holds if and only if `A ⊆ B`. -/
theorem IsPConvex.pConvexHull_subset_iff {A B : Set X} (hB : IsPConvex p B) :
    pConvexHull p A ⊆ B ↔ A ⊆ B :=
  ⟨(subset_pConvexHull p A).trans, fun h ↦ pConvexHull_min h hB⟩

/-- Monotonicity of `pConvexHull p` with respect to set inclusion. -/
@[mono, gcongr]
theorem pConvexHull_mono {A B : Set X} (hAB : A ⊆ B) : pConvexHull p A ⊆ pConvexHull p B :=
  pConvexHull_min (hAB.trans (subset_pConvexHull p B)) (isPConvex_pConvexHull p B)

/-- A `p`-convex set equals its own `p`-convex hull. -/
theorem IsPConvex.pConvexHull_eq {A : Set X} (hA : IsPConvex p A) : pConvexHull p A = A :=
  Subset.antisymm (pConvexHull_min Subset.rfl hA) (subset_pConvexHull p A)

/-- Idempotence of `pConvexHull p`. -/
@[simp]
theorem pConvexHull_idem (p : ℝ) (A : Set X) : pConvexHull p (pConvexHull p A) = pConvexHull p A :=
  (isPConvex_pConvexHull p A).pConvexHull_eq

/-- `pConvexHull p A = A` holds if and only if `A` is `p`-convex. -/
theorem pConvexHull_eq_self_iff_isPConvex {A : Set X} : pConvexHull p A = A ↔ IsPConvex p A :=
  ⟨fun h ↦ h ▸ isPConvex_pConvexHull p A, IsPConvex.pConvexHull_eq⟩

@[simp]
theorem pConvexHull_empty (p : ℝ) : pConvexHull p (∅ : Set X) = ∅ :=
  (IsPConvex.empty p).pConvexHull_eq

@[simp]
theorem pConvexHull_univ (p : ℝ) : pConvexHull p (Set.univ : Set X) = Set.univ :=
  (IsPConvex.univ p).pConvexHull_eq

@[simp]
theorem pConvexHull_singleton_zero (p : ℝ) : pConvexHull p ({(0 : X)} : Set X) = {0} :=
  (IsPConvex.singleton_zero p).pConvexHull_eq

@[simp]
theorem pConvexHull_eq_empty {A : Set X} : pConvexHull p A = ∅ ↔ A = ∅ :=
  ⟨fun h ↦ eq_empty_of_subset (subset_pConvexHull p A) h, by rintro rfl; exact pConvexHull_empty p⟩

@[simp]
theorem pConvexHull_nonempty_iff {A : Set X} : (pConvexHull p A).Nonempty ↔ A.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, ← Set.ne_empty_iff_nonempty, not_iff_not, pConvexHull_eq_empty]

/-- At `p = 1`, `pConvexHull 1 A` coincides with Mathlib's `convexHull ℝ A`. -/
theorem pConvexHull_one_eq_convexHull (A : Set X) : pConvexHull 1 A = convexHull ℝ A :=
  Subset.antisymm
    (pConvexHull_min (subset_convexHull ℝ A) (isPConvex_one_iff_convex.mpr (convex_convexHull ℝ A)))
    (convexHull_min (subset_pConvexHull 1 A)
      (isPConvex_one_iff_convex.mp (isPConvex_pConvexHull 1 A)))

/-- The `p`-convex hull of `A` is always contained in the `ℝ`-linear span `Submodule.span ℝ A`. -/
theorem pConvexHull_subset_span (p : ℝ) (A : Set X) :
    pConvexHull p A ⊆ (Submodule.span ℝ A : Set X) :=
  pConvexHull_min Submodule.subset_span (isPConvex_submodule (Submodule.span ℝ A) p)

/-- Linear maps commute with `pConvexHull p`: `f '' pConvexHull p A = pConvexHull p (f '' A)`. -/
theorem linear_image_pConvexHull (f : X →ₗ[ℝ] Y) (p : ℝ) (A : Set X) :
    f '' pConvexHull p A = pConvexHull p (f '' A) := by
  refine Subset.antisymm ?_
    (pConvexHull_min (image_mono (subset_pConvexHull p A))
      ((isPConvex_pConvexHull p A).linear_image f))
  rw [image_subset_iff]
  exact pConvexHull_min (fun x hx ↦ subset_pConvexHull p (f '' A) ⟨x, hx, rfl⟩)
    ((isPConvex_pConvexHull p (f '' A)).linear_preimage f)

/-- If `A` is symmetric (`∀ x ∈ A, -x ∈ A`), then `pConvexHull p A` is also symmetric. -/
theorem neg_mem_pConvexHull_of_symmetric {A : Set X} (hAsym : ∀ x ∈ A, -x ∈ A)
    {x : X} (hx : x ∈ pConvexHull p A) : -x ∈ pConvexHull p A := by
  refine pConvexHull_min (B := {y : X | -y ∈ pConvexHull p A})
    (fun y hy ↦ subset_pConvexHull p A (hAsym y hy)) ?_ hx
  intro u hu v hv a b ha hb hab
  change -(a • u + b • v) ∈ pConvexHull p A
  rw [neg_add, ← smul_neg, ← smul_neg]
  exact (isPConvex_pConvexHull p A).add_smul_mem hu hv ha hb hab

/-- If `0 < p` and `A` is nonempty and symmetric (`∀ x ∈ A, -x ∈ A`), then `0 ∈ pConvexHull p A`
(via `2 ^ (-1 / p) • x + 2 ^ (-1 / p) • (-x) = 0`). -/
theorem zero_mem_pConvexHull_of_symmetric_nonempty {A : Set X} (hp : 0 < p) (hAne : A.Nonempty)
    (hAsym : ∀ x ∈ A, -x ∈ A) : (0 : X) ∈ pConvexHull p A := by
  obtain ⟨x, hx⟩ := hAne
  let c : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hcp : c ^ p + c ^ p = 1 := by
    have h1 : c ^ p = 1 / 2 := by
      dsimp only [c]
      rw [← Real.rpow_mul zero_le_two, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
      norm_num
    linarith
  simpa only [smul_neg, add_neg_cancel] using (isPConvex_pConvexHull p A).add_smul_mem
    (subset_pConvexHull p A hx) (subset_pConvexHull p A (hAsym x hx))
    (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg zero_le_two _) hcp

/-- Explicit `Fin n` characterization of `pConvexHull p A` (`0 < p`): `w ∈ pConvexHull p A` iff
`w = ∑ i : Fin n, c i • v i` for some `n : ℕ`, `v : Fin n → X` in `A`, and `c : Fin n → ℝ` with
`c i ≥ 0` and `∑ i, c i ^ p = 1`. -/
theorem mem_pConvexHull_iff_exists_fin {A : Set X} (hp : 0 < p) {w : X} :
    w ∈ pConvexHull p A ↔
      ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → X),
        (∀ i, v i ∈ A) ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i ^ p = 1) ∧ ∑ i, c i • v i = w := by
  let C : Set X :=
    {z : X | ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → X),
      (∀ i, v i ∈ A) ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i ^ p = 1) ∧ ∑ i, c i • v i = z}
  have hAC : A ⊆ C := fun x hx ↦
    ⟨1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ hx, fun _ ↦ zero_le_one, by simp, by simp⟩
  have hCp : IsPConvex p C := by
    rintro _ ⟨n₁, c₁, v₁, hv₁, hc₁, hsum₁, rfl⟩ _ ⟨n₂, c₂, v₂, hv₂, hc₂, hsum₂, rfl⟩
      a b ha hb hab
    refine ⟨n₁ + n₂, Fin.addCases (fun i ↦ a * c₁ i) (fun j ↦ b * c₂ j),
      Fin.addCases v₁ v₂, ?_, ?_, ?_, ?_⟩
    · intro k
      refine Fin.addCases (motive := fun k ↦ Fin.addCases v₁ v₂ k ∈ A) ?_ ?_ k
      · intro i; simp [hv₁ i]
      · intro j; simp [hv₂ j]
    · intro k
      refine Fin.addCases
        (motive := fun k ↦ (0 : ℝ) ≤ Fin.addCases (fun i ↦ a * c₁ i) (fun j ↦ b * c₂ j) k) ?_ ?_ k
      · intro i; simp [mul_nonneg ha (hc₁ i)]
      · intro j; simp [mul_nonneg hb (hc₂ j)]
    · rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have h1 : ∑ i : Fin n₁, (a * c₁ i) ^ p = a ^ p * ∑ i : Fin n₁, c₁ i ^ p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow ha (hc₁ i)
      have h2 : ∑ j : Fin n₂, (b * c₂ j) ^ p = b ^ p * ∑ j : Fin n₂, c₂ j ^ p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ Real.mul_rpow hb (hc₂ j)
      rw [h1, h2, hsum₁, hsum₂, mul_one, mul_one, hab]
    · rw [Fin.sum_univ_add, Finset.smul_sum, Finset.smul_sum]
      simp only [Fin.addCases_left, Fin.addCases_right, mul_smul]
  refine ⟨fun hw ↦ pConvexHull_min hAC hCp hw, ?_⟩
  rintro ⟨n, c, v, hv, hc, hsum, rfl⟩
  exact (isPConvex_pConvexHull p A).sum_smul_mem hp
    (fun i _ ↦ subset_pConvexHull p A (hv i)) (fun i _ ↦ hc i) hsum

/-- Explicit `Finset ℕ` characterization of `pConvexHull p A` (`0 < p`): `w ∈ pConvexHull p A` iff
`w = ∑ i ∈ s, c i • v i` for some `s : Finset ℕ`, `v : ℕ → X` in `A` on `s`, and `c : ℕ → ℝ`
nonnegative on `s` with `∑ i ∈ s, c i ^ p = 1`. -/
theorem mem_pConvexHull_iff_exists_finset {A : Set X} (hp : 0 < p) {w : X} :
    w ∈ pConvexHull p A ↔
      ∃ (s : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → X),
        (∀ i ∈ s, v i ∈ A) ∧ (∀ i ∈ s, 0 ≤ c i) ∧
          (∑ i ∈ s, c i ^ p = 1) ∧ ∑ i ∈ s, c i • v i = w := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨n, c, v, hv, hc, hsum, rfl⟩ := (mem_pConvexHull_iff_exists_fin hp).mp hw
    refine ⟨Finset.range n, fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0,
      fun k ↦ if hk : k < n then v ⟨k, hk⟩ else 0, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [Finset.mem_range] at hk; simp [hk, hv ⟨k, hk⟩]
    · intro k hk; rw [Finset.mem_range] at hk; simp [hk, hc ⟨k, hk⟩]
    · rw [← hsum]
      exact Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
        (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.eta i i.isLt⟩)
        (fun k hk ↦ by simp [Finset.mem_range.mp hk])
    · exact Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
        (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.eta i i.isLt⟩)
        (fun k hk ↦ by simp [Finset.mem_range.mp hk])
  · rintro ⟨s, c, v, hv, hc, hsum, rfl⟩
    exact (isPConvex_pConvexHull p A).sum_smul_mem hp
      (fun i hi ↦ subset_pConvexHull p A (hv i hi)) hc hsum

private lemma rpow_sum_le_sum_rpow {ι : Type*} {s : Finset ι} {f : ι → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    linarith [Real.rpow_add_le_add_rpow ha (Finset.sum_nonneg ht) hp0.le hp1, ih ht]

/-- Distinct-point `Finset X` characterization of `pConvexHull p A` (`0 < p ≤ 1`) whenever
`0 ∈ pConvexHull p A`: `w ∈ pConvexHull p A` iff `w = ∑ u ∈ F, c u • u` for some finite subset
`F ⊆ A` and nonnegative weights `c : X → ℝ` with `∑ u ∈ F, c u ^ p ≤ 1`. -/
theorem mem_pConvexHull_iff_exists_finset_subset_of_zero_mem {A : Set X} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (h0 : (0 : X) ∈ pConvexHull p A) {w : X} :
    w ∈ pConvexHull p A ↔
      ∃ (F : Finset X) (c : X → ℝ),
        (F : Set X) ⊆ A ∧ (∀ u ∈ F, 0 ≤ c u) ∧ (∑ u ∈ F, c u ^ p ≤ 1) ∧ ∑ u ∈ F, c u • u = w := by
  classical
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨n, c, v, hv, hc, hsum, rfl⟩ := (mem_pConvexHull_iff_exists_fin hp0).mp hw
    let F : Finset X := Finset.univ.image v
    let d : X → ℝ := fun u ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = u), c i
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i ∈ F :=
      fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i)
    refine ⟨F, d, ?_, fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ hc i, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩
      exact hv i
    · calc ∑ u ∈ F, d u ^ p
          ≤ ∑ u ∈ F, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = u), c i ^ p :=
            Finset.sum_le_sum fun u _ ↦ rpow_sum_le_sum_rpow hp0 hp1 fun i _ ↦ hc i
        _ = ∑ i : Fin n, c i ^ p := Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ c i ^ p)
        _ ≤ 1 := hsum.le
    · calc ∑ u ∈ F, d u • u
          = ∑ u ∈ F, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = u), c i • v i :=
            Finset.sum_congr rfl fun u _ ↦ by
              dsimp only [d]; rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        _ = ∑ i : Fin n, c i • v i := Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ c i • v i)
  · rintro ⟨F, c, hFA, hc, hsum, rfl⟩
    exact (isPConvex_pConvexHull p A).sum_smul_mem_of_le_one hp0 h0
      (fun u hu ↦ subset_pConvexHull p A (hFA hu)) hc hsum

/-- Equivalence of `p`-convex hull and *absolutely `p`-convex hull* for nonempty symmetric sets
(`0 < p ≤ 1`): if `A` is nonempty and symmetric (`∀ x ∈ A, -x ∈ A`), then `w ∈ pConvexHull p A` iff
`w = ∑ u ∈ F, c u • u` for some finite subset `F ⊆ A` and arbitrary real scalars `c : X → ℝ`
satisfying `∑ u ∈ F, |c u| ^ p ≤ 1`. -/
theorem mem_pConvexHull_iff_abs_of_symmetric_nonempty {A : Set X} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hAne : A.Nonempty) (hAsym : ∀ x ∈ A, -x ∈ A) {w : X} :
    w ∈ pConvexHull p A ↔
      ∃ (F : Finset X) (c : X → ℝ),
        (F : Set X) ⊆ A ∧ (∑ u ∈ F, |c u| ^ p ≤ 1) ∧ ∑ u ∈ F, c u • u = w := by
  have h0 : (0 : X) ∈ pConvexHull p A := zero_mem_pConvexHull_of_symmetric_nonempty hp0 hAne hAsym
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨F, c, hFA, hc, hsum, rfl⟩ :=
      (mem_pConvexHull_iff_exists_finset_subset_of_zero_mem hp0 hp1 h0).mp hw
    refine ⟨F, c, hFA, ?_, rfl⟩
    have hcongr : ∑ u ∈ F, |c u| ^ p = ∑ u ∈ F, c u ^ p :=
      Finset.sum_congr rfl fun u hu ↦ by rw [abs_of_nonneg (hc u hu)]
    rwa [hcongr]
  · rintro ⟨F, c, hFA, hsum, rfl⟩
    let v : X → X := fun u ↦ if 0 ≤ c u then u else -u
    have hv_mem : ∀ u ∈ F, v u ∈ pConvexHull p A := fun u hu ↦ by
      dsimp only [v]; split_ifs
      · exact subset_pConvexHull p A (hFA hu)
      · exact subset_pConvexHull p A (hAsym u (hFA hu))
    have hmem := (isPConvex_pConvexHull p A).sum_smul_mem_of_le_one hp0 h0 hv_mem
      (fun u _ ↦ abs_nonneg (c u)) hsum
    refine Eq.subst (motive := (· ∈ pConvexHull p A))
      (Finset.sum_congr rfl fun u _ ↦ ?_) hmem
    dsimp only [v]; split_ifs with hcu
    · rw [abs_of_nonneg hcu]
    · rw [abs_of_neg (not_le.mp hcu), smul_neg, neg_smul, neg_neg]

/-- Equivalence of `p`-convex hull and absolutely `p`-convex hull for symmetric sets containing `0`
(`0 < p ≤ 1`). -/
theorem mem_pConvexHull_iff_abs_of_symmetric_of_zero_mem {A : Set X} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h0 : (0 : X) ∈ A) (hAsym : ∀ x ∈ A, -x ∈ A) {w : X} :
    w ∈ pConvexHull p A ↔
      ∃ (F : Finset X) (c : X → ℝ),
        (F : Set X) ⊆ A ∧ (∑ u ∈ F, |c u| ^ p ≤ 1) ∧ ∑ u ∈ F, c u • u = w :=
  mem_pConvexHull_iff_abs_of_symmetric_nonempty hp0 hp1 ⟨0, h0⟩ hAsym

end PConvexHull

/-! ### 3. Closed and Open Ball `p`-Convexity -/

section Balls

open _root_.NormedSpace PaperLib.NormedSpace

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Norm Y] {p : ℝ}

/-- In any real vector space equipped with a `p`-subadditive, `ℝ`-homogeneous norm functional,
every closed ball `{y : Y | ‖y‖ ≤ R}` (`R : ℝ`) is `p`-convex. -/
theorem isPConvex_closedBall_of_isPSubadditiveNorm
    (hsub : IsPSubadditiveNorm Y p)
    (hsmul : ∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖) (R : ℝ) :
    IsPConvex p {y : Y | ‖y‖ ≤ R} := by
  rcases lt_or_ge R 0 with hR | hR
  · exact fun x hx ↦ False.elim (not_lt_of_ge (hsub.norm_nonneg x) (lt_of_le_of_lt hx hR))
  · intro x hx y hy a b ha hb hab
    change ‖a • x + b • y‖ ≤ R
    have hrpow : ‖a • x + b • y‖ ^ p ≤ R ^ p := by
      calc ‖a • x + b • y‖ ^ p
          ≤ ‖a • x‖ ^ p + ‖b • y‖ ^ p := hsub.norm_add_rpow_le (a • x) (b • y)
        _ = a ^ p * ‖x‖ ^ p + b ^ p * ‖y‖ ^ p := by
            rw [hsmul, hsmul, abs_of_nonneg ha, abs_of_nonneg hb,
              Real.mul_rpow ha (hsub.norm_nonneg x), Real.mul_rpow hb (hsub.norm_nonneg y)]
        _ ≤ a ^ p * R ^ p + b ^ p * R ^ p :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hsub.norm_nonneg x) hx hsub.pos.le)
                (Real.rpow_nonneg ha p))
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hsub.norm_nonneg y) hy hsub.pos.le)
                (Real.rpow_nonneg hb p))
        _ = R ^ p := by rw [← add_mul, hab, one_mul]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hsub.norm_nonneg _) p) hrpow
      (one_div_pos.mpr hsub.pos).le
    rwa [← Real.rpow_mul (hsub.norm_nonneg _), ← Real.rpow_mul hR,
      mul_one_div_cancel hsub.pos.ne', Real.rpow_one, Real.rpow_one] at hpow

/-- In any `p`-Banach space `Y`, every closed ball `{y : Y | ‖y‖ ≤ R}` (`R : ℝ`) is `p`-convex. -/
theorem isPConvex_closedBall (hY : IsPBanachSpace Y p) (R : ℝ) :
    IsPConvex p {y : Y | ‖y‖ ≤ R} :=
  isPConvex_closedBall_of_isPSubadditiveNorm hY.isPSubadditiveNorm hY.norm_smul R

/-- In any real vector space equipped with a `p`-subadditive, `ℝ`-homogeneous norm functional,
every open ball `{y : Y | ‖y‖ < R}` (`R : ℝ`) is `p`-convex. -/
theorem isPConvex_ball_of_isPSubadditiveNorm
    (hsub : IsPSubadditiveNorm Y p)
    (hsmul : ∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖) (R : ℝ) :
    IsPConvex p {y : Y | ‖y‖ < R} := by
  rcases le_or_gt R 0 with hR | hR
  · exact fun x hx ↦ False.elim (not_le_of_gt (lt_of_lt_of_le hx hR) (hsub.norm_nonneg x))
  · intro x hx y hy a b ha hb hab
    change ‖a • x + b • y‖ < R
    have hab_pos : 0 < a ∨ 0 < b := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · exfalso; rw [Real.zero_rpow hsub.pos.ne', add_zero] at hab; exact zero_ne_one hab
        · exact Or.inr hb_pos
      · exact Or.inl ha_pos
    have hrpow : ‖a • x + b • y‖ ^ p < R ^ p := by
      have hadd := hsub.norm_add_rpow_le (a • x) (b • y)
      rw [hsmul, hsmul, abs_of_nonneg ha, abs_of_nonneg hb,
        Real.mul_rpow ha (hsub.norm_nonneg x), Real.mul_rpow hb (hsub.norm_nonneg y)] at hadd
      have hlt : a ^ p * ‖x‖ ^ p + b ^ p * ‖y‖ ^ p < (a ^ p + b ^ p) * R ^ p := by
        rw [add_mul]
        rcases hab_pos with ha_pos | hb_pos
        · exact add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hsub.norm_nonneg x) hx hsub.pos)
              (Real.rpow_pos_of_pos ha_pos p))
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hsub.norm_nonneg y) hy.le hsub.pos.le)
              (Real.rpow_nonneg hb p))
        · exact add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hsub.norm_nonneg x) hx.le hsub.pos.le)
              (Real.rpow_nonneg ha p))
            (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hsub.norm_nonneg y) hy hsub.pos)
              (Real.rpow_pos_of_pos hb_pos p))
      rw [hab, one_mul] at hlt
      exact hadd.trans_lt hlt
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (hsub.norm_nonneg _) p) hrpow
      (one_div_pos.mpr hsub.pos)
    rwa [← Real.rpow_mul (hsub.norm_nonneg _), ← Real.rpow_mul hR.le,
      mul_one_div_cancel hsub.pos.ne', Real.rpow_one, Real.rpow_one] at hpow

/-- In any `p`-Banach space `Y`, every open ball `{y : Y | ‖y‖ < R}` (`R : ℝ`) is `p`-convex. -/
theorem isPConvex_ball (hY : IsPBanachSpace Y p) (R : ℝ) :
    IsPConvex p {y : Y | ‖y‖ < R} :=
  isPConvex_ball_of_isPSubadditiveNorm hY.isPSubadditiveNorm hY.norm_smul R

end Balls

/-! ### 4. Unit-Sphere `p`-Carathéodory Theorem and Basis Norm Formula -/

section PCaratheodory

open _root_.NormedSpace

private lemma rpow_add_lt_add_rpow_of_pos {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp1 : p < 1) :
    (a + b) ^ p < a ^ p + b ^ p := by
  have hab : 0 < a + b := add_pos ha hb
  let t : ℝ := a / (a + b)
  have ht0 : 0 < t := div_pos ha hab
  have ht1 : t < 1 := (div_lt_one hab).mpr (by linarith)
  have htp : t < t ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 hp1
  have h1tp : 1 - t < (1 - t) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr ht1) (by linarith) hp1
  have hmul := mul_lt_mul_of_pos_right (by linarith : 1 < t ^ p + (1 - t) ^ p)
    (Real.rpow_pos_of_pos hab p)
  have h1t_eq : 1 - t = b / (a + b) := by dsimp only [t]; field_simp [hab.ne']; ring
  rw [one_mul, add_mul, h1t_eq, Real.div_rpow ha.le hab.le, Real.div_rpow hb.le hab.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab p).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab p).ne'] at hmul
  exact hmul

/-- Any finite linear combination `∑ i ∈ s, a i • b i` of vectors in `{y : X | ‖y‖ ≤ 1}` satisfies
`‖∑ i ∈ s, a i • b i‖ ^ p ≤ ∑ i ∈ s, |a i| ^ p`. -/
theorem norm_rpow_le_sum_of_subset_closedUnitBall
    {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    (s : Finset ι) {b : ι → X} (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • b i‖ ^ p ≤ ∑ i ∈ s, |a i| ^ p := by
  have h0 : ‖(0 : X)‖ = 0 := by simpa using hsmul 0 0
  refine (hsub.norm_sum_rpow_le h0 s (fun i ↦ a i • b i)).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [hsmul, Real.mul_rpow (abs_nonneg (a i)) (hsub.norm_nonneg (b i))]
  calc |a i| ^ p * ‖b i‖ ^ p
      ≤ |a i| ^ p * (1 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hsub.norm_nonneg (b i)) (hb i hi) hsub.pos.le)
          (Real.rpow_nonneg (abs_nonneg (a i)) p)
    _ = |a i| ^ p := by rw [Real.one_rpow, mul_one]

private def IsPComboRep {X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : ℝ) (Z : Set X) (x : X) (n : ℕ) (lam : Fin n → ℝ) (v : Fin n → X) : Prop :=
  (∀ i, v i ∈ Z) ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i ^ p = 1) ∧ ∑ i, lam i • v i = x

private lemma pos_of_min_pComboRep {X : Type*} [AddCommGroup X] [Module ℝ X]
    {p : ℝ} (hp : 0 < p) {Z : Set X} {x : X} {N : ℕ}
    (hmin : ∀ m < N, ¬ ∃ lam v, IsPComboRep p Z x m lam v)
    {lam : Fin N → ℝ} {v : Fin N → X} (hrep : IsPComboRep p Z x N lam v) :
    ∀ i, 0 < lam i := by
  intro i₀
  rcases N with _ | M
  · exact Fin.elim0 i₀
  · rcases eq_or_lt_of_le (hrep.2.1 i₀) with hzero | hpos
    · exfalso
      refine hmin M (Nat.lt_succ_self M)
        ⟨fun j ↦ lam (i₀.succAbove j), fun j ↦ v (i₀.succAbove j),
          fun j ↦ hrep.1 _, fun j ↦ hrep.2.1 _, ?_, ?_⟩
      · have hs := hrep.2.2.1
        rw [Fin.sum_univ_succAbove _ i₀, ← hzero, Real.zero_rpow hp.ne', zero_add] at hs
        exact hs
      · have hx := hrep.2.2.2
        rw [Fin.sum_univ_succAbove _ i₀, ← hzero, zero_smul, zero_add] at hx
        exact hx
    · exact hpos

private lemma injective_of_min_pComboRep
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) {x : X} (hx : ‖x‖ = 1) {N : ℕ}
    (hmin : ∀ m < N, ¬ ∃ lam v, IsPComboRep p Z x m lam v)
    {lam : Fin N → ℝ} {v : Fin N → X} (hrep : IsPComboRep p Z x N lam v) :
    Function.Injective v := by
  have hlam_pos : ∀ i, 0 < lam i := pos_of_min_pComboRep hsub.pos hmin hrep
  obtain ⟨hv, hlam_nn, hlam_sum, hv_sum⟩ := hrep
  intro j k hjk_eq
  by_contra hjk
  have hjk_ne : j ≠ k := hjk
  rcases eq_or_lt_of_le hsub.le_one with hp1 | hp_lt
  · rcases N with _ | M
    · exact Fin.elim0 k
    · obtain ⟨j', hj'⟩ : ∃ j' : Fin M, k.succAbove j' = j := Fin.exists_succAbove_eq hjk_ne
      let lam' : Fin M → ℝ := fun i ↦ if i = j' then lam j + lam k else lam (k.succAbove i)
      let v' : Fin M → X := fun i ↦ v (k.succAbove i)
      refine hmin M (Nat.lt_succ_self M) ⟨lam', v', fun i ↦ hv _, ?_, ?_, ?_⟩
      · intro i; dsimp only [lam']; split_ifs
        · exact add_nonneg (hlam_nn j) (hlam_nn k)
        · exact hlam_nn _
      · simp_rw [hp1, Real.rpow_one] at hlam_sum ⊢
        rw [Fin.sum_univ_succAbove _ k,
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j')] at hlam_sum
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j')]
        have herase : ∑ i ∈ Finset.univ.erase j', lam' i =
            ∑ i ∈ Finset.univ.erase j', lam (k.succAbove i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [lam', (Finset.mem_erase.mp hi).1]
        have hj'_val : lam' j' = lam j + lam k := by simp [lam']
        rw [herase, hj'_val]; rw [hj'] at hlam_sum; linarith
      · rw [Fin.sum_univ_succAbove _ k,
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j')] at hv_sum
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j')]
        have herase : ∑ i ∈ Finset.univ.erase j', lam' i • v' i =
            ∑ i ∈ Finset.univ.erase j', lam (k.succAbove i) • v (k.succAbove i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [lam', v', (Finset.mem_erase.mp hi).1]
        have hj'_val : lam' j' • v' j' = (lam j + lam k) • v j := by simp [lam', v', hj']
        rw [herase, hj'_val, add_smul, ← hv_sum, hj', hjk_eq]; abel
  · let R : Finset (Fin N) := (Finset.univ.erase j).erase k
    have hk_erase : k ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨hjk_ne.symm, Finset.mem_univ k⟩
    have hdecomp_vec : x = (lam j + lam k) • v j + ∑ i ∈ R, lam i • v i := by
      rw [← hv_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hk_erase, ← hjk_eq, add_smul, add_assoc]
    have hdecomp_p : lam j ^ p + lam k ^ p + ∑ i ∈ R, lam i ^ p = 1 := by
      rw [← hlam_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hk_erase, add_assoc]
    have hljk : 0 ≤ lam j + lam k := add_nonneg (hlam_nn j) (hlam_nn k)
    have h1 : (1 : ℝ) ≤ (lam j + lam k) ^ p + ∑ i ∈ R, lam i ^ p := by
      calc (1 : ℝ) = ‖x‖ ^ p := by rw [hx, Real.one_rpow]
        _ ≤ ‖(lam j + lam k) • v j‖ ^ p + ‖∑ i ∈ R, lam i • v i‖ ^ p := by
            rw [hdecomp_vec]; exact hsub.norm_add_rpow_le _ _
        _ ≤ (lam j + lam k) ^ p + ∑ i ∈ R, lam i ^ p := by
            refine add_le_add ?_ ?_
            · rw [hsmul, abs_of_nonneg hljk, Real.mul_rpow hljk (hsub.norm_nonneg (v j))]
              calc (lam j + lam k) ^ p * ‖v j‖ ^ p
                  ≤ (lam j + lam k) ^ p * 1 ^ p :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (hsub.norm_nonneg _) (hZsub (hv j)) hsub.pos.le)
                      (Real.rpow_nonneg hljk p)
                _ = (lam j + lam k) ^ p := by rw [Real.one_rpow, mul_one]
            · refine (norm_rpow_le_sum_of_subset_closedUnitBall hsub hsmul R
                (fun i _ ↦ hZsub (hv i)) lam).trans_eq
                  (Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hlam_nn i)])
    linarith [rpow_add_lt_add_rpow_of_pos (hlam_pos j) (hlam_pos k) hp_lt]

private lemma linearIndependent_of_min_pComboRep
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) {x : X} (hx : ‖x‖ = 1) {N : ℕ}
    (hmin : ∀ m < N, ¬ ∃ lam v, IsPComboRep p Z x m lam v)
    {lam : Fin N → ℝ} {v : Fin N → X} (hrep : IsPComboRep p Z x N lam v) :
    LinearIndependent ℝ v := by
  classical
  have hlam_pos : ∀ i, 0 < lam i := pos_of_min_pComboRep hsub.pos hmin hrep
  obtain ⟨hv, hlam_nn, hlam_sum, hv_sum⟩ := hrep
  have hsum_ge_one : ∀ (u : Fin N → ℝ), (∀ i, 0 ≤ u i) → (∑ i, u i • v i = x) →
      1 ≤ ∑ i, u i ^ p := fun u hu hux ↦ by
    have hnorm := norm_rpow_le_sum_of_subset_closedUnitBall hsub hsmul Finset.univ
      (b := v) (fun i _ ↦ hZsub (hv i)) u
    rw [hux, hx, Real.one_rpow] at hnorm
    exact hnorm.trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hu i)])
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hpert_sum : ∀ t : ℝ, ∑ i, (lam i + t * g i) • v i = x := fun t ↦ by
    simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hg, smul_zero, add_zero, hv_sum]
  let m : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ lam
  have hm_pos : 0 < m := (Finset.lt_inf'_iff ⟨i₀, Finset.mem_univ i₀⟩).mpr fun i _ ↦ hlam_pos i
  have hm_le : ∀ i, m ≤ lam i := fun i ↦ Finset.inf'_le lam (Finset.mem_univ i)
  let M : ℝ := |g i₀| + ∑ i, |g i|
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg (abs_pos.mpr hi₀) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (g i))
  have hgi_le_M : ∀ i, |g i| ≤ M := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (g k)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg (g i₀)))
  let t₀ : ℝ := m / (2 * M)
  have ht₀_pos : 0 < t₀ := div_pos hm_pos (by positivity)
  have ht₀_bound : ∀ i, t₀ * |g i| ≤ m / 2 := fun i ↦ by
    calc m / (2 * M) * |g i| ≤ m / (2 * M) * M :=
          mul_le_mul_of_nonneg_left (hgi_le_M i) ht₀_pos.le
      _ = m / 2 := by field_simp [hM_pos.ne']
  have hu_pos_pos : ∀ i, 0 < lam i + t₀ * g i := fun i ↦ by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (g i)) ht₀_pos.le
    linarith [hm_le i, ht₀_bound i]
  have hu_neg_pos : ∀ i, 0 < lam i - t₀ * g i := fun i ↦ by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (g i)) ht₀_pos.le
    linarith [hm_le i, ht₀_bound i]
  rcases eq_or_lt_of_le hsub.le_one with hp1 | hp_lt
  · by_cases hS : ∑ i, g i = 0
    · have hex_pos : (Finset.univ.filter (fun i : Fin N ↦ 0 < g i)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle0 : ∀ i : Fin N, g i ≤ 0 := fun i ↦ by
          by_contra hgt
          have hmem : i ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < g k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        have hsum_neg : ∑ i : Fin N, g i < ∑ _i : Fin N, (0 : ℝ) :=
          Finset.sum_lt_sum (fun i _ ↦ hle0 i)
            ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hle0 i₀) hi₀⟩
        simp only [Finset.sum_const_zero] at hsum_neg
        exact hsum_neg.ne hS
      obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
        Finset.exists_min_image (Finset.univ.filter (fun i : Fin N ↦ 0 < g i))
          (fun i ↦ lam i / g i) hex_pos
      have hgj₀_pos : 0 < g j₀ := (Finset.mem_filter.mp hj₀_mem).2
      let t₁ : ℝ := -(lam j₀ / g j₀)
      let lam' : Fin N → ℝ := fun i ↦ lam i + t₁ * g i
      have hlam'_nn : ∀ i, 0 ≤ lam' i := fun i ↦ by
        dsimp only [lam', t₁]
        rcases le_or_gt (g i) 0 with hgi | hgi
        · linarith [hlam_pos i, mul_nonneg_of_nonpos_of_nonpos
            (neg_nonpos.mpr (div_nonneg (hlam_pos j₀).le hgj₀_pos.le)) hgi]
        · have hmul := (le_div_iff₀ hgi).mp
            (hj₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩))
          linarith
      have hlam'_sum : ∑ i, lam' i ^ p = 1 := by
        simp_rw [hp1, Real.rpow_one, lam']
        simp_rw [hp1, Real.rpow_one] at hlam_sum
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS, mul_zero, add_zero, hlam_sum]
      have hlam'_j₀_pos :=
        pos_of_min_pComboRep hsub.pos hmin ⟨hv, hlam'_nn, hlam'_sum, hpert_sum t₁⟩ j₀
      have hlam'_j₀_zero : lam' j₀ = 0 := by
        dsimp only [lam', t₁]; rw [neg_mul, div_mul_cancel₀ _ hgj₀_pos.ne', add_neg_cancel]
      exact hlam'_j₀_pos.ne' hlam'_j₀_zero
    · have hge_pos := hsum_ge_one (fun i ↦ lam i + t₀ * g i) (fun i ↦ (hu_pos_pos i).le)
        (hpert_sum t₀)
      have hge_neg := hsum_ge_one (fun i ↦ lam i + (-t₀) * g i)
        (fun i ↦ by simpa [neg_mul, sub_eq_add_neg] using (hu_neg_pos i).le) (hpert_sum (-t₀))
      simp_rw [hp1, Real.rpow_one] at hlam_sum hge_pos hge_neg
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlam_sum] at hge_pos hge_neg
      rw [neg_mul] at hge_neg
      exact (mul_ne_zero ht₀_pos.ne' hS) (by linarith)
  · let u₁ : Fin N → ℝ := fun i ↦ lam i + t₀ * g i
    let u₂ : Fin N → ℝ := fun i ↦ lam i - t₀ * g i
    have hge₁ : 1 ≤ ∑ i, u₁ i ^ p := hsum_ge_one u₁ (fun i ↦ (hu_pos_pos i).le) (hpert_sum t₀)
    have hge₂ : 1 ≤ ∑ i, u₂ i ^ p := by
      simpa only [neg_mul, ← sub_eq_add_neg] using hsum_ge_one (fun i ↦ lam i + (-t₀) * g i)
        (fun i ↦ by simpa [neg_mul, sub_eq_add_neg] using (hu_neg_pos i).le) (hpert_sum (-t₀))
    have hconc_le : ∀ i : Fin N, u₁ i ^ p + u₂ i ^ p ≤ 2 * lam i ^ p := fun i ↦ by
      have hc := (Real.concaveOn_rpow hsub.pos.le hsub.le_one).2
        (hu_pos_pos i).le (hu_neg_pos i).le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hc
      rw [show (1 / 2 : ℝ) * u₁ i + (1 / 2 : ℝ) * u₂ i = lam i by dsimp [u₁, u₂]; ring] at hc
      linarith
    have hconc_lt : u₁ i₀ ^ p + u₂ i₀ ^ p < 2 * lam i₀ ^ p := by
      have hne : u₁ i₀ ≠ u₂ i₀ := fun heq ↦
        (mul_ne_zero ht₀_pos.ne' hi₀) (by dsimp [u₁, u₂] at heq; linarith)
      have hc := (Real.strictConcaveOn_rpow hsub.pos hp_lt).2
        (hu_pos_pos i₀).le (hu_neg_pos i₀).le hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hc
      rw [show (1 / 2 : ℝ) * u₁ i₀ + (1 / 2 : ℝ) * u₂ i₀ = lam i₀ by dsimp [u₁, u₂]; ring] at hc
      linarith
    have hsum_lt : (∑ i, u₁ i ^ p) + (∑ i, u₂ i ^ p) < 2 * ∑ i, lam i ^ p := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_lt_sum (fun i _ ↦ hconc_le i) ⟨i₀, Finset.mem_univ i₀, hconc_lt⟩
    rw [hlam_sum] at hsum_lt; linarith

/-- **Unit-sphere `p`-Carathéodory theorem**: in any real vector space equipped with a
`p`-subadditive, `ℝ`-homogeneous norm functional, if `Z ⊆ {y : X | ‖y‖ ≤ 1}` and
`x ∈ pConvexHull p Z` satisfies `‖x‖ = 1`, then `x` can be represented as `∑ v : F, c v • (v : X)`
for a linearly independent finite subset `F ⊆ Z` with strictly positive weights `c : F → ℝ`
satisfying `∑ v : F, c v ^ p = 1`. -/
theorem exists_linearIndependent_of_mem_pConvexHull_of_norm_eq_one
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    {x : X} (hxZ : x ∈ pConvexHull p Z) (hx : ‖x‖ = 1) :
    ∃ (F : Finset X) (c : F → ℝ),
      (F : Set X) ⊆ Z ∧ LinearIndependent ℝ (Subtype.val : F → X) ∧
        (∀ v : F, 0 < c v) ∧ (∑ v : F, c v ^ p = 1) ∧ ∑ v : F, c v • (v : X) = x := by
  classical
  have hex : ∃ n, ∃ lam v, IsPComboRep p Z x n lam v :=
    let ⟨n, lam, v, h1, h2, h3, h4⟩ := (mem_pConvexHull_iff_exists_fin hsub.pos).mp hxZ
    ⟨n, lam, v, h1, h2, h3, h4⟩
  have hex_min : ∃ N, (∃ lam v, IsPComboRep p Z x N lam v) ∧
      ∀ m < N, ¬ ∃ lam v, IsPComboRep p Z x m lam v :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  obtain ⟨N, ⟨lam, v, hrep⟩, hmin⟩ := hex_min
  have hlam_pos := pos_of_min_pComboRep hsub.pos hmin hrep
  have hv_inj := injective_of_min_pComboRep hsub hsmul hZsub hx hmin hrep
  have hv_li := linearIndependent_of_min_pComboRep hsub hsmul hZsub hx hmin hrep
  let F : Finset X := Finset.univ.map ⟨v, hv_inj⟩
  let e : Fin N ≃ F := Equiv.ofBijective
    (fun i : Fin N ↦ (⟨v i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : F))
    ⟨fun _ _ h ↦ hv_inj (Subtype.ext_iff.mp h),
      fun u ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp u.property; ⟨i, Subtype.ext hi⟩⟩
  have he_val : ∀ i : Fin N, ((e i : F) : X) = v i := fun _ ↦ rfl
  have hval_eq : (Subtype.val : F → X) = v ∘ e.symm := by
    ext u; change (u : X) = v (e.symm u)
    simpa only [e.apply_symm_apply] using he_val (e.symm u)
  refine ⟨F, fun u ↦ lam (e.symm u), ?_, hval_eq ▸ hv_li.comp e.symm e.symm.injective,
    fun u ↦ hlam_pos (e.symm u), ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨i, _, rfl⟩
    exact hrep.1 i
  · rw [← hrep.2.2.1]; exact Equiv.sum_comp e.symm (fun i ↦ lam i ^ p)
  · rw [← hrep.2.2.2]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      (Equiv.sum_comp e.symm (fun i ↦ lam i • v i))
    have hu : v (e.symm u) = (u : X) := by
      simpa only [e.apply_symm_apply] using (he_val (e.symm u)).symm
    rw [hu]

/-- **Unit-sphere `p`-Carathéodory theorem for `pConvexHull p Z = {y | ‖y‖ ≤ 1}`**: if
`Z ⊆ {y : X | ‖y‖ ≤ 1}` satisfies `pConvexHull p Z = {y : X | ‖y‖ ≤ 1}`, then every vector `x : X`
with `‖x‖ = 1` admits a linearly independent finite subset `F ⊆ Z` and nonnegative weights
`c : F → ℝ` with `∑ v : F, c v ^ p = 1` and `∑ v : F, c v • (v : X) = x`. -/
theorem exists_linearIndependent_mem_pConvexHull_of_norm_eq_one
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    {x : X} (hx : ‖x‖ = 1) :
    ∃ (F : Finset X) (c : F → ℝ),
      (F : Set X) ⊆ Z ∧ LinearIndependent ℝ (Subtype.val : F → X) ∧
        (∀ v : F, 0 ≤ c v) ∧ (∑ v : F, c v ^ p = 1) ∧ ∑ v : F, c v • (v : X) = x := by
  have hxZ : x ∈ pConvexHull p Z := by rw [hZball]; exact hx.le
  obtain ⟨F, c, hFZ, hli, hc_pos, hsum_p, hsum_v⟩ :=
    exists_linearIndependent_of_mem_pConvexHull_of_norm_eq_one hsub hsmul hZsub hxZ hx
  exact ⟨F, c, hFZ, hli, fun v ↦ (hc_pos v).le, hsum_p, hsum_v⟩

/-- Whenever `pConvexHull p Z = {y : X | ‖y‖ ≤ 1}` in a real vector space with a `p`-subadditive,
`ℝ`-homogeneous norm functional, `Z` spans `X` over `ℝ`. -/
theorem span_eq_top_of_pConvexHull_eq_closedUnitBall
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) :
    Submodule.span ℝ Z = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rcases eq_or_lt_of_le (hsub.norm_nonneg y) with hy0 | hy_pos
  · have hy_ball : y ∈ {w : X | ‖w‖ ≤ 1} := by change ‖y‖ ≤ 1; linarith
    rw [← hZball] at hy_ball
    exact pConvexHull_subset_span p Z hy_ball
  · let u : X := ‖y‖⁻¹ • y
    have hu_ball : u ∈ {w : X | ‖w‖ ≤ 1} := by
      change ‖‖y‖⁻¹ • y‖ ≤ 1
      rw [hsmul, abs_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    rw [← hZball] at hu_ball
    have hy_eq : y = ‖y‖ • u := by dsimp only [u]; rw [smul_inv_smul₀ hy_pos.ne']
    rw [hy_eq]
    exact Submodule.smul_mem _ ‖y‖ (pConvexHull_subset_span p Z hu_ball)

/-- Upper `p`-norm bound with respect to any finite basis drawn from `Z ⊆ {y : X | ‖y‖ ≤ 1}`:
if `x = ∑ i, a i • b i`, then `‖x‖ ^ p ≤ ∑ i, |a i| ^ p`. -/
theorem norm_rpow_le_sum_of_basis_subset
    {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [Fintype ι] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (b : Module.Basis ι ℝ X) (hbZ : ∀ i, b i ∈ Z) (a : ι → ℝ) {x : X}
    (hx : x = ∑ i, a i • b i) :
    ‖x‖ ^ p ≤ ∑ i, |a i| ^ p := by
  rw [hx]
  exact norm_rpow_le_sum_of_subset_closedUnitBall hsub hsmul Finset.univ
    (fun i _ ↦ hZsub (hbZ i)) a

/-- **Attainment of the `p`-norm on a basis in `Z`**: on a finite-dimensional real vector space
equipped with a faithful, `ℝ`-homogeneous, `p`-subadditive norm where `Z ⊆ {y : X | ‖y‖ ≤ 1}`
satisfies `pConvexHull p Z = {y : X | ‖y‖ ≤ 1}`, every `x : X` admits a basis
`b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X` in `Z` and coordinates `a` such that
`x = ∑ i, a i • b i` and `‖x‖ ^ p = ∑ i, |a i| ^ p`. -/
theorem exists_basis_norm_rpow_eq_sum
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [FiniteDimensional ℝ X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p)
    (h0 : ∀ y : X, ‖y‖ = 0 ↔ y = 0)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖)
    {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    (x : X) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (a : Fin (Module.finrank ℝ X) → ℝ),
      (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ ‖x‖ ^ p = ∑ i, |a i| ^ p := by
  classical
  have hZspan : ⊤ ≤ Submodule.span ℝ Z :=
    (span_eq_top_of_pConvexHull_eq_closedUnitBall hsub hsmul hZball).ge
  rcases eq_or_lt_of_le (hsub.norm_nonneg x) with hx0 | hx_pos
  · have hx_eq0 : x = 0 := (h0 x).mp hx0.symm
    let b₀ := Module.Basis.ofSpan hZspan
    let _ : Fintype ((linearIndepOn_empty ℝ (id : X → X)).extend (empty_subset Z)) :=
      FiniteDimensional.fintypeBasisIndex b₀
    let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
    refine ⟨b₀.reindex e, 0, fun i ↦ ?_, by simp [hx_eq0],
      by simp [← hx0, Real.zero_rpow hsub.pos.ne']⟩
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hZspan (mem_range_self _)
  · let u : X := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [hsmul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨F, c, hFZ, hli, hc_nn, hc_sum, hu_eq⟩ :=
      exists_linearIndependent_mem_pConvexHull_of_norm_eq_one hsub hsmul hZsub hZball hu_norm
    have hli_on : LinearIndepOn ℝ id (F : Set X) := hli
    let b₀ := Module.Basis.extendLe hli_on hFZ hZspan
    let B : Set X := hli_on.extend hFZ
    let _ : Fintype B := FiniteDimensional.fintypeBasisIndex b₀
    let e : B ≃ Fin (Module.finrank ℝ X) :=
      Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
    let b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X := b₀.reindex e
    have hFB : (F : Set X) ⊆ B := hli_on.subset_extend hFZ
    let a : Fin (Module.finrank ℝ X) → ℝ := fun i ↦
      if hi : ((e.symm i : B) : X) ∈ F then ‖x‖ * c ⟨(e.symm i : B), hi⟩ else 0
    have hb_in_Z : ∀ i, b i ∈ Z := fun i ↦ by
      dsimp only [b]; rw [Module.Basis.reindex_apply]
      exact Module.Basis.extendLe_subset hli_on hFZ hZspan (mem_range_self _)
    have hb_val : ∀ i, b i = ((e.symm i : B) : X) := fun i ↦ by
      dsimp only [b]; rw [Module.Basis.reindex_apply]
      exact Module.Basis.extendLe_apply_self hli_on hFZ hZspan (e.symm i)
    let emb : F → Fin (Module.finrank ℝ X) := fun v ↦ e ⟨v.val, hFB v.property⟩
    have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦ by
      have h' : (⟨v₁.val, hFB v₁.property⟩ : B) = ⟨v₂.val, hFB v₂.property⟩ := e.injective h
      exact Subtype.ext (congrArg (Subtype.val : B → X) h')
    have hemb_symm : ∀ v : F, ((e.symm (emb v) : B) : X) = v.val := fun v ↦ by
      dsimp only [emb]; rw [e.symm_apply_apply]
    have ha_emb : ∀ v : F, a (emb v) = ‖x‖ * c v := fun v ↦ by
      dsimp only [a]
      have hmem : ((e.symm (emb v) : B) : X) ∈ F := by rw [hemb_symm v]; exact v.property
      simp only [hmem, ↓reduceDIte]
      congr 2; exact Subtype.ext (hemb_symm v)
    have ha_outside : ∀ i, i ∉ Finset.univ.image emb → a i = 0 := fun i hi ↦ by
      dsimp only [a]; split_ifs with hmem
      · exfalso
        refine hi (Finset.mem_image.mpr ⟨⟨(e.symm i : B).val, hmem⟩, Finset.mem_univ _, ?_⟩)
        dsimp only [emb]
        have hsub_eq : (⟨(e.symm i : B).val, hFB hmem⟩ : B) = e.symm i := rfl
        rw [hsub_eq, e.apply_symm_apply]
      · rfl
    refine ⟨b, a, hb_in_Z, ?_, ?_⟩
    · have hsum_x : ∑ i, a i • b i = ∑ v : F, (‖x‖ * c v) • (v : X) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
          (fun i _ hi ↦ by rw [ha_outside i hi, zero_smul]),
          Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [ha_emb v, hb_val (emb v), hemb_symm v]
      rw [hsum_x]; simp_rw [mul_smul]
      rw [← Finset.smul_sum, hu_eq]; dsimp only [u]; rw [smul_inv_smul₀ hx_pos.ne']
    · have hsum_p : ∑ i, |a i| ^ p = ∑ v : F, |‖x‖ * c v| ^ p := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
          (fun i _ hi ↦ by rw [ha_outside i hi, abs_zero, Real.zero_rpow hsub.pos.ne']),
          Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [ha_emb v]
      have hfactor : ∑ v : F, |‖x‖ * c v| ^ p = ‖x‖ ^ p * ∑ v : F, c v ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          rw [abs_of_nonneg (mul_nonneg hx_pos.le (hc_nn v)), Real.mul_rpow hx_pos.le (hc_nn v)]
      rw [hsum_p, hfactor, hc_sum, mul_one]

/-- **`IsLeast` basis representation of `‖x‖ ^ p`**: `‖x‖ ^ p` is the attained minimum of
`∑ i, |a i| ^ p` over all bases `b` of `X` in `Z` and coordinate representations
`x = ∑ i, a i • b i`. -/
theorem isLeast_basis_norm_rpow
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [FiniteDimensional ℝ X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p) (h0 : ∀ y : X, ‖y‖ = 0 ↔ y = 0)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    IsLeast
      {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = ∑ i, |a i| ^ p} (‖x‖ ^ p) :=
  ⟨exists_basis_norm_rpow_eq_sum hsub h0 hsmul hZsub hZball x, by
    rintro r ⟨b, a, hbZ, hx_eq, rfl⟩
    exact norm_rpow_le_sum_of_basis_subset hsub hsmul hZsub b hbZ a hx_eq⟩

/-- **Basis infimum formula for `‖x‖ ^ p`**:
`‖x‖ ^ p = sInf {∑ i, |a i| ^ p | b basis in Z, x = ∑ i, a i • b i}`. -/
theorem norm_rpow_eq_sInf_basis
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [FiniteDimensional ℝ X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p) (h0 : ∀ y : X, ‖y‖ = 0 ↔ y = 0)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    ‖x‖ ^ p =
      sInf {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = ∑ i, |a i| ^ p} :=
  (isLeast_basis_norm_rpow hsub h0 hsmul hZsub hZball x).csInf_eq.symm

/-- **`IsLeast` basis representation of `‖x‖`**: `‖x‖` is the attained minimum of
`(∑ i, |a i| ^ p) ^ (1 / p)` over all bases `b` of `X` in `Z` and coordinate representations
`x = ∑ i, a i • b i`. -/
theorem isLeast_basis_norm
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [FiniteDimensional ℝ X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p) (h0 : ∀ y : X, ‖y‖ = 0 ↔ y = 0)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    IsLeast
      {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = (∑ i, |a i| ^ p) ^ (1 / p)} ‖x‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, a, hbZ, hx_eq, hrpow⟩ := exists_basis_norm_rpow_eq_sum hsub h0 hsmul hZsub hZball x
    refine ⟨b, a, hbZ, hx_eq, ?_⟩
    rw [← hrpow, ← Real.rpow_mul (hsub.norm_nonneg x), mul_one_div_cancel hsub.pos.ne',
      Real.rpow_one]
  · rintro r ⟨b, a, hbZ, hx_eq, rfl⟩
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hsub.norm_nonneg x) p)
      (norm_rpow_le_sum_of_basis_subset hsub hsmul hZsub b hbZ a hx_eq)
      (one_div_pos.mpr hsub.pos).le
    rwa [← Real.rpow_mul (hsub.norm_nonneg x), mul_one_div_cancel hsub.pos.ne',
      Real.rpow_one] at hpow

/-- **Basis infimum formula for `‖x‖`**:
`‖x‖ = sInf {(∑ i, |a i| ^ p) ^ (1 / p) | b basis in Z, x = ∑ i, a i • b i}`. -/
theorem norm_eq_sInf_basis
    {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [FiniteDimensional ℝ X] {p : ℝ}
    (hsub : IsPSubadditiveNorm X p) (h0 : ∀ y : X, ‖y‖ = 0 ↔ y = 0)
    (hsmul : ∀ (c : ℝ) (y : X), ‖c • y‖ = |c| * ‖y‖) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    ‖x‖ =
      sInf {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = (∑ i, |a i| ^ p) ^ (1 / p)} :=
  (isLeast_basis_norm hsub h0 hsmul hZsub hZball x).csInf_eq.symm

end PCaratheodory

end PaperLib.Convex

namespace PaperLib.NormedSpace

section PBanachCorollaries

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ}

/-- `IsPBanachSpace` corollary of
`PaperLib.Convex.exists_linearIndependent_mem_pConvexHull_of_norm_eq_one`. -/
theorem IsPBanachSpace.exists_linearIndependent_mem_pConvexHull_of_norm_eq_one
    (hX : IsPBanachSpace X p) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : PaperLib.Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) {x : X} (hx : ‖x‖ = 1) :
    ∃ (F : Finset X) (c : F → ℝ),
      (F : Set X) ⊆ Z ∧ LinearIndependent ℝ (Subtype.val : F → X) ∧
        (∀ v : F, 0 ≤ c v) ∧ (∑ v : F, c v ^ p = 1) ∧ ∑ v : F, c v • (v : X) = x :=
  PaperLib.Convex.exists_linearIndependent_mem_pConvexHull_of_norm_eq_one
    hX.isPSubadditiveNorm hX.norm_smul hZsub hZball hx

/-- `IsPBanachSpace` corollary of `PaperLib.Convex.exists_basis_norm_rpow_eq_sum`. -/
theorem IsPBanachSpace.exists_basis_norm_rpow_eq_sum [FiniteDimensional ℝ X]
    (hX : IsPBanachSpace X p) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : PaperLib.Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (a : Fin (Module.finrank ℝ X) → ℝ),
      (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ ‖x‖ ^ p = ∑ i, |a i| ^ p :=
  PaperLib.Convex.exists_basis_norm_rpow_eq_sum
    hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul hZsub hZball x

/-- `IsPBanachSpace` corollary of `PaperLib.Convex.norm_rpow_eq_sInf_basis`. -/
theorem IsPBanachSpace.norm_rpow_eq_sInf_basis [FiniteDimensional ℝ X]
    (hX : IsPBanachSpace X p) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : PaperLib.Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    ‖x‖ ^ p =
      sInf {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = ∑ i, |a i| ^ p} :=
  PaperLib.Convex.norm_rpow_eq_sInf_basis
    hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul hZsub hZball x

/-- `IsPBanachSpace` corollary of `PaperLib.Convex.norm_eq_sInf_basis`. -/
theorem IsPBanachSpace.norm_eq_sInf_basis [FiniteDimensional ℝ X]
    (hX : IsPBanachSpace X p) {Z : Set X} (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1})
    (hZball : PaperLib.Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1}) (x : X) :
    ‖x‖ =
      sInf {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = (∑ i, |a i| ^ p) ^ (1 / p)} :=
  PaperLib.Convex.norm_eq_sInf_basis
    hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul hZsub hZball x

end PBanachCorollaries

/-! ### 5. Linear Dimension of `EllHalfTwo` and `[Nontrivial]` Witnesses -/

namespace EllHalfTwo

open _root_.NormedSpace.EllHalfTwo

/-- Coordinate `ℝ`-linear equivalence `EllHalfTwo ≃ₗ[ℝ] ℝ × ℝ`. -/
def linearEquivProd : _root_.NormedSpace.EllHalfTwo ≃ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.fst, z.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem linearEquivProd_apply (z : _root_.NormedSpace.EllHalfTwo) :
    linearEquivProd z = (z.fst, z.snd) := by rfl

@[simp, grind =]
theorem linearEquivProd_symm_apply (q : ℝ × ℝ) :
    linearEquivProd.symm q = ⟨q.1, q.2⟩ := by rfl

private noncomputable def stdBasis : Module.Basis (Fin 2) ℝ _root_.NormedSpace.EllHalfTwo :=
  Module.Basis.mk (v := ![e₁, e₂])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 := congrArg fst hg
      have h2 := congrArg snd hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_fst, add_snd,
        smul_fst, smul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd, zero_fst, zero_snd, mul_one, mul_zero,
        add_zero, zero_add] at h1 h2
      intro i; fin_cases i
      · exact h1
      · exact h2)
    (by
      intro z _
      have hz : z = z.fst • e₁ + z.snd • e₂ := by ext <;> simp
      rw [hz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ z.fst (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ z.snd (Submodule.subset_span ⟨1, rfl⟩)))

/-- `EllHalfTwo` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ _root_.NormedSpace.EllHalfTwo :=
  FiniteDimensional.of_injective linearEquivProd.toLinearMap linearEquivProd.injective

/-- `EllHalfTwo` has real vector-space dimension `2`. -/
@[simp]
theorem finrank_eq_two : Module.finrank ℝ _root_.NormedSpace.EllHalfTwo = 2 := by
  rw [Module.finrank_eq_card_basis stdBasis, Fintype.card_fin]

end EllHalfTwo

end PaperLib.NormedSpace

namespace PaperLib.Convex

open _root_.NormedSpace

/-- Positive witness on `ℝ`: the unit interval `[-1, 1]` is `p`-convex for every `0 < p ≤ 1`. -/
theorem isPConvex_Icc_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPConvex p (Set.Icc (-1 : ℝ) 1) := by
  have heq : Set.Icc (-1 : ℝ) 1 = {x : ℝ | ‖x‖ ≤ 1} := by ext x; simp [Real.norm_eq_abs, abs_le]
  rw [heq]; exact isPConvex_closedBall (PaperLib.NormedSpace.isPBanachSpace_real hp0 hp1) 1

/-- Exact `p`-convex hull witness on `ℝ`: `pConvexHull p {-1, 1} = [-1, 1]` for every `0 < p ≤ 1`.
-/
theorem pConvexHull_pair_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    pConvexHull p ({(-1 : ℝ), 1} : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by
  refine Subset.antisymm (pConvexHull_min ?_ (isPConvex_Icc_real hp0 hp1)) fun x hx ↦ ?_
  · rintro x (rfl | rfl) <;> constructor <;> norm_num
  · have hsym : ∀ z ∈ ({(-1 : ℝ), 1} : Set ℝ), -z ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
      rintro z (rfl | rfl) <;> simp
    rw [mem_pConvexHull_iff_abs_of_symmetric_nonempty hp0 hp1 ⟨-1, by simp⟩ hsym]
    refine ⟨{1}, fun _ ↦ x, ?_, ?_, by simp⟩
    · intro z hz; rw [Finset.mem_coe, Finset.mem_singleton] at hz; subst hz; simp
    · simp only [Finset.sum_singleton]
      exact (Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) hp0.le).trans_eq (Real.one_rpow p)

/-- Negative witness: for `0 < p < 1`, no nonzero singleton `{x}` in a real vector space is
`p`-convex (contrasting with `p = 1`, where every singleton is convex). -/
theorem not_isPConvex_singleton_of_lt_one {X : Type*} [AddCommGroup X] [Module ℝ X]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : X} (hx : x ≠ 0) :
    ¬ IsPConvex p ({x} : Set X) := by
  intro h
  let a : ℝ := (2 : ℝ) ^ (-(1 / p))
  have ha0 : 0 ≤ a := Real.rpow_nonneg zero_le_two _
  have hap : a ^ p + a ^ p = 1 := by
    have h1 : a ^ p = 1 / 2 := by
      dsimp only [a]
      rw [← Real.rpow_mul zero_le_two, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
      norm_num
    linarith
  have hmem := h.add_smul_mem (mem_singleton x) (mem_singleton x) ha0 ha0 hap
  rw [mem_singleton_iff, ← add_smul] at hmem
  have hdiff : (2 * a - 1) • x = 0 := by rw [sub_smul, one_smul, two_mul, hmem, sub_self]
  have h2a_lt : 2 * a < 1 := by
    dsimp only [a]
    have h1lt : 1 < 1 / p := (one_lt_div hp0).mpr hp1
    calc 2 * (2 : ℝ) ^ (-(1 / p))
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / p)) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + -(1 / p)) := (Real.rpow_add two_pos 1 (-(1 / p))).symm
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  exact hx ((smul_eq_zero.mp hdiff).resolve_left (by linarith))

/-- Concrete negative witness on `ℝ`: `{1}` is not `p`-convex for any `0 < p < 1`. -/
theorem not_isPConvex_singleton_one_real {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ IsPConvex p ({(1 : ℝ)} : Set ℝ) :=
  not_isPConvex_singleton_of_lt_one hp0 hp1 one_ne_zero

/-- Positive non-normable witness: every closed ball `{y : EllHalfTwo | ‖y‖ ≤ R}` of `EllHalfTwo`
($\ell^{1/2}_2$) is `(1 / 2)`-convex. -/
theorem isPConvex_closedBall_ellHalfTwo (R : ℝ) :
    IsPConvex (1 / 2) {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ R} :=
  isPConvex_closedBall PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo R

/-- Negative witness on `EllHalfTwo`: the closed unit ball `{y : EllHalfTwo | ‖y‖ ≤ 1}` is NOT
`1`-convex (`‖(1 / 2) • e₁ + (1 / 2) • e₂‖ = 2 > 1`). -/
theorem not_isPConvex_one_closedUnitBall_ellHalfTwo :
    ¬ IsPConvex 1 {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ 1} := by
  intro h
  have he₁ : _root_.NormedSpace.EllHalfTwo.e₁ ∈
      {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ 1} := by
    change ‖_root_.NormedSpace.EllHalfTwo.e₁‖ ≤ 1; rw [_root_.NormedSpace.EllHalfTwo.norm_e₁]
  have he₂ : _root_.NormedSpace.EllHalfTwo.e₂ ∈
      {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ 1} := by
    change ‖_root_.NormedSpace.EllHalfTwo.e₂‖ ≤ 1; rw [_root_.NormedSpace.EllHalfTwo.norm_e₂]
  have hmid := h.add_smul_mem he₁ he₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change ‖(1 / 2 : ℝ) • _root_.NormedSpace.EllHalfTwo.e₁ +
    (1 / 2 : ℝ) • _root_.NormedSpace.EllHalfTwo.e₂‖ ≤ 1 at hmid
  rw [← smul_add, PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo.norm_smul,
    _root_.NormedSpace.EllHalfTwo.norm_e₁_add_e₂] at hmid
  norm_num at hmid

/-- Negative witness on `EllHalfTwo`: the closed unit ball `{y : EllHalfTwo | ‖y‖ ≤ 1}` is not
convex over `ℝ`. -/
theorem not_convex_closedUnitBall_ellHalfTwo :
    ¬ Convex ℝ {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ 1} :=
  mt isPConvex_one_iff_convex.mpr not_isPConvex_one_closedUnitBall_ellHalfTwo

/-- The four-point symmetric cross `{e₁, -e₁, e₂, -e₂}` in `EllHalfTwo` ($\ell^{1/2}_2$). -/
def ellHalfTwoCross : Set _root_.NormedSpace.EllHalfTwo :=
  {_root_.NormedSpace.EllHalfTwo.e₁, -_root_.NormedSpace.EllHalfTwo.e₁,
    _root_.NormedSpace.EllHalfTwo.e₂, -_root_.NormedSpace.EllHalfTwo.e₂}

theorem ellHalfTwoCross_def :
    ellHalfTwoCross =
      {_root_.NormedSpace.EllHalfTwo.e₁, -_root_.NormedSpace.EllHalfTwo.e₁,
        _root_.NormedSpace.EllHalfTwo.e₂, -_root_.NormedSpace.EllHalfTwo.e₂} := by rfl

private lemma ellHalfTwoCross_subset_closedUnitBall :
    ellHalfTwoCross ⊆ {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ 1} := by
  rintro z (rfl | rfl | rfl | rfl)
  · change ‖_root_.NormedSpace.EllHalfTwo.e₁‖ ≤ 1; rw [_root_.NormedSpace.EllHalfTwo.norm_e₁]
  · change ‖-_root_.NormedSpace.EllHalfTwo.e₁‖ ≤ 1
    rw [PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo.norm_neg,
      _root_.NormedSpace.EllHalfTwo.norm_e₁]
  · change ‖_root_.NormedSpace.EllHalfTwo.e₂‖ ≤ 1; rw [_root_.NormedSpace.EllHalfTwo.norm_e₂]
  · change ‖-_root_.NormedSpace.EllHalfTwo.e₂‖ ≤ 1
    rw [PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo.norm_neg,
      _root_.NormedSpace.EllHalfTwo.norm_e₂]

private lemma ellHalfTwoCross_symmetric : ∀ z ∈ ellHalfTwoCross, -z ∈ ellHalfTwoCross := by
  rintro z (rfl | rfl | rfl | rfl)
  · exact Or.inr (Or.inl rfl)
  · rw [neg_neg]; exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [neg_neg]; exact Or.inr (Or.inr (Or.inl rfl))

/-- Exact `(1 / 2)`-convex hull evaluation on `EllHalfTwo`:
`pConvexHull (1 / 2) {e₁, -e₁, e₂, -e₂} = {y : EllHalfTwo | ‖y‖ ≤ 1}`. -/
theorem pConvexHull_half_ellHalfTwoCross :
    pConvexHull (1 / 2) ellHalfTwoCross = {y : _root_.NormedSpace.EllHalfTwo | ‖y‖ ≤ 1} := by
  classical
  refine Subset.antisymm
    (pConvexHull_min ellHalfTwoCross_subset_closedUnitBall (isPConvex_closedBall_ellHalfTwo 1)) ?_
  intro y hy
  change ‖y‖ ≤ 1 at hy
  rw [_root_.NormedSpace.EllHalfTwo.norm_def] at hy
  have hsum_sqrt : Real.sqrt |y.fst| + Real.sqrt |y.snd| ≤ 1 := by
    nlinarith [Real.sqrt_nonneg |y.fst|, Real.sqrt_nonneg |y.snd|]
  rw [mem_pConvexHull_iff_abs_of_symmetric_nonempty (by norm_num) (by norm_num)
    ⟨_root_.NormedSpace.EllHalfTwo.e₁, Or.inl rfl⟩ ellHalfTwoCross_symmetric]
  have he₁_ne_e₂ : _root_.NormedSpace.EllHalfTwo.e₁ ≠ _root_.NormedSpace.EllHalfTwo.e₂ :=
    fun h ↦ by
      have h1 := congrArg _root_.NormedSpace.EllHalfTwo.fst h
      simp only [_root_.NormedSpace.EllHalfTwo.e₁_fst,
        _root_.NormedSpace.EllHalfTwo.e₂_fst] at h1
      exact one_ne_zero h1
  let c : _root_.NormedSpace.EllHalfTwo → ℝ := fun z ↦
    if z = _root_.NormedSpace.EllHalfTwo.e₁ then y.fst else y.snd
  refine ⟨{_root_.NormedSpace.EllHalfTwo.e₁, _root_.NormedSpace.EllHalfTwo.e₂}, c, ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [Finset.sum_pair he₁_ne_e₂]
    have hc1 : c _root_.NormedSpace.EllHalfTwo.e₁ = y.fst := by simp [c]
    have hc2 : c _root_.NormedSpace.EllHalfTwo.e₂ = y.snd := by simp [c, he₁_ne_e₂.symm]
    rw [hc1, hc2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact hsum_sqrt
  · rw [Finset.sum_pair he₁_ne_e₂]
    have hc1 : c _root_.NormedSpace.EllHalfTwo.e₁ = y.fst := by simp [c]
    have hc2 : c _root_.NormedSpace.EllHalfTwo.e₂ = y.snd := by simp [c, he₁_ne_e₂.symm]
    rw [hc1, hc2]; ext <;> simp

/-- Strict separation between `(1 / 2)`-convex and `1`-convex hulls in `EllHalfTwo`:
`pConvexHull (1 / 2) ellHalfTwoCross ⊂ pConvexHull 1 ellHalfTwoCross`. -/
theorem pConvexHull_half_ssubset_pConvexHull_one_ellHalfTwoCross :
    pConvexHull (1 / 2) ellHalfTwoCross ⊂ pConvexHull 1 ellHalfTwoCross := by
  have h0 : (0 : _root_.NormedSpace.EllHalfTwo) ∈ pConvexHull 1 ellHalfTwoCross :=
    zero_mem_pConvexHull_of_symmetric_nonempty zero_lt_one
      ⟨_root_.NormedSpace.EllHalfTwo.e₁, Or.inl rfl⟩ ellHalfTwoCross_symmetric
  refine ssubset_iff_subset_ne.mpr
    ⟨pConvexHull_min (subset_pConvexHull 1 ellHalfTwoCross)
      ((isPConvex_pConvexHull 1 ellHalfTwoCross).mono_of_zero_mem (by norm_num) (by norm_num) h0),
      fun heq ↦ ?_⟩
  let w : _root_.NormedSpace.EllHalfTwo :=
    (1 / 2 : ℝ) • _root_.NormedSpace.EllHalfTwo.e₁ +
      (1 / 2 : ℝ) • _root_.NormedSpace.EllHalfTwo.e₂
  have hw1 : w ∈ pConvexHull 1 ellHalfTwoCross :=
    (isPConvex_pConvexHull 1 ellHalfTwoCross).add_smul_mem
      (subset_pConvexHull 1 ellHalfTwoCross (Or.inl rfl))
      (subset_pConvexHull 1 ellHalfTwoCross (Or.inr (Or.inr (Or.inl rfl))))
      (by norm_num) (by norm_num) (by norm_num)
  rw [← heq, pConvexHull_half_ellHalfTwoCross] at hw1
  change ‖w‖ ≤ 1 at hw1; dsimp only [w] at hw1
  rw [← smul_add, PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo.norm_smul,
    _root_.NormedSpace.EllHalfTwo.norm_e₁_add_e₂] at hw1
  norm_num at hw1

/-- Non-normable witness for the finite-dimensional basis infimum formula: on `EllHalfTwo`
($\ell^{1/2}_2$, dimension `2`, `p = 1 / 2`) with `Z = ellHalfTwoCross`, every `x : EllHalfTwo`
satisfies `‖x‖ = sInf {(∑ i, |a i| ^ (1 / 2)) ^ (1 / (1 / 2)) | ...}`. -/
theorem norm_eq_sInf_basis_ellHalfTwo (x : _root_.NormedSpace.EllHalfTwo) :
    ‖x‖ =
      sInf {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ _root_.NormedSpace.EllHalfTwo)) ℝ
          _root_.NormedSpace.EllHalfTwo)
        (a : Fin (Module.finrank ℝ _root_.NormedSpace.EllHalfTwo) → ℝ),
        (∀ i, b i ∈ ellHalfTwoCross) ∧ x = ∑ i, a i • b i ∧
          r = (∑ i, |a i| ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))} :=
  PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo.norm_eq_sInf_basis
    ellHalfTwoCross_subset_closedUnitBall pConvexHull_half_ellHalfTwoCross x

end PaperLib.Convex
