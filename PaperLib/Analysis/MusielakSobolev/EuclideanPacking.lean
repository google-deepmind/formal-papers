/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Euclidean Packing, Lattice Cube Tilings, and Interior Fractional `L¹` Precompactness

Geometric and measure-theoretic infrastructure on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin d)` supporting fractional Musielak--Sobolev spaces and embeddings:

1. **Hyperplane splitting & convex Lipschitz domains**: `EuclideanSpace.splitProdEquiv` gives a
   linear isometry equivalence `EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ]
   WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`, yielding `Set.IsLipschitzDomain` for every open
   convex set, open ball, and open lattice cube.
2. **Open lattice cube tilings (`MeasureTheory.openLatticeCube`)**: open cubes
   `{x | ∀ i, r * z i < x i ∧ x i < r * (z i + 1)}` for scale `r : ℝ` and lattice point
   `z : Fin d → ℤ`, together with `openUnitLatticeCube`, `openLatticeCubeShift`, pairwise
   disjointness, null-boundary coverage of `Set.univ`, countable `tsum` integral and double-integral
   decompositions, and ball containment `openLatticeCube d r z ⊆ Metric.ball c (r * √d)`.
3. **Orthogonal packing on spheres (`exists_disjoint_linearIsometry_balls`)**: for an inner product
   space `E` of dimension at least `2` and any vector `y : E` with `m * r ≤ ‖y‖`, explicit planar
   rotations construct `m` linear isometries whose images of `y` lie at the centres of pairwise
   disjoint open `r`-balls.
4. **Interior `L¹` precompactness (`exists_subseq_tendsto_L1_of_bounded_fractionalGagliardo`)**:
   any sequence bounded in `Lᵖ(Ω)` (`1 < p`) on a bounded open subset `Ω ⊆ ℝ^d` with uniformly
   bounded fractional `W^{s,p}(Ω)` Gagliardo seminorm (`0 < s < 1`) admits an `L¹(Ω)`-convergent
   subsequence, via compact interior sets `K_r`, Hölder tails on `Ω \ K_r`, ball-average Gagliardo
   approximation on `K_r`, and Arzelà--Ascoli finite nets.

## Main declarations

* `EuclideanSpace.splitProdEquiv`, `Convex.isLipschitzDomain_euclideanSpace`,
  `Metric.isLipschitzDomain_ball_euclideanSpace`.
* `MeasureTheory.openLatticeCube`, `MeasureTheory.openUnitLatticeCube`,
  `MeasureTheory.openLatticeCubeShift`, `MeasureTheory.openLatticeCubeCenter`,
  `MeasureTheory.isOpen_openLatticeCube`, `MeasureTheory.convex_openLatticeCube`,
  `MeasureTheory.isBounded_openLatticeCube`, `MeasureTheory.isLipschitzDomain_openLatticeCube`,
  `MeasureTheory.pairwise_disjoint_openLatticeCube`,
  `MeasureTheory.volume_sdiff_iUnion_openLatticeCube_eq_zero`,
  `MeasureTheory.lintegral_eq_tsum_openLatticeCube`,
  `MeasureTheory.tsum_openLatticeCube_prod_lintegral_le`,
  `MeasureTheory.openLatticeCube_subset_ball`.
* `MeasureTheory.exists_disjoint_linearIsometry_balls`.
* `MeasureTheory.exists_subseq_tendsto_L1_of_bounded_fractionalGagliardo`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace Pointwise

/-! ### 1. Hyperplane splitting and convex Lipschitz domains -/

section SplittingAndConvex

namespace EuclideanSpace

/-- Splitting off the leading coordinate gives a linear isometry equivalence between
`EuclideanSpace ℝ (Fin (n + 1))` and `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`. -/
def splitProdEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toLinearEquiv :=
    ((EuclideanSpace.consEquivL ℝ n).symm.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ _).symm
  norm_map' x := by
    have hsq : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        ‖v‖ ^ 2 = ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq]
    have hsqn : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ 2 = ∑ i : Fin n, ‖w i‖ ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖WithLp.toLp 2 ((EuclideanSpace.consEquivL ℝ n).symm x)‖ ^ 2 = ‖x‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, hsq, Fin.sum_univ_succ]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hsqn,
      EuclideanSpace.consEquivL_symm_apply_fst, EuclideanSpace.consEquivL_symm_apply_snd]

theorem splitProdEquiv_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    splitProdEquiv n x = WithLp.toLp 2 ((EuclideanSpace.consEquivL ℝ n).symm x) := rfl

@[simp]
theorem splitProdEquiv_apply_fst (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (splitProdEquiv n x).fst = x 0 := by
  simp [splitProdEquiv_def]

@[simp]
theorem splitProdEquiv_apply_snd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (splitProdEquiv n x).snd i = x i.succ := by
  simp [splitProdEquiv_def]

@[simp]
theorem splitProdEquiv_symm_apply (n : ℕ) (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (splitProdEquiv n).symm z = EuclideanSpace.consEquivL ℝ n z.ofLp := rfl

end EuclideanSpace

/-- Every open convex subset of `EuclideanSpace ℝ (Fin (n + 1))` is a Lipschitz domain modeled on
`ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem Convex.isLipschitzDomain_euclideanSpace {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
  hconv.isLipschitzDomain_of_affineIsometryEquiv hopen
    (EuclideanSpace.splitProdEquiv n).toAffineIsometryEquiv

/-- Every open metric ball in `EuclideanSpace ℝ (Fin (n + 1))` is a Lipschitz domain. -/
theorem Metric.isLipschitzDomain_ball_euclideanSpace {n : ℕ}
    (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    (Metric.ball c r).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
  (convex_ball c r).isLipschitzDomain_euclideanSpace isOpen_ball

end SplittingAndConvex

/-! ### 2. Open lattice cube tilings and `tsum` integral decompositions -/

namespace MeasureTheory

section LatticeCubes

/-- Open axis-aligned cube of side length `r` indexed by `z : Fin d → ℤ`:
`{x | ∀ i, r * z i < x i ∧ x i < r * (z i + 1)}`. -/
def openLatticeCube (d : ℕ) (r : ℝ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, r * (z i : ℝ) < x i ∧ x i < r * ((z i : ℝ) + 1)}

/-- The canonical open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitLatticeCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  openLatticeCube d 1 0

/-- Lattice translation vector `r • z` in `EuclideanSpace ℝ (Fin d)`. -/
def openLatticeCubeShift (d : ℕ) (r : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ r * (z i : ℝ)

/-- Euclidean center of `openLatticeCube d r z`, namely `i ↦ r * ((z i : ℝ) + 1 / 2)`. -/
def openLatticeCubeCenter (d : ℕ) (r : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ r * ((z i : ℝ) + 1 / 2)

theorem openLatticeCube_def (d : ℕ) (r : ℝ) (z : Fin d → ℤ) :
    openLatticeCube d r z =
      {x | ∀ i : Fin d, r * (z i : ℝ) < x i ∧ x i < r * ((z i : ℝ) + 1)} := rfl

theorem openUnitLatticeCube_def (d : ℕ) :
    openUnitLatticeCube d = openLatticeCube d 1 0 := rfl

@[simp, grind =]
theorem mem_openLatticeCube_iff {d : ℕ} {r : ℝ} {z : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openLatticeCube d r z ↔
      ∀ i : Fin d, r * (z i : ℝ) < x i ∧ x i < r * ((z i : ℝ) + 1) := Iff.rfl

@[simp, grind =]
theorem openLatticeCubeShift_apply {d : ℕ} (r : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    openLatticeCubeShift d r z i = r * (z i : ℝ) := rfl

@[simp, grind =]
theorem openLatticeCubeCenter_apply {d : ℕ} (r : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    openLatticeCubeCenter d r z i = r * ((z i : ℝ) + 1 / 2) := rfl

theorem openLatticeCube_eq_vadd (d : ℕ) (r : ℝ) (z : Fin d → ℤ) :
    openLatticeCube d r z = openLatticeCubeShift d r z +ᵥ openLatticeCube d r 0 := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_openLatticeCube_iff, mem_openLatticeCube_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.neg_apply, openLatticeCubeShift_apply, Pi.zero_apply,
    Int.cast_zero, mul_zero, zero_add, mul_one]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem isOpen_openLatticeCube (d : ℕ) (r : ℝ) (z : Fin d → ℤ) :
    IsOpen (openLatticeCube d r z) := by
  have heq : openLatticeCube d r z =
      ⋂ i : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | x i ∈ Ioo (r * (z i : ℝ)) (r * ((z i : ℝ) + 1))} := by
    ext x; simp [mem_openLatticeCube_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem measurableSet_openLatticeCube (d : ℕ) (r : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (openLatticeCube d r z) :=
  (isOpen_openLatticeCube d r z).measurableSet

theorem convex_openLatticeCube (d : ℕ) (r : ℝ) (z : Fin d → ℤ) :
    Convex ℝ (openLatticeCube d r z) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_openLatticeCube_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  intro i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab
    simpa using hy i
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab
      simpa using hx i
    · constructor
      · calc r * (z i : ℝ) = a * (r * (z i : ℝ)) + b * (r * (z i : ℝ)) := by
              rw [← add_mul, hab, one_mul]
          _ < a * x i + b * y i :=
              add_lt_add (mul_lt_mul_of_pos_left (hx i).1 ha')
                (mul_lt_mul_of_pos_left (hy i).1 hb')
      · calc a * x i + b * y i < a * (r * ((z i : ℝ) + 1)) + b * (r * ((z i : ℝ) + 1)) :=
              add_lt_add (mul_lt_mul_of_pos_left (hx i).2 ha')
                (mul_lt_mul_of_pos_left (hy i).2 hb')
          _ = r * ((z i : ℝ) + 1) := by rw [← add_mul, hab, one_mul]

theorem isBounded_openLatticeCube (d : ℕ) (r : ℝ) (z : Fin d → ℤ) :
    Bornology.IsBounded (openLatticeCube d r z) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√d * (|r| * (‖z‖ + 1) + 1), ?_⟩
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hcoord : ∀ i : Fin d, |x i| ≤ |r| * (‖z‖ + 1) + 1 := fun i ↦ by
    have hxi := hx i
    have hzi : |(z i : ℝ)| ≤ ‖z‖ := by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm z i
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_le]
      have h1 : -(|r| * (‖z‖ + 1)) ≤ r * (z i : ℝ) := by
        rw [abs_of_nonneg hr]
        nlinarith [neg_abs_le (z i : ℝ), hzi, hr]
      have h2 : r * ((z i : ℝ) + 1) ≤ |r| * (‖z‖ + 1) := by
        rw [abs_of_nonneg hr]
        nlinarith [le_abs_self (z i : ℝ), hzi, hr]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · rw [abs_le]
      have habs : -r = |r| := (abs_of_neg hr).symm
      have h1 : -(|r| * (‖z‖ + 1)) ≤ r * (z i : ℝ) := by
        nlinarith [habs, le_abs_self (z i : ℝ), hzi]
      have h2 : r * ((z i : ℝ) + 1) ≤ |r| * (‖z‖ + 1) := by
        nlinarith [habs, neg_abs_le (z i : ℝ), hzi]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hsq : ‖x‖ ^ 2 ≤ (√d * (|r| * (‖z‖ + 1) + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _ : Fin d, (|r| * (‖z‖ + 1) + 1) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq₀ (abs_nonneg _) (by positivity)]
          exact hcoord i
      _ = d * (|r| * (‖z‖ + 1) + 1) ^ 2 := by simp [nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Every open lattice cube in `ℝ^{n + 1}` is a Lipschitz domain. -/
theorem isLipschitzDomain_openLatticeCube (n : ℕ) (r : ℝ) (z : Fin (n + 1) → ℤ) :
    (openLatticeCube (n + 1) r z).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
  (convex_openLatticeCube (n + 1) r z).isLipschitzDomain_euclideanSpace
    (isOpen_openLatticeCube (n + 1) r z)

theorem pairwise_disjoint_openLatticeCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on openLatticeCube d r) := by
  intro z₁ z₂ hne
  change Disjoint (openLatticeCube d r z₁) (openLatticeCube d r z₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt₁ : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 :=
    (mul_lt_mul_iff_right₀ hr).1 (h1.1.trans h2.2)
  have hlt₂ : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 :=
    (mul_lt_mul_iff_right₀ hr).1 (h2.1.trans h1.2)
  have hz₁ : z₁ i ≤ z₂ i := Int.lt_add_one_iff.1 (by exact_mod_cast hlt₁)
  have hz₂ : z₂ i ≤ z₁ i := Int.lt_add_one_iff.1 (by exact_mod_cast hlt₂)
  exact le_antisymm hz₁ hz₂

private lemma volume_coord_hyperplane_eq_zero {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp [L] at hmem
  have hvol0 : volume (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume _ hker_ne
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i c
  have heq : {x : EuclideanSpace ℝ (Fin d) | x i = c} =
      v +ᵥ (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have hL : ∀ z : EuclideanSpace ℝ (Fin d), L z = z i := fun _ ↦ rfl
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg, hL, hL,
      neg_add_eq_zero]
    have hvi : v.ofLp i = c := by simp [v]
    rw [hvi]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  rw [heq, measure_vadd, hvol0]

/-- For `r > 0`, the open lattice cubes tile `EuclideanSpace ℝ (Fin d)` up to a Lebesgue-null set
of grid hyperplanes. -/
theorem volume_sdiff_iUnion_openLatticeCube_eq_zero {d : ℕ} {r : ℝ} (hr : 0 < r) :
    volume ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) \ ⋃ z, openLatticeCube d r z) = 0 := by
  refine measure_mono_null (t := ⋃ p : Fin d × ℤ,
      {x : EuclideanSpace ℝ (Fin d) | x p.1 = r * (p.2 : ℝ)}) ?_
    (measure_iUnion_null fun p : Fin d × ℤ ↦ volume_coord_hyperplane_eq_zero p.1 (r * (p.2 : ℝ)))
  intro x hx
  simp only [Set.mem_sdiff, mem_univ, mem_iUnion, mem_openLatticeCube_iff, not_exists, not_forall,
    true_and] at hx
  classical
  let z : Fin d → ℤ := fun i ↦ ⌊x i / r⌋
  obtain ⟨i, hi⟩ := hx z
  have hle : r * (z i : ℝ) ≤ x i := by
    simpa [z, mul_comm] using (le_div_iff₀ hr).1 (Int.floor_le (x i / r))
  have hlt : x i < r * ((z i : ℝ) + 1) := by
    simpa [z, mul_comm] using (div_lt_iff₀ hr).1 (Int.lt_floor_add_one (x i / r))
  refine mem_iUnion.2 ⟨⟨i, z i⟩, ?_⟩
  by_contra hne
  exact hi ⟨lt_of_le_of_ne hle (Ne.symm hne), hlt⟩

/-- Splitting a nonnegative `lintegral` over `EuclideanSpace ℝ (Fin d)` as a `tsum` over all open
lattice cubes `openLatticeCube d r z`. -/
theorem lintegral_eq_tsum_openLatticeCube {d : ℕ} {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' z : Fin d → ℤ, ∫⁻ x in openLatticeCube d r z, f x := by
  have hunion : (⋃ z : Fin d → ℤ, openLatticeCube d r z) =ᵐ[volume]
      (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    ae_eq_univ.2 <| by
      rw [Set.compl_eq_univ_sdiff]
      exact volume_sdiff_iUnion_openLatticeCube_eq_zero hr
  calc ∫⁻ x, f x
      = ∫⁻ x in ⋃ z : Fin d → ℤ, openLatticeCube d r z, f x := by
          conv_lhs =>
            rw [← Measure.restrict_univ (μ := volume), Measure.restrict_congr_set hunion.symm]
    _ = ∑' z : Fin d → ℤ, ∫⁻ x in openLatticeCube d r z, f x :=
          lintegral_iUnion (fun z ↦ measurableSet_openLatticeCube d r z)
            (pairwise_disjoint_openLatticeCube hr) f

/-- Diagonal product `tsum` bound over `openLatticeCube d r z ×ˢ openLatticeCube d r z`. -/
theorem tsum_openLatticeCube_prod_lintegral_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∑' z : Fin d → ℤ, ∫⁻ p in openLatticeCube d r z ×ˢ openLatticeCube d r z, F p ≤
      ∫⁻ p, F p := by
  have hmeas : ∀ z : Fin d → ℤ, MeasurableSet (openLatticeCube d r z ×ˢ openLatticeCube d r z) :=
    fun z ↦ (measurableSet_openLatticeCube d r z).prod (measurableSet_openLatticeCube d r z)
  have hdisj : Pairwise (Disjoint on fun z ↦ openLatticeCube d r z ×ˢ openLatticeCube d r z) :=
    fun z₁ z₂ hne ↦ Set.disjoint_left.2 fun _ hq₁ hq₂ ↦
      Set.disjoint_left.1 (pairwise_disjoint_openLatticeCube hr hne) hq₁.1 hq₂.1
  rw [← lintegral_iUnion hmeas hdisj F]
  exact setLIntegral_le_lintegral _ _

/-- Each open cube `openLatticeCube d r z` of side `r > 0` lies inside the open Euclidean ball
centred at `openLatticeCubeCenter d r z` of radius `r * √d` (when `0 < d`). -/
theorem openLatticeCube_subset_ball {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (z : Fin d → ℤ) :
    openLatticeCube d r z ⊆ Metric.ball (openLatticeCubeCenter d r z) (r * √d) := by
  intro x hx
  rw [mem_ball, dist_eq_norm]
  have hdiff : ∀ i : Fin d, |x i - openLatticeCubeCenter d r z i| < r / 2 := fun i ↦ by
    have hxi := hx i
    rw [openLatticeCubeCenter_apply, abs_lt]
    constructor <;> linarith [hxi.1, hxi.2]
  have hsq : ‖x - openLatticeCubeCenter d r z‖ ^ 2 < (r * √d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hsum : ∑ i : Fin d, ‖(x - openLatticeCubeCenter d r z) i‖ ^ 2 <
        ∑ _ : Fin d, (r / 2) ^ 2 := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
      · rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact ((sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 (hdiff i)).le
      · rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 (hdiff ⟨0, hd⟩)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    refine hsum.trans_le ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [sq_pos_of_pos hr]
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq

end LatticeCubes

/-! ### 3. Orthogonal packing on spheres (`dim E ≥ 2`) -/

section SpherePacking

private def planarRot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e₀ e₁ : E) (θ : ℝ) : E →ₗ[ℝ] E where
  toFun x := x + ((Real.cos θ - 1) * ⟪e₀, x⟫ - Real.sin θ * ⟪e₁, x⟫) • e₀ +
    (Real.sin θ * ⟪e₀, x⟫ + (Real.cos θ - 1) * ⟪e₁, x⟫) • e₁
  map_add' x y := by
    simp only [inner_add_right]
    module
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply]
    module

private def planarRotEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫ = 0) (θ : ℝ) :
    E ≃ₗᵢ[ℝ] E where
  toLinearMap := planarRot e₀ e₁ θ
  invFun := planarRot e₀ e₁ (-θ)
  left_inv x := by
    have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, horth]
    set a := ⟪e₀, x⟫
    set b := ⟪e₁, x⟫
    set x' := planarRot e₀ e₁ θ x
    have hx'0 : ⟪e₀, x'⟫ = Real.cos θ * a - Real.sin θ * b := by
      simp only [x', planarRot, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
        inner_smul_right, h00, horth, mul_one, mul_zero, add_zero]
      ring
    have hx'1 : ⟪e₁, x'⟫ = Real.sin θ * a + Real.cos θ * b := by
      simp only [x', planarRot, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
        inner_smul_right, h10, h11, mul_zero, mul_one, add_zero]
      ring
    change planarRot e₀ e₁ (-θ) x' = x
    rw [show planarRot e₀ e₁ (-θ) x' =
        x' + ((Real.cos (-θ) - 1) * ⟪e₀, x'⟫ - Real.sin (-θ) * ⟪e₁, x'⟫) • e₀ +
          (Real.sin (-θ) * ⟪e₀, x'⟫ + (Real.cos (-θ) - 1) * ⟪e₁, x'⟫) • e₁ from rfl,
      Real.cos_neg, Real.sin_neg, hx'0, hx'1]
    dsimp only [x', planarRot, LinearMap.coe_mk, AddHom.coe_mk]
    have hsc := Real.sin_sq_add_cos_sq θ
    have c1 : ((Real.cos θ - 1) * (Real.cos θ * a - Real.sin θ * b) -
        (-Real.sin θ) * (Real.sin θ * a + Real.cos θ * b)) +
        ((Real.cos θ - 1) * a - Real.sin θ * b) = 0 := by
      linear_combination a * hsc
    have c2 : ((-Real.sin θ) * (Real.cos θ * a - Real.sin θ * b) +
        (Real.cos θ - 1) * (Real.sin θ * a + Real.cos θ * b)) +
        (Real.sin θ * a + (Real.cos θ - 1) * b) = 0 := by
      linear_combination b * hsc
    calc (x + ((Real.cos θ - 1) * a - Real.sin θ * b) • e₀ +
            (Real.sin θ * a + (Real.cos θ - 1) * b) • e₁) +
          ((Real.cos θ - 1) * (Real.cos θ * a - Real.sin θ * b) -
            (-Real.sin θ) * (Real.sin θ * a + Real.cos θ * b)) • e₀ +
          ((-Real.sin θ) * (Real.cos θ * a - Real.sin θ * b) +
            (Real.cos θ - 1) * (Real.sin θ * a + Real.cos θ * b)) • e₁
        = x + ((((Real.cos θ - 1) * (Real.cos θ * a - Real.sin θ * b) -
            (-Real.sin θ) * (Real.sin θ * a + Real.cos θ * b)) +
            ((Real.cos θ - 1) * a - Real.sin θ * b)) • e₀ +
          (((-Real.sin θ) * (Real.cos θ * a - Real.sin θ * b) +
            (Real.cos θ - 1) * (Real.sin θ * a + Real.cos θ * b)) +
            (Real.sin θ * a + (Real.cos θ - 1) * b)) • e₁) := by module
      _ = x := by rw [c1, c2, zero_smul, zero_smul, add_zero, add_zero]
  right_inv x := by
    have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, horth]
    set a := ⟪e₀, x⟫
    set b := ⟪e₁, x⟫
    set x' := planarRot e₀ e₁ (-θ) x
    have hx'0 : ⟪e₀, x'⟫ = Real.cos θ * a + Real.sin θ * b := by
      simp only [x', planarRot, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
        inner_smul_right, Real.cos_neg, Real.sin_neg, h00, horth, mul_one, mul_zero, add_zero]
      ring
    have hx'1 : ⟪e₁, x'⟫ = -Real.sin θ * a + Real.cos θ * b := by
      simp only [x', planarRot, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
        inner_smul_right, Real.cos_neg, Real.sin_neg, h10, h11, mul_zero, mul_one, add_zero]
      ring
    change planarRot e₀ e₁ θ x' = x
    rw [show planarRot e₀ e₁ θ x' =
        x' + ((Real.cos θ - 1) * ⟪e₀, x'⟫ - Real.sin θ * ⟪e₁, x'⟫) • e₀ +
          (Real.sin θ * ⟪e₀, x'⟫ + (Real.cos θ - 1) * ⟪e₁, x'⟫) • e₁ from rfl,
      hx'0, hx'1]
    dsimp only [x', planarRot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Real.cos_neg, Real.sin_neg]
    have hsc := Real.sin_sq_add_cos_sq θ
    have c1 : ((Real.cos θ - 1) * (Real.cos θ * a + Real.sin θ * b) -
        Real.sin θ * (-Real.sin θ * a + Real.cos θ * b)) +
        ((Real.cos θ - 1) * a - (-Real.sin θ) * b) = 0 := by
      linear_combination a * hsc
    have c2 : (Real.sin θ * (Real.cos θ * a + Real.sin θ * b) +
        (Real.cos θ - 1) * (-Real.sin θ * a + Real.cos θ * b)) +
        ((-Real.sin θ) * a + (Real.cos θ - 1) * b) = 0 := by
      linear_combination b * hsc
    calc (x + ((Real.cos θ - 1) * a - (-Real.sin θ) * b) • e₀ +
            ((-Real.sin θ) * a + (Real.cos θ - 1) * b) • e₁) +
          ((Real.cos θ - 1) * (Real.cos θ * a + Real.sin θ * b) -
            Real.sin θ * (-Real.sin θ * a + Real.cos θ * b)) • e₀ +
          (Real.sin θ * (Real.cos θ * a + Real.sin θ * b) +
            (Real.cos θ - 1) * (-Real.sin θ * a + Real.cos θ * b)) • e₁
        = x + ((((Real.cos θ - 1) * (Real.cos θ * a + Real.sin θ * b) -
            Real.sin θ * (-Real.sin θ * a + Real.cos θ * b)) +
            ((Real.cos θ - 1) * a - (-Real.sin θ) * b)) • e₀ +
          ((Real.sin θ * (Real.cos θ * a + Real.sin θ * b) +
            (Real.cos θ - 1) * (-Real.sin θ * a + Real.cos θ * b)) +
            ((-Real.sin θ) * a + (Real.cos θ - 1) * b)) • e₁) := by module
      _ = x := by rw [c1, c2, zero_smul, zero_smul, add_zero, add_zero]
  norm_map' x := by
    have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, horth]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖planarRot e₀ e₁ θ x‖ ^ 2 = ‖x‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    set a := ⟪e₀, x⟫
    set b := ⟪e₁, x⟫
    set c₀ := (Real.cos θ - 1) * a - Real.sin θ * b
    set c₁ := Real.sin θ * a + (Real.cos θ - 1) * b
    change ⟪x + c₀ • e₀ + c₁ • e₁, x + c₀ • e₀ + c₁ • e₁⟫ = ⟪x, x⟫
    have hinner : ⟪x + c₀ • e₀ + c₁ • e₁, x + c₀ • e₀ + c₁ • e₁⟫ =
        ⟪x, x⟫ + 2 * (c₀ * a + c₁ * b) + c₀ ^ 2 + c₁ ^ 2 := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, h00, h11, horth, h10, mul_one, mul_zero, add_zero]
      have hx0 : ⟪x, e₀⟫ = a := real_inner_comm e₀ x
      have hx1 : ⟪x, e₁⟫ = b := real_inner_comm e₁ x
      rw [hx0, hx1]
      ring
    rw [hinner]
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp [c₀, c₁]
    linear_combination (a ^ 2 + b ^ 2) * hsc

private lemma inner_linearComb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (h00 : ⟪e₀, e₀⟫ = 1) (h11 : ⟪e₁, e₁⟫ = 1) (horth : ⟪e₀, e₁⟫ = 0) (a b : ℝ) :
    ⟪a • e₀ + b • e₁, a • e₀ + b • e₁⟫ = a ^ 2 + b ^ 2 := by
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, horth]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, h00, h11, horth, h10]
  ring

/-- **Orthogonal sphere packing**: in a finite-dimensional real inner product space of dimension at
least `2`, for any positive integer `m`, radius `r > 0`, and vector `y` with `m * r ≤ ‖y‖`, there
exist `m` linear isometries `Q : Fin m → (E ≃ₗᵢ[ℝ] E)` whose images `Q i y` have pairwise
disjoint open balls of radius `r`. -/
theorem exists_disjoint_linearIsometry_balls {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    (m : ℕ) {r : ℝ} (hr : 0 < r) {y : E} (hy : (m : ℝ) * r ≤ ‖y‖) :
    ∃ Q : Fin m → (E ≃ₗᵢ[ℝ] E),
      Pairwise (fun i j ↦ Disjoint (Metric.ball (Q i y) r) (Metric.ball (Q j y) r)) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hy_pos : 0 < ‖y‖ := (mul_pos hm_pos hr).trans_le hy
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.1 hy_pos.ne'
  set e₀ : E := ‖y‖⁻¹ • y
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hfin_span : Module.finrank ℝ (ℝ ∙ e₀) = 1 :=
    finrank_span_singleton (smul_ne_zero (inv_ne_zero hy_pos.ne') hy_ne)
  have hfin_orth : 1 ≤ Module.finrank ℝ (ℝ ∙ e₀)ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
    omega
  obtain ⟨v, hv⟩ : ∃ v : (ℝ ∙ e₀)ᗮ, v ≠ 0 := by
    by_contra! hall
    have hsub : Subsingleton (ℝ ∙ e₀)ᗮ := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have h0 : Module.finrank ℝ (ℝ ∙ e₀)ᗮ = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hv_ne : (v : E) ≠ 0 := Subtype.coe_ne_coe.2 hv
  set e₁ : E := ‖(v : E)‖⁻¹ • (v : E)
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
  have horth : ⟪e₀, e₁⟫ = 0 := by
    rw [inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.property, mul_zero]
  let θ : Fin m → ℝ := fun i ↦ (i : ℝ) * (π / m)
  refine ⟨fun i ↦ planarRotEquiv he₀ he₁ horth (θ i), fun i j hij ↦ ?_⟩
  have h2r_sq : (2 * r) ^ 2 ≤ dist (planarRotEquiv he₀ he₁ horth (θ i) y)
      (planarRotEquiv he₀ he₁ horth (θ j) y) ^ 2 := by
    wlog hlt : i < j generalizing i j
    · rw [dist_comm]
      exact this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have h_formula : ∀ k : Fin m, planarRotEquiv he₀ he₁ horth (θ k) y =
        (Real.cos (θ k) * ‖y‖) • e₀ + (Real.sin (θ k) * ‖y‖) • e₁ := fun k ↦ by
      have hy_eq : y = ‖y‖ • e₀ := by
        simp [e₀, smul_smul, mul_inv_cancel₀ hy_pos.ne']
      have he0y : ⟪e₀, y⟫ = ‖y‖ := by
        conv_lhs => rw [hy_eq]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
      have he1y : ⟪e₁, y⟫ = 0 := by
        conv_lhs => rw [hy_eq]
        rw [inner_smul_right, real_inner_comm, horth, mul_zero]
      change planarRot e₀ e₁ (θ k) y = _
      simp only [planarRot, LinearMap.coe_mk, AddHom.coe_mk, he0y, he1y, mul_zero, sub_zero,
        add_zero]
      have hlin : ‖y‖ • e₀ + ((Real.cos (θ k) - 1) * ‖y‖) • e₀ + (Real.sin (θ k) * ‖y‖) • e₁ =
          (Real.cos (θ k) * ‖y‖) • e₀ + (Real.sin (θ k) * ‖y‖) • e₁ := by module
      rwa [← hy_eq] at hlin
    have hdist_sq : dist (planarRotEquiv he₀ he₁ horth (θ i) y)
        (planarRotEquiv he₀ he₁ horth (θ j) y) ^ 2 =
        4 * ‖y‖ ^ 2 * Real.sin ((θ j - θ i) / 2) ^ 2 := by
      rw [dist_eq_norm, h_formula i, h_formula j, ← real_inner_self_eq_norm_sq]
      have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
      have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      set a := (Real.cos (θ i) - Real.cos (θ j)) * ‖y‖
      set b := (Real.sin (θ i) - Real.sin (θ j)) * ‖y‖
      have hsub : (Real.cos (θ i) * ‖y‖) • e₀ + (Real.sin (θ i) * ‖y‖) • e₁ -
          ((Real.cos (θ j) * ‖y‖) • e₀ + (Real.sin (θ j) * ‖y‖) • e₁) = a • e₀ + b • e₁ := by
        dsimp [a, b]; module
      rw [hsub, inner_linearComb_sq h00 h11 horth a b]
      have htrig : (Real.cos (θ i) - Real.cos (θ j)) ^ 2 + (Real.sin (θ i) - Real.sin (θ j)) ^ 2 =
          4 * Real.sin ((θ j - θ i) / 2) ^ 2 := by
        have hhalf : Real.cos (θ j - θ i) = 1 - 2 * Real.sin ((θ j - θ i) / 2) ^ 2 := by
          have h2 := Real.cos_two_mul' ((θ j - θ i) / 2)
          have hsc := Real.sin_sq_add_cos_sq ((θ j - θ i) / 2)
          have harg : 2 * ((θ j - θ i) / 2) = θ j - θ i := by ring
          rw [harg] at h2
          linarith
        have hsub_cos := Real.cos_sub (θ j) (θ i)
        have hsci := Real.sin_sq_add_cos_sq (θ i)
        have hscj := Real.sin_sq_add_cos_sq (θ j)
        have hid : (Real.cos (θ i) - Real.cos (θ j)) ^ 2 + (Real.sin (θ i) - Real.sin (θ j)) ^ 2 =
            (Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) + (Real.sin (θ j) ^ 2 + Real.cos (θ j) ^ 2) -
              2 * (Real.cos (θ j) * Real.cos (θ i) + Real.sin (θ j) * Real.sin (θ i)) := by ring
        linarith
      have hab : a ^ 2 + b ^ 2 =
          ‖y‖ ^ 2 * ((Real.cos (θ i) - Real.cos (θ j)) ^ 2 +
            (Real.sin (θ i) - Real.sin (θ j)) ^ 2) := by
        dsimp [a, b]; ring
      nlinarith [hab, htrig]
    rw [hdist_sq]
    set u := (θ j - θ i) / 2
    have hu_ge : π / (2 * m) ≤ u := by
      dsimp [u, θ]
      have hij_nat : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      have hu_eq : ((j : ℝ) * (π / m) - (i : ℝ) * (π / m)) / 2 =
          ((j : ℝ) - i) * (π / (2 * m)) := by ring
      rw [hu_eq]
      exact le_mul_of_one_le_left (by positivity [Real.pi_pos]) (by linarith)
    have hu_le : u ≤ π / 2 := by
      dsimp [u, θ]
      have hjm : (j : ℝ) - (i : ℝ) ≤ m := by
        have hj' : (j : ℝ) < m := by exact_mod_cast j.isLt
        have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have hmul : ((j : ℝ) - i) * (π / m) ≤ π := by
        calc ((j : ℝ) - i) * (π / m) ≤ m * (π / m) :=
              mul_le_mul_of_nonneg_right hjm (div_nonneg Real.pi_pos.le hm_pos.le)
          _ = π := mul_div_cancel₀ π hm_pos.ne'
      linarith
    have hu_nn : 0 ≤ u := le_trans (by positivity [Real.pi_pos]) hu_ge
    have hsin : (1 / m : ℝ) ≤ Real.sin u := by
      calc (1 / m : ℝ) = (2 / π) * (π / (2 * m)) := by field_simp [Real.pi_ne_zero]
        _ ≤ (2 / π) * u := mul_le_mul_of_nonneg_left hu_ge (by positivity [Real.pi_pos])
        _ ≤ Real.sin u := Real.mul_le_sin hu_nn hu_le
    have hsin_nn : 0 ≤ Real.sin u := le_trans (by positivity) hsin
    have hprod : r ≤ ‖y‖ * Real.sin u := by
      calc r = (m * r) * (1 / m) := by field_simp [hm_pos.ne']
        _ ≤ ‖y‖ * Real.sin u :=
            mul_le_mul hy hsin (by positivity) hy_pos.le
    nlinarith [sq_nonneg (‖y‖ * Real.sin u - r),
      sq_le_sq₀ hr.le (mul_nonneg hy_pos.le hsin_nn)]
  have h2r : 2 * r ≤ dist (planarRotEquiv he₀ he₁ horth (θ i) y)
      (planarRotEquiv he₀ he₁ horth (θ j) y) :=
    (sq_le_sq₀ (by positivity) dist_nonneg).1 h2r_sq
  exact Set.disjoint_left.2 fun z hza hzb ↦ by
    have htri := dist_triangle (planarRotEquiv he₀ he₁ horth (θ i) y) z
      (planarRotEquiv he₀ he₁ horth (θ j) y)
    have hza' : dist (planarRotEquiv he₀ he₁ horth (θ i) y) z < r := by
      simpa [dist_comm] using mem_ball.1 hza
    have hzb' : dist z (planarRotEquiv he₀ he₁ horth (θ j) y) < r := mem_ball.1 hzb
    linarith

end SpherePacking

/-! ### 4. Interior `L¹` precompactness from bounded fractional Gagliardo seminorms -/

section InteriorL1Precompactness

private lemma lintegral_ball_sub_self_le {d : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 1 < p)
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hK_meas : MeasurableSet K) (hK_sub : K ⊆ Ω)
    {r : ℝ} (hr : 0 < r) (hball_sub : ∀ x ∈ K, Metric.ball x r ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict Ω))
    {C : ℝ≥0∞}
    (hG : ∫⁻ q in Ω ×ˢ Ω, ‖u q.1 - u q.2‖ₑ ^ p / (edist q.1 q.2) ^ (d + s * p)
      ∂(volume.prod volume) ≤ C) :
    ∫⁻ x in K, ‖TauCeti.ballAverage volume r (Ω.indicator u) x - Ω.indicator u x‖ₑ ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
        (volume Ω) ^ (1 - 1 / p) * (ENNReal.ofReal r) ^ s * C ^ (1 / p) := by
  let v := Ω.indicator u
  have hv_meas : AEStronglyMeasurable v volume :=
    (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2 hu_mem.aestronglyMeasurable
  let V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hV1_0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume 0 zero_lt_one).ne'
  have hV1_t : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hV_eq : V =
      (ENNReal.ofReal r) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    dsimp [V]
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr,
      ENNReal.ofReal_pow hr.le, finrank_euclideanSpace_fin]
  have hp0 : 0 < p := zero_lt_one.trans hp
  let p' : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.2 ⟨hp, by
    have h1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
    dsimp [p']
    field_simp [h1, hp0.ne']
    ring⟩
  have hpinv : 1 / p' = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hv_ball_int : ∀ x ∈ K, IntegrableOn v (Metric.ball x r) volume := fun x hx ↦ by
    have hu_ball : IntegrableOn u (Metric.ball x r) volume :=
      have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      (hu_mem.mono_measure (Measure.restrict_mono (hball_sub x hx) le_rfl)).integrable
        (ENNReal.one_le_ofReal.2 hp.le)
    exact hu_ball.congr_fun (fun y hy ↦ by simp [v, indicator_of_mem (hball_sub x hx hy)])
      measurableSet_ball
  have hpt : ∀ x ∈ K, ‖TauCeti.ballAverage volume r v x - v x‖ₑ ≤
      V⁻¹ * ∫⁻ y in Metric.ball x r, ‖v y - v x‖ₑ := fun x hx ↦ by
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hsub_eq : TauCeti.ballAverage volume r v x - v x =
        ⨍ y in Metric.ball x r, (v y - v x) := by
      rw [TauCeti.ballAverage_apply,
        setAverage_fun_sub (hv_ball_int x hx) (integrableOn_const measure_ball_lt_top.ne),
        setAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]
    rw [hsub_eq, setAverage_eq, Measure.real_def, Measure.addHaar_ball_center, eNorm_smul,
      Real.eNorm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV0 hVt), ENNReal.ofReal_toReal hVt]
    exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {q | q.1 ∈ K ∧ q.2 ∈ Metric.ball q.1 r}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (K ×ˢ Set.univ) ∩
        {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.2 q.1 < r} := by
      ext ⟨x, y⟩; simp [S, Metric.mem_ball]
    rw [hS_eq]
    exact (hK_meas.prod MeasurableSet.univ).inter
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hS_sub : S ⊆ Ω ×ˢ Ω := fun q hq ↦ ⟨hK_sub hq.1, hball_sub q.1 hq.1 hq.2⟩
  have hS_vol : (volume.prod volume) S ≤ volume Ω * V := by
    rw [Measure.prod_apply hS_meas]
    calc ∫⁻ x, volume (Prod.mk x ⁻¹' S)
        = ∫⁻ x in K, V := by
          have hcongr : ∀ x, volume (Prod.mk x ⁻¹' S) = K.indicator (fun _ ↦ V) x := fun x ↦ by
            by_cases hx : x ∈ K
            · have : Prod.mk x ⁻¹' S = Metric.ball x r := by ext y; simp [S, hx]
              rw [this, indicator_of_mem hx, Measure.addHaar_ball_center]
            · have : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [S, hx]
              rw [this, indicator_of_notMem hx, measure_empty]
          simp_rw [hcongr]
          exact lintegral_indicator hK_meas _
      _ = V * volume K := setLIntegral_const K V
      _ = volume K * V := mul_comm V _
      _ ≤ volume Ω * V := mul_le_mul_of_nonneg_right (measure_mono hK_sub) zero_le
  let exp : ℝ := s + (d : ℝ) / p
  have hexp_pos : 0 < exp := by positivity
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    (Ω ×ˢ Ω).indicator fun q ↦ ‖v q.1 - v q.2‖ₑ / (edist q.1 q.2) ^ exp
  have hv1 : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.1) (volume.prod volume) :=
    hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hv2 : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.2) (volume.prod volume) :=
    hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hf_meas : AEMeasurable f (volume.prod volume) :=
    ((hv1.sub hv2).eNorm.div
      (continuous_edist.measurable.pow_const exp).aemeasurable).indicator
      (hΩ.measurableSet.prod hΩ.measurableSet)
  have hg_meas : AEMeasurable (S.indicator fun _ : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) (volume.prod volume) :=
    aemeasurable_const.indicator hS_meas
  have hprod_le : ∫⁻ q in S, ‖v q.2 - v q.1‖ₑ ∂(volume.prod volume) ≤
      (ENNReal.ofReal r) ^ exp * ∫⁻ q, f q * (S.indicator fun _ ↦ (1 : ℝ≥0∞)) q
        ∂(volume.prod volume) := by
    rw [← lintegral_const_mul' ((ENNReal.ofReal r) ^ exp) _
        (ENNReal.rpow_ne_top_of_nonneg hexp_pos.le ENNReal.ofReal_ne_top),
      ← lintegral_indicator hS_meas]
    refine lintegral_mono fun q ↦ ?_
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, indicator_of_mem hq, mul_one, mul_comm]
      dsimp [f]
      rw [indicator_of_mem (hS_sub hq), eNorm_sub_rev]
      rcases eq_or_ne q.1 q.2 with hsame | hne
      · simp [hsame]
      · have hed_pos : 0 < edist q.1 q.2 := edist_pos.2 hne
        have hed_lt : edist q.1 q.2 < ENNReal.ofReal r := by
          have : dist q.1 q.2 < r := by simpa [dist_comm, mem_ball] using hq.2
          rw [edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff hr).2 this
        have hed_ne0 : (edist q.1 q.2) ^ exp ≠ 0 :=
          (ENNReal.rpow_pos hed_pos (edist_ne_top q.1 q.2)).ne'
        have hed_net : (edist q.1 q.2) ^ exp ≠ ∞ :=
          ENNReal.rpow_ne_top_of_ne_zero hed_pos.ne' (edist_ne_top q.1 q.2)
        calc ‖v q.1 - v q.2‖ₑ
            = (‖v q.1 - v q.2‖ₑ / (edist q.1 q.2) ^ exp) * (edist q.1 q.2) ^ exp :=
                (ENNReal.div_mul_cancel hed_ne0 hed_net).symm
          _ ≤ (‖v q.1 - v q.2‖ₑ / (edist q.1 q.2) ^ exp) * (ENNReal.ofReal r) ^ exp :=
                mul_le_mul_of_nonneg_left
                  (ENNReal.rpow_le_rpow hed_lt.le hexp_pos.le) zero_le
    · simp [indicator_of_notMem hq]
  have hf_Lp : (∫⁻ q, f q ^ p ∂(volume.prod volume)) ^ (1 / p) ≤ C ^ (1 / p) := by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine le_trans ?_ hG
    rw [← lintegral_indicator (hΩ.measurableSet.prod hΩ.measurableSet)]
    refine lintegral_mono fun q ↦ ?_
    by_cases hq : q ∈ Ω ×ˢ Ω
    · rw [indicator_of_mem hq]
      dsimp [f, v]
      rw [indicator_of_mem hq, indicator_of_mem hq.1, indicator_of_mem hq.2]
      rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul]
      have hexp_mul : exp * p = (d : ℝ) + s * p := by
        dsimp [exp]; field_simp [hp0.ne']; ring
      rw [hexp_mul]
    · simp [f, indicator_of_notMem hq, ENNReal.zero_rpow_of_pos hp0]
  have hholder : ∫⁻ q, f q * (S.indicator fun _ ↦ (1 : ℝ≥0∞)) q ∂(volume.prod volume) ≤
      C ^ (1 / p) * (volume Ω * V) ^ (1 / p') := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume) hpq hf_meas hg_meas).trans ?_
    refine mul_le_mul' hf_Lp (ENNReal.rpow_le_rpow ?_ (by positivity))
    have h1pow : ∫⁻ q, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q) ^ p' ∂(volume.prod volume) =
        (volume.prod volume) S := by
      have : (fun q ↦ (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q) ^ p') = S.indicator (fun _ ↦ 1) := by
        ext q
        by_cases hq : q ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hq,
          ENNReal.zero_rpow_of_pos hpq.symm.pos]
      rw [this, lintegral_indicator hS_meas, setLIntegral_one]
    rw [h1pow]
    exact hS_vol
  have hF_meas : AEMeasurable
      (S.indicator fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v q.2 - v q.1‖ₑ) (volume.prod volume) :=
    (hv2.sub hv1).eNorm.indicator hS_meas
  have htonelli : ∫⁻ x in K, ∫⁻ y in Metric.ball x r, ‖v y - v x‖ₑ =
      ∫⁻ q in S, ‖v q.2 - v q.1‖ₑ ∂(volume.prod volume) := by
    rw [← lintegral_indicator hS_meas, MeasureTheory.lintegral_prod _ hF_meas]
    have hslice : ∀ x, ∫⁻ y, (S.indicator fun q ↦ ‖v q.2 - v q.1‖ₑ) (x, y) =
        K.indicator (fun x ↦ ∫⁻ y in Metric.ball x r, ‖v y - v x‖ₑ) x := fun x ↦ by
      by_cases hx : x ∈ K
      · have heq : (fun y ↦ (S.indicator fun q ↦ ‖v q.2 - v q.1‖ₑ) (x, y)) =
            (Metric.ball x r).indicator (fun y ↦ ‖v y - v x‖ₑ) := by
          ext y
          by_cases hy : y ∈ Metric.ball x r
          · have hxy : (x, y) ∈ S := ⟨hx, hy⟩
            simp [hxy, hy]
          · have hxy : (x, y) ∉ S := fun h ↦ hy h.2
            simp [hxy, hy]
        rw [heq, lintegral_indicator measurableSet_ball, indicator_of_mem hx]
      · have heq : (fun y ↦ (S.indicator fun q ↦ ‖v q.2 - v q.1‖ₑ) (x, y)) = fun _ ↦ 0 := by
          ext y
          have hxy : (x, y) ∉ S := fun h ↦ hx h.1
          simp [hxy]
        rw [heq, lintegral_zero, indicator_of_notMem hx]
    simp_rw [hslice, lintegral_indicator hK_meas]
  have hro0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hrot : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_rem_nn : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp.le)
  calc ∫⁻ x in K, ‖TauCeti.ballAverage volume r v x - v x‖ₑ
      ≤ ∫⁻ x in K, V⁻¹ * ∫⁻ y in Metric.ball x r, ‖v y - v x‖ₑ :=
          setLIntegral_mono' hK_meas hpt
    _ = V⁻¹ * ∫⁻ x in K, ∫⁻ y in Metric.ball x r, ‖v y - v x‖ₑ :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0)
    _ = V⁻¹ * ∫⁻ q in S, ‖v q.2 - v q.1‖ₑ ∂(volume.prod volume) := by rw [htonelli]
    _ ≤ V⁻¹ * ((ENNReal.ofReal r) ^ exp * (C ^ (1 / p) * (volume Ω * V) ^ (1 / p'))) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans (mul_le_mul_of_nonneg_left hholder zero_le))
            zero_le
    _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
          (volume Ω) ^ (1 - 1 / p) * (ENNReal.ofReal r) ^ s * C ^ (1 / p) := by
          rw [hpinv, ENNReal.mul_rpow_of_nonneg _ _ hp_rem_nn]
          have hpowV : V⁻¹ * V ^ (1 - 1 / p) =
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
                (ENNReal.ofReal r) ^ ((d : ℝ) * -(1 / p)) := by
            have h1 : V⁻¹ * V ^ (1 - 1 / p) = V ^ (-(1 / p)) := by
              conv_lhs => rw [← ENNReal.rpow_neg_one V]
              rw [← ENNReal.rpow_add _ _ hV0 hVt]
              ring_nf
            have hpowV1_0 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (1 / p) ≠ 0 :=
              (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV1_0) hV1_t).ne'
            have hpowV1_t : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (1 / p) ≠ ∞ :=
              ENNReal.rpow_ne_top_of_nonneg (by positivity) hV1_t
            rw [h1, hV_eq, ENNReal.rpow_neg,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p),
              ENNReal.mul_inv (Or.inr hpowV1_t) (Or.inr hpowV1_0),
              ← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ← ENNReal.rpow_natCast,
              ← ENNReal.rpow_mul, mul_comm]
          have hpowR : (ENNReal.ofReal r) ^ ((d : ℝ) * -(1 / p)) * (ENNReal.ofReal r) ^ exp =
              (ENNReal.ofReal r) ^ s := by
            rw [← ENNReal.rpow_add _ _ hro0 hrot]
            congr 1
            dsimp [exp]
            ring
          calc V⁻¹ * ((ENNReal.ofReal r) ^ exp *
                  (C ^ (1 / p) * ((volume Ω) ^ (1 - 1 / p) * V ^ (1 - 1 / p))))
              = (V⁻¹ * V ^ (1 - 1 / p)) * (ENNReal.ofReal r) ^ exp *
                  (volume Ω) ^ (1 - 1 / p) * C ^ (1 / p) := by ring
            _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
                  ((ENNReal.ofReal r) ^ ((d : ℝ) * -(1 / p)) * (ENNReal.ofReal r) ^ exp) *
                  (volume Ω) ^ (1 - 1 / p) * C ^ (1 / p) := by rw [hpowV]; ring
            _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
                  (volume Ω) ^ (1 - 1 / p) * (ENNReal.ofReal r) ^ s * C ^ (1 / p) := by
                rw [hpowR]; ring

private lemma lintegral_enorm_le_holder_of_memLp {d : ℕ} {p : ℝ} (hp : 1 < p)
    {Ω A : Set (EuclideanSpace ℝ (Fin d))} (hA_sub : A ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω))
    {M : ℝ} (hM : eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal M) :
    ∫⁻ x in A, ‖u x‖ₑ ≤ ENNReal.ofReal M * (volume A) ^ (1 - 1 / p) := by
  let p' : ℝ := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.2 ⟨hp, by
    have h1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
    dsimp [p']
    field_simp [h1, hp0.ne']
    ring⟩
  have hpinv : 1 / p' = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have huA : AEMeasurable (fun x ↦ ‖u x‖ₑ) (volume.restrict A) :=
    (hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hA_sub le_rfl)).eNorm
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hpq
    (g := fun _ ↦ (1 : ℝ≥0∞)) huA aemeasurable_const
  have h1 : (∫⁻ x in A, (1 : ℝ≥0∞) ^ p') ^ (1 / p') = (volume A) ^ (1 - 1 / p) := by
    simp [hpinv]
  have huLp : (∫⁻ x in A, ‖u x‖ₑ ^ p) ^ (1 / p) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ hM
    have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hnet : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 hnet hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (lintegral_mono_set hA_sub) (by positivity)
  have hpinv' : p'⁻¹ = 1 - 1 / p := by simpa [one_div] using hpinv
  simpa [h1, hpinv'] using hholder.trans (mul_le_mul_of_nonneg_right huLp zero_le)

private lemma equicontinuous_ballAverage_of_memLp_bounded {d : ℕ} {p : ℝ} (hp : 1 < p)
    {r : ℝ} (hr : 0 < r) {M : ℝ} (hM0 : 0 ≤ M)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_lp : ∀ n, MemLp (v n) (ENNReal.ofReal p) volume)
    (hv_bdd : ∀ n, eLpNorm (v n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M) :
    Equicontinuous fun n ↦ TauCeti.ballAverage volume r (v n) := by
  let V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hp0 : 0 < p := zero_lt_one.trans hp
  let p' : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.2 ⟨hp, by
    have h1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
    dsimp [p']
    field_simp [h1, hp0.ne']
    ring⟩
  have hp't : ENNReal.ofReal p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp0e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  let k : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball 0 r).indicator fun _ ↦ 1
  have hk_lp : MemLp k (ENNReal.ofReal p') volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1
      (Or.inr measure_ball_lt_top.ne)
  have htrans := hk_lp.tendsto_eLpNorm_comp_add_sub hp't
  rw [Equicontinuous]
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · refine ⟨1, one_pos, fun y _ n ↦ ?_⟩
    have hv0 : ∀ m z, ‖TauCeti.ballAverage volume r (v m) z‖ₑ ≤ 0 := fun m z ↦ by
      have hb := TauCeti.enorm_ballAverage_le (mu := volume) (r := r) (f := v m)
        (ENNReal.one_le_ofReal.2 hp.le) z
      have hbm := hb.trans (mul_le_mul_of_nonneg_left (hv_bdd m) zero_le)
      simpa using hbm
    have hy0 : TauCeti.ballAverage volume r (v n) y = 0 :=
      eNorm_eq_zero.1 (le_antisymm (hv0 n y) zero_le)
    have hx0 : TauCeti.ballAverage volume r (v n) x = 0 :=
      eNorm_eq_zero.1 (le_antisymm (hv0 n x) zero_le)
    simpa [hy0, hx0] using hε
  have hfactor : V⁻¹ * ENNReal.ofReal M ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.2 hVt) (ENNReal.ofReal_pos.2 hMpos).ne'
  have hfactor_t : V⁻¹ * ENNReal.ofReal M ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hV0) ENNReal.ofReal_ne_top
  let tol : ℝ≥0∞ := ENNReal.ofReal ε / (V⁻¹ * ENNReal.ofReal M)
  have htol_pos : 0 < tol := ENNReal.div_pos (ENNReal.ofReal_pos.2 hε).ne' hfactor_t
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.1 (htrans (Iio_mem_nhds htol_pos))
  refine ⟨δ, hδ, fun y hy n ↦ ?_⟩
  have hk_ind : ∀ z c, k (c - z) * v n c = (Metric.ball z r).indicator (v n) c := fun z c ↦ by
    dsimp [k]
    by_cases hc : c ∈ Metric.ball z r
    · have hcz : c - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
        simpa [mem_ball, dist_eq_norm] using hc
      simp [hc, hcz]
    · have hcz : c - z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
        simpa [mem_ball, dist_eq_norm] using hc
      simp [hc, hcz]
  have hint : ∀ z, Integrable ((Metric.ball z r).indicator (v n)) volume := fun z ↦
    (integrable_indicator_iff measurableSet_ball).2 <|
      have : IsFiniteMeasure (volume.restrict (Metric.ball z r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      ((hv_lp n).mono_measure Measure.restrict_le_self).integrable
        (ENNReal.one_le_ofReal.2 hp.le)
  have hdiff_eq : TauCeti.ballAverage volume r (v n) y - TauCeti.ballAverage volume r (v n) x =
      (V.toReal)⁻¹ • ∫ c, (k (c - y) - k (c - x)) * v n c := by
    rw [TauCeti.ballAverage_apply, TauCeti.ballAverage_apply, setAverage_eq, setAverage_eq,
      Measure.real_def, Measure.real_def,
      Measure.addHaar_ball_center volume y r, Measure.addHaar_ball_center volume x r, ← smul_sub,
      ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_sub (hint y) (hint x)]
    congr 2
    ext c
    rw [← hk_ind y c, ← hk_ind x c, sub_mul]
  have hmeas_k : AEStronglyMeasurable (fun c ↦ k (c - y) - k (c - x)) volume := by
    have hm : Measurable (fun c ↦ k (c - y) - k (c - x)) := by
      have hk_m : Measurable k := measurable_const.indicator measurableSet_ball
      exact (hk_m.comp (measurable_id.sub_const y)).sub (hk_m.comp (measurable_id.sub_const x))
    exact hm.aestronglyMeasurable
  have hen_le : ‖TauCeti.ballAverage volume r (v n) y - TauCeti.ballAverage volume r (v n) x‖ₑ ≤
      V⁻¹ * (eLpNorm (fun c ↦ k (c - y) - k (c - x)) (ENNReal.ofReal p') volume *
        eLpNorm (v n) (ENNReal.ofReal p) volume) := by
    rw [hdiff_eq, eNorm_smul, Real.eNorm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV0 hVt), ENNReal.ofReal_toReal hVt]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hmul_enorm : (fun c ↦ ‖(k (c - y) - k (c - x)) * v n c‖ₑ) =
        fun c ↦ ‖k (c - y) - k (c - x)‖ₑ * ‖v n c‖ₑ := by
      ext c; simp [eNorm_mul]
    rw [hmul_enorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp't hmeas_k,
      ENNReal.toReal_ofReal hpq.symm.pos.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0e hpt (hv_lp n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
      hmeas_k.eNorm (hv_lp n).aestronglyMeasurable.eNorm
  have hshift_eq : eLpNorm (fun c ↦ k (c - y) - k (c - x)) (ENNReal.ofReal p') volume =
      eLpNorm (fun w ↦ k (w + (x - y)) - k w) (ENNReal.ofReal p') volume := by
    have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ w + x) volume volume :=
      measurePreserving_add_right volume x
    have hsub : (fun w ↦ k ((w + x) - y) - k ((w + x) - x)) = fun w ↦ k (w + (x - y)) - k w := by
      ext w; simp [add_sub_assoc]
    rw [← hsub]
    exact (eLpNorm_comp_measurePreserving hmeas_k hmp).symm
  have hxy_ball : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hy
  have hmod_lt : eLpNorm (fun w ↦ k (w + (x - y)) - k w) (ENNReal.ofReal p') volume < tol :=
    hδ_lt hxy_ball
  have hdist_enorm :
      ‖TauCeti.ballAverage volume r (v n) y - TauCeti.ballAverage volume r (v n) x‖ₑ <
        ENNReal.ofReal ε := by
    calc ‖TauCeti.ballAverage volume r (v n) y - TauCeti.ballAverage volume r (v n) x‖ₑ
        ≤ (V⁻¹ * ENNReal.ofReal M) *
            eLpNorm (fun w ↦ k (w + (x - y)) - k w) (ENNReal.ofReal p') volume := by
          refine hen_le.trans ?_
          rw [hshift_eq]
          calc V⁻¹ * (eLpNorm (fun w ↦ k (w + (x - y)) - k w) (ENNReal.ofReal p') volume *
                  eLpNorm (v n) (ENNReal.ofReal p) volume)
              ≤ V⁻¹ * (eLpNorm (fun w ↦ k (w + (x - y)) - k w) (ENNReal.ofReal p') volume *
                  ENNReal.ofReal M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv_bdd n) zero_le) zero_le
            _ = (V⁻¹ * ENNReal.ofReal M) *
                  eLpNorm (fun w ↦ k (w + (x - y)) - k w) (ENNReal.ofReal p') volume := by ring
      _ < (V⁻¹ * ENNReal.ofReal M) * tol :=
          ENNReal.mul_lt_mul_right hfactor hfactor_t hmod_lt
      _ = ENNReal.ofReal ε := ENNReal.mul_div_cancel hfactor hfactor_t
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at hdist_enorm
  rwa [dist_comm, dist_eq_norm]

/-- **Interior `L¹` precompactness on bounded open sets**: if `Ω ⊆ ℝ^d` is open and bounded and
`u : ℕ → ℝ^d → ℝ` is bounded in `Lᵖ(Ω)` (`1 < p`) with uniformly bounded fractional
`W^{s,p}(Ω)` Gagliardo seminorm (`0 < s`), then `(u n)` admits a subsequence converging in
`L¹(Ω)` to some `u₀ ∈ L¹(Ω)`. -/
theorem exists_subseq_tendsto_L1_of_bounded_fractionalGagliardo {d : ℕ} {s p : ℝ}
    (hs0 : 0 < s) (hp : 1 < p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lp : ∀ n, MemLp (u n) (ENNReal.ofReal p) (volume.restrict Ω))
    (hM_lp : ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal M)
    (hC_gag : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∫⁻ q in Ω ×ˢ Ω, ‖u n q.1 - u n q.2‖ₑ ^ p / (edist q.1 q.2) ^ (d + s * p)
        ∂(volume.prod volume) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp u₀ 1 (volume.restrict Ω) ∧
        Tendsto (fun k ↦ eLpNorm (u (φ k) - u₀) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  by_cases hΩe : Ω = ∅
  · subst hΩe
    refine ⟨id, strictMono_id, 0, MemLp.zero, ?_⟩
    simp
  have hΩ_ne : Ω.Nonempty := Set.ne_empty_iff_nonempty.1 hΩe
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  have hΩ_lt : volume Ω < ∞ := hbdd.measure_lt_top
  have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ_lt⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y := fun x y ↦ by
      ext i; exact Fin.elim0 i
    have hΩ0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Ω := by
      obtain ⟨x, hx⟩ := hΩ_ne
      rwa [hsub x 0] at hx
    have hvol0 : volume Ω ≠ 0 := (hΩ.measure_pos volume hΩ_ne).ne'
    have hvolt : volume Ω ≠ ∞ := hΩ_lt.ne
    obtain ⟨M, hM0, hMbdd⟩ := hM_lp
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hconst_le : ∀ n, ‖u n 0‖ₑ * (volume Ω) ^ (1 / p) ≤ ENNReal.ofReal M := fun n ↦ by
      have heq_fn : u n = fun _ ↦ u n 0 := funext fun x ↦ by rw [hsub x 0]
      have heLp : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 0) ↦ u n 0) (ENNReal.ofReal p) μΩ =
          ‖u n 0‖ₑ * (volume Ω) ^ (1 / p) := by
        rw [eLpNorm_const' (u n 0) (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le]
        simp [μΩ]
      calc ‖u n 0‖ₑ * (volume Ω) ^ (1 / p) = eLpNorm (u n) (ENNReal.ofReal p) μΩ := by
            conv_rhs => rw [heq_fn]
            exact heLp.symm
        _ ≤ ENNReal.ofReal M := hMbdd n
    let R : ℝ := ((ENNReal.ofReal M) / (volume Ω) ^ (1 / p)).toReal
    have hcbdd : ∀ n, u n 0 ∈ Metric.closedBall (0 : ℝ) R := fun n ↦ by
      rw [mem_closedBall, dist_zero_right, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ofReal_norm, ENNReal.ofReal_toReal (ENNReal.div_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_pos (pos_iff_ne_zero.2 hvol0) hvolt).ne')]
      exact ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 hvol0) hvolt).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvolt)) |>.2 (hconst_le n)
    obtain ⟨c, _, φ, hφ, hclim⟩ :=
      (isCompact_closedBall (0 : ℝ) R).isSeqCompact (fun n ↦ hcbdd n)
    refine ⟨φ, hφ, (fun _ ↦ c), memLp_const c, ?_⟩
    have heq_norm : (fun k ↦ eLpNorm (u (φ k) - fun _ ↦ c) 1 μΩ) =
        fun k ↦ ‖u (φ k) 0 - c‖ₑ * volume Ω := by
      ext k
      have hfn : (u (φ k) - fun _ ↦ c) = fun _ ↦ u (φ k) 0 - c :=
        funext fun x ↦ by simp [hsub x 0]
      rw [hfn, eLpNorm_const' (u (φ k) 0 - c) one_ne_zero ENNReal.one_ne_top]
      simp [μΩ]
    rw [heq_norm]
    have hlim_en : Tendsto (fun k ↦ ‖u (φ k) 0 - c‖ₑ) atTop (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.1 hclim |>.congr fun k ↦ by simp [eDist_eq_eNorm_sub]
    simpa using ENNReal.Tendsto.mul_const hlim_en (Or.inr hvolt)
  obtain ⟨M, hM0, hMbdd⟩ := hM_lp
  obtain ⟨C, hC0, hCbdd⟩ := hC_gag
  have hu_L1 : ∀ n, MemLp (u n) 1 μΩ := fun n ↦
    (hu_lp n).mono_exponent (ENNReal.one_le_ofReal.2 hp.le)
  let fLp : ℕ → Lp ℝ 1 μΩ := fun n ↦ (hu_L1 n).toLp (u n)
  let v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ Ω.indicator (u n)
  have hv_lp : ∀ n, MemLp (v n) (ENNReal.ofReal p) volume := fun n ↦
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).2 (hu_lp n)
  have hv_bdd : ∀ n, eLpNorm (v n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M := fun n ↦ by
    dsimp [v]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
    exact hMbdd n
  have hΩc_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    let y : EuclideanSpace ℝ (Fin d) :=
      (max R 0 + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hy_norm : ‖y‖ = max R 0 + 1 := by
      simp [y, norm_smul, PiLp.norm_single, abs_of_pos (by positivity : 0 < max R 0 + 1)]
    refine ⟨y, fun hyΩ ↦ ?_⟩
    have hyR : dist y 0 < R := hR hyΩ
    rw [dist_zero_right, hy_norm] at hyR
    linarith [le_max_left R 0]
  have htb : TotallyBounded (Set.range fLp) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
      closure Ω ∩ {x | 1 / ((m : ℝ) + 1) ≤ Metric.infDist x Ωᶜ}
    have hK_comp : ∀ m, IsCompact (Kseq m) := fun m ↦
      hbdd.isCompact_closure.inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
    have hK_meas : ∀ m, MeasurableSet (Kseq m) := fun m ↦ (hK_comp m).measurableSet
    have hK_sub : ∀ m, Kseq m ⊆ Ω := fun m x hx ↦ by
      by_contra hxΩ
      have h0 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hxΩ
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact not_le_of_gt hpos ((hx.2 : 1 / ((m : ℝ) + 1) ≤ Metric.infDist x Ωᶜ).trans_eq h0)
    have hdiff_anti : Antitone (fun m ↦ Ω \ Kseq m) := fun m n hmn x hx ↦ by
      have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact ⟨hx.1, fun hxn ↦ hx.2 ⟨hxn.1, le_trans
        (one_div_le_one_div_of_le (by positivity) hmn') hxn.2⟩⟩
    have hdiff_inter : (⋂ m : ℕ, Ω \ Kseq m) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
      by_cases hxΩ : x ∈ Ω
      · obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
        refine ⟨m, fun hx_diff ↦ hx_diff.2 ⟨subset_closure hxΩ, le_trans hm.le ?_⟩⟩
        refine (Metric.le_infDist hΩc_ne).2 fun y hyc ↦ ?_
        by_contra hlt
        exact hyc (hδball (by simpa [Metric.mem_ball, dist_comm] using lt_of_not_ge hlt))
      · exact ⟨0, fun h ↦ hxΩ h.1⟩
    have hvol_diff : Tendsto (fun m ↦ volume (Ω \ Kseq m)) atTop (𝓝 0) := by
      have hlim := tendsto_measure_iInter_atTop (μ := volume)
        (fun m ↦ (hΩ.measurableSet.diff (hK_meas m)).nullMeasurableSet)
        hdiff_anti ⟨0, ((measure_mono sdiff_subset).trans_lt hΩ_lt).ne⟩
      rw [hdiff_inter, measure_empty] at hlim
      exact hlim
    have hp_rem : 0 < 1 - 1 / p := sub_pos.2 (div_lt_one (zero_lt_one.trans hp) |>.2 hp)
    have htail_lim : Tendsto (fun m ↦ ENNReal.ofReal M * (volume (Ω \ Kseq m)) ^ (1 - 1 / p))
        atTop (𝓝 0) :=
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.ofReal_ne_top hp_rem).comp hvol_diff
    obtain ⟨m₀, hm₀⟩ := ((tendsto_order.1 htail_lim).2 (ENNReal.ofReal (ε / 8))
      (ENNReal.ofReal_pos.2 (by linarith))).exists
    let K := Kseq m₀
    let δ : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hδpos : 0 < δ := by positivity
    have hball_sub : ∀ x ∈ K, Metric.ball x δ ⊆ Ω := fun x hx y hy ↦ by
      by_contra hyΩ
      have hinf : Metric.infDist x Ωᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyΩ
      have hyx : dist x y < δ := by simpa [dist_comm] using hy
      have hxK : δ ≤ Metric.infDist x Ωᶜ := hx.2
      linarith [hxK, hinf, hyx]
    let A0 : ℝ≥0∞ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
      (volume Ω) ^ (1 - 1 / p) * (ENNReal.ofReal C) ^ (1 / p)
    have hA0_ne_top : A0 ≠ ∞ := by
      have hV1_0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
        (measure_ball_pos volume 0 zero_lt_one).ne'
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hV1_0 measure_ball_lt_top.ne)
          (ENNReal.rpow_ne_top_of_nonneg hp_rem.le hΩ_lt.ne))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have hr_lim : Tendsto (fun k : ℕ ↦ A0 * (ENNReal.ofReal (δ / ((k : ℝ) + 1))) ^ s)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (δ / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hs0' : (0 : ℝ≥0∞) ^ s = 0 := ENNReal.zero_rpow_of_pos hs0
      have hcomp := ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h0
      rw [hs0'] at hcomp
      simpa using ENNReal.Tendsto.const_mul hcomp (Or.inr hA0_ne_top)
    obtain ⟨k₀, hk₀⟩ := ((tendsto_order.1 hr_lim).2 (ENNReal.ofReal (ε / 8))
      (ENNReal.ofReal_pos.2 (by linarith))).exists
    let r : ℝ := δ / ((k₀ : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ δ := div_le_self hδpos.le (by linarith)
    have hsmooth : ∀ n, ∫⁻ x in K, ‖TauCeti.ballAverage volume r (v n) x - v n x‖ₑ ≤
        ENNReal.ofReal (ε / 8) := fun n ↦ by
      refine (lintegral_ball_sub_self_le hs0 hp hΩ (hK_meas m₀) (hK_sub m₀) hr_pos
        (fun x hx y hy ↦ hball_sub x hx (Metric.ball_subset_ball hr_le hy))
        (hu_lp n) (hCbdd n)).trans ?_
      have heq : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / p)) *
            (volume Ω) ^ (1 - 1 / p) * (ENNReal.ofReal r) ^ s * (ENNReal.ofReal C) ^ (1 / p) =
          A0 * (ENNReal.ofReal r) ^ s := by
        dsimp [A0]; ring
      rw [heq]
      exact hk₀.le
    have hV0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≠ 0 :=
      (measure_ball_pos volume 0 hr_pos).ne'
    have hVt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ∞ := measure_ball_lt_top.ne
    let Bₑ : ℝ≥0∞ :=
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) ^ (-(1 / p)) * ENNReal.ofReal M
    have hBₑt : Bₑ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hV0 hVt) ENNReal.ofReal_ne_top
    have hpt_bdd : ∀ n x,
        TauCeti.ballAverage volume r (v n) x ∈ Metric.closedBall (0 : ℝ) Bₑ.toReal := fun n x ↦ by
      rw [mem_closedBall, dist_zero_right, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ofReal_norm, ENNReal.ofReal_toReal hBₑt]
      have h1 := TauCeti.enorm_ballAverage_le (mu := volume) (r := r) (f := v n)
        (ENNReal.one_le_ofReal.2 hp.le) x
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hv_bdd n) zero_le)
      rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le, inv_eq_one_div] at h2
      exact h2
    have hequi : EquicontinuousOn (fun n ↦ TauCeti.ballAverage volume r (v n)) K :=
      (equicontinuous_ballAverage_of_memLp_bounded hp hr_pos hM0 hv_lp hv_bdd).equicontinuousOn K
    have hKt : volume K ≠ ∞ := ((measure_mono (hK_sub m₀)).trans_lt hΩ_lt).ne
    obtain ⟨η, hη_pos, hη_mul⟩ := ENNReal.exists_nnreal_pos_mul_lt hKt
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε / 4)).ne'
    obtain ⟨t₀, ht₀_fin, ht₀⟩ := hequi.exists_finite_approx_of_isCompact (hK_comp m₀)
      (fun x _ ↦ (isCompact_closedBall (0 : ℝ) Bₑ.toReal).totallyBounded.subset
        (range_subset_iff.2 fun n ↦ hpt_bdd n x))
      (dist_mem_uniformity (NNReal.coe_pos.2 hη_pos))
    refine ⟨fLp '' t₀, ht₀_fin.image fLp, fun y hy ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hy
    obtain ⟨j, hj, hmid⟩ := ht₀ n
    refine mem_iUnion₂.2 ⟨fLp j, ⟨j, hj, rfl⟩, ?_⟩
    rw [mem_ball, Lp.dist_def]
    have hae : ⇑(fLp n) - ⇑(fLp j) =ᵐ[μΩ] u n - u j :=
      (hu_L1 n).coeFn_toLp.sub (hu_L1 j).coeFn_toLp
    have hsplit : eLpNorm (⇑(fLp n) - ⇑(fLp j)) 1 μΩ ≤ ENNReal.ofReal (3 * ε / 4) := by
      rw [eLpNorm_congr_ae hae,
        eLpNorm_one_eq_lintegral_eNorm ((hu_L1 n).aestronglyMeasurable.sub
          (hu_L1 j).aestronglyMeasurable)]
      have hdecomp : ∫⁻ x in Ω, ‖u n x - u j x‖ₑ ≤
          (∫⁻ x in K, ‖u n x - u j x‖ₑ) + ∫⁻ x in Ω \ K, ‖u n x - u j x‖ₑ := by
        have hsub : Ω ⊆ K ∪ (Ω \ K) := fun x hx ↦ by
          by_cases hxK : x ∈ K
          · exact Or.inl hxK
          · exact Or.inr ⟨hx, hxK⟩
        exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
      have hK_bound : ∫⁻ x in K, ‖u n x - u j x‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
        have hcongr : ∫⁻ x in K, ‖u n x - u j x‖ₑ = ∫⁻ x in K, ‖v n x - v j x‖ₑ :=
          setLIntegral_congr_fun (hK_meas m₀) fun x hx ↦ by
            simp [v, indicator_of_mem (hK_sub m₀ hx)]
        rw [hcongr]
        let g := fun m x ↦ TauCeti.ballAverage volume r (v m) x
        have hgv_meas : ∀ m, AEMeasurable (fun x ↦ ‖g m x - v m x‖ₑ) (volume.restrict K) :=
          fun m ↦ by
            have hg_cont := TauCeti.continuous_ballAverage (mu := volume) (r := r) (f := v m)
              (ENNReal.one_le_ofReal.2 hp.le) ENNReal.ofReal_ne_top (hv_lp m)
            exact ((hg_cont.aestronglyMeasurable.sub
              (hv_lp m).aestronglyMeasurable).mono_measure Measure.restrict_le_self).eNorm
        have htri : ∀ x ∈ K, ‖v n x - v j x‖ₑ ≤
            ‖g n x - v n x‖ₑ + (ENNReal.ofReal (η : ℝ) + ‖g j x - v j x‖ₑ) := fun x hx ↦ by
          have h1 : v n x - v j x = -(g n x - v n x) + ((g n x - g j x) + (g j x - v j x)) := by
            ring
          calc ‖v n x - v j x‖ₑ
              ≤ ‖-(g n x - v n x)‖ₑ + ‖(g n x - g j x) + (g j x - v j x)‖ₑ := by
                  rw [h1]; exact eNorm_add_le _ _
            _ ≤ ‖g n x - v n x‖ₑ + (‖g n x - g j x‖ₑ + ‖g j x - v j x‖ₑ) := by
                  rw [eNorm_neg]
                  exact add_le_add le_rfl (eNorm_add_le _ _)
            _ ≤ ‖g n x - v n x‖ₑ + (ENNReal.ofReal (η : ℝ) + ‖g j x - v j x‖ₑ) := by
                  refine add_le_add le_rfl (add_le_add ?_ le_rfl)
                  rw [← ofReal_norm, ← dist_eq_norm]
                  exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg η)).2 (hmid x hx).le
        have hmid_int : ∫⁻ _ in K, ENNReal.ofReal (η : ℝ) ≤ ENNReal.ofReal (ε / 4) := by
          rw [setLIntegral_const, ENNReal.ofReal_coe_nnreal]
          exact hη_mul.le
        calc ∫⁻ x in K, ‖v n x - v j x‖ₑ
            ≤ ∫⁻ x in K, (‖g n x - v n x‖ₑ + (ENNReal.ofReal (η : ℝ) + ‖g j x - v j x‖ₑ)) :=
              setLIntegral_mono' (hK_meas m₀) htri
          _ = (∫⁻ x in K, ‖g n x - v n x‖ₑ) +
                ((∫⁻ _ in K, ENNReal.ofReal (η : ℝ)) + ∫⁻ x in K, ‖g j x - v j x‖ₑ) := by
              rw [lintegral_add_left' (hgv_meas n),
                lintegral_add_left' measurable_const.aemeasurable]
          _ ≤ ENNReal.ofReal (ε / 8) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 8)) :=
              add_le_add (hsmooth n) (add_le_add hmid_int (hsmooth j))
          _ = ENNReal.ofReal (ε / 2) := by
              simp (disch := positivity) only [← ENNReal.ofReal_add]
              congr 1; ring
      have htail_bound : ∫⁻ x in Ω \ K, ‖u n x - u j x‖ₑ ≤ ENNReal.ofReal (ε / 4) := by
        have hsplit_u : ∫⁻ x in Ω \ K, ‖u n x - u j x‖ₑ ≤
            (∫⁻ x in Ω \ K, ‖u n x‖ₑ) + ∫⁻ x in Ω \ K, ‖u j x‖ₑ := by
          calc ∫⁻ x in Ω \ K, ‖u n x - u j x‖ₑ
              ≤ ∫⁻ x in Ω \ K, (‖u n x‖ₑ + ‖u j x‖ₑ) :=
                setLIntegral_mono' (hΩ.measurableSet.diff (hK_meas m₀)) fun x _ ↦
                  eNorm_sub_le
            _ = (∫⁻ x in Ω \ K, ‖u n x‖ₑ) + ∫⁻ x in Ω \ K, ‖u j x‖ₑ :=
                lintegral_add_left' ((hu_L1 n).aestronglyMeasurable.mono_measure
                  (Measure.restrict_mono sdiff_subset le_rfl)).eNorm _
        have hn_tail := (lintegral_enorm_le_holder_of_memLp hp sdiff_subset (hu_lp n)
          (hMbdd n)).trans hm₀.le
        have hj_tail := (lintegral_enorm_le_holder_of_memLp hp sdiff_subset (hu_lp j)
          (hMbdd j)).trans hm₀.le
        calc ∫⁻ x in Ω \ K, ‖u n x - u j x‖ₑ
            ≤ ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
              hsplit_u.trans (add_le_add hn_tail hj_tail)
          _ = ENNReal.ofReal (ε / 4) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      calc ∫⁻ x in Ω, ‖u n x - u j x‖ₑ
          ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) :=
            hdecomp.trans (add_le_add hK_bound htail_bound)
        _ = ENNReal.ofReal (3 * ε / 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsplit
    rw [ENNReal.toReal_ofReal (by linarith)] at htoReal
    linarith
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (htb.closure.isCompact_of_isClosed isClosed_closure).isSeqCompact
      fun n ↦ subset_closure (mem_range_self n)
  refine ⟨φ, hφ, ⇑g, Lp.memLp g, ?_⟩
  have heq_norm : ∀ k, eLpNorm (u (φ k) - ⇑g) 1 μΩ = edist (fLp (φ k)) g := fun k ↦ by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hu_L1 (φ k)).coeFn_toLp.sub Filter.EventuallyEq.rfl).symm
  change Tendsto (fun k ↦ eLpNorm (u (φ k) - ⇑g) 1 μΩ) atTop (𝓝 0)
  simp_rw [heq_norm]
  exact tendsto_iff_edist_tendsto_0.1 hlim

end InteriorL1Precompactness

end MeasureTheory

end
