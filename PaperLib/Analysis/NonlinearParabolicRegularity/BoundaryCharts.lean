module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CompatibilityExtension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth Boundary Flattening Charts and Pullback Quasilinear Operators

This module constructs local `C^∞` boundary-flattening diffeomorphisms at boundary points of a
smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`) and pulls back quasilinear parabolic operators
`∂_t u = ∑ a_{ij}(x, u, ∇u) D²_{ij} u + b_ql(x, u, ∇u)` to globally `C^∞` extension operators
that are uniformly parabolic and satisfy the exact pullback identity on `closedBall 0 C.R`.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.bumpExtendBump`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.bumpExtend`: smooth global cutoff extension from
  `closedBall 0 rIn` supported inside `closedBall 0 rOut` (`0 < rIn < rOut`).
* `PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryChart`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.exists_boundaryChart`: local `C^∞` flattening
  chart at any `x₀ ∈ U ∩ frontier Q`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.chartPsi`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartJ`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartH`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartPullbackGrad`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartPullbackA`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartPullbackB`: globally `C^∞` pure coordinate
  pullback coefficients agreeing with the exact pullback on `closedBall 0 C.R`, with uniform
  parabolicity (`exists_parabolicity_chartPullbackA`), chain-rule PDE identity
  (`chart_qlOp_pullback_eq`), and `C^{1;1}` bound (`exists_chart_pullback_C11_bound`) on
  `closedBall 0 C.R`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.chartG`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartGradG`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartHessG`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartP`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartA`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.chartB`: shifted pullback coefficients for
  `w(y, t) = u(C.e.symm y, t) - g(C.e.symm y)` with uniform parabolicity
  (`exists_parabolicity_chartA`), chain-rule identity (`chart_qlOp_eq`), and `C^{1;1}` bound
  (`exists_chart_C11_bound`) on `closedBall 0 C.R`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff

variable {n : ℕ}

/-! ### Smooth global bump cutoff extension -/

section BumpExtension

/-- Canonical radial `ContDiffBump` centered at `0`, equal to `1` on `closedBall 0 rIn` and
supported inside `closedBall 0 rOut` (`0 < rIn < rOut`). -/
@[expose] def bumpExtendBump (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  { rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr }

/-- Smooth global cutoff extension of `f` from `closedBall 0 rIn`, equal to `f` on
`closedBall 0 rIn` and vanishing outside `ball 0 rOut` (`0 < rIn < rOut`). -/
@[expose] def bumpExtend {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    EuclideanSpace ℝ (Fin n) → F :=
  fun y ↦ bumpExtendBump rIn rOut hrIn hr y • f y

@[simp] lemma bumpExtend_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    bumpExtend rIn rOut hrIn hr f 0 = f 0 := by
  change bumpExtendBump rIn rOut hrIn hr (0 : EuclideanSpace ℝ (Fin n)) • f 0 = f 0
  rw [(bumpExtendBump rIn rOut hrIn hr).one_of_mem_closedBall (mem_closedBall_self hrIn.le),
    one_smul]

lemma bumpExtend_eq_of_mem_closedBall {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) rIn) :
    bumpExtend rIn rOut hrIn hr f y = f y := by
  change bumpExtendBump rIn rOut hrIn hr y • f y = f y
  rw [(bumpExtendBump rIn rOut hrIn hr).one_of_mem_closedBall hy, one_smul]

lemma bumpExtend_eq_zero_of_le_dist {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : rOut ≤ dist y 0) :
    bumpExtend rIn rOut hrIn hr f y = 0 := by
  change bumpExtendBump rIn rOut hrIn hr y • f y = 0
  rw [(bumpExtendBump rIn rOut hrIn hr).zero_of_le_dist hy, zero_smul]

lemma hasCompactSupport_bumpExtend {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    HasCompactSupport (bumpExtend rIn rOut hrIn hr f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) rOut) fun y hy ↦ ?_
  by_contra hnot
  apply hy
  have hle : rOut ≤ dist y 0 := le_of_lt (not_le.mp (by simpa only [mem_closedBall] using hnot))
  exact bumpExtend_eq_zero_of_le_dist rIn rOut hrIn hr f hle

lemma contDiff_bumpExtend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) rOut, ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ (bumpExtend rIn rOut hrIn hr f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) rOut
  · exact ((bumpExtendBump rIn rOut hrIn hr).contDiff.contDiffAt).smul (hf y hy)
  · have hgt : rOut < dist y 0 := not_le.mp (by simpa only [mem_closedBall] using hy)
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | rOut < dist z 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hev : bumpExtend rIn rOut hrIn hr f =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      exact bumpExtend_eq_zero_of_le_dist rIn rOut hrIn hr f (le_of_lt (Set.mem_ofPred_eq.mp hz))
    exact contDiffAt_const.congr_of_eventuallyEq hev

end BumpExtension

/-! ### Local `C^∞` boundary-flattening chart -/

section ChartConstruction

private lemma single_coord (j i : Fin n) :
    (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0 := by
  simp

private lemma finset_sum_coord {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  map_sum (EuclideanSpace.proj i) f s

private lemma sum_ijkl_swap (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, f k l i j) =
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f k l i j) := by
  calc (∑ k, ∑ l, ∑ i, ∑ j, f k l i j)
      = ∑ k, ∑ i, ∑ l, ∑ j, f k l i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, f k l i j := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f k l i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma basis_decomp (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  rw [finset_sum_coord, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma fderiv_euclidean_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin n)} {x : E} (hg : DifferentiableAt ℝ g x) (i : Fin n) (v : E) :
    fderiv ℝ (fun y ↦ g y i) x v = (fderiv ℝ g x v) i := by
  have hcomp : (fun y ↦ g y i) = (EuclideanSpace.proj i) ∘ g := rfl
  rw [hcomp, fderiv_comp x (EuclideanSpace.proj i).differentiableAt hg,
    ContinuousLinearMap.fderiv]
  rfl

private lemma contDiffAt_hessianMatrix_entry_of_top {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ hessianMatrix f y i j) x := by
  have hfd1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (m := ∞) (by simp)
  have hfd2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hfd1.fderiv_right (m := ∞) (by simp)
  have hev1 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)) x :=
    hfd2.clm_apply contDiffAt_const
  have hev2 : ContDiffAt ℝ ∞
      (fun y ↦ fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      x :=
    hev1.clm_apply contDiffAt_const
  simpa only [hessianMatrix_apply] using hev2

/-- Local `C^∞` boundary-flattening chart at `x₀ ∈ U ∩ frontier Q` mapping `x₀ ↦ 0`
and straightening `Q` into the upper half-space `{y | 0 < y ⟨n - 1, _⟩}`. -/
structure BoundaryChart (hn : 0 < n)
    (Q U : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) where
  /-- Underlying local diffeomorphism flattening the boundary near `x₀`. -/
  e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  /-- Positive radius parameter such that `ball 0 (2 * R) ⊆ e.target`. -/
  R : ℝ
  hR : 0 < R
  x₀_mem : x₀ ∈ e.source
  toFun_x₀ : e x₀ = 0
  toFun_cd : ContDiff ℝ ∞ e
  ball_sub_target : ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ⊆ e.target
  symm_maps_U : MapsTo e.symm (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) U
  symm_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), ContDiffAt ℝ ∞ e.symm y
  symm_mem_Q_iff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
    e.symm y ∈ Q ↔ 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  symm_mem_closure_iff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
    e.symm y ∈ closure Q ↔ 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  symm_mem_frontier_iff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
    e.symm y ∈ frontier Q ↔ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0

@[simp] lemma BoundaryChart.symm_zero {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    C.e.symm 0 = x₀ := by
  rw [← C.toFun_x₀, C.e.left_inv C.x₀_mem]

lemma BoundaryChart.closedBall_sub_ball {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) {r : ℝ} (hr : r ≤ C.R) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
  closedBall_subset_ball (by linarith [C.hR])

lemma BoundaryChart.symm_mem_source {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R)) :
    C.e.symm y ∈ C.e.source :=
  C.e.map_target (C.ball_sub_target hy)

lemma BoundaryChart.toFun_symm {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R)) :
    C.e (C.e.symm y) = y :=
  C.e.right_inv (C.ball_sub_target hy)

/-- Existence of a local `C^∞` boundary-flattening chart at every `x₀ ∈ U ∩ frontier Q` for a
smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`). -/
theorem exists_boundaryChart (hn : 0 < n) {Q U : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U ∩ frontier Q) :
    Nonempty (BoundaryChart hn Q U x₀) := by
  obtain ⟨hQ_open, _, hQ_bdy⟩ := isSmoothBoundedDomain_iff.mp hQ
  obtain ⟨V, φ, hV_open, hx₀_V, hφ_cd, hφ_zero, hgrad_ne, hVQ⟩ := hQ_bdy x₀ hx₀.2
  have hk₀_ex : ∃ k₀ : Fin n, gradient φ x₀ k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hgrad_ne (by ext k; exact h k)
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap k₀ i_last
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    (-φ x) • EuclideanSpace.single i_last (1 : ℝ) +
    ∑ j ∈ Finset.univ.erase i_last, ((x - x₀) (σ j)) • EuclideanSpace.single j (1 : ℝ)
  have hΦ_coord_last : ∀ x, Φ x i_last = -φ x := fun x ↦ by
    dsimp only [Φ]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_coord, finset_sum_coord]
    simp only [↓reduceIte, mul_one]
    have hsum0 : ∑ j ∈ Finset.univ.erase i_last,
        (((x - x₀) (σ j)) • EuclideanSpace.single j (1 : ℝ)) i_last = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i_last := (Finset.mem_erase.mp hj).1
      rw [PiLp.smul_apply, smul_eq_mul, single_coord]
      simp only [hne.symm, ↓reduceIte, mul_zero]
    rw [hsum0, add_zero]
  have hΦ_x₀ : Φ x₀ = 0 := by
    ext j
    dsimp only [Φ]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hφ_zero, neg_zero, zero_mul, zero_add,
      finset_sum_coord]
    have hsum0 : ∑ k ∈ Finset.univ.erase i_last,
        (((x₀ - x₀) (σ k)) • EuclideanSpace.single k (1 : ℝ)) j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hsum0]; rfl
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    refine (hφ_cd.neg.smul contDiff_const).add ?_
    refine ContDiff.sum fun j _ ↦ ?_
    have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (x - x₀) (σ j)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).contDiff.comp (contDiff_id.sub contDiff_const)
    exact hproj.smul contDiff_const
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ Φ x₀
  have hL₀_eval : ∀ v : EuclideanSpace ℝ (Fin n),
      L₀ v = (-fderiv ℝ φ x₀ v) • EuclideanSpace.single i_last (1 : ℝ) +
        ∑ j ∈ Finset.univ.erase i_last, (v (σ j)) • EuclideanSpace.single j (1 : ℝ) := by
    intro v
    have h1 : HasFDerivAt (fun x ↦ (-φ x) • EuclideanSpace.single i_last (1 : ℝ))
        ((-(fderiv ℝ φ x₀)).smulRight (EuclideanSpace.single i_last (1 : ℝ))) x₀ :=
      ((hφ_cd.differentiable (by simp) x₀).hasFDerivAt.neg).smul_const _
    have h2 : HasFDerivAt (fun x ↦ ∑ j ∈ Finset.univ.erase i_last,
          ((x - x₀) (σ j)) • EuclideanSpace.single j (1 : ℝ))
        (∑ j ∈ Finset.univ.erase i_last,
          (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).smulRight (EuclideanSpace.single j (1 : ℝ))) x₀ := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x - x₀) (σ j))
          (EuclideanSpace.proj (𝕜 := ℝ) (σ j)) x₀ := by
        have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₀)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ :=
          (hasFDerivAt_id (𝕜 := ℝ) x₀).sub_const x₀
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).hasFDerivAt.comp x₀ hsub
        rwa [ContinuousLinearMap.comp_id] at hcomp
      exact hp.smul_const _
    have hsum := h1.add h2
    have hfeq : L₀ = (-(fderiv ℝ φ x₀)).smulRight (EuclideanSpace.single i_last (1 : ℝ)) +
        ∑ j ∈ Finset.univ.erase i_last,
          (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).smulRight (EuclideanSpace.single j (1 : ℝ)) :=
      hsum.fderiv
    rw [hfeq]
    simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, neg_apply]
    rfl
  have hL₀_inj : Function.Injective L₀ := by
    intro v₁ v₂ hv
    have hv0 : L₀ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
    set w := v₁ - v₂
    have hw_ne : ∀ j : Fin n, j ≠ i_last → w (σ j) = 0 := fun j hj ↦ by
      have hcoord : (L₀ w) j = 0 := by rw [hv0]; rfl
      rw [hL₀_eval w] at hcoord
      have hsum_j : (∑ m ∈ Finset.univ.erase i_last,
          w (σ m) • EuclideanSpace.single m (1 : ℝ)) j = w (σ j) := by
        rw [finset_sum_coord, Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [hmj.symm]
        · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).elim
      have hfirst : ((-fderiv ℝ φ x₀ w) • EuclideanSpace.single i_last (1 : ℝ)) j = 0 := by
        simp [hj]
      change ((-fderiv ℝ φ x₀ w) • EuclideanSpace.single i_last (1 : ℝ)) j +
        (∑ m ∈ Finset.univ.erase i_last, w (σ m) • EuclideanSpace.single m (1 : ℝ)) j = 0 at hcoord
      rw [hfirst, zero_add, hsum_j] at hcoord
      exact hcoord
    have hw_other : ∀ m : Fin n, m ≠ k₀ → w m = 0 := fun m hm ↦ by
      have hne : σ.symm m ≠ i_last := by
        intro heq
        have : m = σ i_last := (Equiv.symm_apply_eq σ).mp heq
        rw [show σ i_last = k₀ from Equiv.swap_apply_right k₀ i_last] at this
        exact hm this
      simpa using hw_ne (σ.symm m) hne
    have hw_last : (L₀ w) i_last = 0 := by rw [hv0]; rfl
    rw [hL₀_eval w] at hw_last
    have hsum0 : (∑ m ∈ Finset.univ.erase i_last,
        w (σ m) • EuclideanSpace.single m (1 : ℝ)) i_last = 0 := by
      rw [finset_sum_coord]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : m ≠ i_last := (Finset.mem_erase.mp hm).1
      simp [hne.symm]
    change ((-fderiv ℝ φ x₀ w) • EuclideanSpace.single i_last (1 : ℝ)) i_last +
      (∑ m ∈ Finset.univ.erase i_last, w (σ m) • EuclideanSpace.single m (1 : ℝ)) i_last = 0
      at hw_last
    rw [hsum0, add_zero, PiLp.smul_apply, smul_eq_mul, single_coord] at hw_last
    simp only [↓reduceIte, mul_one, neg_eq_zero] at hw_last
    have hinner : fderiv ℝ φ x₀ w = gradient φ x₀ k₀ * w k₀ := by
      rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      rw [Finset.sum_eq_single k₀]
      · ring
      · intro m _ hmk; rw [hw_other m hmk, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
    rw [hinner] at hw_last
    have hwk₀ : w k₀ = 0 := (mul_eq_zero.mp hw_last).resolve_left hk₀
    ext m
    by_cases hm : m = k₀
    · subst hm; exact hwk₀
    · exact hw_other m hm
  have hL₀_surj : Function.Surjective L₀ :=
    LinearMap.injective_iff_surjective.mp hL₀_inj
  let eL₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofBijective L₀ (LinearMap.ker_eq_bot.mpr hL₀_inj)
      (LinearMap.range_eq_top.mpr hL₀_surj)
  have hΦ_fderiv : HasFDerivAt Φ (eL₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      x₀ := (hΦ_cd.differentiable (by simp) x₀).hasFDerivAt
  let e := hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = Φ :=
    ContDiffAt.toOpenPartialHomeomorph_coe hΦ_cd.contDiffAt hΦ_fderiv (by simp)
  have hx₀_src : x₀ ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_cd.contDiffAt hΦ_fderiv (by simp)
  have h0_tgt : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := by
    rw [← hΦ_x₀, ← he_coe]
    exact e.map_source hx₀_src
  have h_inv_nhds : {x : EuclideanSpace ℝ (Fin n) |
      ∃ eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ Φ x} ∈
      𝓝 x₀ := by
    have hcont_fd : Continuous (fderiv ℝ Φ) := hΦ_cd.continuous_fderiv (by simp)
    have h0_mem : {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
        ∃ eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = f} ∈
        𝓝 (fderiv ℝ Φ x₀) := by
      have hfd_eq : fderiv ℝ Φ x₀ = (eL₀ : _ →L[ℝ] _) := hΦ_fderiv.fderiv
      rw [hfd_eq]
      exact eL₀.nhds
    exact hcont_fd.continuousAt.preimage_mem_nhds h0_mem
  obtain ⟨U_inv, hU_inv_sub, hU_inv_open, hx₀_inv⟩ := _root_.mem_nhds_iff.mp h_inv_nhds
  let G_x : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ V ∩ U ∩ U_inv
  have hGx_open : IsOpen G_x :=
    ((e.open_source.inter hV_open).inter hU).inter hU_inv_open
  have hx₀_Gx : x₀ ∈ G_x := ⟨⟨⟨hx₀_src, hx₀_V⟩, hx₀.1⟩, hx₀_inv⟩
  let G_y : Set (EuclideanSpace ℝ (Fin n)) := e.target ∩ e.symm ⁻¹' G_x
  have hGy_open : IsOpen G_y := e.isOpen_inter_preimage_symm hGx_open
  have h0_Gy : (0 : EuclideanSpace ℝ (Fin n)) ∈ G_y := by
    refine ⟨h0_tgt, ?_⟩
    have hsym0 : e.symm 0 = x₀ := by
      rw [← hΦ_x₀, ← he_coe, e.left_inv hx₀_src]
    change e.symm 0 ∈ G_x
    rw [hsym0]
    exact hx₀_Gx
  obtain ⟨ρ, hρ_pos, hball_Gy⟩ := Metric.isOpen_iff.mp hGy_open 0 h0_Gy
  let R : ℝ := ρ / 2
  have hR_pos : 0 < R := half_pos hρ_pos
  have h2R_sub : ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ⊆ G_y := by
    have : 2 * R = ρ := by dsimp only [R]; ring
    rw [this]; exact hball_Gy
  have hsym_Q : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      e.symm y ∈ Q ↔ 0 < y i_last := by
    intro y hy
    have hyG := h2R_sub hy
    have hxV : e.symm y ∈ V := hyG.2.1.1.2
    have hφ_eq : -φ (e.symm y) = y i_last := by
      have h1 : Φ (e.symm y) = y := by rw [← he_coe]; exact e.right_inv hyG.1
      rw [← hΦ_coord_last, h1]
    constructor
    · intro hQ_mem
      have hlt : φ (e.symm y) < 0 := by
        have hmem : e.symm y ∈ V ∩ {x | φ x < 0} := hVQ ▸ ⟨hxV, hQ_mem⟩
        exact hmem.2
      linarith
    · intro hpos
      have hlt : φ (e.symm y) < 0 := by linarith
      have hmem : e.symm y ∈ V ∩ Q := hVQ.symm ▸ ⟨hxV, hlt⟩
      exact hmem.2
  have hsym_cl : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      e.symm y ∈ closure Q ↔ 0 ≤ y i_last := by
    intro y hy
    have hyG := h2R_sub hy
    have hxV : e.symm y ∈ V := hyG.2.1.1.2
    have hφ_eq : -φ (e.symm y) = y i_last := by
      have h1 : Φ (e.symm y) = y := by rw [← he_coe]; exact e.right_inv hyG.1
      rw [← hΦ_coord_last, h1]
    constructor
    · intro hcl
      by_contra hneg
      push Not at hneg
      have hpos_φ : 0 < φ (e.symm y) := by linarith
      let W := V ∩ {x | 0 < φ x}
      have hW_open : IsOpen W := hV_open.inter (isOpen_lt continuous_const hφ_cd.continuous)
      have hxW : e.symm y ∈ W := ⟨hxV, hpos_φ⟩
      obtain ⟨z, hzW, hzQ⟩ := _root_.mem_closure_iff.mp hcl W hW_open hxW
      have hz_mem : z ∈ V ∩ Q := ⟨hzW.1, hzQ⟩
      rw [hVQ] at hz_mem
      have h1 : 0 < φ z := hzW.2
      have h2 : φ z < 0 := hz_mem.2
      linarith
    · intro hnn
      rw [_root_.mem_closure_iff]
      intro W hW_open hxW
      have hcont_symm : ContinuousAt e.symm y := e.continuousOn_invFun.continuousAt
        (e.open_target.mem_nhds hyG.1)
      have hnhds : e.symm ⁻¹' W ∩ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ∈ 𝓝 y :=
        Filter.inter_mem (hcont_symm.preimage_mem_nhds (hW_open.mem_nhds hxW))
          (isOpen_ball.mem_nhds hy)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let y' := y + (δ / 2) • EuclideanSpace.single i_last (1 : ℝ)
      have hy'_ball : y' ∈ ball y δ := by
        rw [mem_ball, dist_eq_norm]
        dsimp only [y']
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos),
          PiLp.norm_single, norm_one, mul_one]
        linarith
      have hy'_mem := hδ_sub hy'_ball
      have hy'_pos : 0 < y' i_last := by
        dsimp only [y']
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_coord]
        simp only [↓reduceIte, mul_one]
        linarith
      exact ⟨e.symm y', hy'_mem.1, (hsym_Q y' hy'_mem.2).mpr hy'_pos⟩
  refine ⟨{
    e := e
    R := R
    hR := hR_pos
    x₀_mem := hx₀_src
    toFun_x₀ := by rw [he_coe]; exact hΦ_x₀
    toFun_cd := by rw [he_coe]; exact hΦ_cd
    ball_sub_target := fun y hy ↦ (h2R_sub hy).1
    symm_maps_U := fun y hy ↦ (h2R_sub hy).2.1.2
    symm_cd := fun y hy ↦ by
      have hyG := h2R_sub hy
      obtain ⟨eL, heL⟩ := hU_inv_sub hyG.2.2
      have hfd : HasFDerivAt e (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (e.symm y) := by
        rw [he_coe, heL]
        exact (hΦ_cd.differentiable (by simp) _).hasFDerivAt
      exact e.contDiffAt_symm hyG.1 hfd (by rw [he_coe]; exact hΦ_cd.contDiffAt)
    symm_mem_Q_iff := hsym_Q
    symm_mem_closure_iff := hsym_cl
    symm_mem_frontier_iff := fun y hy ↦ by
      rw [frontier, hQ_open.interior_eq, Set.mem_sdiff, hsym_cl y hy, hsym_Q y hy]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1,
        fun h ↦ ⟨h.ge, by linarith⟩⟩
  }⟩

end ChartConstruction

/-! ### Pure coordinate pullback coefficients and chain-rule PDE transfer -/

section CoordinatePullback

private lemma contDiff_bumpExtend_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U x₀) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R), ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ (bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) f) :=
  contDiff_bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) fun y hy ↦
    hf y (closedBall_subset_ball (by linarith [C.hR]) hy)

/-- Globally `C^∞` compactly supported cutoff extension of `C.e.symm`, agreeing with
`C.e.symm` on `closedBall 0 C.R` and vanishing outside `ball 0 ((3 / 2) * C.R)`. -/
@[expose] def chartPsi {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) C.e.symm

/-- Globally smooth Jacobian entries `J_{k i}(y) = (DΦ(chartPsi C y) e_i)_k`. -/
@[expose] def chartJ {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (y : EuclideanSpace ℝ (Fin n)) (k i : Fin n) : ℝ :=
  (fderiv ℝ C.e (chartPsi C y) (EuclideanSpace.single i 1)) k

/-- Globally smooth second-derivative tensor `H_{k i j}(y) = (D²Φ(chartPsi C y)(e_i, e_j))_k`. -/
@[expose] def chartH {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  (fderiv ℝ (fun x ↦ fderiv ℝ C.e x (EuclideanSpace.single j 1)) (chartPsi C y)
    (EuclideanSpace.single i 1)) k

/-- Pure coordinate pullback of a chart-coordinate gradient vector `p ↦ J(y)ᵀ p`. -/
@[expose] def chartPullbackGrad {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (y p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * p k) • EuclideanSpace.single i (1 : ℝ)

/-- Pure coordinate pullback diffusion matrix
`ã₀_{kl}(y, z, p) = ∑_{i,j} J_{ki}(y) a_{ij}(ψ y, z, chartPullbackGrad C y p) J_{lj}(y)`. -/
@[expose] def chartPullbackA {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦
    ∑ i : Fin n, ∑ j : Fin n,
      chartJ C y k i * a (chartPsi C y) z (chartPullbackGrad C y p) i j * chartJ C y l j

/-- Pure coordinate pullback drift `b̃₀(y, z, p)` absorbing the chart curvature term
`D²Φ · p` into `b_ql`. -/
@[expose] def chartPullbackB {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
    a (chartPsi C y) z (chartPullbackGrad C y p) i j * ∑ k : Fin n, chartH C y k i j * p k) +
    b_ql (chartPsi C y) z (chartPullbackGrad C y p)

@[simp] lemma chartPullbackA_apply {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    chartPullbackA C a y z p k l = ∑ i : Fin n, ∑ j : Fin n,
      chartJ C y k i * a (chartPsi C y) z (chartPullbackGrad C y p) i j * chartJ C y l j := rfl

lemma chartPsi_eq_of_mem_closedBall {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :
    chartPsi C y = C.e.symm y :=
  bumpExtend_eq_of_mem_closedBall C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) C.e.symm hy

lemma hasCompactSupport_chartPsi {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    HasCompactSupport (chartPsi C) :=
  hasCompactSupport_bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) C.e.symm

lemma contDiff_chartPsi {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    ContDiff ℝ ∞ (chartPsi C) :=
  contDiff_bumpExtend_chart C C.symm_cd

lemma contDiff_chartJ {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) (k i : Fin n) :
    ContDiff ℝ ∞ (fun y ↦ chartJ C y k i) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ C.e) := C.toFun_cd.fderiv_right (m := ∞) (by simp)
  have hev : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ C.e x (EuclideanSpace.single i 1)) :=
    hfd.clm_apply contDiff_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hev).comp (contDiff_chartPsi C)

lemma contDiff_chartH {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) (k i j : Fin n) :
    ContDiff ℝ ∞ (fun y ↦ chartH C y k i j) := by
  have hfd1 : ContDiff ℝ ∞ (fderiv ℝ C.e) := C.toFun_cd.fderiv_right (m := ∞) (by simp)
  have hev1 : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ C.e x (EuclideanSpace.single j 1)) :=
    hfd1.clm_apply contDiff_const
  have hfd2 : ContDiff ℝ ∞ (fderiv ℝ (fun x ↦ fderiv ℝ C.e x (EuclideanSpace.single j 1))) :=
    hev1.fderiv_right (m := ∞) (by simp)
  have hev2 : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ C.e z (EuclideanSpace.single j 1))
      x (EuclideanSpace.single i 1)) :=
    hfd2.clm_apply contDiff_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hev2).comp (contDiff_chartPsi C)

private lemma contDiff_chart_z :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2.1) :=
  (contDiff_fst : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1)).comp contDiff_snd

private lemma contDiff_chart_p (k : Fin n) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2.2 k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
    ((contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2)).comp contDiff_snd)

lemma contDiff_chartPullbackGrad {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      chartPullbackGrad C q.1 q.2.2) := by
  have hscal : ∀ i : Fin n, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, chartJ C q.1 k i * q.2.2 k) := fun i ↦
    ContDiff.sum fun k _ ↦ ((contDiff_chartJ C k i).comp contDiff_fst).mul (contDiff_chart_p k)
  simp only [chartPullbackGrad]
  exact ContDiff.sum fun i _ ↦ (hscal i).smul contDiff_const

/-- Global `C^∞` smoothness of every entry of the pure pullback diffusion matrix
`chartPullbackA`. -/
theorem contDiff_chartPullbackA {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)) (k l : Fin n) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      chartPullbackA C a q.1 q.2.1 q.2.2 k l) := by
  have harg : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      (chartPsi C q.1, q.2.1, chartPullbackGrad C q.1 q.2.2)) :=
    ((contDiff_chartPsi C).comp contDiff_fst).prodMk
      (contDiff_chart_z.prodMk (contDiff_chartPullbackGrad C))
  simp only [chartPullbackA_apply]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (((contDiff_chartJ C k i).comp contDiff_fst).mul ((ha_sm i j).comp harg)).mul
    ((contDiff_chartJ C l j).comp contDiff_fst)

/-- Global `C^∞` smoothness of the pure pullback drift `chartPullbackB`. -/
theorem contDiff_chartPullbackB {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2)) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      chartPullbackB C a b_ql q.1 q.2.1 q.2.2) := by
  have harg : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      (chartPsi C q.1, q.2.1, chartPullbackGrad C q.1 q.2.2)) :=
    ((contDiff_chartPsi C).comp contDiff_fst).prodMk
      (contDiff_chart_z.prodMk (contDiff_chartPullbackGrad C))
  refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add (hb_sm.comp harg)
  refine ((ha_sm i j).comp harg).mul (ContDiff.sum fun k _ ↦ ?_)
  exact ((contDiff_chartH C k i j).comp contDiff_fst).mul (contDiff_chart_p k)

/-- Uniform parabolicity of `chartPullbackA` on `closedBall 0 C.R` with distortion constants
depending only on `C`. -/
theorem exists_parabolicity_chartPullbackA {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    ∃ M_J M_K : ℝ, 1 ≤ M_J ∧ 1 ≤ M_K ∧
      ∀ (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (lam₀ Lam₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)),
        y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R →
        IsUniformlyParabolicMatrix lam₀ Lam₀
          (a (chartPsi C y) z (chartPullbackGrad C y p)) →
        IsUniformlyParabolicMatrix (lam₀ / M_K ^ 2) (Lam₀ * M_J ^ 2)
          (chartPullbackA C a y z p) := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :=
    isCompact_closedBall 0 C.R
  have hJ_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ k : Fin n, (chartJ C y k i) ^ 2) :=
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦ (contDiff_chartJ C k i).pow 2).continuous
  obtain ⟨B_J, hBJ⟩ := hcomp.exists_bound_of_continuousOn hJ_cont.continuousOn
  have hK_cd : ∀ i m : Fin n, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R),
      ContDiffAt ℝ ∞ (fun y' ↦ (fderiv ℝ C.e.symm y' (EuclideanSpace.single m 1)) i) y := by
    intro i m y hy
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ C.e.symm) y :=
      (C.symm_cd y hy).fderiv_right (m := ∞) (by simp)
    have hev : ContDiffAt ℝ ∞ (fun y' ↦ fderiv ℝ C.e.symm y' (EuclideanSpace.single m 1)) y :=
      hfd.clm_apply contDiffAt_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp y hev
  have hK_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ m : Fin n, ∑ i : Fin n, ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) := fun y hy ↦ by
    have hyb := C.closedBall_sub_ball le_rfl hy
    exact (ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun i _ ↦
      (hK_cd i m y hyb).pow 2).continuousAt.continuousWithinAt
  obtain ⟨B_K, hBK⟩ := hcomp.exists_bound_of_continuousOn hK_cont
  let M_J : ℝ := max 1 (Real.sqrt (max 0 B_J))
  let M_K : ℝ := max 1 (Real.sqrt (max 0 B_K))
  have hMJ_ge : 1 ≤ M_J := le_max_left _ _
  have hMK_ge : 1 ≤ M_K := le_max_left _ _
  refine ⟨M_J, M_K, hMJ_ge, hMK_ge, fun a lam₀ Lam₀ y z p hy hpar ↦ ?_⟩
  obtain ⟨hlam, hle, hsymm, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hpar
  have hMK_sq_pos : 0 < M_K ^ 2 := by positivity
  have hMJ_sq_ge : 1 ≤ M_J ^ 2 := by nlinarith
  have hMK_sq_ge : 1 ≤ M_K ^ 2 := by nlinarith
  refine isUniformlyParabolicMatrix_iff.mpr ⟨div_pos hlam hMK_sq_pos, ?_, ?_, fun ξ ↦ ?_⟩
  · have h1 : lam₀ / M_K ^ 2 ≤ lam₀ := div_le_self hlam.le hMK_sq_ge
    have h2 : Lam₀ ≤ Lam₀ * M_J ^ 2 := le_mul_of_one_le_right (hlam.le.trans hle) hMJ_sq_ge
    linarith
  · ext k l
    simp only [Matrix.transpose_apply, chartPullbackA_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have ha_sym : a (chartPsi C y) z (chartPullbackGrad C y p) j i =
        a (chartPsi C y) z (chartPullbackGrad C y p) i j := by
      have := congr_fun (congr_fun hsymm.eq i) j
      simpa only [Matrix.transpose_apply] using this
    rw [ha_sym]; ring
  · let η : EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * ξ k) • EuclideanSpace.single i (1 : ℝ)
    have hη_coord : ∀ i : Fin n, η i = ∑ k : Fin n, chartJ C y k i * ξ k := fun i ↦ by
      dsimp only [η]
      rw [finset_sum_coord, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hquad_eq : ∑ k : Fin n, ∑ l : Fin n, chartPullbackA C a y z p k l * ξ k * ξ l =
        ∑ i : Fin n, ∑ j : Fin n,
          a (chartPsi C y) z (chartPullbackGrad C y p) i j * η i * η j := by
      simp_rw [chartPullbackA_apply, Finset.sum_mul]
      rw [sum_ijkl_swap (fun k l i j ↦
        chartJ C y k i * a (chartPsi C y) z (chartPullbackGrad C y p) i j *
          chartJ C y l j * ξ k * ξ l)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hη_coord i, hη_coord j, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hη_le : ‖η‖ ^ 2 ≤ M_J ^ 2 * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hη_coord]
      have hcs : ∀ i : Fin n, (∑ k : Fin n, chartJ C y k i * ξ k) ^ 2 ≤
          (∑ k : Fin n, (chartJ C y k i) ^ 2) * ∑ k : Fin n, (ξ k) ^ 2 := fun i ↦
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ chartJ C y k i) (fun k ↦ ξ k)
      have hsum_le : ∑ i : Fin n, (∑ k : Fin n, chartJ C y k i * ξ k) ^ 2 ≤
          (∑ i : Fin n, ∑ k : Fin n, (chartJ C y k i) ^ 2) * ∑ k : Fin n, (ξ k) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hcs i
      have hBJ_y : ∑ i : Fin n, ∑ k : Fin n, (chartJ C y k i) ^ 2 ≤ M_J ^ 2 := by
        have h1 := hBJ y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        have h2 : max 0 B_J ≤ M_J ^ 2 := by
          have hsq : Real.sqrt (max 0 B_J) ≤ M_J := le_max_right _ _
          have hsq2 : (Real.sqrt (max 0 B_J)) ^ 2 ≤ M_J ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
          rwa [Real.sq_sqrt (le_max_left 0 B_J)] at hsq2
        exact h1.trans ((le_max_right 0 B_J).trans h2)
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hBJ_y
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hξ_le : ‖ξ‖ ^ 2 ≤ M_K ^ 2 * ‖η‖ ^ 2 := by
      have hyb := C.closedBall_sub_ball le_rfl hy
      have hid : (fderiv ℝ C.e (C.e.symm y)).comp (fderiv ℝ C.e.symm y) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        have hev : (C.e ∘ C.e.symm) =ᶠ[𝓝 y] id := by
          filter_upwards [isOpen_ball.mem_nhds hyb] with w hw
          exact C.toFun_symm hw
        have hcomp := fderiv_comp y (C.toFun_cd.differentiable (by simp) (C.e.symm y))
          ((C.symm_cd y hyb).differentiableAt (by simp))
        rw [← hcomp, hev.fderiv_eq, fderiv_id]
      have hJK_id : ∀ k m : Fin n,
          ∑ i : Fin n, chartJ C y k i * (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i =
          if k = m then 1 else 0 := fun k m ↦ by
        have h1 : fderiv ℝ C.e (C.e.symm y) (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) =
            EuclideanSpace.single m 1 := by
          have := congrArg (fun L ↦ L (EuclideanSpace.single m 1)) hid
          simpa using this
        have h2 : fderiv ℝ C.e (C.e.symm y) (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) =
            ∑ i : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i •
              fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single i 1) := by
          conv_lhs => rw [basis_decomp (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1))]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        have hcoord := congr_fun (congr_arg WithLp.ofLp (h2.symm.trans h1)) k
        change (∑ i : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i •
            fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single i 1)) k =
            (EuclideanSpace.single m (1 : ℝ)) k at hcoord
        rw [finset_sum_coord, single_coord] at hcoord
        simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
        rw [← hcoord]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [chartJ, chartPsi_eq_of_mem_closedBall C hy, mul_comm]
      have hξ_eq : ∀ m : Fin n, ξ m =
          ∑ i : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i * η i := fun m ↦ by
        simp_rw [hη_coord, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ k : Fin n,
            (∑ i : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i *
              (chartJ C y k i * ξ k)) = (if k = m then 1 else 0) * ξ k := fun k ↦ by
          rw [← hJK_id k m, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hinner]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hξ_eq]
      have hsum_le : ∑ m : Fin n,
          (∑ i : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i * η i) ^ 2 ≤
          (∑ m : Fin n, ∑ i : Fin n,
            ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i) ^ 2) *
            ∑ i : Fin n, (η i) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i ↦ (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i) (fun i ↦ η i)
      have hBK_y : ∑ m : Fin n, ∑ i : Fin n,
          ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) i) ^ 2 ≤ M_K ^ 2 := by
        have h1 := hBK y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        have h2 : max 0 B_K ≤ M_K ^ 2 := by
          have hsq : Real.sqrt (max 0 B_K) ≤ M_K := le_max_right _ _
          have hsq2 : (Real.sqrt (max 0 B_K)) ^ 2 ≤ M_K ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
          rwa [Real.sq_sqrt (le_max_left 0 B_K)] at hsq2
        exact h1.trans ((le_max_right 0 B_K).trans h2)
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hBK_y
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hquad_eq]
    refine ⟨?_, ?_⟩
    · have hlow := (hquad η).1
      have hdiv : ‖ξ‖ ^ 2 / M_K ^ 2 ≤ ‖η‖ ^ 2 := (div_le_iff₀ hMK_sq_pos).mpr (by linarith)
      calc lam₀ / M_K ^ 2 * ‖ξ‖ ^ 2 = lam₀ * (‖ξ‖ ^ 2 / M_K ^ 2) := by ring
        _ ≤ lam₀ * ‖η‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hlam.le
        _ ≤ _ := hlow
    · calc ∑ i, ∑ j, a (chartPsi C y) z (chartPullbackGrad C y p) i j * η i * η j
          ≤ Lam₀ * ‖η‖ ^ 2 := (hquad η).2
        _ ≤ Lam₀ * (M_J ^ 2 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hη_le (hlam.le.trans hle)
        _ = Lam₀ * M_J ^ 2 * ‖ξ‖ ^ 2 := by ring

/-- Pure chain-rule gradient identity for `v(y, t) = u(C.e.symm y, t)` at
`y ∈ closedBall 0 C.R`. -/
lemma chart_grad_pullback_eq {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu : ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y)) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s
    gradient (fun x ↦ u x t) (C.e.symm y) =
      chartPullbackGrad C y (gradient (fun y' ↦ v y' t) y) := by
  intro v
  have hyb := C.closedBall_sub_ball le_rfl hy
  set x := C.e.symm y
  have hx_src : x ∈ C.e.source := C.symm_mem_source hyb
  have hΦx : C.e x = y := C.toFun_symm hyb
  have hv_diff : DifferentiableAt ℝ (fun y' ↦ v y' t) y :=
    (hu.differentiableAt one_ne_zero).comp y ((C.symm_cd y hyb).differentiableAt (by simp))
  have hev : (fun x' ↦ u x' t) =ᶠ[𝓝 x] fun x' ↦ v (C.e x') t := by
    filter_upwards [C.e.open_source.mem_nhds hx_src] with x' hx'
    dsimp only [v]
    rw [C.e.left_inv hx']
  have hv_diff_e : DifferentiableAt ℝ (fun y' ↦ v y' t) (C.e x) := by
    rw [hΦx]; exact hv_diff
  have hfd : fderiv ℝ (fun x' ↦ u x' t) x =
      (fderiv ℝ (fun y' ↦ v y' t) y).comp (fderiv ℝ C.e x) := by
    rw [hev.fderiv_eq,
      show (fun x' ↦ v (C.e x') t) = (fun y' ↦ v y' t) ∘ C.e from rfl,
      fderiv_comp x hv_diff_e (C.toFun_cd.differentiable (by simp) x), hΦx]
  ext i
  rw [gradient_apply_eq_fderiv_apply_single, hfd]
  change (fderiv ℝ (fun y' ↦ v y' t) y) (fderiv ℝ C.e x (EuclideanSpace.single i 1)) =
    (chartPullbackGrad C y (gradient (fun y' ↦ v y' t) y)) i
  have hsum_i : (chartPullbackGrad C y (gradient (fun y' ↦ v y' t) y)) i =
      ∑ k : Fin n, chartJ C y k i * gradient (fun y' ↦ v y' t) y k := by
    dsimp only [chartPullbackGrad]
    rw [finset_sum_coord, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum_i]
  conv_lhs => rw [basis_decomp (fderiv ℝ C.e x (EuclideanSpace.single i 1))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, gradient_apply_eq_fderiv_apply_single, chartJ,
    chartPsi_eq_of_mem_closedBall C hy]

/-- Pure chain-rule Hessian identity for `v(y, t) = u(C.e.symm y, t)` at
`y ∈ closedBall 0 C.R`. -/
lemma chart_hess_pullback_eq {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu : ContDiffAt ℝ 2 (fun x ↦ u x t) (C.e.symm y)) (i j : Fin n) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s
    hessianMatrix (fun x ↦ u x t) (C.e.symm y) i j =
      (∑ k : Fin n, ∑ l : Fin n,
        chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ v y' t) y k l) +
      ∑ k : Fin n, chartH C y k i j * gradient (fun y' ↦ v y' t) y k := by
  intro v
  have hyb := C.closedBall_sub_ball le_rfl hy
  set x := C.e.symm y
  have hx_src : x ∈ C.e.source := C.symm_mem_source hyb
  have hΦx : C.e x = y := C.toFun_symm hyb
  have hv_cd2 : ContDiffAt ℝ 2 (fun y' ↦ v y' t) y :=
    hu.comp y ((C.symm_cd y hyb).of_le (by simp))
  have hev_u : (fun x' ↦ u x' t) =ᶠ[𝓝 x] fun x' ↦ v (C.e x') t := by
    filter_upwards [C.e.open_source.mem_nhds hx_src] with x' hx'
    dsimp only [v]; rw [C.e.left_inv hx']
  have hcomp_cd2 : ContDiffAt ℝ 2 (fun x' ↦ v (C.e x') t) x :=
    (by rw [hΦx]; exact hv_cd2 : ContDiffAt ℝ 2 (fun y' ↦ v y' t) (C.e x)).comp x
      (C.toFun_cd.contDiffAt.of_le (by simp))
  have hhess_ev : hessianMatrix (fun x' ↦ u x' t) x i j =
      hessianMatrix (fun x' ↦ v (C.e x') t) x i j := by
    have hfd_eq : fderiv ℝ (fun x' ↦ u x' t) =ᶠ[𝓝 x] fderiv ℝ (fun x' ↦ v (C.e x') t) :=
      hev_u.fderiv
    simp only [hessianMatrix_apply, hfd_eq.fderiv_eq]
  rw [hhess_ev]
  have hv_ev_diff : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ (fun z ↦ v z t) y' :=
    (hv_cd2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y' hy' ↦
      hy'.differentiableAt (by decide)
  have hev_fd : (fun x' ↦ fderiv ℝ (fun z ↦ v (C.e z) t) x' (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun x' ↦ ∑ k : Fin n,
        (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k *
          fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1) := by
    filter_upwards [(C.toFun_cd.continuous.continuousAt.preimage_mem_nhds
      (by rw [hΦx]; exact hv_ev_diff))] with x' hx'
    rw [show (fun z ↦ v (C.e z) t) = (fun z ↦ v z t) ∘ C.e from rfl,
      fderiv_comp x' hx' (C.toFun_cd.differentiable (by simp) x')]
    change fderiv ℝ (fun z ↦ v z t) (C.e x') (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) = _
    conv_lhs => rw [basis_decomp (fderiv ℝ C.e x' (EuclideanSpace.single j 1))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  have hhess_ev_j : hessianMatrix (fun z ↦ v (C.e z) t) x i j =
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ v (C.e z) t) x' (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
    rw [hessianMatrix_apply]
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      ((hcomp_cd2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    have hfeq := hclm.fderiv
    change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
      fderiv ℝ (fun z ↦ v (C.e z) t)) x (EuclideanSpace.single i 1)
    rw [hfeq]; rfl
  rw [hhess_ev_j, hev_fd.fderiv_eq]
  have hdiff_J : ∀ k : Fin n,
      DifferentiableAt ℝ (fun x' ↦ (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k) x := fun k ↦ by
    have h1 : ContDiff ℝ ∞ (fun x' ↦ (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
        ((C.toFun_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    exact h1.differentiable (by simp) x
  have hdiff_Dv_y : ∀ k : Fin n,
      DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun z ↦ v z t) y' (EuclideanSpace.single k 1)) y :=
    fun k ↦ ((hv_cd2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdiff_Dv : ∀ k : Fin n,
      DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1))
        x := fun k ↦
    (show DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun z ↦ v z t) y' (EuclideanSpace.single k 1))
      (C.e x) by rw [hΦx]; exact hdiff_Dv_y k).comp x (C.toFun_cd.differentiable (by simp) x)
  have hsum_fd : fderiv ℝ (fun x' ↦ ∑ k : Fin n,
        (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k *
          fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1)) x =
      ∑ k : Fin n, fderiv ℝ (fun x' ↦ (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k *
        fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1)) x :=
    (HasFDerivAt.fun_sum fun k _ ↦ ((hdiff_J k).mul (hdiff_Dv k)).hasFDerivAt).fderiv
  rw [hsum_fd, sum_apply, add_comm]
  have hterm : ∀ k : Fin n,
      fderiv ℝ (fun x' ↦ (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k *
        fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single i 1) =
      chartH C y k i j * gradient (fun y' ↦ v y' t) y k +
      ∑ l : Fin n, chartJ C y l i * chartJ C y k j * hessianMatrix (fun y' ↦ v y' t) y l k := by
    intro k
    rw [fderiv_fun_mul (hdiff_J k) (hdiff_Dv k)]
    change (fderiv ℝ C.e x (EuclideanSpace.single j 1)) k *
        fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single i 1) +
      fderiv ℝ (fun z ↦ v z t) (C.e x) (EuclideanSpace.single k 1) *
        fderiv ℝ (fun x' ↦ (fderiv ℝ C.e x' (EuclideanSpace.single j 1)) k) x
          (EuclideanSpace.single i 1) = _
    rw [add_comm]
    congr 1
    · rw [hΦx, ← gradient_apply_eq_fderiv_apply_single, mul_comm]
      congr 1
      have hfd_J := fderiv_euclidean_apply
        (((C.toFun_cd.fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiff_const (c := EuclideanSpace.single j (1 : ℝ)))).differentiable
          (by simp) x) k (EuclideanSpace.single i 1)
      rw [hfd_J, chartH, chartPsi_eq_of_mem_closedBall C hy]
    · have hcomp_Dv :
          fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single i 1) =
          fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ v z t) y' (EuclideanSpace.single k 1)) y
            (fderiv ℝ C.e x (EuclideanSpace.single i 1)) := by
        rw [show (fun x' ↦ fderiv ℝ (fun z ↦ v z t) (C.e x') (EuclideanSpace.single k 1)) =
            (fun y' ↦ fderiv ℝ (fun z ↦ v z t) y' (EuclideanSpace.single k 1)) ∘ C.e from rfl,
          fderiv_comp x (by rw [hΦx]; exact hdiff_Dv_y k)
            (C.toFun_cd.differentiable (by simp) x), hΦx]
        rfl
      rw [hcomp_Dv]
      conv_lhs =>
        arg 2
        rw [basis_decomp (fderiv ℝ C.e x (EuclideanSpace.single i 1))]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hhess_lk :
          fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ v z t) y' (EuclideanSpace.single k 1)) y
            (EuclideanSpace.single l 1) = hessianMatrix (fun y' ↦ v y' t) y l k := by
        rw [hessianMatrix_apply]
        have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp y
          ((hv_cd2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘
          fderiv ℝ (fun z ↦ v z t)) y (EuclideanSpace.single l 1) = _
        rw [hclm.fderiv]; rfl
      rw [hhess_lk, chartJ, chartJ, chartPsi_eq_of_mem_closedBall C hy]
      ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- Pure coordinate pullback quasilinear PDE identity on `closedBall 0 C.R`:
`qlOp a b_ql u (C.e.symm y) t = qlOp (chartPullbackA C a) (chartPullbackB C a b_ql) v y t`
for `v(y, t) = u(C.e.symm y, t)`. -/
theorem chart_qlOp_pullback_eq {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu : ContDiffAt ℝ 2 (fun x ↦ u x t) (C.e.symm y)) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s
    qlOp a b_ql u (C.e.symm y) t =
      qlOp (chartPullbackA C a) (chartPullbackB C a b_ql) v y t := by
  intro v
  have hu1 : ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y) := hu.of_le (by decide)
  have hgrad : gradient (fun x ↦ u x t) (C.e.symm y) =
      chartPullbackGrad C y (gradient (fun y' ↦ v y' t) y) := chart_grad_pullback_eq C hy hu1
  simp only [qlOp_apply, chartPullbackB, chartPsi_eq_of_mem_closedBall C hy, ← hgrad]
  have hhess : ∀ i j, hessianMatrix (fun x ↦ u x t) (C.e.symm y) i j =
      (∑ k : Fin n, ∑ l : Fin n,
        chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ v y' t) y k l) +
      ∑ k : Fin n, chartH C y k i j * gradient (fun y' ↦ v y' t) y k :=
    fun i j ↦ chart_hess_pullback_eq C hy hu i j
  simp_rw [hhess, mul_add, Finset.sum_add_distrib, ← add_assoc]
  congr 1
  congr 1
  simp_rw [chartPullbackA_apply, chartPsi_eq_of_mem_closedBall C hy, ← hgrad,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_ijkl_swap (fun k l i j ↦
    chartJ C y k i * a (C.e.symm y) (u (C.e.symm y) t)
      (gradient (fun y' ↦ u y' t) (C.e.symm y)) i j *
      chartJ C y l j * hessianMatrix (fun y' ↦ v y' t) y k l)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma exists_chart_symm_fderiv_bound {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    ∃ A_1 : ℝ, 1 ≤ A_1 ∧
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ‖fderiv ℝ C.e.symm y‖ ≤ A_1 := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :=
    isCompact_closedBall 0 C.R
  have hfd_cont : ContinuousOn (fderiv ℝ C.e.symm)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) := fun y hy ↦
    ((C.symm_cd y (C.closedBall_sub_ball le_rfl hy)).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M_dψ, hMdψ⟩ := hcomp.exists_bound_of_continuousOn hfd_cont
  exact ⟨max 1 (max 0 M_dψ), le_max_left _ _, fun y hy ↦
    (hMdψ y hy).trans ((le_max_right 0 M_dψ).trans (le_max_right _ _))⟩

/-- Uniform `C^{1;1}` bound on `v(y, t) = u(C.e.symm y, t)` over `closedBall 0 C.R` from a
`C^{1;1}` bound `M₁` on `u`. -/
theorem exists_chart_pullback_C11_bound {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    ∃ A_1 : ℝ, 1 ≤ A_1 ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (M₁ : ℝ), 0 ≤ M₁ →
        let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (C.e.symm y) s
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ∀ t : ℝ,
          ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y) →
          |u (C.e.symm y) t| + ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ + |deriv (u (C.e.symm y)) t|
            ≤ M₁ →
          |v y t| ≤ A_1 * M₁ ∧ ‖gradient (fun y' ↦ v y' t) y‖ ≤ A_1 * M₁ ∧
            |deriv (v y) t| ≤ A_1 * M₁ := by
  obtain ⟨A_1, hA1, hMdψ⟩ := exists_chart_symm_fderiv_bound C
  refine ⟨A_1, hA1, fun u M₁ hM₁ y hy t hu hbd ↦ ?_⟩
  dsimp only
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s
  have hyb := C.closedBall_sub_ball le_rfl hy
  have hu_le : |u (C.e.symm y) t| ≤ M₁ := by
    linarith [norm_nonneg (gradient (fun x ↦ u x t) (C.e.symm y)),
      abs_nonneg (deriv (u (C.e.symm y)) t)]
  have hgu_le : ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ ≤ M₁ := by
    linarith [abs_nonneg (u (C.e.symm y) t), abs_nonneg (deriv (u (C.e.symm y)) t)]
  have hdt_le : |deriv (u (C.e.symm y)) t| ≤ M₁ := by
    linarith [abs_nonneg (u (C.e.symm y) t), norm_nonneg (gradient (fun x ↦ u x t) (C.e.symm y))]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hfd_v : fderiv ℝ (fun y' ↦ v y' t) y =
        (fderiv ℝ (fun x ↦ u x t) (C.e.symm y)).comp (fderiv ℝ C.e.symm y) :=
      fderiv_comp y (hu.differentiableAt one_ne_zero) ((C.symm_cd y hyb).differentiableAt (by simp))
    rw [norm_gradient_eq_norm_fderiv, hfd_v]
    calc ‖(fderiv ℝ (fun x ↦ u x t) (C.e.symm y)).comp (fderiv ℝ C.e.symm y)‖
        ≤ ‖fderiv ℝ (fun x ↦ u x t) (C.e.symm y)‖ * ‖fderiv ℝ C.e.symm y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ * ‖fderiv ℝ C.e.symm y‖ := by
          rw [norm_gradient_eq_norm_fderiv]
      _ ≤ M₁ * A_1 := mul_le_mul hgu_le (hMdψ y hy) (norm_nonneg _) hM₁
      _ = A_1 * M₁ := by ring
  · nlinarith

end CoordinatePullback

/-! ### Shifted pullback coefficients (`u ↦ u ∘ C.e.symm - g ∘ C.e.symm`) -/

section ShiftedPullback

/-- Globally smooth compactly supported cutoff extension of `g ∘ C.e.symm` from
`closedBall 0 C.R`. -/
@[expose] def chartG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) (fun y ↦ g (C.e.symm y))

/-- Globally smooth compactly supported cutoff extension of `y ↦ ∇g(C.e.symm y)` from
`closedBall 0 C.R`. -/
@[expose] def chartGradG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) (fun y ↦ gradient g (C.e.symm y))

/-- Globally smooth compactly supported cutoff extension of `y ↦ D²g(C.e.symm y)` from
`closedBall 0 C.R`. -/
@[expose] def chartHessG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR])
    (fun y ↦ hessianMatrix g (C.e.symm y) i j)

/-- Shifted pullback spatial gradient map `p ↦ chartPullbackGrad C y p + chartGradG C g y`. -/
@[expose] def chartP {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  chartPullbackGrad C y p + chartGradG C g y

/-- Shifted pullback diffusion matrix
`ã_{kl}(y, z, p) = ∑_{i,j} J_{ki} a_{ij}(ψ y, z + chartG C g y, chartP C g y p) J_{lj}`,
obtained by composing `chartPullbackA` with the shift `z ↦ z + chartG C g y`,
`p' ↦ p' + chartGradG C g y`. -/
@[expose] def chartA {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  chartPullbackA C (fun x z' p' ↦ a x (z' + chartG C g y) (p' + chartGradG C g y)) y z p

/-- Shifted pullback drift `b̃(y, z, p)` obtained by composing `chartPullbackB` with the shift
by `g` and absorbing `D²g` terms. -/
@[expose] def chartB {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  chartPullbackB C
    (fun x z' p' ↦ a x (z' + chartG C g y) (p' + chartGradG C g y))
    (fun x z' p' ↦
      (∑ i : Fin n, ∑ j : Fin n,
        a x (z' + chartG C g y) (p' + chartGradG C g y) i j * chartHessG C g i j y) +
        b_ql x (z' + chartG C g y) (p' + chartGradG C g y))
    y z p

@[simp] lemma chartA_apply {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (z : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    chartA C a g y z p k l = ∑ i : Fin n, ∑ j : Fin n,
      chartJ C y k i * a (chartPsi C y) (z + chartG C g y) (chartP C g y p) i j *
        chartJ C y l j := rfl

lemma hasCompactSupport_chartG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSupport (chartG C g) :=
  hasCompactSupport_bumpExtend C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR])
    (fun y ↦ g (C.e.symm y))

lemma chartG_eq_of_mem_closedBall {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :
    chartG C g y = g (C.e.symm y) :=
  bumpExtend_eq_of_mem_closedBall C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) _ hy

lemma chartGradG_eq_of_mem_closedBall {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :
    chartGradG C g y = gradient g (C.e.symm y) :=
  bumpExtend_eq_of_mem_closedBall C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) _ hy

lemma chartHessG_eq_of_mem_closedBall {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :
    chartHessG C g i j y = hessianMatrix g (C.e.symm y) i j :=
  bumpExtend_eq_of_mem_closedBall C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) _ hy

lemma contDiff_chartG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (chartG C g) :=
  contDiff_bumpExtend_chart C fun y hy ↦ (hg _ (C.symm_maps_U hy)).comp y (C.symm_cd y hy)

lemma contDiff_chartGradG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (chartGradG C g) :=
  contDiff_bumpExtend_chart C fun y hy ↦
    ((hg _ (C.symm_maps_U hy)).gradient_right (by simp)).comp y (C.symm_cd y hy)

lemma contDiff_chartHessG {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) (i j : Fin n) :
    ContDiff ℝ ∞ (chartHessG C g i j) :=
  contDiff_bumpExtend_chart C fun y hy ↦
    (contDiffAt_hessianMatrix_entry_of_top (hg _ (C.symm_maps_U hy)) i j).comp y (C.symm_cd y hy)

lemma contDiff_chartP {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      chartP C g q.1 q.2.2) :=
  (contDiff_chartPullbackGrad C).add ((contDiff_chartGradG C hg).comp contDiff_fst)

/-- Global `C^∞` smoothness of every entry of the shifted pullback diffusion matrix `chartA`. -/
theorem contDiff_chartA {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) (k l : Fin n) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      chartA C a g q.1 q.2.1 q.2.2 k l) := by
  have harg : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      (chartPsi C q.1, q.2.1 + chartG C g q.1, chartP C g q.1 q.2.2)) :=
    ((contDiff_chartPsi C).comp contDiff_fst).prodMk
      ((contDiff_chart_z.add ((contDiff_chartG C hg).comp contDiff_fst)).prodMk
        (contDiff_chartP C hg))
  simp only [chartA_apply]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (((contDiff_chartJ C k i).comp contDiff_fst).mul ((ha_sm i j).comp harg)).mul
    ((contDiff_chartJ C l j).comp contDiff_fst)

/-- Global `C^∞` smoothness of the shifted pullback drift `chartB`. -/
theorem contDiff_chartB {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      chartB C a b_ql g q.1 q.2.1 q.2.2) := by
  have harg : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      (chartPsi C q.1, q.2.1 + chartG C g q.1, chartP C g q.1 q.2.2)) :=
    ((contDiff_chartPsi C).comp contDiff_fst).prodMk
      ((contDiff_chart_z.add ((contDiff_chartG C hg).comp contDiff_fst)).prodMk
        (contDiff_chartP C hg))
  change ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
    (∑ i : Fin n, ∑ j : Fin n,
      a (chartPsi C q.1) (q.2.1 + chartG C g q.1) (chartP C g q.1 q.2.2) i j *
        ∑ k : Fin n, chartH C q.1 k i j * q.2.2 k) +
    ((∑ i : Fin n, ∑ j : Fin n,
      a (chartPsi C q.1) (q.2.1 + chartG C g q.1) (chartP C g q.1 q.2.2) i j *
        chartHessG C g i j q.1) +
      b_ql (chartPsi C q.1) (q.2.1 + chartG C g q.1) (chartP C g q.1 q.2.2)))
  refine ((ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add
    ((ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add (hb_sm.comp harg)))
  · exact ((ha_sm i j).comp harg).mul
      (ContDiff.sum fun k _ ↦
        ((contDiff_chartH C k i j).comp contDiff_fst).mul (contDiff_chart_p k))
  · exact ((ha_sm i j).comp harg).mul ((contDiff_chartHessG C hg i j).comp contDiff_fst)

/-- Uniform parabolicity of `chartA` on `closedBall 0 C.R` with constants depending only on `C`,
`lam₀`, and `Lam₀`. -/
theorem exists_parabolicity_chartA {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀) :
    ∃ M_J M_K : ℝ, 1 ≤ M_J ∧ 1 ≤ M_K ∧
      ∀ (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (lam₀ Lam₀ : ℝ)
        (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)),
        y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R →
        IsUniformlyParabolicMatrix lam₀ Lam₀
          (a (chartPsi C y) (z + chartG C g y) (chartP C g y p)) →
        IsUniformlyParabolicMatrix (lam₀ / M_K ^ 2) (Lam₀ * M_J ^ 2) (chartA C a g y z p) := by
  obtain ⟨M_J, M_K, hMJ, hMK, hpar⟩ := exists_parabolicity_chartPullbackA C
  exact ⟨M_J, M_K, hMJ, hMK, fun a g lam₀ Lam₀ y z p hy h ↦
    hpar (fun x z' p' ↦ a x (z' + chartG C g y) (p' + chartGradG C g y)) lam₀ Lam₀ y z p hy h⟩

/-- Chain-rule gradient identity for `w(y, t) = u(C.e.symm y, t) - g(C.e.symm y)` at
`y ∈ closedBall 0 C.R`. -/
lemma chart_grad_eq {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu : ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y)) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
    gradient (fun x ↦ u x t) (C.e.symm y) = chartP C g y (gradient (fun y' ↦ w y' t) y) := by
  intro w
  set x := C.e.symm y
  have hyb := C.closedBall_sub_ball le_rfl hy
  have hg_cd : ContDiffAt ℝ ∞ g x := hg x (C.symm_maps_U hyb)
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ u x' s - g x'
  have hu₀ : ContDiffAt ℝ 1 (fun x' ↦ u₀ x' t) x := hu.sub (hg_cd.of_le (by simp))
  have hpb := chart_grad_pullback_eq C hy hu₀
  have hadd : (fun x' ↦ u x' t) = (fun x' ↦ u₀ x' t) + g := by
    ext x'; simp [u₀]
  rw [hadd, gradient_add (hu₀.differentiableAt one_ne_zero) (hg_cd.differentiableAt (by simp)),
    hpb, ← chartGradG_eq_of_mem_closedBall C g hy]
  rfl

/-- Chain-rule Hessian identity for `w(y, t) = u(C.e.symm y, t) - g(C.e.symm y)` at
`y ∈ closedBall 0 C.R`. -/
lemma chart_hess_eq {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu : ContDiffAt ℝ 2 (fun x ↦ u x t) (C.e.symm y)) (i j : Fin n) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
    hessianMatrix (fun x ↦ u x t) (C.e.symm y) i j =
      (∑ k : Fin n, ∑ l : Fin n,
        chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ w y' t) y k l) +
      (∑ k : Fin n, chartH C y k i j * gradient (fun y' ↦ w y' t) y k) +
      chartHessG C g i j y := by
  intro w
  set x := C.e.symm y
  have hyb := C.closedBall_sub_ball le_rfl hy
  have hg_cd : ContDiffAt ℝ ∞ g x := hg x (C.symm_maps_U hyb)
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ u x' s - g x'
  have hu₀ : ContDiffAt ℝ 2 (fun x' ↦ u₀ x' t) x := hu.sub (hg_cd.of_le (by simp))
  have hpb := chart_hess_pullback_eq C hy hu₀ i j
  have hadd : (fun x' ↦ u x' t) = (fun x' ↦ u₀ x' t) + g := by ext x'; simp [u₀]
  have hhess_add := congr_fun (congr_fun (hessianMatrix_add hu₀ (hg_cd.of_le (by simp))) i) j
  rw [hadd, hhess_add, Matrix.add_apply, hpb, chartHessG_eq_of_mem_closedBall C g i j hy]

/-- Pullback quasilinear PDE identity on `closedBall 0 C.R`:
`qlOp a b_ql u (C.e.symm y) t = qlOp (chartA C a g) (chartB C a b_ql g) w y t`. -/
theorem chart_qlOp_eq {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (hu : ContDiffAt ℝ 2 (fun x ↦ u x t) (C.e.symm y)) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
    qlOp a b_ql u (C.e.symm y) t = qlOp (chartA C a g) (chartB C a b_ql g) w y t := by
  intro w
  have hu1 : ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y) := hu.of_le (by decide)
  have hgrad : gradient (fun x ↦ u x t) (C.e.symm y) =
      chartP C g y (gradient (fun y' ↦ w y' t) y) := chart_grad_eq C hg hy hu1
  have hu_val : u (C.e.symm y) t = w y t + chartG C g y := by
    rw [chartG_eq_of_mem_closedBall C g hy]; dsimp only [w]; ring
  simp only [qlOp_apply, chartB, chartPullbackB, chartPsi_eq_of_mem_closedBall C hy, ← hu_val]
  rw [show chartPullbackGrad C y (gradient (fun y' ↦ w y' t) y) + chartGradG C g y =
      chartP C g y (gradient (fun y' ↦ w y' t) y) from rfl, ← hgrad]
  have hhess : ∀ i j, hessianMatrix (fun x ↦ u x t) (C.e.symm y) i j =
      (∑ k : Fin n, ∑ l : Fin n,
        chartJ C y k i * chartJ C y l j * hessianMatrix (fun y' ↦ w y' t) y k l) +
      (∑ k : Fin n, chartH C y k i j * gradient (fun y' ↦ w y' t) y k) +
      chartHessG C g i j y := fun i j ↦ chart_hess_eq C hg hy hu i j
  simp_rw [hhess, mul_add, Finset.sum_add_distrib, ← add_assoc]
  congr 1; congr 1; congr 1
  simp_rw [chartA_apply, chartPsi_eq_of_mem_closedBall C hy, ← hu_val, ← hgrad,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_ijkl_swap (fun k l i j ↦
    chartJ C y k i * a (C.e.symm y) (u (C.e.symm y) t)
      (gradient (fun y' ↦ u y' t) (C.e.symm y)) i j *
      chartJ C y l j * hessianMatrix (fun y' ↦ w y' t) y k l)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Uniform `C^{1;1}` bound on `w(y, t) = u(C.e.symm y, t) - g(C.e.symm y)` over `closedBall 0 C.R`
from a `C^{1;1}` bound `M₁` on `u`. -/
theorem exists_chart_C11_bound {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ∃ A_1 B_1 : ℝ, 1 ≤ A_1 ∧ 0 ≤ B_1 ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (M₁ : ℝ), 0 ≤ M₁ →
        let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (C.e.symm y) s - g (C.e.symm y)
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ∀ t : ℝ,
          ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y) →
          |u (C.e.symm y) t| + ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ + |deriv (u (C.e.symm y)) t|
            ≤ M₁ →
          |w y t| ≤ A_1 * M₁ + B_1 ∧ ‖gradient (fun y' ↦ w y' t) y‖ ≤ A_1 * M₁ + B_1 ∧
            |deriv (w y) t| ≤ A_1 * M₁ + B_1 := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :=
    isCompact_closedBall 0 C.R
  obtain ⟨M_g, hMg⟩ := hcomp.exists_bound_of_continuousOn
    (contDiff_chartG C hg).continuous.continuousOn
  obtain ⟨M_dg, hMdg⟩ := hcomp.exists_bound_of_continuousOn
    (contDiff_chartGradG C hg).continuous.continuousOn
  obtain ⟨A_1, hA1, hMdψ⟩ := exists_chart_symm_fderiv_bound C
  let B_1 : ℝ := max (max 0 M_g) (A_1 * max 0 M_dg)
  have hB1 : 0 ≤ B_1 := (le_max_left 0 M_g).trans (le_max_left _ _)
  refine ⟨A_1, B_1, hA1, hB1, fun u M₁ hM₁ y hy t hu hbd ↦ ?_⟩
  dsimp only
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y')
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦ u x s - g x
  have hyb := C.closedBall_sub_ball le_rfl hy
  have hg_cd : ContDiffAt ℝ ∞ g (C.e.symm y) := hg _ (C.symm_maps_U hyb)
  have hu₀_cd : ContDiffAt ℝ 1 (fun x ↦ u₀ x t) (C.e.symm y) := hu.sub (hg_cd.of_le (by simp))
  have hg_y : |g (C.e.symm y)| ≤ max 0 M_g := by
    have h1 := hMg y hy
    rw [chartG_eq_of_mem_closedBall C g hy, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 M_g)
  have hdg_y : ‖gradient g (C.e.symm y)‖ ≤ max 0 M_dg := by
    have h1 := hMdg y hy
    rw [chartGradG_eq_of_mem_closedBall C g hy] at h1
    exact h1.trans (le_max_right 0 M_dg)
  have hgrad_u₀ : ‖gradient (fun x ↦ u₀ x t) (C.e.symm y)‖ ≤
      ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ + max 0 M_dg := by
    have hsub : (fun x ↦ u₀ x t) = (fun x ↦ u x t) - g := by ext x; simp [u₀]
    rw [hsub, gradient_sub (hu.differentiableAt one_ne_zero) (hg_cd.differentiableAt (by simp))]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hdg_y)
  have hB_g : max 0 M_g ≤ B_1 := le_max_left _ _
  have hB_dg : A_1 * max 0 M_dg ≤ B_1 := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · have hu_le : |u (C.e.symm y) t| ≤ M₁ := by
      linarith [norm_nonneg (gradient (fun x ↦ u x t) (C.e.symm y)),
        abs_nonneg (deriv (u (C.e.symm y)) t)]
    calc |w y t| = |u (C.e.symm y) t - g (C.e.symm y)| := rfl
      _ ≤ |u (C.e.symm y) t| + |g (C.e.symm y)| := abs_sub _ _
      _ ≤ M₁ + B_1 := add_le_add hu_le (hg_y.trans hB_g)
      _ ≤ A_1 * M₁ + B_1 := by nlinarith
  · have hgu_le : ‖gradient (fun x ↦ u x t) (C.e.symm y)‖ ≤ M₁ := by
      linarith [abs_nonneg (u (C.e.symm y) t), abs_nonneg (deriv (u (C.e.symm y)) t)]
    have hgrad_sub : ‖gradient (fun x ↦ u₀ x t) (C.e.symm y)‖ * A_1 ≤ A_1 * M₁ + B_1 := by
      calc ‖gradient (fun x ↦ u₀ x t) (C.e.symm y)‖ * A_1
          ≤ (M₁ + max 0 M_dg) * A_1 :=
            mul_le_mul_of_nonneg_right (hgrad_u₀.trans (add_le_add hgu_le le_rfl)) (by linarith)
        _ = A_1 * M₁ + A_1 * max 0 M_dg := by ring
        _ ≤ A_1 * M₁ + B_1 := add_le_add le_rfl hB_dg
    have hfd_w : fderiv ℝ (fun y' ↦ w y' t) y =
        (fderiv ℝ (fun x ↦ u₀ x t) (C.e.symm y)).comp (fderiv ℝ C.e.symm y) :=
      fderiv_comp y (hu₀_cd.differentiableAt one_ne_zero)
        ((C.symm_cd y hyb).differentiableAt (by simp))
    rw [norm_gradient_eq_norm_fderiv, hfd_w]
    calc ‖(fderiv ℝ (fun x ↦ u₀ x t) (C.e.symm y)).comp (fderiv ℝ C.e.symm y)‖
        ≤ ‖fderiv ℝ (fun x ↦ u₀ x t) (C.e.symm y)‖ * ‖fderiv ℝ C.e.symm y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖gradient (fun x ↦ u₀ x t) (C.e.symm y)‖ * ‖fderiv ℝ C.e.symm y‖ := by
          rw [norm_gradient_eq_norm_fderiv]
      _ ≤ ‖gradient (fun x ↦ u₀ x t) (C.e.symm y)‖ * A_1 :=
          mul_le_mul_of_nonneg_left (hMdψ y hy) (norm_nonneg _)
      _ ≤ A_1 * M₁ + B_1 := hgrad_sub
  · have hdt_le : |deriv (u (C.e.symm y)) t| ≤ M₁ := by
      linarith [abs_nonneg (u (C.e.symm y) t), norm_nonneg (gradient (fun x ↦ u x t) (C.e.symm y))]
    have hdt_eq : deriv (w y) t = deriv (u (C.e.symm y)) t := by
      have : w y = fun s ↦ u (C.e.symm y) s - g (C.e.symm y) := rfl
      rw [this, deriv_sub_const]
    rw [hdt_eq]
    nlinarith

end ShiftedPullback

end PaperLib.Analysis.NonlinearParabolicRegularity
