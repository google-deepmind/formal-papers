/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Flatness, Taylor Vanishing, and Iterated Coordinate Derivatives

Characterizations of smooth flatness at a point on real normed and Euclidean spaces:

1. **Flatness and Taylor flatness (`ContDiff.IsFlatAt`, `ContDiff.IsTaylorFlatAt`)**:
   a `C^∞` map `f : E → F` at `x₀` has vanishing iterated Fréchet derivatives
   `iteratedFDeriv ℝ k f x₀ = 0` for all `k` if and only if `f x = o(‖x - x₀‖ ^ k)` as `x → x₀`
   for all `k` (`ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_isLittleO_pow`), equivalently
   `f x₀ = 0` and `‖f x‖ / ‖x - x₀‖ ^ k → 0` along `𝓝[≠] x₀` for all `k`
   (`ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow`). The forward direction uses the
   iterated mean-value estimate `TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero`; the converse
   reduces finite-dimensional slices to 1D Taylor polynomials and multilinear polarization
   (`MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl`).
2. **Euclidean coordinate partial equivalence**:
   for `f : EuclideanSpace ℝ (Fin n) → F` that is `C^∞` at `x₀`, all iterated Fréchet
   derivatives vanish at `x₀` if and only if every iterated coordinate derivative
   `TauCeti.coordinateDeriv α f x₀` vanishes
   (`ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_coordinateDeriv_eq_zero`).
3. **One-dimensional boundary flatness and standard witnesses**:
   restricted-domain Taylor decay `ContDiffWithinAt.isLittleO_pow_of_iteratedDerivWithin_eq_zero`
   on convex sets such as `[0, 1]`, plus positive flatness witnesses for `expNegInvGlue` and
   `x ↦ expNegInvGlue (‖x‖ ^ 2)` and a negative polynomial witness.

## Main declarations

* `ContDiff.IsFlatAt`, `ContDiff.isFlatAt_def`, `ContDiff.isFlatAt_iff`:
  infinite-order smoothness and vanishing of all iterated Fréchet derivatives at `x₀`.
* `ContDiff.IsTaylorFlatAt`, `ContDiff.isTaylorFlatAt_def`, `ContDiff.isTaylorFlatAt_iff`:
  superpolynomial decay `f =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ k)` for all `k`.
* `ContDiffAt.isLittleO_pow_of_iteratedFDeriv_eq_zero`,
  `ContDiffAt.iteratedFDeriv_eq_zero_of_isLittleO_pow`,
  `ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_isLittleO_pow`,
  `ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow`,
  `ContDiff.isFlatAt_iff_isTaylorFlatAt`:
  equivalence between derivative flatness and Taylor decay.
* `ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_coordinateDeriv_eq_zero`,
  `ContDiffAt.forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow`:
  Euclidean multi-index partial derivative equivalence.
* `ContDiffWithinAt.isLittleO_pow_of_iteratedDerivWithin_eq_zero`,
  `ContDiffWithinAt.tendsto_div_pow_zero_of_iteratedDerivWithin_eq_zero`:
  one-dimensional boundary Taylor decay on convex sets.
* `ContDiff.isFlatAt_expNegInvGlue`, `ContDiff.isFlatAt_expNegInvGlue_norm_sq`,
  `ContDiff.not_isFlatAt_pow`: positive and negative flatness witnesses.

## References

* Ali Taghavi, *A Dynamical approach to Quasi-Analytic type Problems*, arXiv:2103.16343 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped ContDiff Finset Nat

/-! ### 1. Flatness and Taylor Decay Predicates -/

namespace ContDiff

section FlatPredicate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function `f : E → F` is **flat at `x₀`** if it is `C^∞` at `x₀` and all of its iterated
Fréchet derivatives at `x₀` vanish. -/
def IsFlatAt (f : E → F) (x₀ : E) : Prop :=
  ContDiffAt ℝ ∞ f x₀ ∧ ∀ k : ℕ, iteratedFDeriv ℝ k f x₀ = 0

/-- Definitional unfolding of `ContDiff.IsFlatAt`. -/
lemma isFlatAt_def (f : E → F) (x₀ : E) :
    IsFlatAt f x₀ ↔ ContDiffAt ℝ ∞ f x₀ ∧ ∀ k : ℕ, iteratedFDeriv ℝ k f x₀ = 0 :=
  Iff.rfl

/-- Characterization of `ContDiff.IsFlatAt`. -/
@[simp, grind =]
lemma isFlatAt_iff (f : E → F) (x₀ : E) :
    IsFlatAt f x₀ ↔ ContDiffAt ℝ ∞ f x₀ ∧ ∀ k : ℕ, iteratedFDeriv ℝ k f x₀ = 0 :=
  Iff.rfl

lemma IsFlatAt.contDiffAt {f : E → F} {x₀ : E} (hf : IsFlatAt f x₀) : ContDiffAt ℝ ∞ f x₀ :=
  hf.1

lemma IsFlatAt.iteratedFDeriv_eq_zero {f : E → F} {x₀ : E} (hf : IsFlatAt f x₀) (k : ℕ) :
    iteratedFDeriv ℝ k f x₀ = 0 :=
  hf.2 k

lemma IsFlatAt.apply_eq_zero {f : E → F} {x₀ : E} (hf : IsFlatAt f x₀) : f x₀ = 0 := by
  have h0 := congrArg (fun M ↦ M Fin.elim0) (hf.iteratedFDeriv_eq_zero 0)
  simpa [iteratedFDeriv_zero_apply] using h0

end FlatPredicate

section TaylorPredicate

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A function `f : E → F` is **Taylor-flat at `x₀`** if `f x = o(‖x - x₀‖ ^ k)` as `x → x₀` for
every `k : ℕ`. -/
def IsTaylorFlatAt (f : E → F) (x₀ : E) : Prop :=
  ∀ k : ℕ, f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k

/-- Definitional unfolding of `ContDiff.IsTaylorFlatAt`. -/
lemma isTaylorFlatAt_def (f : E → F) (x₀ : E) :
    IsTaylorFlatAt f x₀ ↔ ∀ k : ℕ, f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k :=
  Iff.rfl

/-- Characterization of `ContDiff.IsTaylorFlatAt`. -/
@[simp, grind =]
lemma isTaylorFlatAt_iff (f : E → F) (x₀ : E) :
    IsTaylorFlatAt f x₀ ↔ ∀ k : ℕ, f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k :=
  Iff.rfl

lemma IsTaylorFlatAt.apply_eq_zero {f : E → F} {x₀ : E} (hf : IsTaylorFlatAt f x₀) :
    f x₀ = 0 := by
  have h0 := (hf 0).bound
  simp only [pow_zero, norm_one] at h0
  by_contra hne
  have hpos : 0 < ‖f x₀‖ / 2 := half_pos (norm_pos_iff.mpr hne)
  have hmem := (h0 hpos).self_of_nhds
  linarith [mul_one (‖f x₀‖ / 2)]

/-- Characterization of `IsTaylorFlatAt` via `f x₀ = 0` and punctured-limit vanishing of
`‖f x‖ / ‖x - x₀‖ ^ k`. -/
theorem isTaylorFlatAt_iff_tendsto_div_pow {f : E → F} {x₀ : E} :
    IsTaylorFlatAt f x₀ ↔
      f x₀ = 0 ∧ ∀ k : ℕ, Tendsto (fun x ↦ ‖f x‖ / ‖x - x₀‖ ^ k) (𝓝[≠] x₀) (𝓝 0) := by
  constructor
  · intro ho
    refine ⟨ho.apply_eq_zero, fun k ↦ ?_⟩
    have h1 : Tendsto (fun x ↦ ‖f x‖ / ‖‖x - x₀‖ ^ k‖) (𝓝[≠] x₀) (𝓝 0) :=
      ((ho k).mono nhdsWithin_le_nhds).norm_norm.tendsto_div_nhds_zero
    simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using h1
  · rintro ⟨hf0, hlim⟩ k
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hmem : ∀ᶠ x in 𝓝[≠] x₀, ‖f x‖ / ‖x - x₀‖ ^ k < c :=
      (hlim k).eventually (Iio_mem_nhds hc)
    rw [eventually_nhdsWithin_iff] at hmem
    filter_upwards [hmem] with x hx
    by_cases hxe : x = x₀
    · subst hxe
      simp only [hf0, norm_zero, sub_self, norm_zero]
      positivity
    · have hlt := hx hxe
      have hpos : 0 < ‖x - x₀‖ ^ k := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxe)) k
      rw [div_lt_iff₀ hpos] at hlt
      simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)] using hlt.le

end TaylorPredicate

end ContDiff

/-! ### 2. Equivalence of Iterated Derivative Vanishing and Taylor Decay -/

section FlatnessEquivalence

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma iteratedFDeriv_comp_const_add (k : ℕ) (f : E → F) (x₀ y : E) :
    iteratedFDeriv ℝ k (fun z ↦ f (x₀ + z)) y = iteratedFDeriv ℝ k f (x₀ + y) := by
  induction k generalizing y with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hfun : iteratedFDeriv ℝ k (fun z ↦ f (x₀ + z)) = fun z ↦ iteratedFDeriv ℝ k f (x₀ + z) :=
      funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun, fderiv_comp_add_left,
      iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]

private lemma iteratedFDeriv_comp_right_of_contDiffAt
    (L : G →L[ℝ] E) {f : E → F} {x₀ : E} {n : ℕ} (hf : ContDiffAt ℝ n f x₀) :
    iteratedFDeriv ℝ n (fun y ↦ f (x₀ + L y)) 0 =
      (iteratedFDeriv ℝ n f x₀).compContinuousLinearMap fun _ ↦ L := by
  let f₁ : E → F := fun z ↦ f (x₀ + z)
  have hf₁ : ContDiffAt ℝ n f₁ 0 := by
    have had : ContDiffAt ℝ n (fun z : E ↦ x₀ + z) 0 :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hf' : ContDiffAt ℝ n f (x₀ + 0) := by simpa only [add_zero] using hf
    exact hf'.comp 0 had
  obtain ⟨u, hu, hcu⟩ := hf₁.contDiffOn le_rfl (by simp)
  let s : Set E := interior u
  have hs_open : IsOpen s := isOpen_interior
  have h0s : (0 : E) ∈ s := mem_interior_iff_mem_nhds.mpr hu
  have hs_cu : ContDiffOn ℝ n f₁ s := hcu.mono interior_subset
  have hpre_open : IsOpen (L ⁻¹' s) := hs_open.preimage L.continuous
  have h0pre : (0 : G) ∈ L ⁻¹' s := by simpa [map_zero] using h0s
  have hcomp := L.iteratedFDerivWithin_comp_right hs_cu
    hs_open.uniqueDiffOn hpre_open.uniqueDiffOn (x := (0 : G)) h0pre (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre_open h0pre,
    iteratedFDerivWithin_of_isOpen n hs_open (by simpa only [map_zero] using h0s)] at hcomp
  simpa [f₁, iteratedFDeriv_comp_const_add, Function.comp_def, map_zero, add_zero] using hcomp

private lemma iteratedDeriv_eq_zero_of_isLittleO_pow {h : ℝ → F} {n : ℕ}
    (hh : ContDiff ℝ n h) (ho : h =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n) :
    ∀ j ≤ n, iteratedDeriv j h 0 = 0 := by
  have htp : (fun t : ℝ ↦ taylorWithinEval h n univ 0 t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n := by
    have h_tay : (fun t : ℝ ↦ h t - taylorWithinEval h n univ 0 t) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ n := by
      simpa only [sub_zero] using taylor_isLittleO_univ (x₀ := (0 : ℝ)) hh
    simpa [sub_sub_cancel] using ho.sub h_tay
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hj_big : (fun t : ℝ ↦ t ^ n) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ j := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      simp only [norm_pow, Real.norm_eq_abs, one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg t) ht.le hj
    have htp_j : (fun t : ℝ ↦ taylorWithinEval h n univ 0 t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ j :=
      htp.trans_isBigO hj_big
    have hrest : (fun t : ℝ ↦
        taylorWithinEval h n univ 0 t - ((j ! : ℝ)⁻¹ * t ^ j) • iteratedDeriv j h 0) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ j := by
      have hsplit : ∀ t : ℝ,
          taylorWithinEval h n univ 0 t - ((j ! : ℝ)⁻¹ * t ^ j) • iteratedDeriv j h 0 =
            ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k h 0 := by
        intro t
        rw [taylor_within_apply]
        simp only [sub_zero, iteratedDerivWithin_univ]
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hj)]
        have hlow : ∑ k ∈ Finset.range j, ((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k h 0 = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).le.trans hj), smul_zero]
        rw [hlow, zero_add, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_succ hj),
          add_sub_cancel_left]
      have hsum_o : (fun t : ℝ ↦
          ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k h 0) =o[𝓝 0]
          fun t : ℝ ↦ t ^ j := by
        refine IsLittleO.fun_sum fun k hk ↦ ?_
        have hkj : j < k := (Finset.mem_Ico.mp hk).1
        have hpow_o : (fun t : ℝ ↦ t ^ k) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ j :=
          isLittleO_pow_pow hkj
        have hbig : (fun t : ℝ ↦ ((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k h 0) =O[𝓝 (0 : ℝ)]
            fun t : ℝ ↦ (k ! : ℝ)⁻¹ * t ^ k :=
          IsBigO.of_bound ‖iteratedDeriv k h 0‖
            (Eventually.of_forall fun t ↦ by rw [norm_smul, mul_comm])
        exact hbig.trans_isLittleO (hpow_o.const_mul_left (k ! : ℝ)⁻¹)
      simpa only [hsplit] using hsum_o
    have hterm : (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * t ^ j) • iteratedDeriv j h 0) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ j := by
      have := htp_j.sub hrest
      simpa [sub_sub_cancel] using this
    rw [Asymptotics.isLittleO_iff] at hterm
    by_contra hne
    let c : ℝ := ‖((j ! : ℝ)⁻¹) • iteratedDeriv j h 0‖
    have hc_pos : 0 < c := by
      refine norm_pos_iff.mpr ?_
      rw [smul_ne_zero_iff]
      exact ⟨inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), hne⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hterm (half_pos hc_pos))
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    have ht_dist : dist t 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hbd := hball ht_dist
    have htpj : 0 < t ^ j := pow_pos ht_pos j
    rw [mul_comm _ (t ^ j), mul_smul] at hbd
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpj] at hbd
    have hle : c ≤ c / 2 :=
      le_of_mul_le_mul_left (by simpa [c, Real.norm_of_nonneg htpj.le, mul_comm] using hbd) htpj
    linarith

omit [NormedSpace ℝ F] in
private lemma isLittleO_norm_pow_slice {k : ℕ} {f : E → F} {x₀ : E}
    (L : G →L[ℝ] E) (ho : f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k) (v : G) :
    (fun t : ℝ ↦ f (x₀ + t • L v)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
  have hmap : Tendsto (fun t : ℝ ↦ x₀ + t • L v) (𝓝 0) (𝓝 x₀) := by
    have hcont : Continuous fun t : ℝ ↦ x₀ + t • L v :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hcont.tendsto 0
  have h1 : (fun t : ℝ ↦ f (x₀ + t • L v)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖(x₀ + t • L v) - x₀‖ ^ k :=
    ho.comp_tendsto hmap
  have h2 : (fun t : ℝ ↦ ‖(x₀ + t • L v) - x₀‖ ^ k) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
    refine IsBigO.of_bound (‖L v‖ ^ k) ?_
    filter_upwards with t
    rw [add_sub_cancel_left, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k),
      norm_smul, Real.norm_eq_abs, mul_pow, norm_pow, Real.norm_eq_abs, mul_comm]
  exact h1.trans_isBigO h2

private lemma contDiff_bump_smul_euclidean {n k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → F} (hg : ContDiffAt ℝ k g x₀) :
    ∃ gtilde : EuclideanSpace ℝ (Fin n) → F, ContDiff ℝ k gtilde ∧ gtilde =ᶠ[𝓝 x₀] g := by
  obtain ⟨u, hu, hcu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
  let χ : ContDiffBump x₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  let gtilde : EuclideanSpace ℝ (Fin n) → F := fun y ↦ χ y • g y
  refine ⟨gtilde, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : dist y x₀ < r
    · have hyu : u ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hy) hball
      exact χ.contDiffAt.smul ((hcu y (hball hy)).contDiffAt hyu)
    · have hout : tsupport χ = closedBall x₀ (r / 2) := χ.tsupport_eq
      have hnot : y ∉ tsupport χ := by
        rw [hout, mem_closedBall]
        linarith
      have hev : gtilde =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin n) → F) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
        have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [gtilde, hχ0]
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hev
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [gtilde, hy]

private lemma iteratedFDeriv_eq_zero_of_isLittleO_pow_eq {n : ℕ} {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ n f x₀) (ho : f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ n) :
    iteratedFDeriv ℝ n f x₀ = 0 := by
  ext m
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (m i)
  have hLm (i : Fin n) : L (EuclideanSpace.single i (1 : ℝ)) = m i := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, PiLp.single_apply]
    simp
  let g : EuclideanSpace ℝ (Fin n) → F := fun c ↦ f (x₀ + L c)
  have hg : ContDiffAt ℝ n g 0 := by
    have hadd : ContDiffAt ℝ n (fun c : EuclideanSpace ℝ (Fin n) ↦ x₀ + L c) 0 :=
      (contDiff_const.add L.contDiff).contDiffAt
    have hf' : ContDiffAt ℝ n f (x₀ + L 0) := by simpa only [map_zero, add_zero] using hf
    exact hf'.comp 0 hadd
  obtain ⟨gtilde, hgtilde_cd, hgtilde_ev⟩ := contDiff_bump_smul_euclidean hg
  have hdiag : ∀ v : EuclideanSpace ℝ (Fin n), iteratedFDeriv ℝ n gtilde 0 (fun _ ↦ v) = 0 := by
    intro v
    let ℓ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.toSpanSingleton ℝ v
    have hcomp : iteratedFDeriv ℝ n (gtilde ∘ ℓ) 0 =
        (iteratedFDeriv ℝ n gtilde 0).compContinuousLinearMap fun _ ↦ ℓ := by
      simpa [ℓ] using ℓ.iteratedFDeriv_comp_right hgtilde_cd 0 le_rfl
    have hslice_o : (gtilde ∘ ℓ) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n := by
      have hev : (fun t : ℝ ↦ (gtilde ∘ ℓ) t) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ f (x₀ + t • L v) := by
        have hcont : ContinuousAt ℓ 0 := ℓ.continuous.continuousAt
        have h0 : ℓ 0 = 0 := map_zero ℓ
        filter_upwards [hcont.tendsto.eventually (h0 ▸ hgtilde_ev)] with t ht
        change gtilde (ℓ t) = f (x₀ + t • L v)
        rw [ht]
        simp [g, ℓ, map_smul]
      exact (isLittleO_norm_pow_slice L ho v).congr' hev.symm EventuallyEq.rfl
    have hderiv0 := iteratedDeriv_eq_zero_of_isLittleO_pow
      (hgtilde_cd.comp ℓ.contDiff) hslice_o n le_rfl
    have heval : iteratedFDeriv ℝ n (gtilde ∘ ℓ) 0 (fun _ ↦ 1) =
        iteratedFDeriv ℝ n gtilde 0 (fun _ ↦ v) := by
      rw [hcomp]
      simp [ℓ]
    rw [← heval, ← iteratedDeriv_eq_iteratedFDeriv, hderiv0]
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hpol := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl
    (iteratedFDeriv ℝ n gtilde 0).toMultilinearMap e
  have hlhs : ∑ S : Finset (Fin n), (-1 : ℝ) ^ #S •
      (iteratedFDeriv ℝ n gtilde 0).toMultilinearMap (fun _ ↦ ∑ i ∈ Sᶜ, e i) = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    change (-1 : ℝ) ^ #S • iteratedFDeriv ℝ n gtilde 0 (fun _ ↦ ∑ i ∈ Sᶜ, e i) = 0
    rw [hdiag, smul_zero]
  have hperm (σ : Equiv.Perm (Fin n)) :
      (iteratedFDeriv ℝ n gtilde 0).toMultilinearMap (fun i ↦ e (σ i)) =
        iteratedFDeriv ℝ n gtilde 0 e := by
    change iteratedFDeriv ℝ n gtilde 0 (fun i ↦ e (σ i)) = iteratedFDeriv ℝ n gtilde 0 e
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hgtilde_cd,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hgtilde_cd]
    have hperm_list : (List.ofFn (e ∘ σ)).Perm (List.ofFn e) := Equiv.Perm.ofFn_comp_perm σ e
    exact congrFun (hperm_list.iteratedFDerivAlong_eq hgtilde_cd (by simp)) 0
  rw [hlhs, Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ (n !) (iteratedFDeriv ℝ n gtilde 0 e)] at hpol
  have he0 : iteratedFDeriv ℝ n gtilde 0 e = 0 :=
    (smul_eq_zero.mp hpol.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have heq_f : iteratedFDeriv ℝ n gtilde 0 = iteratedFDeriv ℝ n g 0 :=
    (hgtilde_ev.iteratedFDeriv ℝ n).eq_of_nhds
  have hcomp_f : iteratedFDeriv ℝ n g 0 =
      (iteratedFDeriv ℝ n f x₀).compContinuousLinearMap fun _ ↦ L :=
    iteratedFDeriv_comp_right_of_contDiffAt L hf
  have hres := congrArg (fun M ↦ M e) (heq_f.trans hcomp_f)
  rw [he0, ContinuousMultilinearMap.compContinuousLinearMap_apply] at hres
  have hLm' : (fun i ↦ L (e i)) = m := funext hLm
  simpa [hLm'] using hres.symm

/-- **Finite-order Taylor decay from vanishing jets**: if `f` is `C^{k+1}` at `x₀` and its
iterated Fréchet derivatives of order `1 ≤ i ≤ k` vanish at `x₀`, then
`(fun x ↦ f x - f x₀) =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ k)`. -/
theorem _root_.ContDiffAt.isLittleO_pow_of_iteratedFDeriv_eq_zero {f : E → F} {x₀ : E} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x₀)
    (hzero : ∀ i, 1 ≤ i → i ≤ k → iteratedFDeriv ℝ i f x₀ = 0) :
    (fun x ↦ f x - f x₀) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn le_rfl (by simp)
  have hcont : ContinuousAt (iteratedFDeriv ℝ (k + 1) f) x₀ :=
    hf.continuousAt_iteratedFDeriv (by simp)
  have hbd_nhds : ∀ᶠ y in 𝓝 x₀,
      ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f x₀‖ + 1 := by
    filter_upwards [hcont.tendsto.eventually
      (Metric.ball_mem_nhds (iteratedFDeriv ℝ (k + 1) f x₀) zero_lt_one)] with y hy
    rw [dist_eq_norm] at hy
    linarith [norm_sub_norm_le (iteratedFDeriv ℝ (k + 1) f y) (iteratedFDeriv ℝ (k + 1) f x₀)]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hu hbd_nhds)
  let M : ℝ := ‖iteratedFDeriv ℝ (k + 1) f x₀‖ + 1
  have hM0 : 0 ≤ M := by positivity
  have hsub_o : (fun x ↦ M * ‖x - x₀‖ ^ (k + 1)) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k := by
    have hnorm0 : Tendsto (fun x : E ↦ M * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
      have hcont_sub : Continuous fun x : E ↦ M * ‖x - x₀‖ :=
        continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))
      simpa only [sub_self, norm_zero, mul_zero] using hcont_sub.tendsto x₀
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hnorm0.eventually (Iio_mem_nhds hc)] with x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ']
    calc M * (‖x - x₀‖ * ‖x - x₀‖ ^ k) = (M * ‖x - x₀‖) * ‖x - x₀‖ ^ k := by ring
      _ ≤ c * ‖x - x₀‖ ^ k := mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg _) k)
  refine IsBigO.trans_isLittleO ?_ hsub_o
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with y hy
  have hc_ball : ∀ z ∈ Metric.ball x₀ r, ContDiffAt ℝ (k + 1 : ℕ) f z := fun z hz ↦
    (hcu z (hball hz).1).contDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) fun _ h ↦ (hball h).1)
  have hM_ball : ∀ z ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M := fun z hz ↦
    (hball hz).2
  have hest := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero hc_ball (convex_ball x₀ r)
    (mem_ball_self hr) hy hM_ball hzero
  simpa [one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ M * ‖y - x₀‖ ^ (k + 1))] using hest

/-- **Vanishing jets from Taylor decay**: if `f` is `C^n` at `x₀` and `f =o[𝓝 x₀] (‖x - x₀‖ ^ n)`,
then `iteratedFDeriv ℝ k f x₀ = 0` for every `k ≤ n`. -/
theorem _root_.ContDiffAt.iteratedFDeriv_eq_zero_of_isLittleO_pow {f : E → F} {x₀ : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x₀) (ho : f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ n) :
    ∀ k ≤ n, iteratedFDeriv ℝ k f x₀ = 0 := by
  intro k hkn
  have hk_o : f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k := by
    refine ho.trans_isBigO (IsBigO.of_bound 1 ?_)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    simp only [norm_pow, norm_norm, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hx.le hkn
  exact iteratedFDeriv_eq_zero_of_isLittleO_pow_eq (hf.of_le (by exact_mod_cast hkn)) hk_o

/-- **Full `C^∞` equivalence of derivative flatness and Taylor decay**: for `f` `C^∞` at `x₀`,
all iterated Fréchet derivatives at `x₀` vanish if and only if `f x = o(‖x - x₀‖ ^ k)` as
`x → x₀` for every `k : ℕ`. -/
theorem _root_.ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_isLittleO_pow {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) :
    (∀ k : ℕ, iteratedFDeriv ℝ k f x₀ = 0) ↔
      ∀ k : ℕ, f =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k := by
  constructor
  · intro hzero k
    have hf0 : f x₀ = 0 := by
      have h0 := congrArg (fun M ↦ M Fin.elim0) (hzero 0)
      simpa [iteratedFDeriv_zero_apply] using h0
    have hle : ((k + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have h1 := (hf.of_le hle).isLittleO_pow_of_iteratedFDeriv_eq_zero
      (fun i _ _ ↦ hzero i)
    simpa [hf0] using h1
  · intro ho k
    have hle : ((k : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact (hf.of_le hle).iteratedFDeriv_eq_zero_of_isLittleO_pow (ho k) k le_rfl

/-- **Punctured-limit equivalence of derivative flatness**: for `f` `C^∞` at `x₀`, all iterated
Fréchet derivatives vanish at `x₀` if and only if `f x₀ = 0` and
`‖f x‖ / ‖x - x₀‖ ^ k → 0` as `x → x₀`, `x ≠ x₀`, for all `k : ℕ`. -/
theorem _root_.ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) :
    (∀ k : ℕ, iteratedFDeriv ℝ k f x₀ = 0) ↔
      f x₀ = 0 ∧ ∀ k : ℕ, Tendsto (fun x ↦ ‖f x‖ / ‖x - x₀‖ ^ k) (𝓝[≠] x₀) (𝓝 0) :=
  hf.forall_iteratedFDeriv_eq_zero_iff_isLittleO_pow.trans
    ContDiff.isTaylorFlatAt_iff_tendsto_div_pow

/-- For `C^∞` functions at `x₀`, `ContDiff.IsFlatAt f x₀ ↔ ContDiff.IsTaylorFlatAt f x₀`. -/
theorem ContDiff.isFlatAt_iff_isTaylorFlatAt {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) :
    ContDiff.IsFlatAt f x₀ ↔ ContDiff.IsTaylorFlatAt f x₀ := by
  simp only [ContDiff.isFlatAt_iff, ContDiff.isTaylorFlatAt_iff, hf, true_and]
  exact hf.forall_iteratedFDeriv_eq_zero_iff_isLittleO_pow

end FlatnessEquivalence

/-! ### 3. Euclidean Multi-Index Coordinate Partial Equivalence -/

section EuclideanCoordinate

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma eventuallyEq_coordinateDeriv {α : List (Fin n)} {g f : TauCeti.CoordinateSpace n → F}
    {x₀ : TauCeti.CoordinateSpace n} (h : g =ᶠ[𝓝 x₀] f) :
    TauCeti.coordinateDeriv α g =ᶠ[𝓝 x₀] TauCeti.coordinateDeriv α f := by
  induction α with
  | nil => simpa only [TauCeti.coordinateDeriv_nil] using h
  | cons j js ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, hy.fderiv_eq]

/-- **Euclidean coordinate partial characterization of flatness**: if
`f : EuclideanSpace ℝ (Fin n) → F` is `C^∞` at `x₀`, then all iterated Fréchet derivatives at `x₀`
vanish if and only if every iterated coordinate derivative `TauCeti.coordinateDeriv α f x₀`
vanishes. -/
theorem _root_.ContDiffAt.forall_iteratedFDeriv_eq_zero_iff_coordinateDeriv_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → F} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ ∞ f x₀) :
    (∀ k : ℕ, iteratedFDeriv ℝ k f x₀ = 0) ↔
      ∀ α : List (Fin n), TauCeti.coordinateDeriv α f x₀ = 0 := by
  constructor
  · intro hzero α
    obtain ⟨gtilde, hgtilde_cd, hgtilde_ev⟩ :=
      contDiff_bump_smul_euclidean
        (hf.of_le (WithTop.coe_le_coe.mpr le_top : ((α.length : ℕ) : ℕ∞ω) ≤ ∞))
    have hcoord := (eventuallyEq_coordinateDeriv (α := α) hgtilde_ev).eq_of_nhds
    have hfderiv : iteratedFDeriv ℝ α.length gtilde x₀ = iteratedFDeriv ℝ α.length f x₀ :=
      (hgtilde_ev.iteratedFDeriv ℝ α.length).eq_of_nhds
    rw [← hcoord, TauCeti.coordinateDeriv_eq_iteratedFDeriv α hgtilde_cd, hfderiv, hzero]
    simp
  · intro hcoord k
    obtain ⟨gtilde, hgtilde_cd, hgtilde_ev⟩ :=
      contDiff_bump_smul_euclidean
        (hf.of_le (WithTop.coe_le_coe.mpr le_top : ((k : ℕ) : ℕ∞ω) ≤ ∞))
    have hfderiv : iteratedFDeriv ℝ k f x₀ = iteratedFDeriv ℝ k gtilde x₀ :=
      (hgtilde_ev.iteratedFDeriv ℝ k).eq_of_nhds.symm
    have hbound := TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hgtilde_cd x₀
    have hsum0 : ∑ r : Fin k → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) gtilde x₀‖ = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have heq := (eventuallyEq_coordinateDeriv (α := List.ofFn r) hgtilde_ev).eq_of_nhds
      rw [heq, hcoord (List.ofFn r), norm_zero]
    rw [hsum0] at hbound
    rw [hfderiv]
    exact norm_le_zero_iff.mp hbound

/-- For a `C^∞` map `f : EuclideanSpace ℝ (Fin n) → F` at `x₀`, all iterated coordinate partial
derivatives vanish at `x₀` if and only if `f x₀ = 0` and `‖f x‖ / ‖x - x₀‖ ^ k → 0` as
`x → x₀`, `x ≠ x₀`, for all `k : ℕ`. -/
theorem _root_.ContDiffAt.forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow
    {f : EuclideanSpace ℝ (Fin n) → F} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ ∞ f x₀) :
    (∀ α : List (Fin n), TauCeti.coordinateDeriv α f x₀ = 0) ↔
      f x₀ = 0 ∧ ∀ k : ℕ, Tendsto (fun x ↦ ‖f x‖ / ‖x - x₀‖ ^ k) (𝓝[≠] x₀) (𝓝 0) :=
  hf.forall_iteratedFDeriv_eq_zero_iff_coordinateDeriv_eq_zero.symm.trans
    hf.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow

end EuclideanCoordinate

/-! ### 4. One-Dimensional Boundary Flatness and Witnesses -/

section OneDimBoundary

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **One-dimensional boundary Taylor decay**: if `s : Set ℝ` is convex with `x₀ ∈ s`, `f` is
`C^∞` at `x₀` within `s`, and all restricted iterated derivatives `iteratedDerivWithin k f s x₀`
vanish, then `f =o[𝓝[s] x₀] (fun x ↦ (x - x₀) ^ k)` for every `k : ℕ`. -/
theorem _root_.ContDiffWithinAt.isLittleO_pow_of_iteratedDerivWithin_eq_zero
    {f : ℝ → F} {s : Set ℝ} {x₀ : ℝ} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hf : ContDiffWithinAt ℝ ∞ f s x₀) (hzero : ∀ n : ℕ, iteratedDerivWithin n f s x₀ = 0)
    (k : ℕ) :
    f =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ k := by
  obtain ⟨u, hu_open, hx₀u, hcu⟩ :=
    hf.contDiffOn' (m := (k : ℕ)) (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu_open x₀ hx₀u
  let t : Set ℝ := s ∩ Metric.ball x₀ r
  have ht_conv : Convex ℝ t := hs.inter (convex_ball x₀ r)
  have hx₀t : x₀ ∈ t := ⟨hx₀, mem_ball_self hr⟩
  have hts_nhds : t =ᶠ[𝓝 x₀] s := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with y hy
    simp [t, hy]
  have hnt_nhds : 𝓝[t] x₀ = 𝓝[s] x₀ := nhdsWithin_eq_iff_eventuallyEqSet.mpr hts_nhds
  have hct : ContDiffOn ℝ k f t := hcu.mono fun y hy ↦ ⟨Or.inr hy.1, hball hy.2⟩
  have htay := taylor_isLittleO ht_conv hx₀t hct
  have hpoly0 : taylorWithinEval f k t x₀ = 0 := by
    funext x
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_eq : iteratedDerivWithin j f t x₀ = iteratedDerivWithin j f s x₀ := by
      simp only [iteratedDerivWithin]
      rw [iteratedFDerivWithin_congr_set hts_nhds]
    rw [hj_eq, hzero j, smul_zero]
  simp only [hpoly0, Pi.zero_apply, sub_zero, hnt_nhds] at htay
  exact htay

/-- **One-dimensional boundary punctured-limit decay**: under the hypotheses of
`ContDiffWithinAt.isLittleO_pow_of_iteratedDerivWithin_eq_zero`,
`‖f x‖ / |x - x₀| ^ k → 0` as `x → x₀` within `s \ {x₀}` for every `k : ℕ`. -/
theorem _root_.ContDiffWithinAt.tendsto_div_pow_zero_of_iteratedDerivWithin_eq_zero
    {f : ℝ → F} {s : Set ℝ} {x₀ : ℝ} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hf : ContDiffWithinAt ℝ ∞ f s x₀) (hzero : ∀ n : ℕ, iteratedDerivWithin n f s x₀ = 0)
    (k : ℕ) :
    Tendsto (fun x ↦ ‖f x‖ / |x - x₀| ^ k) (𝓝[s \ {x₀}] x₀) (𝓝 0) := by
  have ho : f =o[𝓝[s \ {x₀}] x₀] fun x ↦ (x - x₀) ^ k :=
    (hf.isLittleO_pow_of_iteratedDerivWithin_eq_zero hs hx₀ hzero k).mono
      (nhdsWithin_mono x₀ Set.sdiff_subset)
  have h1 : Tendsto (fun x ↦ ‖f x‖ / ‖(x - x₀) ^ k‖) (𝓝[s \ {x₀}] x₀) (𝓝 0) :=
    ho.norm_norm.tendsto_div_nhds_zero
  simpa only [norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using h1

end OneDimBoundary

namespace ContDiff

/-- **Positive witness**: `expNegInvGlue` is smooth and flat at `0`. -/
theorem isFlatAt_expNegInvGlue : IsFlatAt expNegInvGlue 0 := by
  have hcd : ContDiffAt ℝ ∞ expNegInvGlue 0 := (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).contDiffAt
  refine ⟨hcd, hcd.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow.mpr ⟨expNegInvGlue.zero,
    fun k ↦ ?_⟩⟩
  have hlim : Tendsto (fun x : ℝ ↦ ‖(x⁻¹) ^ k * expNegInvGlue x‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, inv_pow, norm_zero] using
      ((expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ k)).norm.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [norm_mul, norm_pow, norm_inv, sub_zero, div_eq_mul_inv, inv_pow, mul_comm]

/-- **Multivariable positive witness**: `x ↦ expNegInvGlue (‖x‖ ^ 2)` is smooth and flat at
`0` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isFlatAt_expNegInvGlue_norm_sq (n : ℕ) :
    IsFlatAt (fun x : EuclideanSpace ℝ (Fin n) ↦ expNegInvGlue (‖x‖ ^ 2)) 0 := by
  have hcd_all : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ expNegInvGlue (‖x‖ ^ 2)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_norm_sq ℝ)
  have hcd : ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin n) ↦ expNegInvGlue (‖x‖ ^ 2)) 0 :=
    hcd_all.contDiffAt
  refine ⟨hcd, hcd.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow.mpr
    ⟨by simp [expNegInvGlue.zero], fun k ↦ ?_⟩⟩
  have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) 0 := by fun_prop
      simpa using hc.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun u : ℝ ↦ (u⁻¹) ^ k * expNegInvGlue u) (𝓝 0) (𝓝 0) := by
    simpa [Polynomial.eval_pow, Polynomial.eval_X, inv_pow] using
      expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ k)
  have hcomp : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖((‖x‖ ^ 2)⁻¹) ^ k * expNegInvGlue (‖x‖ ^ 2)‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using (hlim.comp hsq).norm
  have h2k : (fun x : EuclideanSpace ℝ (Fin n) ↦
      expNegInvGlue (‖x‖ ^ 2) / ‖x‖ ^ (2 * k)) =ᶠ[𝓝[≠] 0]
      fun x ↦ ‖((‖x‖ ^ 2)⁻¹) ^ k * expNegInvGlue (‖x‖ ^ 2)‖ := by
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) k)
      (expNegInvGlue.nonneg _)), div_eq_inv_mul, inv_pow, pow_mul]
  have htend2k : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖expNegInvGlue (‖x‖ ^ 2)‖ / ‖x - 0‖ ^ (2 * k)) (𝓝[≠] 0) (𝓝 0) := by
    refine (hcomp.congr' h2k.symm).congr fun x ↦ ?_
    rw [sub_zero, Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  have hle : ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)),
      ‖expNegInvGlue (‖x‖ ^ 2)‖ / ‖x - 0‖ ^ k ≤
        ‖expNegInvGlue (‖x‖ ^ 2)‖ / ‖x - 0‖ ^ (2 * k) := by
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝[≠] 0 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hne
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    rw [sub_zero]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hpos (2 * k)) ?_
    exact pow_le_pow_of_le_one hpos.le hx.le (by omega)
  exact squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    hle htend2k

/-- **Negative witness**: `fun x : ℝ ↦ x ^ (k + 1)` is not flat at `0`. -/
theorem not_isFlatAt_pow (k : ℕ) : ¬ IsFlatAt (fun x : ℝ ↦ x ^ (k + 1)) 0 := by
  intro hf
  have ho := (hf.1.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow.mp hf.2).2 (k + 1)
  have h1 : (fun x : ℝ ↦ ‖x ^ (k + 1)‖ / ‖x - 0‖ ^ (k + 1)) =ᶠ[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    rw [sub_zero, norm_pow, Real.norm_eq_abs, div_self (pow_ne_zero _ (abs_ne_zero.mpr hx0))]
  have hlim1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[≠] 0) (𝓝 0) := ho.congr' h1
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim1)

end ContDiff

end
