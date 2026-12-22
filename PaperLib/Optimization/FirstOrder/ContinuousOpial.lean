/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Continuous-Time Opial Weak Convergence Principle in Hilbert Spaces

Asymptotic convergence of continuous-time dissipative and Tikhonov-regularized optimization
trajectories in Hilbert spaces relies on Opial's weak convergence principle for trajectories
`x : ℝ → H` whose anchor distances `‖x t - z‖` converge as `t → ∞` for every `z ∈ S` and whose weak
sequential cluster points lie in `S`.

This module develops weak sequential cluster points (`InnerProductSpace.IsWeakSeqClusterPt`) and
proves continuous-time Opial weak convergence in arbitrary complete real inner product spaces
without finite-dimensionality or separability assumptions under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), via Milman–Pettis reflexivity and Šmulian's relative weak
sequential compactness theorem, concluding with infinite-dimensional `ℓ²(ℕ)` and oscillatory
sharpness witnesses.

## Main definitions

* `InnerProductSpace.IsWeakSeqClusterPt`: weak sequential cluster points of a continuous-time
  trajectory `x : ℝ → H` as `t → ∞`.

## Main results

* `InnerProductSpace.tendsto_inner_of_tendsto_toWeakSpace`,
  `InnerProductSpace.tendsto_toWeakSpace_iff_forall_inner_tendsto`,
  `InnerProductSpace.isWeakSeqClusterPt_iff_inner`, `InnerProductSpace.isWeakSeqClusterPt_iff_ge`:
  inner-product and tail-ray characterizations of weak convergence and weak sequential cluster
  points.
* `InnerProductSpace.eq_of_isWeakSeqClusterPt_of_tendsto_norm_sub`: uniqueness of weak sequential
  cluster points in `S` when all anchor distances `‖x t - z‖` (`z ∈ S`) converge as `t → ∞`.
* `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_opial`,
  `InnerProductSpace.exists_mem_and_tendsto_toWeakSpace_of_opial`,
  `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_opial_on_Ici`: continuous-time
  Opial weak convergence theorems in arbitrary real Hilbert spaces.
* `InnerProductSpace.continuousOpial_lp_two_witness`,
  `InnerProductSpace.continuousOpial_sin_counterexample`: infinite-dimensional `ℓ²(ℕ)` non-vacuity
  witness (weak without strong convergence) and oscillatory sharpness counterexample.

## References

* Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. 73 (1967), 591–597, `doi:10.1090/s0002-9904-1967-11761-0`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Springer, 2012,
  `doi:10.1007/978-3-642-30901-4`.
* Szilárd Csaba László, *On the strong convergence of the trajectories of a Tikhonov regularized
  second order dynamical system with asymptotically vanishing damping*, arXiv:2202.08980 (2022)
  (source licensed under CC BY 4.0).

## Tags

Opial lemma, weak convergence, weak sequential cluster point, Hilbert space, continuous-time
-/

public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace InnerProductSpace

section WeakCluster

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `x_bar : H` is a weak sequential cluster point of a continuous-time trajectory
`x : ℝ → H` as `t → ∞` if there exists a sequence of times `t : ℕ → ℝ` tending to `∞` along which
`x (t n)` converges weakly to `x_bar`. -/
def IsWeakSeqClusterPt (x : ℝ → H) (x_bar : H) : Prop :=
  ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) Filter.atTop
      (nhds (toWeakSpace ℝ H x_bar))

/-- Unfolding equivalence for `InnerProductSpace.IsWeakSeqClusterPt`. -/
@[simp, grind =]
theorem isWeakSeqClusterPt_iff {x : ℝ → H} {x_bar : H} :
    IsWeakSeqClusterPt x x_bar ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  rfl

/-- Defining formula for `InnerProductSpace.IsWeakSeqClusterPt`. -/
theorem isWeakSeqClusterPt_def (x : ℝ → H) (x_bar : H) :
    IsWeakSeqClusterPt x x_bar =
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (𝓝 (toWeakSpace ℝ H x_bar))) := by
  rfl

/-- Weak convergence in a real inner product space implies convergence of inner products against
every fixed vector `y : H`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace {α : Type*} {l : Filter α} {x : α → H} {x_star : H}
    (hx : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) l (𝓝 (toWeakSpace ℝ H x_star))) (y : H) :
    Tendsto (fun t ↦ ⟪x t, y⟫_ℝ) l (𝓝 ⟪x_star, y⟫_ℝ) := by
  have heval : Tendsto (fun t ↦ ⟪y, x t⟫_ℝ) l (𝓝 ⟪y, x_star⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) (innerSL ℝ y)
  simpa only [real_inner_comm y] using heval

/-- In a complete real inner product space, weak convergence along a filter `l` is equivalent to
convergence of inner products against every test vector `y : H`. -/
theorem tendsto_toWeakSpace_iff_forall_inner_tendsto [CompleteSpace H]
    {α : Type*} {l : Filter α} {x : α → H} {x_star : H} :
    Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) l (𝓝 (toWeakSpace ℝ H x_star)) ↔
      ∀ y : H, Tendsto (fun t ↦ ⟪x t, y⟫_ℝ) l (𝓝 ⟪x_star, y⟫_ℝ) := by
  refine ⟨tendsto_inner_of_tendsto_toWeakSpace, fun h ↦ ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let y : H := (InnerProductSpace.toDual ℝ H).symm f
  have hf_eq (z : H) : f z = ⟪z, y⟫_ℝ := by
    rw [real_inner_comm]
    change f z = InnerProductSpace.toDual ℝ H y z
    simp only [y, LinearIsometryEquiv.apply_symm_apply]
  simpa only [hf_eq] using h y

/-- In a complete real inner product space, `x_bar` is a weak sequential cluster point of `x` as
`t → ∞` if and only if there exists `t : ℕ → ℝ` tending to `∞` along which `⟪x (t n), y⟫_ℝ`
converges to `⟪x_bar, y⟫_ℝ` for every `y : H`. -/
theorem isWeakSeqClusterPt_iff_inner [CompleteSpace H] {x : ℝ → H} {x_bar : H} :
    IsWeakSeqClusterPt x x_bar ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ y : H, Tendsto (fun n ↦ ⟪x (t n), y⟫_ℝ) atTop (𝓝 ⟪x_bar, y⟫_ℝ) := by
  simp only [isWeakSeqClusterPt_iff, tendsto_toWeakSpace_iff_forall_inner_tendsto]

/-- Characterization of `InnerProductSpace.IsWeakSeqClusterPt` by sequences of times `t : ℕ → ℝ`
satisfying `t₀ ≤ t n` for all `n : ℕ`. -/
theorem isWeakSeqClusterPt_iff_ge {x : ℝ → H} {x_bar : H} (t₀ : ℝ) :
    IsWeakSeqClusterPt x x_bar ↔
      ∃ t : ℕ → ℝ, (∀ n, t₀ ≤ t n) ∧ Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  rw [isWeakSeqClusterPt_iff]
  refine ⟨fun ⟨t, ht, hlim⟩ ↦ ?_, fun ⟨t, _, ht, hlim⟩ ↦ ⟨t, ht, hlim⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop t₀))
  exact ⟨fun n ↦ t (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
    ht.comp (tendsto_add_atTop_nat N), hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Uniqueness of weak sequential cluster points in `S` when anchor distances converge: if
`‖x t - z‖` has a finite limit as `t → ∞` for every `z ∈ S`, then any two weak sequential cluster
points `z₁, z₂ ∈ S` of `x` are equal. -/
theorem eq_of_isWeakSeqClusterPt_of_tendsto_norm_sub {S : Set H} {x : ℝ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hcl₁ : IsWeakSeqClusterPt x z₁) (hcl₂ : IsWeakSeqClusterPt x z₂) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun t ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪w, z₁ - z₂⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂, inner_sub_right]
    linarith
  have heval (w : H) (hcl : IsWeakSeqClusterPt x w) :
      l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪w, z₁ - z₂⟫_ℝ := by
    obtain ⟨t, ht, hw⟩ := hcl
    have hinner := tendsto_inner_of_tendsto_toWeakSpace hw (z₁ - z₂)
    have hrhs : Tendsto (fun n ↦ ‖x (t n) - z₁‖ ^ 2 - ‖x (t n) - z₂‖ ^ 2)
        atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪w, z₁ - z₂⟫_ℝ)) :=
      (tendsto_const_nhds.sub (hinner.const_mul 2)).congr fun n ↦ (hid (x (t n))).symm
    exact tendsto_nhds_unique (hdiff.comp ht) hrhs
  have heq₁ := heval z₁ hcl₁
  have heq₂ := heval z₂ hcl₂
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Continuous-time Opial's weak convergence lemma.** In a complete real inner product space `H`,
if `S ⊆ H` is nonempty, `‖x t - z‖` converges to a finite limit as `t → ∞` for every `z ∈ S`, and
every weak sequential cluster point of `x` as `t → ∞` belongs to `S`, then `x t` converges weakly
as `t → ∞` to a unique point `x_star ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_opial [CompleteSpace H]
    {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ x_bar : H, IsWeakSeqClusterPt x x_bar → x_bar ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
        (nhds (toWeakSpace ℝ H x_star)) := by
  -- Step 1: establish tail boundedness and relative weak compactness via Milman–Pettis.
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hl₀.eventually (Iio_mem_nhds (lt_add_one l₀)))
  have hbdd : Bornology.IsBounded (x '' Ici T₀) := by
    refine Metric.isBounded_iff_subset_closedBall (0 : H) |>.mpr ⟨l₀ + 1 + ‖z₀‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlt : ‖x t - z₀‖ < l₀ + 1 := hT₀ t ht
    have htri := norm_le_insert' (x t) z₀
    linarith
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' (x '' Ici T₀))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  -- Step 2: extract a weak sequential cluster point `x_star ∈ S` via Šmulian's theorem.
  let s₀ : ℕ → ℝ := fun n ↦ T₀ + n
  have hs₀_top : Tendsto s₀ atTop atTop :=
    tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop
  have hs₀_mem : ∀ n : ℕ, x (s₀ n) ∈ x '' Ici T₀ :=
    fun n ↦ ⟨s₀ n, le_add_of_nonneg_right (Nat.cast_nonneg n), rfl⟩
  obtain ⟨x_star, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hs₀_mem
  have hx_star_cl : IsWeakSeqClusterPt x x_star :=
    ⟨s₀ ∘ φ₀, hs₀_top.comp hφ₀.tendsto_atTop, hlim₀⟩
  have hx_star_mem : x_star ∈ S := hcluster x_star hx_star_cl
  -- Step 3: upgrade to full weak convergence by contradiction against cluster-point uniqueness.
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    by_contra hnot
    obtain ⟨U, hU, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
    rw [Filter.frequently_atTop] at hfreq
    choose s hs_ge hs_not_mem using fun n : ℕ ↦ hfreq (max T₀ (n : ℝ))
    have hs_mem : ∀ n : ℕ, x (s n) ∈ x '' Ici T₀ :=
      fun n ↦ ⟨s n, (le_max_left T₀ (n : ℝ)).trans (hs_ge n), rfl⟩
    have hs_top : Tendsto s atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ (le_max_right T₀ (n : ℝ)).trans (hs_ge n))
        tendsto_natCast_atTop_atTop
    obtain ⟨z, ψ, hψ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hs_mem
    have hz_cl : IsWeakSeqClusterPt x z := ⟨s ∘ ψ, hs_top.comp hψ.tendsto_atTop, hlim_z⟩
    have hz_mem : z ∈ S := hcluster z hz_cl
    have hz_eq : z = x_star :=
      eq_of_isWeakSeqClusterPt_of_tendsto_norm_sub hlim hz_mem hx_star_mem hz_cl hx_star_cl
    rw [hz_eq] at hlim_z
    obtain ⟨k, hk⟩ := (hlim_z.eventually hU).exists
    exact hs_not_mem (ψ k) hk
  refine ⟨x_star, ⟨hx_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Existential form of continuous-time Opial's weak convergence lemma in a complete real inner
product space `H`. -/
theorem exists_mem_and_tendsto_toWeakSpace_of_opial [CompleteSpace H]
    {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ x_bar : H, IsWeakSeqClusterPt x x_bar → x_bar ∈ S) :
    ∃ x_star ∈ S,
      Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
        (nhds (toWeakSpace ℝ H x_star)) := by
  obtain ⟨x_star, ⟨hx_mem, hx_lim⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_opial hS hlim hcluster
  exact ⟨x_star, hx_mem, hx_lim⟩

/-- Continuous-time Opial's weak convergence lemma with weak sequential cluster points tested only
along sequences `t : ℕ → ℝ` restricted to a ray `[t₀, ∞)`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_opial_on_Ici [CompleteSpace H]
    {S : Set H} {x : ℝ → H} {t₀ : ℝ} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ t : ℕ → ℝ, (∀ n, t₀ ≤ t n) → Tendsto t atTop atTop → ∀ x_bar : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (𝓝 (toWeakSpace ℝ H x_bar)) →
        x_bar ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
        (nhds (toWeakSpace ℝ H x_star)) := by
  refine existsUnique_mem_and_tendsto_toWeakSpace_of_opial hS hlim fun x_bar hx_cl ↦ ?_
  obtain ⟨t, ht_ge, ht_top, hlim_t⟩ := (isWeakSeqClusterPt_iff_ge t₀).mp hx_cl
  exact hcluster t ht_ge ht_top x_bar hlim_t

end WeakCluster

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_add_nat_mul_two_pi (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c + (k : ℝ) * (2 * Real.pi)) atTop atTop :=
  tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

/-- Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the moving unit basis
trajectory `x t := lp.single 2 ⌊t⌋₊ 1` has constant unit norm (so fails to converge in norm to `0`),
yet satisfies all hypotheses of `existsUnique_mem_and_tendsto_toWeakSpace_of_opial` with `S = {0}`
and converges weakly to `0` as `t → ∞`. -/
theorem continuousOpial_lp_two_witness :
    let x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ lp.single 2 ⌊t⌋₊ (1 : ℝ)
    let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {0}
    S.Nonempty ∧
      (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      (∀ x_bar : lp (fun _ : ℕ ↦ ℝ) 2, IsWeakSeqClusterPt x x_bar → x_bar ∈ S) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x t)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  intro x S
  have hS : S.Nonempty := singleton_nonempty 0
  have hnorm : ∀ t : ℝ, ‖x t‖ = 1 := fun t ↦ by
    dsimp only [x]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
    rintro z rfl
    refine ⟨1, tendsto_const_nhds.congr fun t ↦ ?_⟩
    rw [sub_zero, hnorm t]
  have hcluster : ∀ x_bar : lp (fun _ : ℕ ↦ ℝ) 2, IsWeakSeqClusterPt x x_bar → x_bar ∈ S := by
    intro x_bar ⟨t, ht, hw⟩
    have hinner := tendsto_inner_of_tendsto_toWeakSpace hw x_bar
    have hcoord_zero : Tendsto (fun n : ℕ ↦ x_bar n) atTop (𝓝 0) := by
      have hsum : Summable (fun n : ℕ ↦ ‖x_bar n‖ ^ (2 : ℝ)) := by
        simpa only [ENNReal.toReal_ofNat] using
          (lp.memℓp x_bar).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hsq := hsum.tendsto_atTop_zero
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_lt_sq, abs_of_pos hε] at h1
      simpa only [Real.dist_eq, sub_zero, abs_abs] using h1
    have hfloor : Tendsto (fun k : ℕ ↦ ⌊t k⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ht
    have hval_zero : Tendsto (fun k : ℕ ↦ ⟪x (t k), x_bar⟫_ℝ) atTop (𝓝 0) := by
      refine (hcoord_zero.comp hfloor).congr fun k ↦ ?_
      dsimp only [x]
      rw [lp.inner_single_left]
      simp only [Function.comp_apply, RCLike.inner_apply, conj_trivial, mul_one]
    have heq : ⟪x_bar, x_bar⟫_ℝ = 0 := tendsto_nhds_unique hinner hval_zero
    exact mem_singleton_iff.mpr (inner_self_eq_zero.mp heq)
  obtain ⟨x_star, ⟨hx_mem, hx_weak⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_opial hS hlim hcluster
  rw [mem_singleton_iff.mp hx_mem] at hx_weak
  have hnot_strong : ¬ Tendsto x atTop (𝓝 0) := fun hstr ↦ by
    have hn : Tendsto (fun t : ℝ ↦ ‖x t‖) atTop (𝓝 ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) := hstr.norm
    simp only [hnorm, norm_zero] at hn
    linarith [tendsto_nhds_unique hn tendsto_const_nhds]
  exact ⟨hS, hlim, hcluster, hx_weak, hnot_strong⟩

/-- Oscillatory sharpness counterexample (`t ↦ Real.sin t`, `S = [-1, 1]`): `S` is nonempty and
contains every weak sequential cluster point of `Real.sin`, yet anchor distances fail to converge
and `Real.sin` has no weak limit as `t → ∞`. -/
theorem continuousOpial_sin_counterexample :
    let x : ℝ → ℝ := Real.sin
    let S : Set ℝ := Icc (-1) 1
    S.Nonempty ∧
      (∀ x_bar : ℝ, IsWeakSeqClusterPt x x_bar → x_bar ∈ S) ∧
      (¬ ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      (¬ ∃ x_star : ℝ, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop
        (𝓝 (toWeakSpace ℝ ℝ x_star))) := by
  intro x S
  have hS : S.Nonempty := ⟨0, by dsimp only [S]; norm_num⟩
  have hcluster : ∀ x_bar : ℝ, IsWeakSeqClusterPt x x_bar → x_bar ∈ S := by
    intro x_bar ⟨t, _, hw⟩
    have hlim_sin : Tendsto (fun n ↦ Real.sin (t n)) atTop (𝓝 x_bar) := by
      simpa only [x, RCLike.inner_apply, conj_trivial, one_mul] using
        tendsto_inner_of_tendsto_toWeakSpace hw (1 : ℝ)
    exact ⟨ge_of_tendsto hlim_sin (Eventually.of_forall fun n ↦ Real.neg_one_le_sin (t n)),
      le_of_tendsto hlim_sin (Eventually.of_forall fun n ↦ Real.sin_le_one (t n))⟩
  have ht_pos := tendsto_add_nat_mul_two_pi (Real.pi / 2)
  have ht_neg := tendsto_add_nat_mul_two_pi (-(Real.pi / 2))
  have hno_lim : ¬ ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
    intro hall
    obtain ⟨l, hl⟩ := hall 1 ⟨by norm_num, le_rfl⟩
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 l) :=
      (hl.comp ht_pos).congr fun k ↦ by
        simp only [Function.comp_apply, x, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two,
          sub_self, norm_zero]
    have h2 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 l) :=
      (hl.comp ht_neg).congr fun k ↦ by
        simp only [Function.comp_apply, x, Real.sin_add_nat_mul_two_pi, Real.sin_neg,
          Real.sin_pi_div_two]
        norm_num
    linarith [tendsto_nhds_unique h0 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds]
  have hno_weak : ¬ ∃ x_star : ℝ, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop
      (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
    rintro ⟨x_star, hx⟩
    have hsin : Tendsto Real.sin atTop (𝓝 x_star) := by
      simpa only [x, RCLike.inner_apply, conj_trivial, one_mul] using
        tendsto_inner_of_tendsto_toWeakSpace hx (1 : ℝ)
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 x_star) :=
      (hsin.comp ht_pos).congr fun k ↦ by
        simp only [Function.comp_apply, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hm1 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 x_star) :=
      (hsin.comp ht_neg).congr fun k ↦ by
        simp only [Function.comp_apply, Real.sin_add_nat_mul_two_pi, Real.sin_neg,
          Real.sin_pi_div_two]
    linarith [tendsto_nhds_unique h1 tendsto_const_nhds,
      tendsto_nhds_unique hm1 tendsto_const_nhds]
  exact ⟨hS, hcluster, hno_lim, hno_weak⟩

end Witnesses

end InnerProductSpace
