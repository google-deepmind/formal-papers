module

public import PaperLib.Geometry.Metric.HadamardProximal.UniformConvexBicombing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Asymptotic Centers and $\Delta$-Convergence in Uniformly Convex Hyperbolic Spaces

This module develops asymptotic radii and unique asymptotic centers on nonempty closed convex
subsets of complete uniformly convex $W$-hyperbolic spaces, Kirk--Panyanak $\Delta$-convergence on
metric and Hadamard spaces, and the equivalence of $\Delta$-convergence with weak convergence in
real Hilbert spaces.

## Main declarations

- `Metric.asymptoticRadius`, `Metric.asymptoticRadiusSet`, `Metric.asymptoticCenterSet`,
  `Metric.DeltaConverges`: asymptotic radius functionals, asymptotic centers, and
  $\Delta$-convergence.
- `Metric.ConicalBicombing.tendsto_of_tendsto_asymptoticRadius`,
  `Metric.ConicalBicombing.existsUnique_mem_asymptoticCenterSet`,
  `Metric.ConicalBicombing.asymptoticCenter`, `Metric.catZeroAsymptoticCenter`,
  `Metric.asymptoticCenterSet_univ_eq_of_isCATZeroSpace`,
  `Metric.deltaConverges_iff_forall_subseq_asymptoticCenterSet_eq`: convergence of minimizing
  sequences, existence and uniqueness of asymptotic centers, and subset invariance of
  $\Delta$-limits in Hadamard spaces.
- `Metric.deltaConverges_iff_tendsto_toWeakSpace`,
  `Metric.deltaConverges_iff_forall_tendsto_inner`, `Metric.deltaConverges_lp_single_two`,
  `Metric.not_tendsto_lp_single_two`: equivalence of $\Delta$-convergence and weak convergence in
  real Hilbert spaces, separated from norm convergence on $\ell^2(\mathbb{N})$.

## References

* Muhammad Aqeel Ahmad Khan, Hafiza Arham Maqbool, *A multi-step approximant for fixed point
  problem and convex optimization problem in Hadamard spaces*, arXiv:1802.09717 (2018) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bornology Filter Set
open scoped Topology

namespace Metric

/-! ### 4. Asymptotic Radius, Asymptotic Centers, and $\Delta$-Convergence -/

section AsymptoticDefs
variable {X : Type*} [PseudoMetricSpace X]

/-- The *asymptotic radius functional* `r(y, (u_n)) = limsup_{n → ∞} dist y (u n)` of a sequence
`u : ℕ → X` at `y : X`. -/
noncomputable def asymptoticRadius (u : ℕ → X) (y : X) : ℝ :=
  Filter.limsup (fun n ↦ dist y (u n)) Filter.atTop

/-- Definitional equality for `Metric.asymptoticRadius`. -/
theorem asymptoticRadius_def (u : ℕ → X) (y : X) :
    asymptoticRadius u y = Filter.limsup (fun n ↦ dist y (u n)) Filter.atTop :=
  rfl

/-- The *asymptotic radius* `r_K((u_n)) = inf_{y ∈ K} r(y, (u_n))` of `u : ℕ → X` relative to a
subset `K ⊆ X`. -/
noncomputable def asymptoticRadiusSet (K : Set X) (u : ℕ → X) : ℝ :=
  sInf (asymptoticRadius u '' K)

/-- Definitional equality for `Metric.asymptoticRadiusSet`. -/
theorem asymptoticRadiusSet_def (K : Set X) (u : ℕ → X) :
    asymptoticRadiusSet K u = sInf (asymptoticRadius u '' K) :=
  rfl

/-- The *asymptotic center set* `A_K((u_n))` of `u : ℕ → X` relative to `K ⊆ X`, consisting of
those points in `K` minimizing `asymptoticRadius u` over `K`. -/
def asymptoticCenterSet (K : Set X) (u : ℕ → X) : Set X :=
  {x ∈ K | ∀ y ∈ K, asymptoticRadius u x ≤ asymptoticRadius u y}

/-- Definitional equality for `Metric.asymptoticCenterSet`. -/
theorem asymptoticCenterSet_def (K : Set X) (u : ℕ → X) :
    asymptoticCenterSet K u = {x ∈ K | ∀ y ∈ K, asymptoticRadius u x ≤ asymptoticRadius u y} :=
  rfl

@[simp, grind =]
theorem mem_asymptoticCenterSet_iff {K : Set X} {u : ℕ → X} {x : X} :
    x ∈ asymptoticCenterSet K u ↔ x ∈ K ∧ ∀ y ∈ K, asymptoticRadius u x ≤ asymptoticRadius u y :=
  Iff.rfl

private lemma isBoundedUnder_dist_atTop {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u))
    (y : X) : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist y (u n)) := by
  obtain ⟨R, hR⟩ := hu.subset_closedBall y
  exact ⟨R, eventually_map.2 (Eventually.of_forall fun n ↦
    mem_closedBall'.1 (hR (mem_range_self n)))⟩

private lemma isCoboundedUnder_dist {ι : Type*} {f : Filter ι} [NeBot f] (v : ι → X) (y : X) :
    IsCoboundedUnder (· ≤ ·) f (fun n ↦ dist y (v n)) :=
  ⟨0, fun _ ha ↦ let ⟨_, hn⟩ := (eventually_map.1 ha).exists; dist_nonneg.trans hn⟩

/-- If `u : ℕ → X` has bounded range, then `0 ≤ asymptoticRadius u y` for every `y : X`. -/
theorem asymptoticRadius_nonneg {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) (y : X) :
    0 ≤ asymptoticRadius u y :=
  le_limsup_of_frequently_le (Eventually.of_forall fun _ ↦ dist_nonneg).frequently
    (isBoundedUnder_dist_atTop hu y)

/-- An eventual upper bound `dist y (u n) ≤ R` (`R ≥ 0`) bounds `asymptoticRadius u y` above. -/
theorem asymptoticRadius_le_of_eventually {u : ℕ → X} {y : X} {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∀ᶠ n in atTop, dist y (u n) ≤ R) : asymptoticRadius u y ≤ R := by
  rw [← max_eq_right hR₀]
  exact limsup_le_of_le (isCoboundedUnder_dist u y) (hR.mono fun _ h ↦ h.trans (le_max_right 0 R))

/-- For a bounded sequence `u : ℕ → X` and every `ε > 0`, eventually
`dist y (u n) ≤ asymptoticRadius u y + ε`. -/
theorem eventually_dist_le_asymptoticRadius_add {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) (y : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist y (u n) ≤ asymptoticRadius u y + ε :=
  (eventually_lt_add_pos_of_limsup_le (isBoundedUnder_dist_atTop hu y) le_rfl hε).mono
    fun _ h ↦ h.le

/-- Strict drop of `asymptoticRadius` from a uniform quadratic gap `3 * d ^ 2 / 4` (`d > 0`). -/
private lemma asymptoticRadius_lt_of_forall_pos_eventually_sq_le {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) {p y : X} {d : ℝ} (hd : 0 < d)
    (hsq : ∀ ε > 0, ∀ᶠ n in atTop,
      dist p (u n) ^ 2 ≤ (asymptoticRadius u y + ε) ^ 2 - 3 * d ^ 2 / 4) :
    asymptoticRadius u p < asymptoticRadius u y := by
  set rp := asymptoticRadius u p
  set ry := asymptoticRadius u y
  have hry_nonneg : 0 ≤ ry := asymptoticRadius_nonneg hu y
  set ε := min 1 (d ^ 2 / (8 * ry + 8))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (sq_pos_of_pos hd) (by positivity))
  have hε_bound : ε * (2 * ry + ε) ≤ d ^ 2 / 4 := by
    calc ε * (2 * ry + ε) ≤ (d ^ 2 / (8 * ry + 8)) * (2 * ry + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith [min_le_left 1 (d ^ 2 / (8 * ry + 8))])
            (by positivity) (by positivity)
      _ ≤ d ^ 2 / 4 := by
          have hden : (0 : ℝ) < 8 * ry + 8 := by positivity
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
          nlinarith [sq_nonneg d]
  have hsq_ev : ∀ᶠ n in atTop, dist p (u n) ^ 2 ≤ ry ^ 2 - d ^ 2 / 2 :=
    (hsq ε hε_pos).mono fun _ hn ↦ by nlinarith
  obtain ⟨n₀, hn₀⟩ := hsq_ev.exists
  have hM_nonneg : 0 ≤ ry ^ 2 - d ^ 2 / 2 := (sq_nonneg _).trans hn₀
  have hrp_le : rp ≤ Real.sqrt (ry ^ 2 - d ^ 2 / 2) :=
    asymptoticRadius_le_of_eventually (Real.sqrt_nonneg _)
      (hsq_ev.mono fun _ h ↦ Real.le_sqrt_of_sq_le h)
  have hrp_sq : rp ^ 2 ≤ ry ^ 2 - d ^ 2 / 2 := by
    have h1 : rp ^ 2 ≤ Real.sqrt (ry ^ 2 - d ^ 2 / 2) ^ 2 := by
      nlinarith [asymptoticRadius_nonneg hu p, Real.sqrt_nonneg (ry ^ 2 - d ^ 2 / 2)]
    rwa [Real.sq_sqrt hM_nonneg] at h1
  by_contra! hry_le
  nlinarith [sq_pos_of_pos hd]

/-- Passing to a strictly increasing subsequence does not increase `asymptoticRadius`. -/
theorem asymptoticRadius_subseq_le {u : ℕ → X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hu : Bornology.IsBounded (Set.range u)) (y : X) :
    asymptoticRadius (u ∘ φ) y ≤ asymptoticRadius u y :=
  hφ.tendsto_atTop.limsup_comp_le_limsup (isCoboundedUnder_dist u y)
    (isBoundedUnder_dist_atTop hu y)

/-- If `dist y (u n) → r`, then `asymptoticRadius u y = r`. -/
theorem asymptoticRadius_eq_of_tendsto_dist {u : ℕ → X} {y : X} {r : ℝ}
    (h : Tendsto (fun n ↦ dist y (u n)) atTop (𝓝 r)) : asymptoticRadius u y = r :=
  h.limsup_eq

/-- For a bounded sequence `u : ℕ → X`, `asymptoticRadius u` is `1`-Lipschitz. -/
theorem lipschitzWith_one_asymptoticRadius {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    LipschitzWith 1 (asymptoticRadius u) := by
  refine LipschitzWith.of_le_add fun y z ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, dist y (u n) ≤ asymptoticRadius u z + dist y z + ε :=
    (eventually_dist_le_asymptoticRadius_add hu z hε).mono fun n hn ↦
      (dist_triangle y z (u n)).trans (by linarith)
  exact asymptoticRadius_le_of_eventually
    (by linarith [asymptoticRadius_nonneg hu z, dist_nonneg (x := y) (y := z)]) hev

/-- For a bounded sequence `u : ℕ → X`, `asymptoticRadius u` is continuous. -/
@[continuity, fun_prop]
theorem continuous_asymptoticRadius {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    Continuous (asymptoticRadius u) :=
  (lipschitzWith_one_asymptoticRadius hu).continuous

private lemma bddBelow_image_asymptoticRadius (K : Set X) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) : BddBelow (asymptoticRadius u '' K) :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact asymptoticRadius_nonneg hu y⟩

/-- For a bounded sequence `u : ℕ → X` and nonempty `K ⊆ X`, `0 ≤ asymptoticRadiusSet K u`. -/
theorem asymptoticRadiusSet_nonneg {K : Set X} (hKne : K.Nonempty) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) : 0 ≤ asymptoticRadiusSet K u :=
  le_csInf (hKne.image _) <| by rintro _ ⟨y, -, rfl⟩; exact asymptoticRadius_nonneg hu y

/-- Every `y ∈ K` satisfies `asymptoticRadiusSet K u ≤ asymptoticRadius u y` when `u` is bounded. -/
theorem asymptoticRadiusSet_le {K : Set X} {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u))
    {y : X} (hy : y ∈ K) : asymptoticRadiusSet K u ≤ asymptoticRadius u y :=
  csInf_le (bddBelow_image_asymptoticRadius K hu) ⟨y, hy, rfl⟩

/-- Any `x ∈ asymptoticCenterSet K u` attains `asymptoticRadiusSet K u`. -/
theorem asymptoticRadius_eq_asymptoticRadiusSet_of_mem_asymptoticCenterSet {K : Set X} {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) {x : X} (hx : x ∈ asymptoticCenterSet K u) :
    asymptoticRadius u x = asymptoticRadiusSet K u :=
  le_antisymm
    (le_csInf ⟨asymptoticRadius u x, x, hx.1, rfl⟩ <| by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy)
    (asymptoticRadiusSet_le hu hx.1)

/-- For bounded `u`, membership in `asymptoticCenterSet K u` is equivalent to lying in `K` and
attaining `asymptoticRadiusSet K u`. -/
theorem mem_asymptoticCenterSet_iff_asymptoticRadius_eq {K : Set X} {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) {x : X} :
    x ∈ asymptoticCenterSet K u ↔ x ∈ K ∧ asymptoticRadius u x = asymptoticRadiusSet K u :=
  ⟨fun hx ↦ ⟨hx.1, asymptoticRadius_eq_asymptoticRadiusSet_of_mem_asymptoticCenterSet hu hx⟩,
    fun ⟨hxK, hxeq⟩ ↦ ⟨hxK, fun _ hy ↦ hxeq ▸ asymptoticRadiusSet_le hu hy⟩⟩

/-- Kirk--Panyanak *$\Delta$-convergence*: a sequence `x : ℕ → X` $\Delta$-converges to `p : X` if
`x` is bounded and `p` is the unique global asymptotic center of every subsequence `x ∘ φ`. -/
def DeltaConverges (x : ℕ → X) (p : X) : Prop :=
  Bornology.IsBounded (Set.range x) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → asymptoticCenterSet Set.univ (x ∘ φ) = {p}

/-- Definitional equality for `Metric.DeltaConverges`. -/
theorem deltaConverges_def (x : ℕ → X) (p : X) :
    DeltaConverges x p =
      (Bornology.IsBounded (Set.range x) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → asymptoticCenterSet Set.univ (x ∘ φ) = {p}) :=
  rfl

@[simp, grind =]
theorem deltaConverges_iff {x : ℕ → X} {p : X} :
    DeltaConverges x p ↔
      Bornology.IsBounded (Set.range x) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → asymptoticCenterSet Set.univ (x ∘ φ) = {p} :=
  Iff.rfl

/-- Every $\Delta$-convergent sequence has bounded range. -/
theorem DeltaConverges.isBounded_range {x : ℕ → X} {p : X} (h : DeltaConverges x p) :
    Bornology.IsBounded (Set.range x) :=
  h.1

/-- $\Delta$-limits are unique in any pseudometric space. -/
theorem DeltaConverges.unique {x : ℕ → X} {p q : X} (hp : DeltaConverges x p)
    (hq : DeltaConverges x q) : p = q :=
  singleton_eq_singleton_iff.1 ((hp.2 id strictMono_id).symm.trans (hq.2 id strictMono_id))

/-- Every subsequence of a $\Delta$-convergent sequence $\Delta$-converges to the same limit. -/
theorem DeltaConverges.subseq {x : ℕ → X} {p : X} (h : DeltaConverges x p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : DeltaConverges (x ∘ φ) p :=
  ⟨h.1.subset (range_comp_subset_range φ x), fun ψ hψ ↦ h.2 (φ ∘ ψ) (hφ.comp hψ)⟩

end AsymptoticDefs

section MetricDeltaProperties
variable {X : Type*} [MetricSpace X]

/-- In any nontrivial metric space, `DeltaConverges x p` is equivalent to the pure subsequence
asymptotic-center condition `∀ φ, StrictMono φ → asymptoticCenterSet Set.univ (x ∘ φ) = {p}`
(boundedness of `x` holds automatically). -/
theorem deltaConverges_of_nontrivial_iff [Nontrivial X] {x : ℕ → X} {p : X} :
    DeltaConverges x p ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → asymptoticCenterSet Set.univ (x ∘ φ) = {p} := by
  refine ⟨fun h ↦ h.2, fun hcenter ↦ ⟨?_, hcenter⟩⟩
  by_contra hunb
  have hex_gt (N : ℕ) (R : ℝ) : ∃ m ≥ N, R ≤ dist p (x m) := by
    classical
    obtain ⟨B, hB⟩ := ((Finset.range N).image x).finite_toSet.isBounded.subset_closedBall p
    have hnot : ¬ Set.range x ⊆ closedBall p (max R B + 1) :=
      fun hsub ↦ hunb (isBounded_closedBall.subset hsub)
    rw [not_subset] at hnot
    obtain ⟨_, ⟨m, rfl⟩, hm_out⟩ := hnot
    rw [mem_closedBall'] at hm_out
    push Not at hm_out
    refine ⟨m, ?_, (le_max_left R B).trans (by linarith)⟩
    by_contra hm_lt
    push Not at hm_lt
    have hm_in : x m ∈ (((Finset.range N).image x : Finset X) : Set X) :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem x (Finset.mem_range.2 hm_lt))
    have hm_B := mem_closedBall'.1 (hB hm_in)
    linarith [le_max_right R B]
  let step (k : ℕ) (prev : ℕ) : ℕ := (hex_gt (prev + 1) (k + 1 : ℝ)).choose
  let φ : ℕ → ℕ := fun n ↦ Nat.rec (hex_gt 0 0).choose step n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hex_gt (φ k + 1) (k + 1 : ℝ)).choose_spec.1
  have hφ_dist (n : ℕ) : (n : ℝ) ≤ dist p (x (φ n)) := by
    cases n with
    | zero => exact (by norm_num : ((0 : ℕ) : ℝ) = 0).trans_le (hex_gt 0 0).choose_spec.2
    | succ k =>
      simpa [φ, step] using (hex_gt (φ k + 1) (k + 1 : ℝ)).choose_spec.2
  have hrad_zero (y : X) : asymptoticRadius (x ∘ φ) y = 0 := by
    rw [asymptoticRadius_def, limsup_eq]
    have hemp : {a : ℝ | ∀ᶠ n in atTop, dist y ((x ∘ φ) n) ≤ a} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun a ha ↦ ?_
      rw [mem_ofPred_eq, eventually_atTop] at ha
      obtain ⟨N, hN⟩ := ha
      obtain ⟨M, hM⟩ := exists_nat_gt (a + dist p y)
      have hNM : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right N M)
      have htri := dist_triangle p y (x (φ (max N M)))
      have hd := hφ_dist (max N M)
      have hle : dist y (x (φ (max N M))) ≤ a := hN (max N M) (le_max_left N M)
      linarith
    rw [hemp, Real.sInf_empty]
  obtain ⟨q, hqp⟩ := exists_ne p
  have hq_mem : q ∈ asymptoticCenterSet Set.univ (x ∘ φ) :=
    ⟨mem_univ q, fun y _ ↦ by rw [hrad_zero q, hrad_zero y]⟩
  rw [hcenter φ hφ_mono, mem_singleton_iff] at hq_mem
  exact hqp hq_mem

/-- Strong metric convergence `Tendsto x atTop (𝓝 p)` implies `DeltaConverges x p`. -/
theorem DeltaConverges.of_tendsto {x : ℕ → X} {p : X} (hx : Tendsto x atTop (𝓝 p)) :
    DeltaConverges x p := by
  refine ⟨Metric.isBounded_range_of_tendsto x hx, fun φ hφ ↦ ?_⟩
  have hsub : Tendsto (x ∘ φ) atTop (𝓝 p) := hx.comp hφ.tendsto_atTop
  have hrad (y : X) : asymptoticRadius (x ∘ φ) y = dist y p :=
    asymptoticRadius_eq_of_tendsto_dist
      ((continuous_const.dist continuous_id).tendsto p |>.comp hsub)
  ext y
  rw [mem_asymptoticCenterSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hy⟩ ↦ dist_le_zero.1 ?_, fun hy ↦ ⟨mem_univ y, fun z _ ↦ ?_⟩⟩
  · simpa only [hrad, dist_self] using hy p (mem_univ p)
  · rw [hy, hrad, hrad, dist_self]
    exact dist_nonneg

end MetricDeltaProperties

/-! ### 5. Minimizing Sequences and Unique Asymptotic Centers -/

namespace ConicalBicombing

section AsymptoticMinimizing
variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative diameter estimate for near-minimizers of `asymptoticRadius` on a `σ`-convex set
under uniform convexity of `σ`. -/
private lemma exists_add_lt_dist_lt_of_isUniformlyConvex {σ : ConicalBicombing X}
    (hUC : σ.IsUniformlyConvex) {K : Set X} (hKne : K.Nonempty) (hKconv : σ.IsConvex K)
    {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ > 0, ∀ ⦃w₁ w₂ : X⦄, w₁ ∈ K → w₂ ∈ K →
      asymptoticRadius u w₁ < asymptoticRadiusSet K u + τ →
      asymptoticRadius u w₂ < asymptoticRadiusSet K u + τ →
      dist w₁ w₂ < δ := by
  set ρ := asymptoticRadiusSet K u
  have hρ_nonneg : 0 ≤ ρ := asymptoticRadiusSet_nonneg hKne hu
  rcases hρ_nonneg.eq_or_lt with hρ0 | hρ_pos
  · refine ⟨δ / 3, by positivity, fun w₁ w₂ _ _ hw₁ hw₂ ↦ ?_⟩
    rw [← hρ0, zero_add] at hw₁ hw₂
    have hev₁ := eventually_dist_le_asymptoticRadius_add hu w₁ (ε := δ / 12) (by positivity)
    have hev₂ := eventually_dist_le_asymptoticRadius_add hu w₂ (ε := δ / 12) (by positivity)
    obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
    have htri := dist_triangle_right w₁ w₂ (u n)
    linarith
  · obtain ⟨η, hη⟩ := hUC
    set ε₀ := min 2 ((δ / 2) / (2 * ρ))
    have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 2 := ⟨lt_min zero_lt_two (by positivity), min_le_left _ _⟩
    obtain ⟨hθ_pos, -, -⟩ := hη hρ_pos hε₀
    set θ := η ρ ε₀
    set γ := min (δ / 8) (θ * ρ / 4)
    have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
    refine ⟨γ / 2, half_pos hγ_pos, fun w₁ w₂ hw₁K hw₂K hw₁ hw₂ ↦ ?_⟩
    by_contra! hge
    have hge' : δ / 2 ≤ dist w₁ w₂ := by linarith
    have hev₁ := eventually_dist_le_asymptoticRadius_add hu w₁ (ε := γ / 2) (half_pos hγ_pos)
    have hev₂ := eventually_dist_le_asymptoticRadius_add hu w₂ (ε := γ / 2) (half_pos hγ_pos)
    have hmid_ev : ∀ᶠ n in atTop, dist (σ w₁ w₂ (1 / 2)) (u n) ≤ ρ - θ * ρ / 2 := by
      filter_upwards [hev₁, hev₂] with n hn₁ hn₂
      have hd₁ : dist w₁ (u n) ≤ ρ + γ := by linarith
      have hd₂ : dist w₂ (u n) ≤ ρ + γ := by linarith
      obtain ⟨p, q, hpu, hqu, hw₁p, hw₂q, hmid⟩ :=
        dist_combo_le_of_radial_pullback σ hη hρ_pos (half_pos hδ) hγ_pos
          (by linarith [min_le_left (δ / 8) (θ * ρ / 4)]) hd₁ hd₂ hge'
      have hcon := σ.dist_conical (x := w₁) (y := w₂) (x' := p) (y' := q)
        (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      have htri := dist_triangle (σ w₁ w₂ (1 / 2)) (σ p q (1 / 2)) (u n)
      have hγ_le : γ ≤ θ * ρ / 4 := min_le_right _ _
      linarith
    have hmid_ev' : ∀ᶠ n in atTop, dist (σ w₁ w₂ (1 / 2)) (u n) ≤ max 0 (ρ - θ * ρ / 2) :=
      hmid_ev.mono fun _ h ↦ h.trans (le_max_right _ _)
    have hrad_le := asymptoticRadius_le_of_eventually (le_max_left _ _) hmid_ev'
    have hmK : σ w₁ w₂ (1 / 2) ∈ K := hKconv hw₁K hw₂K ⟨by norm_num, by norm_num⟩
    have hρ_le : ρ ≤ asymptoticRadius u (σ w₁ w₂ (1 / 2)) := asymptoticRadiusSet_le hu hmK
    have hθρ_pos : 0 < θ * ρ := mul_pos hθ_pos hρ_pos
    rcases le_total 0 (ρ - θ * ρ / 2) with hpos | hneg
    · rw [max_eq_right hpos] at hrad_le
      linarith
    · rw [max_eq_left hneg] at hrad_le
      linarith

/-- If `σ` is uniformly convex, `K` is nonempty and `σ`-convex, `u` is bounded with unique
asymptotic center `asymptoticCenterSet K u = {y}`, and `v : ℕ → X` in `K` satisfies
`asymptoticRadius u (v m) → asymptoticRadiusSet K u`, then `v m → y`. -/
theorem tendsto_of_tendsto_asymptoticRadius {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) {y : X} (hy : asymptoticCenterSet K u = {y})
    {v : ℕ → X} (hvK : ∀ m, v m ∈ K)
    (hlim : Tendsto (fun m ↦ asymptoticRadius u (v m)) atTop (𝓝 (asymptoticRadiusSet K u))) :
    Tendsto v atTop (𝓝 y) := by
  have hy_mem : y ∈ asymptoticCenterSet K u := by rw [hy]; exact mem_singleton y
  have hy_rad : asymptoticRadius u y = asymptoticRadiusSet K u :=
    asymptoticRadius_eq_asymptoticRadiusSet_of_mem_asymptoticCenterSet hu hy_mem
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨τ, hτ, hdiam⟩ := exists_add_lt_dist_lt_of_isUniformlyConvex hUC hKne hKconv hu hδ
  have hev := hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right (asymptoticRadiusSet K u) hτ))
  exact hev.mono fun m hm ↦ hdiam (hvK m) hy_mem.1 hm (by linarith)

end AsymptoticMinimizing

section AsymptoticExistence
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Every bounded sequence `u : ℕ → X` in a complete metric space equipped with a uniformly convex
conical bicombing `σ` admits a unique asymptotic center in any nonempty closed `σ`-convex subset
`K ⊆ X`. -/
theorem existsUnique_mem_asymptoticCenterSet {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃! z : X, z ∈ asymptoticCenterSet K u := by
  set ρ := asymptoticRadiusSet K u
  have hchoose (k : ℕ) : ∃ w ∈ K, asymptoticRadius u w < ρ + 1 / (k + 1 : ℝ) := by
    have hlt : sInf (asymptoticRadius u '' K) < ρ + 1 / (k + 1 : ℝ) :=
      lt_add_of_pos_right ρ (by positivity)
    obtain ⟨_, ⟨w, hwK, rfl⟩, hwr⟩ :=
      (csInf_lt_iff (bddBelow_image_asymptoticRadius K hu) (hKne.image _)).1 hlt
    exact ⟨w, hwK, hwr⟩
  choose z hzK hzr using hchoose
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨τ, hτ, hdiam⟩ := exists_add_lt_dist_lt_of_isUniformlyConvex hUC hKne hKconv hu hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hbound (m : ℕ) (hm : N ≤ m) : 1 / (m + 1 : ℝ) ≤ τ := by
      have hτ_inv : 1 / (m + 1 : ℝ) < 1 / (1 / τ) :=
        one_div_lt_one_div_of_lt (one_div_pos.2 hτ)
          (hN.trans_le (by exact_mod_cast le_trans hm (Nat.le_succ m)))
      rw [one_div_one_div] at hτ_inv
      exact hτ_inv.le
    exact hdiam (hzK j) (hzK k) ((hzr j).trans_le (by linarith [hbound j hj]))
      ((hzr k).trans_le (by linarith [hbound k hk]))
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz₀K : z₀ ∈ K := hKcl.mem_of_tendsto hz₀ (Eventually.of_forall hzK)
  have hrad_lim : Tendsto (fun k ↦ asymptoticRadius u (z k)) atTop (𝓝 (asymptoticRadius u z₀)) :=
    ((continuous_asymptoticRadius hu).tendsto z₀).comp hz₀
  have hρ_lim : Tendsto (fun k ↦ asymptoticRadius u (z k)) atTop (𝓝 ρ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ asymptoticRadiusSet_le hu (hzK k)) fun k ↦ (hzr k).le
    simpa only [add_zero] using
      (tendsto_const_nhds (x := ρ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hz₀_rad : asymptoticRadius u z₀ = ρ := tendsto_nhds_unique hrad_lim hρ_lim
  have hz₀_mem : z₀ ∈ asymptoticCenterSet K u :=
    (mem_asymptoticCenterSet_iff_asymptoticRadius_eq hu).2 ⟨hz₀K, hz₀_rad⟩
  refine ⟨z₀, hz₀_mem, fun w hw ↦ ?_⟩
  have hw_rad : asymptoticRadius u w = ρ :=
    asymptoticRadius_eq_asymptoticRadiusSet_of_mem_asymptoticCenterSet hu hw
  by_contra hne
  have hpos : 0 < dist w z₀ := dist_pos.2 hne
  obtain ⟨τ, hτ, hdiam⟩ := exists_add_lt_dist_lt_of_isUniformlyConvex hUC hKne hKconv hu hpos
  exact (hdiam hw.1 hz₀K (by linarith) (by linarith)).false

/-- The unique *asymptotic center* of a bounded sequence `u : ℕ → X` in a nonempty closed
`σ`-convex subset `K` of a complete metric space equipped with a uniformly convex bicombing `σ`. -/
noncomputable def asymptoticCenter {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) : X :=
  (existsUnique_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu).choose

/-- Definitional equality for `Metric.ConicalBicombing.asymptoticCenter`. -/
theorem asymptoticCenter_def {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticCenter hUC hKne hKcl hKconv hu =
      (existsUnique_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu).choose :=
  rfl

/-- The unique asymptotic center `asymptoticCenter` belongs to `asymptoticCenterSet K u`. -/
theorem asymptoticCenter_mem_asymptoticCenterSet {σ : ConicalBicombing X}
    (hUC : σ.IsUniformlyConvex) {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : σ.IsConvex K) {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticCenter hUC hKne hKcl hKconv hu ∈ asymptoticCenterSet K u :=
  (existsUnique_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu).choose_spec.1

@[simp]
theorem asymptoticCenter_mem {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticCenter hUC hKne hKcl hKconv hu ∈ K :=
  (asymptoticCenter_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu).1

/-- In a complete metric space with uniformly convex bicombing `σ`, `asymptoticCenterSet K u` is
the singleton `{asymptoticCenter hUC hKne hKcl hKconv hu}`. -/
theorem asymptoticCenterSet_eq_singleton {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticCenterSet K u = {asymptoticCenter hUC hKne hKcl hKconv hu} := by
  ext w
  exact ⟨fun hw ↦ mem_singleton_iff.2
    ((existsUnique_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu).choose_spec.2 w hw),
    fun hw ↦ mem_singleton_iff.1 hw ▸ asymptoticCenter_mem_asymptoticCenterSet hUC hKne hKcl
      hKconv hu⟩

@[simp]
theorem asymptoticRadius_asymptoticCenter {σ : ConicalBicombing X} (hUC : σ.IsUniformlyConvex)
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : σ.IsConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticRadius u (asymptoticCenter hUC hKne hKcl hKconv hu) = asymptoticRadiusSet K u :=
  asymptoticRadius_eq_asymptoticRadiusSet_of_mem_asymptoticCenterSet hu
    (asymptoticCenter_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu)

/-- Any element of `asymptoticCenterSet K u` equals `asymptoticCenter`. -/
theorem eq_asymptoticCenter_of_mem_asymptoticCenterSet {σ : ConicalBicombing X}
    (hUC : σ.IsUniformlyConvex) {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : σ.IsConvex K) {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) {w : X}
    (hw : w ∈ asymptoticCenterSet K u) :
    w = asymptoticCenter hUC hKne hKcl hKconv hu :=
  (existsUnique_mem_asymptoticCenterSet hUC hKne hKcl hKconv hu).choose_spec.2 w hw

end AsymptoticExistence

end ConicalBicombing

/-! ### 6. $\mathrm{CAT}(0)$ and Hadamard Space Specializations -/

section CATZeroAsymptotic

/-- Minimizing sequences for `asymptoticRadius` on a nonempty geodesically convex subset `K` of a
$\mathrm{CAT}(0)$ metric space converge strongly to the unique asymptotic center. -/
theorem tendsto_of_tendsto_asymptoticRadius_of_isCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {K : Set X} (hKne : K.Nonempty) (hKconv : IsGeodesicallyConvex K)
    {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) {y : X}
    (hy : asymptoticCenterSet K u = {y}) {v : ℕ → X} (hvK : ∀ m, v m ∈ K)
    (hlim : Tendsto (fun m ↦ asymptoticRadius u (v m)) atTop (𝓝 (asymptoticRadiusSet K u))) :
    Tendsto v atTop (𝓝 y) :=
  ConicalBicombing.tendsto_of_tendsto_asymptoticRadius
    ConicalBicombing.isUCW_ofCATZeroSpace.isUniformlyConvex hKne
    (ConicalBicombing.isConvex_ofCATZeroSpace_iff.2 hKconv) hu hy hvK hlim

section Hadamard
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a Hadamard space, every bounded sequence `u : ℕ → X` admits a unique asymptotic center in
any nonempty closed geodesically convex subset `K ⊆ X`. -/
theorem existsUnique_mem_asymptoticCenterSet_of_isCATZeroSpace {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃! z : X, z ∈ asymptoticCenterSet K u :=
  ConicalBicombing.existsUnique_mem_asymptoticCenterSet
    ConicalBicombing.isUCW_ofCATZeroSpace.isUniformlyConvex hKne hKcl
    (ConicalBicombing.isConvex_ofCATZeroSpace_iff.2 hKconv) hu

/-- The unique asymptotic center of a bounded sequence `u : ℕ → X` relative to a nonempty closed
geodesically convex subset `K` of a Hadamard space. -/
noncomputable def catZeroAsymptoticCenter {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : IsGeodesicallyConvex K) {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) : X :=
  (existsUnique_mem_asymptoticCenterSet_of_isCATZeroSpace hKne hKcl hKconv hu).choose

/-- Definitional equality for `Metric.catZeroAsymptoticCenter`. -/
theorem catZeroAsymptoticCenter_def {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : IsGeodesicallyConvex K) {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    catZeroAsymptoticCenter hKne hKcl hKconv hu =
      (existsUnique_mem_asymptoticCenterSet_of_isCATZeroSpace hKne hKcl hKconv hu).choose :=
  rfl

/-- The unique asymptotic center `catZeroAsymptoticCenter` belongs to `asymptoticCenterSet K u`. -/
theorem catZeroAsymptoticCenter_mem_asymptoticCenterSet {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    catZeroAsymptoticCenter hKne hKcl hKconv hu ∈ asymptoticCenterSet K u :=
  (existsUnique_mem_asymptoticCenterSet_of_isCATZeroSpace hKne hKcl hKconv hu).choose_spec.1

@[simp]
theorem catZeroAsymptoticCenter_mem {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : IsGeodesicallyConvex K) {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    catZeroAsymptoticCenter hKne hKcl hKconv hu ∈ K :=
  (catZeroAsymptoticCenter_mem_asymptoticCenterSet hKne hKcl hKconv hu).1

/-- In a Hadamard space, `asymptoticCenterSet K u` equals `{catZeroAsymptoticCenter ...}`. -/
theorem asymptoticCenterSet_eq_singleton_catZeroAsymptoticCenter {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticCenterSet K u = {catZeroAsymptoticCenter hKne hKcl hKconv hu} := by
  ext w
  exact ⟨fun hw ↦ mem_singleton_iff.2
    ((existsUnique_mem_asymptoticCenterSet_of_isCATZeroSpace hKne hKcl hKconv hu).choose_spec.2
      w hw),
    fun hw ↦ mem_singleton_iff.1 hw ▸ catZeroAsymptoticCenter_mem_asymptoticCenterSet hKne hKcl
      hKconv hu⟩

@[simp]
theorem asymptoticRadius_catZeroAsymptoticCenter {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    asymptoticRadius u (catZeroAsymptoticCenter hKne hKcl hKconv hu) = asymptoticRadiusSet K u :=
  asymptoticRadius_eq_asymptoticRadiusSet_of_mem_asymptoticCenterSet hu
    (catZeroAsymptoticCenter_mem_asymptoticCenterSet hKne hKcl hKconv hu)

/-- Any element of `asymptoticCenterSet K u` in a Hadamard space equals
`catZeroAsymptoticCenter`. -/
theorem eq_catZeroAsymptoticCenter_of_mem_asymptoticCenterSet {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) {w : X} (hw : w ∈ asymptoticCenterSet K u) :
    w = catZeroAsymptoticCenter hKne hKcl hKconv hu :=
  (existsUnique_mem_asymptoticCenterSet_of_isCATZeroSpace hKne hKcl hKconv hu).choose_spec.2 w hw

/-- Projection contraction of `asymptoticRadius` onto a nonempty closed geodesically convex subset
`K` containing the sequence `u`. -/
private lemma asymptoticRadius_catZeroProj_le {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : IsGeodesicallyConvex K) {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u))
    (huK : ∀ n, u n ∈ K) (y : X) :
    asymptoticRadius u (catZeroProj hKne hKcl.isComplete hKconv y) ≤ asymptoticRadius u y := by
  set p := catZeroProj hKne hKcl.isComplete hKconv y
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := (eventually_dist_le_asymptoticRadius_add hu y hε).mono fun n hn ↦ by
    have hquad := dist_catZeroProj_sq_add_dist_sq_le hKne hKcl.isComplete hKconv y (huK n)
    have hle : dist p (u n) ≤ dist y (u n) := by
      nlinarith [sq_nonneg (dist y p), dist_nonneg (x := p) (y := u n),
        dist_nonneg (x := y) (y := u n)]
    exact hle.trans hn
  exact asymptoticRadius_le_of_eventually (by linarith [asymptoticRadius_nonneg hu y]) hev

/-- Strict projection drop of `asymptoticRadius` for `y ∉ K` when `u` takes values in `K`. -/
private lemma asymptoticRadius_catZeroProj_lt_of_notMem {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) (huK : ∀ n, u n ∈ K) {y : X} (hy : y ∉ K) :
    asymptoticRadius u (catZeroProj hKne hKcl.isComplete hKconv y) < asymptoticRadius u y := by
  set p := catZeroProj hKne hKcl.isComplete hKconv y
  have hpK : p ∈ K := catZeroProj_mem hKne hKcl.isComplete hKconv y
  have hd_pos : 0 < dist y p := dist_pos.2 fun h ↦ hy (h ▸ hpK)
  refine asymptoticRadius_lt_of_forall_pos_eventually_sq_le hu hd_pos fun ε hε ↦ ?_
  filter_upwards [eventually_dist_le_asymptoticRadius_add hu y hε] with n hn
  have hquad := dist_catZeroProj_sq_add_dist_sq_le hKne hKcl.isComplete hKconv y (huK n)
  have hyn_sq : dist y (u n) ^ 2 ≤ (asymptoticRadius u y + ε) ^ 2 := by
    nlinarith [dist_nonneg (x := y) (y := u n)]
  nlinarith [sq_nonneg (dist y p)]

/-- In a Hadamard space, for any bounded sequence `u` taking values in a nonempty closed
geodesically convex set `K`, the global asymptotic radius equals `asymptoticRadiusSet K u`. -/
theorem asymptoticRadiusSet_univ_eq_of_isCATZeroSpace {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) (huK : ∀ n, u n ∈ K) :
    asymptoticRadiusSet Set.univ u = asymptoticRadiusSet K u := by
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf (bddBelow_image_asymptoticRadius Set.univ hu) (hKne.image _)
      (image_mono (subset_univ K))
  · refine le_csInf ((hKne.mono (subset_univ K)).image _) ?_
    rintro _ ⟨y, -, rfl⟩
    exact (asymptoticRadiusSet_le hu (catZeroProj_mem hKne hKcl.isComplete hKconv y)).trans
      (asymptoticRadius_catZeroProj_le hKne hKcl hKconv hu huK y)

/-- In a Hadamard space, for any bounded sequence `u` taking values in a nonempty closed
geodesically convex set `K`, `asymptoticCenterSet Set.univ u = asymptoticCenterSet K u`. -/
theorem asymptoticCenterSet_univ_eq_of_isCATZeroSpace {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) (huK : ∀ n, u n ∈ K) :
    asymptoticCenterSet Set.univ u = asymptoticCenterSet K u := by
  ext x
  constructor
  · intro hx
    have hxK : x ∈ K := by
      by_contra hx_not
      exact (asymptoticRadius_catZeroProj_lt_of_notMem hKne hKcl hKconv hu huK hx_not).not_ge
        (hx.2 _ (mem_univ _))
    exact ⟨hxK, fun y _ ↦ hx.2 y (mem_univ y)⟩
  · intro hx
    refine ⟨mem_univ x, fun y _ ↦ ?_⟩
    exact (hx.2 _ (catZeroProj_mem hKne hKcl.isComplete hKconv y)).trans
      (asymptoticRadius_catZeroProj_le hKne hKcl hKconv hu huK y)

/-- In a Hadamard space, a sequence `x` in a nonempty closed geodesically convex subset `K`
$\Delta$-converges to `p` if and only if `x` is bounded and `asymptoticCenterSet K (x ∘ φ) = {p}`
for every strictly increasing subsequence `φ`. -/
theorem deltaConverges_iff_forall_subseq_asymptoticCenterSet_eq {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K) {x : ℕ → X} (hxK : ∀ n, x n ∈ K)
    {p : X} :
    DeltaConverges x p ↔
      Bornology.IsBounded (Set.range x) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → asymptoticCenterSet K (x ∘ φ) = {p} := by
  rw [deltaConverges_iff]
  refine and_congr_right fun hx_bdd ↦ forall₂_congr fun φ _ ↦ ?_
  rw [asymptoticCenterSet_univ_eq_of_isCATZeroSpace hKne hKcl hKconv
    (hx_bdd.subset (range_comp_subset_range φ x)) (fun n ↦ hxK (φ n))]

/-- In a Hadamard space, if a sequence `x` in a closed geodesically convex subset `K`
$\Delta$-converges to `p`, then `p ∈ K`. -/
theorem DeltaConverges.mem_of_forall_mem {K : Set X} {x : ℕ → X} {p : X}
    (hx : DeltaConverges x p) (hKcl : IsClosed K) (hKconv : IsGeodesicallyConvex K)
    (hxK : ∀ n, x n ∈ K) : p ∈ K := by
  have heq := (deltaConverges_iff_forall_subseq_asymptoticCenterSet_eq ⟨x 0, hxK 0⟩ hKcl hKconv
    hxK).1 hx |>.2 id strictMono_id
  rw [Function.comp_id] at heq
  have hp_mem : p ∈ asymptoticCenterSet K x := by rw [heq]; exact mem_singleton p
  exact hp_mem.1

end Hadamard

end CATZeroAsymptotic

/-! ### 7. Equivalence of $\Delta$-Convergence and Weak Convergence in Real Hilbert Spaces -/

section HilbertWeak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Opial's identity in a real Hilbert space: if a bounded sequence `u` satisfies
`⟪u n, z⟫ → ⟪w, z⟫` for every `z : E`, then `w` is the unique global asymptotic center of `u`. -/
private lemma asymptoticCenterSet_univ_eq_of_tendsto_inner {u : ℕ → E}
    (hu : Bornology.IsBounded (Set.range u)) {w : E}
    (hw : ∀ z : E, Tendsto (fun n ↦ inner ℝ (u n) z) atTop (𝓝 (inner ℝ w z))) :
    asymptoticCenterSet Set.univ u = {w} := by
  suffices hstrict : ∀ y : E, y ≠ w → asymptoticRadius u w < asymptoticRadius u y by
    ext y
    rw [mem_asymptoticCenterSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, hy⟩ ↦ ?_, fun hy ↦ ⟨mem_univ y, fun z _ ↦ ?_⟩⟩
    · by_contra hne
      exact (hstrict y hne).not_ge (hy w (mem_univ w))
    · rw [hy]
      by_cases hzw : z = w
      · rw [hzw]
      · exact (hstrict z hzw).le
  intro y hyw
  set d := ‖w - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.2 hyw.symm
  have hinn_zero : Tendsto (fun n ↦ 2 * inner ℝ (u n - w) (w - y)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ inner ℝ (u n) (w - y) - inner ℝ w (w - y)) atTop
        (𝓝 (inner ℝ w (w - y) - inner ℝ w (w - y))) :=
      (hw (w - y)).sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa only [inner_sub_left, mul_zero] using hsub.const_mul 2
  have hev_inn : ∀ᶠ n in atTop, -(d ^ 2 / 4) < 2 * inner ℝ (u n - w) (w - y) :=
    hinn_zero.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_pos hd_pos]))
  refine asymptoticRadius_lt_of_forall_pos_eventually_sq_le hu hd_pos fun ε hε ↦ ?_
  filter_upwards [eventually_dist_le_asymptoticRadius_add hu y hε, hev_inn] with n hny hni
  have hy_le : ‖u n - y‖ ≤ asymptoticRadius u y + ε := by
    rwa [← dist_eq_norm, dist_comm]
  have hy_sq : ‖u n - y‖ ^ 2 ≤ (asymptoticRadius u y + ε) ^ 2 := by
    nlinarith [norm_nonneg (u n - y)]
  have hopial : ‖u n - y‖ ^ 2 = ‖u n - w‖ ^ 2 + 2 * inner ℝ (u n - w) (w - y) + d ^ 2 := by
    have heq : u n - y = (u n - w) + (w - y) := by abel
    rw [heq, norm_add_sq_real]
  rw [dist_comm, dist_eq_norm]
  nlinarith

variable [CompleteSpace E]

/-- Characterization of weak convergence in a real Hilbert space via inner products against all
test vectors. -/
private lemma tendsto_toWeakSpace_iff_forall_tendsto_inner {x : ℕ → E} {p : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E p)) ↔
      ∀ v : E, Tendsto (fun n ↦ inner ℝ (x n) v) atTop (𝓝 (inner ℝ p v)) := by
  have hinj : Function.Injective (WeakSpace.pairing ℝ E) := fun a b hab ↦ by
    apply (toWeakSpace ℝ E).symm.injective
    set a' := (toWeakSpace ℝ E).symm a
    set b' := (toWeakSpace ℝ E).symm b
    have h0 : innerSL ℝ (a' - b') a' = innerSL ℝ (a' - b') b' :=
      LinearMap.congr_fun hab (innerSL ℝ (a' - b'))
    simp only [innerSL_apply_apply] at h0
    exact sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 (by rw [inner_sub_right, h0, sub_self]))
  refine (LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto (B := WeakSpace.pairing ℝ E)
    (f := fun n ↦ toWeakSpace ℝ E (x n)) (x := toWeakSpace ℝ E p) hinj).trans ⟨?_, ?_⟩
  · intro hf v
    have hfv (u : E) :
        WeakSpace.pairing ℝ E (toWeakSpace ℝ E u) (innerSL ℝ v) = inner ℝ u v := by
      rw [← WeakSpace.pairing_apply_apply, LinearEquiv.symm_apply_apply,
        innerSL_apply_apply, real_inner_comm]
    simpa only [hfv] using hf (innerSL ℝ v)
  · intro hinn f
    set v := (InnerProductSpace.toDual ℝ E).symm f
    have hfv (u : E) : WeakSpace.pairing ℝ E (toWeakSpace ℝ E u) f = inner ℝ u v := by
      rw [← WeakSpace.pairing_apply_apply, LinearEquiv.symm_apply_apply,
        ← InnerProductSpace.toDual_symm_apply, real_inner_comm]
    simpa only [hfv] using hinn v

/-- Every real Hilbert space is reflexive (`inclusionInDoubleDual ℝ E` is surjective). -/
private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let e : E →L[ℝ] StrongDual ℝ E :=
    { toFun := InnerProductSpace.toDual ℝ E
      map_add' := map_add _
      map_smul' := fun r x ↦ by simp [map_smul (InnerProductSpace.toDual ℝ E) r x]
      cont := (InnerProductSpace.toDual ℝ E).continuous }
  let z : E := (InnerProductSpace.toDual ℝ E).symm (Φ.comp e)
  refine ⟨z, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have h1 : NormedSpace.inclusionInDoubleDual ℝ E z f = f z := rfl
  have h2 : f z = inner ℝ ((InnerProductSpace.toDual ℝ E).symm f) z :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  have h3 : inner ℝ ((InnerProductSpace.toDual ℝ E).symm f) z =
      (Φ.comp e) ((InnerProductSpace.toDual ℝ E).symm f) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := Φ.comp e)
  have h4 : e ((InnerProductSpace.toDual ℝ E).symm f) = f :=
    (InnerProductSpace.toDual ℝ E).apply_symm_apply f
  rw [h1, h2, h3, ContinuousLinearMap.comp_apply, h4]

/-- In a real Hilbert space, `DeltaConverges x p` holds if and only if `⟪x n, v⟫ → ⟪p, v⟫` for
every `v : E`. -/
theorem deltaConverges_iff_forall_tendsto_inner {x : ℕ → E} {p : E} :
    DeltaConverges x p ↔ ∀ v : E, Tendsto (fun n ↦ inner ℝ (x n) v) atTop (𝓝 (inner ℝ p v)) := by
  constructor
  · intro hΔ v
    obtain ⟨R, hR⟩ := hΔ.isBounded_range.subset_closedBall 0
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hex⟩ := hnot
    let step (k : ℕ) (prev : ℕ) : ℕ := (hex (prev + 1)).choose
    let φ : ℕ → ℕ := fun n ↦ Nat.rec (hex 0).choose step n
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
    have hφ_sep (n : ℕ) : ε ≤ dist (inner ℝ (x (φ n)) v) (inner ℝ p v) := by
      cases n with
      | zero => exact (hex 0).choose_spec.2
      | succ k => exact (hex (φ k + 1)).choose_spec.2
    have hseq : IsSeqCompact (toWeakSpace ℝ E '' closedBall (0 : E) R) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert 0 R)
    obtain ⟨_, ⟨w, -, rfl⟩, ψ, hψ_mono, hweak⟩ :=
      hseq (x := fun n ↦ toWeakSpace ℝ E (x (φ n)))
        (fun n ↦ mem_image_of_mem _ (hR (mem_range_self (φ n))))
    have hinn_w := tendsto_toWeakSpace_iff_forall_tendsto_inner.1 hweak
    have hbdd_sub : IsBounded (range (x ∘ (φ ∘ ψ))) :=
      hΔ.isBounded_range.subset (range_comp_subset_range (φ ∘ ψ) x)
    have hAw : asymptoticCenterSet Set.univ (x ∘ (φ ∘ ψ)) = {w} :=
      asymptoticCenterSet_univ_eq_of_tendsto_inner hbdd_sub hinn_w
    have hAp : asymptoticCenterSet Set.univ (x ∘ (φ ∘ ψ)) = {p} :=
      hΔ.2 (φ ∘ ψ) (hφ_mono.comp hψ_mono)
    have hwp : w = p := singleton_eq_singleton_iff.1 (hAw.symm.trans hAp)
    subst hwp
    have hv_lim := hinn_w v
    rw [Metric.tendsto_atTop] at hv_lim
    obtain ⟨K₀, hK₀⟩ := hv_lim ε hε
    exact (hK₀ K₀ le_rfl).not_ge (hφ_sep (ψ K₀))
  · intro hinn
    let g : ℕ → E →L[ℝ] ℝ := fun n ↦ (InnerProductSpace.toDualMap ℝ E (x n))
    have hpt (v : E) : ∃ C, ∀ n, ‖g n v‖ ≤ C := by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hinn v)).subset_closedBall 0
      exact ⟨C, fun n ↦ by simpa [g, mem_closedBall_zero_iff] using hC (mem_range_self n)⟩
    obtain ⟨C', hC'⟩ := banach_steinhaus hpt
    have hbdd : IsBounded (range x) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C', ?_⟩
      rintro _ ⟨n, rfl⟩
      have hnorm : ‖g n‖ = ‖x n‖ := (InnerProductSpace.toDualMap ℝ E).norm_map (x n)
      exact hnorm ▸ hC' n
    refine ⟨hbdd, fun φ hφ ↦ asymptoticCenterSet_univ_eq_of_tendsto_inner
      (hbdd.subset (range_comp_subset_range φ x)) fun z ↦ (hinn z).comp hφ.tendsto_atTop⟩

/-- In a real Hilbert space, `DeltaConverges x p` holds if and only if `x` converges weakly to
`p` (`Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E p))`). -/
theorem deltaConverges_iff_tendsto_toWeakSpace {x : ℕ → E} {p : E} :
    DeltaConverges x p ↔
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E p)) :=
  deltaConverges_iff_forall_tendsto_inner.trans tendsto_toWeakSpace_iff_forall_tendsto_inner.symm

end HilbertWeak

/-! ### 8. Separation Witness on $\ell^2(\mathbb{N})$ -/

/-- In the real Hilbert space $\ell^2(\mathbb{N})$, modeled by `lp (fun _ : ℕ ↦ ℝ) 2`, the
standard orthonormal basis `n ↦ lp.single 2 n 1` $\Delta$-converges to `0`. -/
theorem deltaConverges_lp_single_two :
    DeltaConverges (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) 0 := by
  rw [deltaConverges_iff_forall_tendsto_inner]
  intro v
  rw [inner_zero_left]
  have hsingle (n : ℕ) : inner ℝ (lp.single 2 n (1 : ℝ)) v = v n := by
    rw [lp.inner_single_left, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_one,
      RCLike.re_to_real]
  simp_rw [hsingle]
  have hsq : Tendsto (fun n : ℕ ↦ v n * v n) atTop (𝓝 0) :=
    (lp.summable_inner (𝕜 := ℝ) v v).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← sq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- In $\ell^2(\mathbb{N})$, the standard orthonormal basis `n ↦ lp.single 2 n 1` does not
converge in norm to any vector `p`. -/
theorem not_tendsto_lp_single_two {p : lp (fun _ : ℕ ↦ ℝ) 2} :
    ¬ Tendsto (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) atTop (𝓝 p) := by
  intro hp
  have hp0 : p = 0 := (DeltaConverges.of_tendsto hp).unique deltaConverges_lp_single_two
  subst hp0
  have hnorm : Tendsto (fun n : ℕ ↦ ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖) atTop
      (𝓝 ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) :=
    hp.norm
  have h1 (n : ℕ) : ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  simp_rw [h1, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end Metric
