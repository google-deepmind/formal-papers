/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Block Coordinate Descent and Two-Step Kurdyka–Łojasiewicz Convergence

Reusable theory for two-step abstract Kurdyka–Łojasiewicz (`KL`) descent sequences and sufficient
decrease of block coordinate updates on real normed, Banach, and inner product spaces (Attouch,
Bolte, and Svaiter 2013, *Math. Program.* 137, 91–129; Xu and Yin 2013, *SIAM J. Imaging Sci.*
6(3), 1758–1789):

1. **Two-step abstract KL descent (`Optimization.IsKLDescentSeq`)**: monotone objective convergence,
   square-summable and vanishing steps, subsequential and cluster-point stationarity, and
   full-sequence summable path length and convergence in complete normed spaces under
   `VariationalAnalysis.HasLocalSubdiffKLAt Φ xStar`.
2. **Xu–Yin block sufficient-decrease primitives**: differentiability-free `(μ / 2)` decrease for
   `μ`-strongly convex block minimization, `(τ / 2)` proximal decrease, `((2 * τ - L) / 2)`
   proximal-linear composite decrease, and exact 1D quadratic steps `exactQuadLineSearchStep`.
3. **Concrete witnesses on `ℝ`**: harmonic descent witness `1 / (k + 1)` on `|u| ^ 3` (`θ = 2 / 3`)
   and `sin (log (k + 1))` continuum cluster-set sharpness witness.

## Main declarations

- `Optimization.IsKLDescentSeq`, `Optimization.isKLDescentSeq_def`,
  `Optimization.isKLDescentSeq_iff`, `Optimization.IsKLDescentSeq.antitone_obj`,
  `Optimization.IsKLDescentSeq.tendsto_obj`, `Optimization.IsKLDescentSeq.summable_norm_sub_sq`,
  `Optimization.IsKLDescentSeq.tendsto_norm_sub_zero`,
  `Optimization.IsKLDescentSeq.zero_mem_limitingSubdiff_of_tendsto_subseq`,
  `Optimization.IsKLDescentSeq.tendsto_obj_of_mem_clusterSet_of_continuousAt`,
  `Optimization.IsKLDescentSeq.zero_mem_limitingSubdiff_of_mem_clusterSet`,
  `Optimization.IsKLDescentSeq.zero_mem_limitingSubdiff_of_mem_clusterSet_charIndicator`,
  `Optimization.IsKLDescentSeq.summable_and_tendsto_of_hasLocalSubdiffKLAt`,
  `Optimization.IsKLDescentSeq.summable_and_tendsto_of_continuousAt_of_isSubdiffKLFun`.
- `Optimization.strongConvexOn_sub_ge_half_norm_sq`, `Optimization.proximal_sub_ge_half_norm_sq`,
  `Optimization.proxLinear_sub_ge_half_norm_sq`, `Optimization.proxLinear_sub_ge_half_norm_sq_self`,
  `Optimization.exactQuadLineSearchStep`, `Optimization.exactQuadLineSearchStep_def`,
  `Optimization.exactQuadLineSearchStep_apply`, `Optimization.exactQuadLineSearchStep_le`,
  `Optimization.exactQuadLineSearch_decrease`.
- `Optimization.exists_klDescentSeq_harmonic_witness`,
  `Optimization.sin_log_clusterSet_kl_sharpness_witness`.

## References

* April Sagan, John E. Mitchell, *Low-Rank Factorization for Rank Minimization with Nonconvex
  Regularizers*, arXiv:2006.07702 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Optimization

/-! ### Two-Step Abstract Kurdyka–Łojasiewicz Descent Sequences -/

private lemma norm_sub_le_sum_range_norm_sub {F : Type*} [NormedAddCommGroup F] (x : ℕ → F)
    (xStar : F) (k₀ m : ℕ) :
    ‖x (k₀ + m + 1) - xStar‖ ≤ ‖x (k₀ + 1) - x k₀‖ +
      (∑ i ∈ Finset.range m, ‖x (k₀ + 1 + i + 1) - x (k₀ + 1 + i)‖) + ‖x k₀ - xStar‖ := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
    linarith [norm_sub_le_norm_sub_add_norm_sub (x (k₀ + 1)) (x k₀) xStar]
  | succ m ih =>
    rw [Finset.sum_range_succ, show k₀ + (m + 1) + 1 = k₀ + 1 + m + 1 by omega]
    have htri := norm_sub_le_norm_sub_add_norm_sub (x (k₀ + 1 + m + 1)) (x (k₀ + m + 1)) xStar
    rw [show k₀ + 1 + m = k₀ + m + 1 by omega] at htri ⊢; linarith

private lemma tendsto_of_summable_norm_sub_of_mem_clusterSet {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {x : ℕ → F} {xStar : F} (hsumm : Summable fun k ↦ ‖x (k + 1) - x k‖)
    (hxStar : xStar ∈ clusterSet x) : Tendsto x atTop (𝓝 xStar) := by
  have hd : Summable fun k ↦ x (k + 1) - x k := Summable.of_norm hsumm
  have htel : ∀ n, x 0 + ∑ k ∈ Finset.range n, (x (k + 1) - x k) = x n := fun n ↦ by
    rw [Finset.sum_range_sub (fun k ↦ x k) n, add_sub_cancel]
  have hlim : Tendsto x atTop (𝓝 (x 0 + ∑' k, (x (k + 1) - x k))) :=
    (tendsto_const_nhds.add hd.hasSum.tendsto_sum_nat).congr htel
  exact mem_singleton_iff.mp (clusterSet_eq_singleton_of_tendsto hlim ▸ hxStar) ▸ hlim

section KLDescentSeq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence `x : ℕ → E` is a *two-step abstract Kurdyka–Łojasiewicz descent sequence* for
`Φ : E → EReal` with parameters `a > 0` and `b > 0` if all `Φ (x k)` are finite and bounded below,
`a * ‖x (k + 1) - x k‖ ^ 2 ≤ (Φ (x k)).toReal - (Φ (x (k + 1))).toReal` for all `k`, and for every
`k ≥ 1` there exists `ξ ∈ VariationalAnalysis.limitingSubdiff Φ (x (k + 1))` satisfying
`‖ξ‖ ≤ b * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖)`. -/
def IsKLDescentSeq (Φ : E → EReal) (x : ℕ → E) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ (∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤) ∧
    BddBelow (Set.range fun k ↦ (Φ (x k)).toReal) ∧
    (∀ k, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (Φ (x k)).toReal - (Φ (x (k + 1))).toReal) ∧
    (∀ k, 1 ≤ k → ∃ ξ ∈ VariationalAnalysis.limitingSubdiff Φ (x (k + 1)),
      ‖ξ‖ ≤ b * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖))

/-- Definitional unfolding of `Optimization.IsKLDescentSeq`. -/
theorem isKLDescentSeq_def (Φ : E → EReal) (x : ℕ → E) (a b : ℝ) :
    IsKLDescentSeq Φ x a b = (0 < a ∧ 0 < b ∧ (∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤) ∧
      BddBelow (Set.range fun k ↦ (Φ (x k)).toReal) ∧
      (∀ k, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (Φ (x k)).toReal - (Φ (x (k + 1))).toReal) ∧
      (∀ k, 1 ≤ k → ∃ ξ ∈ VariationalAnalysis.limitingSubdiff Φ (x (k + 1)),
        ‖ξ‖ ≤ b * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖))) := by delta IsKLDescentSeq; rfl

@[simp, grind =]
theorem isKLDescentSeq_iff {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} :
    IsKLDescentSeq Φ x a b ↔ 0 < a ∧ 0 < b ∧ (∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤) ∧
      BddBelow (Set.range fun k ↦ (Φ (x k)).toReal) ∧
      (∀ k, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (Φ (x k)).toReal - (Φ (x (k + 1))).toReal) ∧
      (∀ k, 1 ≤ k → ∃ ξ ∈ VariationalAnalysis.limitingSubdiff Φ (x (k + 1)),
        ‖ξ‖ ≤ b * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖)) := by delta IsKLDescentSeq; rfl

namespace IsKLDescentSeq

/-- Strict positivity of the sufficient-decrease constant `a`. -/
theorem a_pos {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) : 0 < a := h.1

/-- Strict positivity of the relative-error constant `b`. -/
theorem b_pos {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) : 0 < b := h.2.1

/-- Every iterate satisfies `Φ (x k) ≠ ⊥`. -/
theorem ne_bot {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) (k : ℕ) :
    Φ (x k) ≠ ⊥ := (h.2.2.1 k).1

/-- Every iterate satisfies `Φ (x k) ≠ ⊤`. -/
theorem ne_top {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) (k : ℕ) :
    Φ (x k) ≠ ⊤ := (h.2.2.1 k).2

/-- Lower boundedness of `fun k ↦ (Φ (x k)).toReal`. -/
theorem bddBelow {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) :
    BddBelow (Set.range fun k ↦ (Φ (x k)).toReal) := h.2.2.2.1

/-- Quadratic sufficient decrease at step `k`. -/
theorem sufficient_decrease {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b)
    (k : ℕ) : a * ‖x (k + 1) - x k‖ ^ 2 ≤ (Φ (x k)).toReal - (Φ (x (k + 1))).toReal :=
  h.2.2.2.2.1 k

/-- Two-step relative subgradient bound at `x (k + 1)` for `1 ≤ k`. -/
theorem exists_subgradient_le {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b)
    {k : ℕ} (hk : 1 ≤ k) : ∃ ξ ∈ VariationalAnalysis.limitingSubdiff Φ (x (k + 1)),
      ‖ξ‖ ≤ b * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖) := h.2.2.2.2.2 k hk

/-- The real objective sequence `fun k ↦ (Φ (x k)).toReal` along `x` is antitone. -/
theorem antitone_obj {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) :
    Antitone fun k ↦ (Φ (x k)).toReal :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [h.sufficient_decrease k, mul_nonneg h.a_pos.le (sq_nonneg ‖x (k + 1) - x k‖)]

/-- Along `x`, `fun k ↦ (Φ (x k)).toReal` converges to a finite lower bound `cStar`. -/
theorem tendsto_obj {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) :
    ∃ cStar : ℝ, Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 cStar) ∧
      ∀ k, cStar ≤ (Φ (x k)).toReal :=
  ⟨⨅ k, (Φ (x k)).toReal, tendsto_atTop_ciInf h.antitone_obj h.bddBelow,
    fun k ↦ ciInf_le h.bddBelow k⟩

/-- Squared successive step norms `‖x (k + 1) - x k‖ ^ 2` are summable along `x`. -/
theorem summable_norm_sub_sq {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 := by
  obtain ⟨cStar, _, hle⟩ := h.tendsto_obj
  refine summable_of_sum_range_le (c := ((Φ (x 0)).toReal - cStar) / a) (fun _ ↦ sq_nonneg _)
    fun N ↦ ?_
  rw [le_div_iff₀ h.a_pos, Finset.sum_mul]
  have hsum : ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 * a ≤
      ∑ k ∈ Finset.range N, ((Φ (x k)).toReal - (Φ (x (k + 1))).toReal) :=
    Finset.sum_le_sum fun k _ ↦ by linarith [h.sufficient_decrease k]
  linarith [Finset.sum_range_sub' (fun k ↦ (Φ (x k)).toReal) N, hle N]

/-- Successive step norms `‖x (k + 1) - x k‖` converge to `0` along `x`. -/
theorem tendsto_norm_sub_zero {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} (h : IsKLDescentSeq Φ x a b) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h.summable_norm_sub_sq.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Subsequential limiting-subdifferential stationarity**: if `x (ns j) → xStar` along a strictly
increasing index sequence `ns` with finite `Φ xStar` and `(Φ (x (ns j))).toReal → (Φ xStar).toReal`,
then `(0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar`. -/
theorem zero_mem_limitingSubdiff_of_tendsto_subseq {Φ : E → EReal} {x : ℕ → E} {a b : ℝ}
    {ns : ℕ → ℕ} {xStar : E} (h : IsKLDescentSeq Φ x a b) (hns : StrictMono ns)
    (hx : Tendsto (x ∘ ns) atTop (𝓝 xStar)) (hbot : Φ xStar ≠ ⊥) (htop : Φ xStar ≠ ⊤)
    (hval : Tendsto (fun j ↦ (Φ (x (ns j))).toReal) atTop (𝓝 (Φ xStar).toReal)) :
    (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar := by
  let idx : ℕ → ℕ := fun j ↦ ns (j + 2) - 1
  have hge2 : ∀ j, j + 2 ≤ ns (j + 2) := fun j ↦ hns.id_le (j + 2)
  have hidx_ge1 : ∀ j, 1 ≤ idx j := fun j ↦ by have := hge2 j; dsimp [idx]; omega
  choose ξ hξ_mem hξ_le using fun j ↦ h.exists_subgradient_le (hidx_ge1 j)
  have hmem' : ∀ j, ξ j ∈ VariationalAnalysis.limitingSubdiff Φ (x (ns (j + 2))) := fun j ↦ by
    simpa only [show idx j + 1 = ns (j + 2) by have := hge2 j; dsimp [idx]; omega] using hξ_mem j
  have hidx_top : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by have := hge2 j; dsimp [idx, id]; omega) tendsto_id
  have hprev_top : Tendsto (fun j ↦ idx j - 1) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by have := hge2 j; dsimp [idx, id]; omega) tendsto_id
  have hs1 := h.tendsto_norm_sub_zero.comp hidx_top
  have hs2 : Tendsto (fun j ↦ ‖x (idx j) - x (idx j - 1)‖) atTop (𝓝 0) :=
    (h.tendsto_norm_sub_zero.comp hprev_top).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [show idx j - 1 + 1 = idx j by have := hidx_ge1 j; omega]
  have hrhs : Tendsto (fun j ↦ b * (‖x (idx j + 1) - x (idx j)‖ + ‖x (idx j) - x (idx j - 1)‖))
      atTop (𝓝 0) := by simpa using (hs1.add hs2).const_mul b
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop hmem'
    (hx.comp (tendsto_add_atTop_nat 2)) (hval.comp (tendsto_add_atTop_nat 2))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hξ_le hrhs))

/-- If `xStar ∈ clusterSet x` and `Φ` is continuous at `xStar` in `EReal`, then `Φ xStar` is finite
and `(Φ (x k)).toReal` converges to `(Φ xStar).toReal`. -/
theorem tendsto_obj_of_mem_clusterSet_of_continuousAt {Φ : E → EReal} {x : ℕ → E} {a b : ℝ}
    {xStar : E} (h : IsKLDescentSeq Φ x a b) (hxStar : xStar ∈ clusterSet x)
    (hcont : ContinuousAt Φ xStar) :
    Φ xStar ≠ ⊥ ∧ Φ xStar ≠ ⊤ ∧
      Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 (Φ xStar).toReal) := by
  obtain ⟨cStar, hcStar, _⟩ := h.tendsto_obj
  obtain ⟨ns, hns, hx_ns⟩ := subseq_tendsto_of_neBot (mem_clusterSet_iff.mp hxStar)
  have hereal_sub : Tendsto (fun j ↦ Φ (x (ns j))) atTop (𝓝 (cStar : EReal)) :=
    ((continuous_coe_real_ereal.tendsto cStar).comp (hcStar.comp hns.tendsto_atTop)).congr
      fun j ↦ EReal.coe_toReal (h.ne_top (ns j)) (h.ne_bot (ns j))
  rw [tendsto_nhds_unique (hcont.tendsto.comp hx_ns) hereal_sub]
  exact ⟨EReal.coe_ne_bot cStar, EReal.coe_ne_top cStar, by simpa using hcStar⟩

/-- **Cluster-point stationarity under continuity**: if `xStar ∈ clusterSet x` and `Φ` is
continuous at `xStar`, then `(0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar`. -/
theorem zero_mem_limitingSubdiff_of_mem_clusterSet {Φ : E → EReal} {x : ℕ → E} {a b : ℝ}
    {xStar : E} (h : IsKLDescentSeq Φ x a b) (hxStar : xStar ∈ clusterSet x)
    (hcont : ContinuousAt Φ xStar) :
    (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar := by
  obtain ⟨hbot, htop, hval⟩ := h.tendsto_obj_of_mem_clusterSet_of_continuousAt hxStar hcont
  obtain ⟨ns, hns, hx_ns⟩ := subseq_tendsto_of_neBot (mem_clusterSet_iff.mp hxStar)
  exact h.zero_mem_limitingSubdiff_of_tendsto_subseq hns hx_ns hbot htop
    (hval.comp hns.tendsto_atTop)

/-- **Cluster-point stationarity for closed-domain composite objectives**: if
`Φ u = (F u : EReal) + VariationalAnalysis.charIndicator K u` for a closed set `K ⊆ E` and `F`
continuous on `K`, then every `xStar ∈ clusterSet x` lies in `K`, satisfies
`(Φ (x k)).toReal → F xStar`, and satisfies `0 ∈ VariationalAnalysis.limitingSubdiff Φ xStar`. -/
theorem zero_mem_limitingSubdiff_of_mem_clusterSet_charIndicator {F : E → ℝ} {K : Set E}
    {x : ℕ → E} {a b : ℝ} {xStar : E} (hK : IsClosed K) (hF : ContinuousOn F K)
    (h : IsKLDescentSeq (fun u ↦ (F u : EReal) + VariationalAnalysis.charIndicator K u) x a b)
    (hxStar : xStar ∈ clusterSet x) :
    xStar ∈ K ∧
      Tendsto (fun k ↦ ((F (x k) : EReal) + VariationalAnalysis.charIndicator K (x k)).toReal)
        atTop (𝓝 (F xStar)) ∧
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
        (fun u ↦ (F u : EReal) + VariationalAnalysis.charIndicator K u) xStar := by
  have hx_mem : ∀ k, x k ∈ K := fun k ↦
    by_contra fun hnk ↦ h.ne_top k (by simp [VariationalAnalysis.charIndicator_of_notMem hnk])
  have hxStar_mem : xStar ∈ K :=
    clusterSet_subset_of_eventually_mem hK (Eventually.of_forall hx_mem) hxStar
  have hstar_eq : ((F xStar : EReal) + VariationalAnalysis.charIndicator K xStar) =
      (F xStar : EReal) := by simp [VariationalAnalysis.charIndicator_of_mem hxStar_mem]
  obtain ⟨ns, hns, hx_ns⟩ := subseq_tendsto_of_neBot (mem_clusterSet_iff.mp hxStar)
  have hF_sub : Tendsto (fun j ↦ F (x (ns j))) atTop (𝓝 (F xStar)) :=
    (hF.continuousWithinAt hxStar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_ns, Eventually.of_forall fun j ↦ hx_mem (ns j)⟩)
  obtain ⟨cStar, hcStar, _⟩ := h.tendsto_obj
  have hcEq : cStar = F xStar := tendsto_nhds_unique ((hcStar.comp hns.tendsto_atTop).congr
    fun j ↦ by simp [VariationalAnalysis.charIndicator_of_mem (hx_mem (ns j))]) hF_sub
  have hfull := hcEq ▸ hcStar
  refine ⟨hxStar_mem, hfull, h.zero_mem_limitingSubdiff_of_tendsto_subseq hns hx_ns
    (by rw [hstar_eq]; exact EReal.coe_ne_bot _) (by rw [hstar_eq]; exact EReal.coe_ne_top _) ?_⟩
  rw [hstar_eq, EReal.toReal_coe]; exact hfull.comp hns.tendsto_atTop

end IsKLDescentSeq

private lemma two_step_kl_bound {Φ : E → EReal} {x : ℕ → E} {a b cStar η : ℝ} {ψ : ℝ → ℝ}
    {U : Set E} (h : IsKLDescentSeq Φ x a b)
    (hsat : VariationalAnalysis.SatisfiesSubdiffKLOn Φ U cStar η ψ) {k : ℕ} (hk : 1 ≤ k)
    (hxU : x (k + 1) ∈ U) (hf_lt : (Φ (x (k + 1))).toReal < cStar + η)
    (hf_gt : cStar < (Φ (x (k + 2))).toReal) :
    2 * ‖x (k + 2) - x (k + 1)‖ ≤
      (2 * b / a) * (ψ ((Φ (x (k + 1))).toReal - cStar) - ψ ((Φ (x (k + 2))).toReal - cStar)) +
        (1 / 2) * ‖x (k + 1) - x k‖ + (1 / 2) * ‖x k - x (k - 1)‖ := by
  set f1 := (Φ (x (k + 1))).toReal; set f2 := (Φ (x (k + 2))).toReal
  set s_next := ‖x (k + 2) - x (k + 1)‖; set s_cur := ‖x (k + 1) - x k‖
  set s_prev := ‖x k - x (k - 1)‖
  have hf2_le_f1 : f2 ≤ f1 := h.antitone_obj (Nat.le_succ (k + 1))
  have hf1_gt : cStar < f1 := hf_gt.trans_le hf2_le_f1
  obtain ⟨ξ, hξ_mem, hξ_le⟩ := h.exists_subgradient_le hk
  have hd_pos : 0 < deriv ψ (f1 - cStar) := hsat.1.deriv_pos ⟨sub_pos.mpr hf1_gt, by linarith⟩
  have h1_le : 1 ≤ deriv ψ (f1 - cStar) * (b * (s_cur + s_prev)) :=
    (hsat.2 (x (k + 1)) hxU (h.ne_bot (k + 1)) (h.ne_top (k + 1)) ⟨hf1_gt, hf_lt⟩ ξ hξ_mem).trans
      (mul_le_mul_of_nonneg_left hξ_le hd_pos.le)
  have htan : deriv ψ (f1 - cStar) * (f1 - f2) ≤ ψ (f1 - cStar) - ψ (f2 - cStar) := by
    simpa [sub_sub_sub_cancel_right] using hsat.1.mul_sub_le_sub (sub_pos.mpr hf_gt).le
      (sub_le_sub_right hf2_le_f1 cStar) (by linarith) (sub_pos.mpr hf1_gt)
  have hmul1 : deriv ψ (f1 - cStar) * (a * s_next ^ 2) ≤ ψ (f1 - cStar) - ψ (f2 - cStar) :=
    (mul_le_mul_of_nonneg_left (h.sufficient_decrease (k + 1)) hd_pos.le).trans htan
  have hb_nn : 0 ≤ b * (s_cur + s_prev) :=
    mul_nonneg h.b_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmul2 : a * s_next ^ 2 ≤ (ψ (f1 - cStar) - ψ (f2 - cStar)) * (b * (s_cur + s_prev)) := by
    calc a * s_next ^ 2
        ≤ (deriv ψ (f1 - cStar) * (b * (s_cur + s_prev))) * (a * s_next ^ 2) :=
          le_mul_of_one_le_left (mul_nonneg h.a_pos.le (sq_nonneg _)) h1_le
      _ = (deriv ψ (f1 - cStar) * (a * s_next ^ 2)) * (b * (s_cur + s_prev)) := by ring
      _ ≤ (ψ (f1 - cStar) - ψ (f2 - cStar)) * (b * (s_cur + s_prev)) :=
          mul_le_mul_of_nonneg_right hmul1 hb_nn
  let u : ℝ := (2 * b / a) * (ψ (f1 - cStar) - ψ (f2 - cStar))
  let v : ℝ := (1 / 2) * s_cur + (1 / 2) * s_prev
  have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg (by linarith [h.b_pos]) h.a_pos.le)
    (sub_nonneg.mpr (hsat.1.strictMonoOn.monotoneOn
      ⟨(sub_pos.mpr hf_gt).le, by linarith⟩ ⟨(sub_pos.mpr hf1_gt).le, by linarith⟩
      (sub_le_sub_right hf2_le_f1 cStar)))
  have hv_nn : 0 ≤ v := by dsimp [v]; positivity
  have hsq : s_next ^ 2 ≤ u * v := by
    rw [show u * v = ((ψ (f1 - cStar) - ψ (f2 - cStar)) * (b * (s_cur + s_prev))) / a by
      dsimp [u, v]; ring, le_div_iff₀ h.a_pos]; linarith
  have h4 : (2 * s_next) ^ 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have habs := abs_le_of_sq_le_sq' h4 (add_nonneg hu_nn hv_nn)
  dsimp only [u, v] at habs; linarith [habs.2]

/-- **Full-sequence two-step Kurdyka–Łojasiewicz convergence** (Attouch, Bolte, and Svaiter 2013):
in a complete real normed space, if `x` is a two-step KL descent sequence for `Φ`,
`xStar ∈ Optimization.clusterSet x`, `(Φ (x k)).toReal → (Φ xStar).toReal`, and
`VariationalAnalysis.HasLocalSubdiffKLAt Φ xStar` holds, then
`Summable (fun k ↦ ‖x (k + 1) - x k‖)`, `Tendsto x atTop (𝓝 xStar)`, and
`(0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar`. -/
theorem IsKLDescentSeq.summable_and_tendsto_of_hasLocalSubdiffKLAt [CompleteSpace E]
    {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} {xStar : E} (h : IsKLDescentSeq Φ x a b)
    (hxStar : xStar ∈ clusterSet x)
    (hlim_val : Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 (Φ xStar).toReal))
    (hkl : VariationalAnalysis.HasLocalSubdiffKLAt Φ xStar) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 xStar) ∧
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar := by
  obtain ⟨ns, hns, hx_ns⟩ := subseq_tendsto_of_neBot (mem_clusterSet_iff.mp hxStar)
  have hzero := h.zero_mem_limitingSubdiff_of_tendsto_subseq hns hx_ns hkl.1 hkl.2.1
    (hlim_val.comp hns.tendsto_atTop)
  suffices hsumm : Summable fun k ↦ ‖x (k + 1) - x k‖ from
    ⟨hsumm, tendsto_of_summable_norm_sub_of_mem_clusterSet hsumm hxStar, hzero⟩
  set f : ℕ → ℝ := fun k ↦ (Φ (x k)).toReal; set cStar : ℝ := (Φ xStar).toReal
  set s : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  have hs_nn : ∀ n, 0 ≤ s n := fun _ ↦ norm_nonneg _
  obtain ⟨c', hc', hle'⟩ := h.tendsto_obj
  have hf_ge : ∀ k, cStar ≤ f k := fun k ↦ tendsto_nhds_unique hc' hlim_val ▸ hle' k
  by_cases hex : ∃ k₁, f k₁ = cStar
  · obtain ⟨k₁, hk₁⟩ := hex
    refine summable_of_ne_finset_zero (s := Finset.range k₁) fun k hk ↦ ?_
    have hk_ge : k₁ ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    have hfk : f k = cStar := le_antisymm (hk₁ ▸ h.antitone_obj hk_ge) (hf_ge k)
    have hfk1 : f (k + 1) = cStar :=
      le_antisymm (hk₁ ▸ h.antitone_obj (hk_ge.trans (Nat.le_succ k))) (hf_ge (k + 1))
    have hdec : a * s k ^ 2 ≤ f k - f (k + 1) := h.sufficient_decrease k
    rw [hfk, hfk1, sub_self] at hdec
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hdec h.a_pos) (sq_nonneg _))
  · push Not at hex
    have hf_gt : ∀ k, cStar < f k := fun k ↦ lt_of_le_of_ne (hf_ge k) (hex k).symm
    obtain ⟨_, _, U, hU, η, ψ, hsat⟩ := hkl
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    let Δ : ℕ → ℝ := fun m ↦ ψ (f m - cStar); let T : ℕ → ℝ := fun m ↦ s m + (1 / 2) * s (m - 1)
    let idx : ℕ → ℕ := fun j ↦ ns (j + 1)
    have hge1 : ∀ j, j + 1 ≤ ns (j + 1) := fun j ↦ hns.id_le (j + 1)
    have hidx_ge1 : ∀ j, 1 ≤ idx j := fun j ↦ by have := hge1 j; dsimp [idx]; omega
    have hidx_top : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun j ↦ by have := hge1 j; dsimp [idx, id]; omega) tendsto_id
    have hprev_top : Tendsto (fun j ↦ idx j - 1) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ by have := hge1 j; dsimp [idx, id]; omega) tendsto_id
    have hsub_zero : Tendsto (fun j ↦ f (idx j) - cStar) atTop (𝓝 0) := by
      simpa using (hlim_val.comp hidx_top).sub_const cStar
    have hmem_Ico : ∀ᶠ j in atTop, f (idx j) - cStar ∈ Ico 0 η :=
      (hsub_zero.eventually (gt_mem_nhds hsat.1.eta_pos)).mono fun j hj ↦
        ⟨(sub_pos.mpr (hf_gt (idx j))).le, hj⟩
    have hΔ_zero : Tendsto (fun j ↦ Δ (idx j)) atTop (𝓝 0) := by
      rw [← hsat.1.map_zero]
      exact (hsat.1.continuousOn.continuousWithinAt ⟨le_rfl, hsat.1.eta_pos⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hsub_zero, hmem_Ico⟩)
    have hx_idx : Tendsto (fun j ↦ ‖x (idx j) - xStar‖) atTop (𝓝 0) := by
      have h0 := (hx_ns.comp (tendsto_add_atTop_nat 1)).sub_const xStar; rw [sub_self] at h0
      exact tendsto_zero_iff_norm_tendsto_zero.mp h0
    have hR_zero : Tendsto
        (fun j ↦ (2 * b / a) * Δ (idx j) + 2 * s (idx j) + s (idx j - 1) + ‖x (idx j) - xStar‖)
        atTop (𝓝 0) := by
      simpa using (((hΔ_zero.const_mul (2 * b / a)).add
        ((h.tendsto_norm_sub_zero.comp hidx_top).const_mul 2)).add
        (h.tendsto_norm_sub_zero.comp hprev_top)).add hx_idx
    obtain ⟨j₀, hj₀_R, hj₀_Ico⟩ := ((hR_zero.eventually (gt_mem_nhds hr_pos)).and hmem_Ico).exists
    set k₀ := idx j₀; have hk₀_ge1 : 1 ≤ k₀ := hidx_ge1 j₀
    have hΔ_nn : ∀ m, 0 ≤ Δ (k₀ + m) := fun m ↦ hsat.1.nonneg
      ⟨(sub_pos.mpr (hf_gt (k₀ + m))).le,
        by linarith [hj₀_Ico.2, h.antitone_obj (Nat.le_add_right k₀ m)]⟩
    have hΔ1_le : Δ (k₀ + 1) ≤ Δ k₀ := by
      have hfk1 : f (k₀ + 1) - cStar < η := by linarith [hj₀_Ico.2, h.antitone_obj (Nat.le_succ k₀)]
      exact hsat.1.strictMonoOn.monotoneOn ⟨(sub_pos.mpr (hf_gt (k₀ + 1))).le, hfk1⟩
        ⟨(sub_pos.mpr (hf_gt k₀)).le, hj₀_Ico.2⟩
        (sub_le_sub_right (h.antitone_obj (Nat.le_succ k₀)) cStar)
    have hcap : ∀ m, (∑ i ∈ Finset.range m, s (k₀ + 1 + i)) + T (k₀ + m) ≤
        (2 * b / a) * (Δ (k₀ + 1) - Δ (k₀ + m + 1)) + T k₀ →
        ∑ i ∈ Finset.range m, s (k₀ + 1 + i) ≤ (2 * b / a) * Δ k₀ + s k₀ + s (k₀ - 1) := by
      intro m hbound
      have hT_nn : 0 ≤ T (k₀ + m) := by
        dsimp only [T]; linarith [hs_nn (k₀ + m), hs_nn (k₀ + m - 1)]
      have hTk₀ : T k₀ ≤ s k₀ + s (k₀ - 1) := by dsimp only [T]; linarith [hs_nn (k₀ - 1)]
      have hnn_m1 : 0 ≤ Δ (k₀ + m + 1) := by simpa only [Nat.add_assoc] using hΔ_nn (m + 1)
      have h1 : (2 * b / a) * (Δ (k₀ + 1) - Δ (k₀ + m + 1)) ≤ (2 * b / a) * Δ k₀ :=
        mul_le_mul_of_nonneg_left (by linarith [hΔ1_le, hnn_m1])
          (div_nonneg (by linarith [h.b_pos]) h.a_pos.le)
      linarith
    have hind : ∀ m : ℕ, (∑ i ∈ Finset.range m, s (k₀ + 1 + i)) + T (k₀ + m) ≤
        (2 * b / a) * (Δ (k₀ + 1) - Δ (k₀ + m + 1)) + T k₀ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hsum_le := hcap m ih
        have hx_ball : x (k₀ + m + 1) ∈ Metric.ball xStar r := by
          rw [Metric.mem_ball, dist_eq_norm]
          linarith [norm_sub_le_sum_range_norm_sub x xStar k₀ m]
        have hraw := two_step_kl_bound h hsat (hk₀_ge1.trans (Nat.le_add_right k₀ m))
          (hball hx_ball) (by linarith [hj₀_Ico.2, h.antitone_obj (by omega : k₀ ≤ k₀ + m + 1)])
          (hf_gt (k₀ + m + 2))
        have hstep : 2 * s (k₀ + m + 1) ≤ (2 * b / a) * (Δ (k₀ + m + 1) - Δ (k₀ + m + 2)) +
            (1 / 2) * s (k₀ + m) + (1 / 2) * s (k₀ + m - 1) := by
          have hsub0 : x (k₀ + m) = x (k₀ + m - 1 + 1) := congrArg x (by omega)
          dsimp only [s, Δ, f, cStar]; rw [← hsub0]; exact hraw
        have hstep_T : s (k₀ + m + 1) + (T (k₀ + (m + 1)) - T (k₀ + m)) ≤
            (2 * b / a) * (Δ (k₀ + m + 1) - Δ (k₀ + (m + 1) + 1)) := by
          dsimp only [T]
          rw [show k₀ + (m + 1) - 1 = k₀ + m by omega, show k₀ + (m + 1) + 1 = k₀ + m + 2 by omega,
            show k₀ + (m + 1) = k₀ + m + 1 by omega]; linarith
        rw [Finset.sum_range_succ, show k₀ + 1 + m = k₀ + m + 1 by omega]; linarith
    refine (summable_nat_add_iff (k₀ + 1)).mp
      (summable_of_sum_range_le (c := (2 * b / a) * Δ k₀ + s k₀ + s (k₀ - 1))
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    simpa only [Nat.add_comm _ (k₀ + 1)] using hcap m (hind m)

/-- Full-sequence convergence corollary when `Φ` satisfies `VariationalAnalysis.IsSubdiffKLFun Φ`
and is continuous at a cluster point `xStar`. -/
theorem IsKLDescentSeq.summable_and_tendsto_of_continuousAt_of_isSubdiffKLFun [CompleteSpace E]
    {Φ : E → EReal} {x : ℕ → E} {a b : ℝ} {xStar : E} (h : IsKLDescentSeq Φ x a b)
    (hxStar : xStar ∈ clusterSet x) (hcont : ContinuousAt Φ xStar)
    (hkl : VariationalAnalysis.IsSubdiffKLFun Φ) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 xStar) ∧
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ xStar :=
  h.summable_and_tendsto_of_hasLocalSubdiffKLAt hxStar
    (h.tendsto_obj_of_mem_clusterSet_of_continuousAt hxStar hcont).2.2
    (hkl xStar ⟨0, h.zero_mem_limitingSubdiff_of_mem_clusterSet hxStar hcont⟩)

end KLDescentSeq

/-! ### Xu–Yin Block Sufficient-Decrease Primitives and Exact Quadratic Line Search -/

section BlockDecrease

/-- **Strongly convex block minimization sufficient decrease** (without differentiability): if
`g : E → ℝ` satisfies `StrongConvexOn S μ g` (`μ : ℝ`) on a normed space `E`, `x ∈ S`, `x_plus ∈ S`,
and `x_plus` minimizes `g` over `S`, then `(μ / 2) * ‖x_plus - x‖ ^ 2 ≤ g x - g x_plus`. -/
theorem strongConvexOn_sub_ge_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {μ : ℝ} {g : E → ℝ} {x x_plus : E} (hg : StrongConvexOn S μ g) (hx : x ∈ S)
    (hx_plus : x_plus ∈ S) (hmin : ∀ y ∈ S, g x_plus ≤ g y) :
    (μ / 2) * ‖x_plus - x‖ ^ 2 ≤ g x - g x_plus := by
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((μ / 2) * ‖x_plus - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 ((μ / 2) * ‖x_plus - x‖ ^ 2)) := by
    have hc : Continuous fun t : ℝ ↦ (1 - t) * ((μ / 2) * ‖x_plus - x‖ ^ 2) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hy_mem : t • x + (1 - t) • x_plus ∈ S := hg.1 hx hx_plus ht.1.le ht1 (add_sub_cancel _ _)
  have hsc := (hmin _ hy_mem).trans (hg.2 hx hx_plus ht.1.le ht1 (add_sub_cancel _ _))
  simp only [smul_eq_mul, norm_sub_rev x x_plus] at hsc
  exact le_of_mul_le_mul_left (by linarith) ht.1

/-- **Proximal block minimization sufficient decrease**: for any `g : E → ℝ`, subset `S ⊆ E`,
proximal weight `τ : ℝ`, and `x ∈ S`, if `x_plus` minimizes `y ↦ g y + (τ / 2) * ‖y - x‖ ^ 2`
over `S`, then `(τ / 2) * ‖x_plus - x‖ ^ 2 ≤ g x - g x_plus`. -/
theorem proximal_sub_ge_half_norm_sq {E : Type*} [SeminormedAddCommGroup E] {S : Set E} {τ : ℝ}
    {g : E → ℝ} {x x_plus : E} (hx : x ∈ S)
    (hmin : ∀ y ∈ S, g x_plus + (τ / 2) * ‖x_plus - x‖ ^ 2 ≤ g y + (τ / 2) * ‖y - x‖ ^ 2) :
    (τ / 2) * ‖x_plus - x‖ ^ 2 ≤ g x - g x_plus := by
  have h0 := hmin x hx
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h0
  linarith

private lemma strongConvexOn_proxLinear_surrogate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {τ : ℝ} {r : H → ℝ} (hr : ConvexOn ℝ S r) (x grad_x : H) :
    StrongConvexOn S τ (fun y ↦ ⟪grad_x, y - x⟫_ℝ + (τ / 2) * ‖y - x‖ ^ 2 + r y) := by
  rw [strongConvexOn_iff_convex]
  have haff : ConvexOn ℝ S
      (fun y ↦ ⟪grad_x, y - x⟫_ℝ + (τ / 2) * ‖y - x‖ ^ 2 - τ / 2 * ‖y‖ ^ 2) := by
    refine ⟨hr.1, fun u _ v _ a b _ _ hab ↦ ?_⟩
    have hid : ∀ z : H, ⟪grad_x, z - x⟫_ℝ + (τ / 2) * ‖z - x‖ ^ 2 - τ / 2 * ‖z‖ ^ 2 =
        ⟪grad_x, z⟫_ℝ - τ * ⟪z, x⟫_ℝ + ((τ / 2) * ‖x‖ ^ 2 - ⟪grad_x, x⟫_ℝ) := fun z ↦ by
      rw [inner_sub_right, norm_sub_sq_real]; ring
    simp only [hid, smul_eq_mul, inner_add_right, inner_smul_right, inner_add_left,
      real_inner_smul_left]
    obtain rfl := eq_sub_of_add_eq hab; linarith
  exact (haff.add hr).congr fun y _ ↦ by dsimp only [Pi.add_apply]; ring

/-- **Proximal-linear block minimization sufficient decrease** (Xu and Yin 2013): on a real inner
product space `H`, if `r : H → ℝ` is convex on `S`, `g : H → ℝ` satisfies the `L`-smooth upper
bound `g y ≤ g x + ⟪grad_x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2` on `S`, `x ∈ S`, `x_plus ∈ S`, and
`x_plus` minimizes `y ↦ ⟪grad_x, y - x⟫_ℝ + (τ / 2) * ‖y - x‖ ^ 2 + r y` over `S`, then
`((2 * τ - L) / 2) * ‖x_plus - x‖ ^ 2 ≤ (g x + r x) - (g x_plus + r x_plus)`. -/
theorem proxLinear_sub_ge_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {L τ : ℝ} {g r : H → ℝ} {x x_plus grad_x : H} (hr : ConvexOn ℝ S r)
    (hsmooth : ∀ y ∈ S, g y ≤ g x + ⟪grad_x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2)
    (hx : x ∈ S) (hx_plus : x_plus ∈ S)
    (hmin : ∀ y ∈ S, ⟪grad_x, x_plus - x⟫_ℝ + (τ / 2) * ‖x_plus - x‖ ^ 2 + r x_plus ≤
      ⟪grad_x, y - x⟫_ℝ + (τ / 2) * ‖y - x‖ ^ 2 + r y) :
    ((2 * τ - L) / 2) * ‖x_plus - x‖ ^ 2 ≤ (g x + r x) - (g x_plus + r x_plus) := by
  have hsc := strongConvexOn_sub_ge_half_norm_sq
    (strongConvexOn_proxLinear_surrogate hr x grad_x) hx hx_plus hmin
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, zero_add] at hsc
  linarith [hsmooth x_plus hx_plus]

/-- Proximal-linear sufficient decrease at the canonical stepsize `τ = L`:
`(L / 2) * ‖x_plus - x‖ ^ 2 ≤ (g x + r x) - (g x_plus + r x_plus)`. -/
theorem proxLinear_sub_ge_half_norm_sq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {L : ℝ} {g r : H → ℝ} {x x_plus grad_x : H}
    (hr : ConvexOn ℝ S r)
    (hsmooth : ∀ y ∈ S, g y ≤ g x + ⟪grad_x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2)
    (hx : x ∈ S) (hx_plus : x_plus ∈ S)
    (hmin : ∀ y ∈ S, ⟪grad_x, x_plus - x⟫_ℝ + (L / 2) * ‖x_plus - x‖ ^ 2 + r x_plus ≤
      ⟪grad_x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + r y) :
    (L / 2) * ‖x_plus - x‖ ^ 2 ≤ (g x + r x) - (g x_plus + r x_plus) := by
  simpa [show (2 * L - L) / 2 = L / 2 by ring] using
    proxLinear_sub_ge_half_norm_sq hr hsmooth hx hx_plus hmin

/-- Exact one-dimensional quadratic line-search step size `α / q` minimizing
`t ↦ c₀ - t * α + (t ^ 2 / 2) * q` when `0 < q`. -/
noncomputable def exactQuadLineSearchStep (α q : ℝ) : ℝ := α / q

/-- Definitional unfolding of `Optimization.exactQuadLineSearchStep`. -/
theorem exactQuadLineSearchStep_def (α q : ℝ) : exactQuadLineSearchStep α q = α / q := by
  delta exactQuadLineSearchStep; rfl

@[simp, grind =]
theorem exactQuadLineSearchStep_apply (α q : ℝ) : exactQuadLineSearchStep α q = α / q := by
  delta exactQuadLineSearchStep; rfl

/-- Global optimality of `Optimization.exactQuadLineSearchStep α q` for the one-dimensional
quadratic `t ↦ c₀ - t * α + (t ^ 2 / 2) * q` whenever `0 < q`. -/
theorem exactQuadLineSearchStep_le {c₀ α q : ℝ} (hq : 0 < q) (t : ℝ) :
    c₀ - exactQuadLineSearchStep α q * α + (exactQuadLineSearchStep α q ^ 2 / 2) * q ≤
      c₀ - t * α + (t ^ 2 / 2) * q := by
  rw [exactQuadLineSearchStep_apply]
  have hdiff : (c₀ - t * α + (t ^ 2 / 2) * q) - (c₀ - (α / q) * α + ((α / q) ^ 2 / 2) * q) =
      (q / 2) * (t - α / q) ^ 2 := by field_simp [hq.ne']; ring
  linarith [mul_nonneg (half_pos hq).le (sq_nonneg (t - α / q))]

/-- **Exact quadratic steepest-descent block decrease**: if `0 < μ`, `d ≠ 0`, and
`μ * ‖d‖ ^ 2 ≤ q ≤ L * ‖d‖ ^ 2`, then `0 < q`, `0 < L`, and for
`tStar := exactQuadLineSearchStep (‖d‖ ^ 2) q` and `x_plus := x - tStar • d`, the quadratic
decrease `‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q` equals both `‖d‖ ^ 4 / (2 * q)` and
`(q / 2) * tStar ^ 2`, and dominates both `(μ / 2) * ‖x_plus - x‖ ^ 2` and
`(1 / (2 * L)) * ‖d‖ ^ 2`. -/
theorem exactQuadLineSearch_decrease {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ L q : ℝ} {x d : E} (hμ : 0 < μ) (hd : d ≠ 0) (hq_lo : μ * ‖d‖ ^ 2 ≤ q)
    (hq_hi : q ≤ L * ‖d‖ ^ 2) :
    let tStar : ℝ := exactQuadLineSearchStep (‖d‖ ^ 2) q
    let x_plus : E := x - tStar • d
    0 < q ∧ 0 < L ∧
      ‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q = ‖d‖ ^ 4 / (2 * q) ∧
      ‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q = (q / 2) * tStar ^ 2 ∧
      (μ / 2) * ‖x_plus - x‖ ^ 2 ≤ ‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q ∧
      (1 / (2 * L)) * ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q := by
  have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hq : 0 < q := (mul_pos hμ hd_sq).trans_le hq_lo
  have hL : 0 < L := pos_of_mul_pos_left (hq.trans_le hq_hi) hd_sq.le
  dsimp only
  set tStar : ℝ := exactQuadLineSearchStep (‖d‖ ^ 2) q
  have ht : tStar = ‖d‖ ^ 2 / q := rfl
  have heq1 : ‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q = ‖d‖ ^ 4 / (2 * q) := by
    rw [ht]; field_simp [hq.ne']; ring
  have heq2 : ‖d‖ ^ 2 * tStar - (tStar ^ 2 / 2) * q = (q / 2) * tStar ^ 2 := by
    rw [ht]; field_simp [hq.ne']; ring
  have hstep_norm : ‖(x - tStar • d) - x‖ ^ 2 = tStar ^ 2 * ‖d‖ ^ 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hq, hL, heq1, heq2, ?_, ?_⟩
  · rw [heq2, hstep_norm]; nlinarith [sq_nonneg tStar]
  · rw [heq1, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end BlockDecrease

/-! ### Concrete Benchmark and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma norm_toSpanSingleton_real (c : ℝ) :
    ‖ContinuousLinearMap.toSpanSingleton ℝ c‖ = |c| :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun _ ↦ by
    simp [Real.norm_eq_abs, mul_comm]) (by simp [Real.norm_eq_abs])

private lemma limitingSubdiff_coe_of_eventuallyEq_deriv {g h h' : ℝ → ℝ} {u : ℝ}
    (heq : g =ᶠ[𝓝 u] h) (hh : ∀ y, HasDerivAt h (h' y) y) (hc : Continuous h') :
    VariationalAnalysis.limitingSubdiff (fun z : ℝ ↦ (g z : EReal)) u =
      {ContinuousLinearMap.toSpanSingleton ℝ (h' u)} := by
  have hev_hd : ∀ᶠ y in 𝓝 u, HasDerivAt g (h' y) y :=
    heq.eventually_nhds.mono fun y hy ↦ (hh y).congr_of_eventuallyEq hy
  have hg_u := hev_hd.self_of_nhds.hasFDerivAt
  have hdiff : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ g y := hev_hd.mono fun _ hy ↦ hy.differentiableAt
  have hfderiv_eq : fderiv ℝ g =ᶠ[𝓝 u] fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (h' y) :=
    hev_hd.mono fun _ hy ↦ hy.hasFDerivAt.fderiv
  have hsub_span : ∀ a b : ℝ,
      ContinuousLinearMap.toSpanSingleton ℝ a - ContinuousLinearMap.toSpanSingleton ℝ b =
        ContinuousLinearMap.toSpanSingleton ℝ (a - b) := fun _ _ ↦ by ext; simp
  have hcont_span : Continuous fun c : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ c :=
    continuous_iff_continuousAt.mpr fun _ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
      (Metric.tendsto_nhds.mp tendsto_id ε hε).mono fun _ hd ↦ by
        rwa [dist_eq_norm, hsub_span, norm_toSpanSingleton_real, ← Real.dist_eq]
  have hcont := ((hcont_span.comp hc).continuousAt).congr hfderiv_eq.symm
  ext ξ
  have hfun : (fun z : ℝ ↦ (g z : EReal)) =
      fun z ↦ VariationalAnalysis.charIndicator (Set.univ : Set ℝ) z + (g z : EReal) := by
    ext; simp
  rw [hfun, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt hg_u hdiff hcont,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (Set.mem_univ u),
    VariationalAnalysis.limitingNormalCone_eq_singleton_zero_of_isOpen isOpen_univ
      (Set.mem_univ u),
    Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]

private lemma abs_pow_three_subdiff_eq {u : ℝ} (hu : u ≠ 0) :
    ∃ ξ₀ : ℝ →L[ℝ] ℝ,
      VariationalAnalysis.limitingSubdiff (fun z : ℝ ↦ ((|z| ^ 3 : ℝ) : EReal)) u = {ξ₀} ∧
        ‖ξ₀‖ = 3 * |u| ^ 2 := by
  let s : ℝ := if u < 0 then -1 else 1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have heq : (fun z : ℝ ↦ |z| ^ 3) =ᶠ[𝓝 u] fun z : ℝ ↦ s * z ^ 3 := by
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · filter_upwards [Iio_mem_nhds hlt] with z hz; simp [s, hlt, abs_of_neg hz]; ring
    · exact absurd rfl hu
    · filter_upwards [Ioi_mem_nhds hgt] with z hz; simp [s, not_lt_of_gt hgt, abs_of_pos hz]
  have hh : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ s * z ^ 3) (s * (3 * y ^ 2)) y := fun y ↦
    ((hasDerivAt_pow 3 y).const_mul s).congr_deriv (by ring)
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ (s * (3 * u ^ 2)),
    limitingSubdiff_coe_of_eventuallyEq_deriv heq hh (by continuity), ?_⟩
  rw [norm_toSpanSingleton_real, abs_mul, hs_abs, one_mul, abs_of_nonneg (by positivity), sq_abs]

private lemma hasLocalSubdiffKLAt_abs_pow_three_zero :
    VariationalAnalysis.HasLocalSubdiffKLAt (fun z : ℝ ↦ ((|z| ^ 3 : ℝ) : EReal)) 0 := by
  refine ⟨by simp, by simp, Set.univ, Filter.univ_mem, 1,
    TauCeti.lojasiewiczProfile (1 / 3) (2 / 3),
    TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one (by norm_num)
      ⟨by norm_num, by norm_num⟩, fun u _ _ _ hmem ξ hξ ↦ ?_⟩
  simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, EReal.coe_zero,
    EReal.toReal_zero, EReal.toReal_coe, sub_zero] at hmem ⊢
  have hu_pos : 0 < |u| := by
    by_contra hle; push Not at hle
    linarith [hmem.1, show |u| ^ 3 = 0 by rw [le_antisymm hle (abs_nonneg u)]; norm_num]
  obtain ⟨ξ₀, hsub_eq, hnorm_eq⟩ := abs_pow_three_subdiff_eq (abs_pos.mp hu_pos)
  rw [hsub_eq, Set.mem_singleton_iff] at hξ
  rw [hξ, hnorm_eq, TauCeti.deriv_lojasiewiczProfile (by norm_num) hmem.1]
  have hrpow : (|u| ^ 3) ^ (-2 / 3 : ℝ) * |u| ^ 2 = 1 := by
    rw [← Real.rpow_natCast |u| 3, ← Real.rpow_mul hu_pos.le,
      show ((3 : ℕ) : ℝ) * (-2 / 3 : ℝ) = -2 by norm_num, ← Real.rpow_natCast |u| 2,
      ← Real.rpow_add hu_pos, show (-2 : ℝ) + ((2 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero]
  linarith

/-- Concrete positive benchmark on `ℝ`: for `Φ(u) = |u| ^ 3` and the harmonic trajectory
`x k = 1 / (k + 1)`, `IsKLDescentSeq Φ x 3 3` and `VariationalAnalysis.HasLocalSubdiffKLAt Φ 0`
both hold, yielding summable steps, convergence `x k → 0`, and `0 ∈ limitingSubdiff Φ 0`. -/
theorem exists_klDescentSeq_harmonic_witness :
    let Φ : ℝ → EReal := fun z ↦ ((|z| ^ 3 : ℝ) : EReal)
    let x : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    IsKLDescentSeq Φ x 3 3 ∧ VariationalAnalysis.HasLocalSubdiffKLAt Φ 0 ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 0) ∧
      (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ 0 := by
  let Φ : ℝ → EReal := fun z ↦ ((|z| ^ 3 : ℝ) : EReal)
  let x : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    dsimp only [x]
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring, Real.norm_eq_abs,
      show (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 1) =
        -(1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) by field_simp; ring,
      abs_neg, abs_of_pos (div_pos zero_lt_one (mul_pos hk1 hk2))]
  have hseq : IsKLDescentSeq Φ x 3 3 := by
    refine ⟨by norm_num, by norm_num, fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      ⟨0, by rintro _ ⟨k, rfl⟩; simp only [Φ, EReal.toReal_coe]; exact pow_nonneg (abs_nonneg _) 3⟩,
      fun k ↦ ?_, fun k _ ↦ ?_⟩
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      simp only [Φ, EReal.toReal_coe, hstep k]; dsimp only [x]
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
        abs_of_pos (div_pos zero_lt_one hk1), abs_of_pos (div_pos zero_lt_one hk2)]
      have hden : 0 < ((k : ℝ) + 1) ^ 3 * ((k : ℝ) + 2) ^ 3 := by positivity
      rw [div_pow, div_pow, div_pow, one_pow,
        div_sub_div _ _ (pow_ne_zero 3 hk1.ne') (pow_ne_zero 3 hk2.ne'),
        show 3 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2) =
          (3 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) / (((k : ℝ) + 1) ^ 3 * ((k : ℝ) + 2) ^ 3) by
            field_simp,
        div_le_div_iff_of_pos_right hden]
      nlinarith
    · have hxk1_pos : 0 < x (k + 1) := by
        dsimp [x]; rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]; positivity
      obtain ⟨ξ₀, hsub_eq, hnorm_eq⟩ := abs_pow_three_subdiff_eq hxk1_pos.ne'
      refine ⟨ξ₀, hsub_eq ▸ Set.mem_singleton _, ?_⟩
      rw [hnorm_eq, abs_of_pos hxk1_pos, hstep k]; dsimp only [x]
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      have hle1 : 3 * (1 / ((k : ℝ) + 2)) ^ 2 ≤ 3 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        rw [div_pow, one_pow, mul_div_assoc', mul_div_assoc', mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith [norm_nonneg (x k - x (k - 1))]
  have hx0_cluster : (0 : ℝ) ∈ clusterSet x := by
    rw [clusterSet_harmonic_eq_singleton]; exact Set.mem_singleton 0
  have hcont0 : ContinuousAt Φ 0 :=
    continuous_coe_real_ereal.continuousAt.comp ((continuous_abs.pow 3).continuousAt)
  obtain ⟨hsumm, hlim, hzero⟩ := hseq.summable_and_tendsto_of_hasLocalSubdiffKLAt hx0_cluster
    (hseq.tendsto_obj_of_mem_clusterSet_of_continuousAt hx0_cluster hcont0).2.2
    hasLocalSubdiffKLAt_abs_pow_three_zero
  exact ⟨hseq, hasLocalSubdiffKLAt_abs_pow_three_zero, hsumm, hlim, hzero⟩

/-- **Sharpness witness on `ℝ`**: the bounded trajectory `x k = sin (log (k + 1)) ∈ [-1, 1]` has
vanishing step norms `‖x (k + 1) - x k‖ → 0`, yet its cluster set is the full continuum `[-1, 1]`,
its step norms are not summable, `x` does not converge, and `x` cannot be a two-step KL descent
sequence for any objective `Φ` continuous at `0` with `VariationalAnalysis.HasLocalSubdiffKLAt Φ 0`.
-/
theorem sin_log_clusterSet_kl_sharpness_witness :
    let x : ℕ → ℝ := fun k ↦ Real.sin (Real.log ((k : ℝ) + 1))
    (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) ∧ Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      clusterSet x = Set.Icc (-1 : ℝ) 1 ∧ ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (¬ ∃ xStar : ℝ, Tendsto x atTop (𝓝 xStar)) ∧
      ∀ (Φ : ℝ → EReal) (a b : ℝ), ContinuousAt Φ 0 →
        VariationalAnalysis.HasLocalSubdiffKLAt Φ 0 → ¬ IsKLDescentSeq Φ x a b := by
  let x : ℕ → ℝ := fun k ↦ Real.sin (Real.log ((k : ℝ) + 1))
  have hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa only [← dist_eq_norm] using tendsto_dist_succ_sin_log_zero
  have hnot_conv : ¬ ∃ xStar : ℝ, Tendsto x atTop (𝓝 xStar) := by
    rintro ⟨xStar, hx⟩
    have hsing := clusterSet_eq_singleton_of_tendsto hx
    rw [clusterSet_sin_log_eq_Icc] at hsing
    have heq1 : (-1 : ℝ) = xStar := Set.mem_singleton_iff.mp (hsing ▸ ⟨le_rfl, by norm_num⟩)
    have heq2 : (1 : ℝ) = xStar := Set.mem_singleton_iff.mp (hsing ▸ ⟨by norm_num, le_rfl⟩)
    linarith
  have h0_mem : (0 : ℝ) ∈ clusterSet x := by rw [clusterSet_sin_log_eq_Icc]; norm_num
  have hnot_summ : ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) := fun hsumm ↦
    hnot_conv ⟨0, tendsto_of_summable_norm_sub_of_mem_clusterSet hsumm h0_mem⟩
  refine ⟨fun _ ↦ Real.sin_mem_Icc _, hstep, clusterSet_sin_log_eq_Icc, hnot_summ, hnot_conv,
    fun Φ a b hcont hkl hseq ↦ hnot_summ
      (hseq.summable_and_tendsto_of_hasLocalSubdiffKLAt h0_mem
        (hseq.tendsto_obj_of_mem_clusterSet_of_continuousAt h0_mem hcont).2.2 hkl).1⟩

end Witnesses

end Optimization
