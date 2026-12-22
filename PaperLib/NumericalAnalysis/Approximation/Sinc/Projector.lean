module

public import PaperLib.Analysis.IntegralEquation.NystromPerturbation
public import PaperLib.NumericalAnalysis.Approximation.Sinc.Basis

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Generalized Boundary-Corrected Sinc Projectors and Pulled-Back Indefinite Bases

This module constructs boundary-corrected generalized Sinc cardinal interpolation bases and
projectors together with pulled-back Sinc indefinite integration bases on compact intervals
$[a, b]$ over an arbitrary scalar field `𝕜` (`[RCLike 𝕜]`):

1. **Boundary-corrected generalized Sinc cardinal bases and projectors** (`Sinc.genSincNode`,
   `Sinc.genSincBasis`, `Sinc.genSincProjectorCLM`,
   `Sinc.exists_opNorm_genSincProjectorCLM_le_log`): given a continuous conformal bijection
   `ψ : ℝ → (a, b)` with inverse `ψInv` tending to `atBot` at `a⁺` and `atTop` at `b⁻`, builds
   continuous Kronecker-delta cardinal bases and compact idempotent projectors on
   `C(Set.Icc a b, 𝕜)` via `IntegralEquation.cardinalProjectorCLM`, proves endpoint and interior
   boundary-corrected evaluation formulas, and establishes universal $O(\log(N + 1))$
   operator-norm stability via `Sinc.exists_sum_abs_basis_le_log`.
2. **Pulled-back Sinc indefinite integration basis** (`Sinc.pulledIndefSincC`,
   `Sinc.pulledIndefSincC_apply_left`, `Sinc.pulledIndefSincC_apply_right`,
   `Sinc.pulledIndefSincC_apply_Ioo`, `Sinc.pulledIndefSincC_node`,
   `Sinc.norm_pulledIndefSincC_le`): extends `t ↦ (Sinc.indefBasis j h (ψInv t) : 𝕜)` continuously
   from `Set.Ioo a b` to `Set.Icc a b` with boundary values `0` at `a` and `(h : 𝕜)` at `b`,
   proves nodal evaluation at `Sinc.genSincNode`, and bounds its supremum norm by `(11 / 10) * h`.
3. **Hyperbolic tangent conformal map** (`Sinc.tanh_genSinc_hypotheses`): verifies all bijection
   and endpoint-limit hypotheses on `[-1, 1]` for `ψ(x) = Real.tanh x` and
   `ψInv(t) = (1 / 2) * Real.log ((1 + t) / (1 - t))`.

## Main declarations

* `Sinc.genSincNode`, `Sinc.genSincNode_def`, `Sinc.genSincNode_val`: collocation nodes
  `t_i = ψ(i h) ∈ [a, b]` indexed by `Finset.Icc (-(N : ℤ)) N`.
* `Sinc.genSincBasis`, `Sinc.genSincBasis_node`, `Sinc.genSincBasis_apply_left`,
  `Sinc.genSincBasis_apply_right`, `Sinc.genSincBasis_apply_Ioo`: boundary-corrected generalized
  Sinc cardinal basis on `C(Set.Icc a b, 𝕜)` and its nodal/pointwise evaluations.
* `Sinc.genSincProjectorCLM`, `Sinc.genSincProjectorCLM_def`, `Sinc.genSincProjectorCLM_node`,
  `Sinc.isCompactOperator_genSincProjectorCLM`, `Sinc.genSincProjectorCLM_comp_self`,
  `Sinc.cardinalExpand_genSincBasis_apply_left`, `Sinc.cardinalExpand_genSincBasis_apply_right`,
  `Sinc.cardinalExpand_genSincBasis_apply_Ioo`, `Sinc.genSincProjectorCLM_apply_left`,
  `Sinc.genSincProjectorCLM_apply_right`, `Sinc.genSincProjectorCLM_apply_Ioo`,
  `Sinc.exists_opNorm_genSincProjectorCLM_le_log`: generalized Sinc cardinal projector,
  compactness, idempotence, boundary-corrected evaluation formulas, and universal logarithmic
  operator-norm bound.
* `Sinc.pulledIndefSincC`, `Sinc.pulledIndefSincC_def`, `Sinc.pulledIndefSincC_apply_left`,
  `Sinc.pulledIndefSincC_apply_right`, `Sinc.pulledIndefSincC_apply_Ioo`,
  `Sinc.pulledIndefSincC_node`, `Sinc.norm_pulledIndefSincC_le`: continuous pulled-back Sinc
  indefinite integration basis on `C(Set.Icc a b, 𝕜)`, boundary/interior/nodal evaluations, and
  `(11 / 10) * h` supremum-norm bound.
* `Sinc.tanh_genSinc_hypotheses`: explicit realization on `[-1, 1]` via `Real.tanh`.

## References

* Tomoaki Okayama, *Improvement of Sinc-collocation methods for Volterra-Fredholm integral
  equations of the second kind and their theoretical analysis*, arXiv:2503.11569 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sinc

open Filter Set
open scoped Topology

/-! ### Section 1: Continuous inverse regularity and pulled-back Sinc helpers -/

private lemma continuousOn_psiInv_Ioo {a b : ℝ} {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b) (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t)
    (hleft : ∀ x : ℝ, ψInv (ψ x) = x) : ContinuousOn ψInv (Ioo a b) := by
  have hmono_or := hψ_cont.strictMono_of_inj (Function.LeftInverse.injective hleft)
  have hsurj : ψInv '' Ioo a b = univ := by
    ext x; simp only [mem_image, mem_univ, iff_true]; exact ⟨ψ x, hψ_mem x, hleft x⟩
  intro t ht
  rcases hmono_or with hmono | hanti
  · have hinv_mono : StrictMonoOn ψInv (Ioo a b) := fun s hs u hu hsu ↦ by
      by_contra hle; push Not at hle
      have hge := hmono.monotone hle; rw [hright s hs, hright u hu] at hge; linarith
    exact (hinv_mono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds ht)
      (by rw [hsurj]; exact univ_mem)).continuousWithinAt
  · have hinv_mono : StrictMonoOn (fun s ↦ -ψInv s) (Ioo a b) := fun s hs u hu hsu ↦ by
      simp only [neg_lt_neg_iff]; by_contra hle; push Not at hle
      have hge := hanti.antitone hle; rw [hright s hs, hright u hu] at hge; linarith
    have himg : (fun s ↦ -ψInv s) '' Ioo a b = univ := by
      ext x; simp only [mem_image, mem_univ, iff_true]
      exact ⟨ψ (-x), hψ_mem (-x), by rw [hleft, neg_neg]⟩
    have hc : ContinuousAt (fun s ↦ -ψInv s) t :=
      hinv_mono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds ht)
        (by rw [himg]; exact univ_mem)
    have hneg : -(fun s ↦ -ψInv s) = ψInv := by ext s; simp
    rw [← hneg]
    exact hc.neg.continuousWithinAt

private def pulledSincRaw (a b : ℝ) (ψInv : ℝ → ℝ) (k : ℤ) (h : ℝ) (t : Icc a b) : ℝ :=
  if (t : ℝ) ∈ Ioo a b then basis k h (ψInv t) else 0

private lemma continuous_pulledSincRaw {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (k : ℤ) {h : ℝ} (hh : 0 < h) : Continuous (pulledSincRaw a b ψInv k h) := by
  have hinv_cont := continuousOn_psiInv_Ioo hψ_cont hψ_mem hright hleft
  rw [continuous_iff_continuousAt]; intro ⟨t, ht⟩
  rcases eq_or_lt_of_le ht.1 with hta_eq | hta
  · have hval : pulledSincRaw a b ψInv k h ⟨t, ht⟩ = 0 := by simp [pulledSincRaw, hta_eq]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]; intro ε hε
    have hlim0 := (tendsto_basis_atBot hh.ne' k).comp hlim_a
    rw [Metric.tendsto_nhds] at hlim0
    obtain ⟨U, hU_open, haU, hU_sub⟩ := mem_nhdsWithin.mp (hlim0 ε hε)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open a haU
    filter_upwards [Metric.ball_mem_nhds (⟨t, ht⟩ : Icc a b) (lt_min hδ_pos (sub_pos.mpr hab))]
      with ⟨s, hs⟩ hs_ball
    have hs_dist : dist s a < min δ (b - a) := by
      simpa [Subtype.dist_eq, hta_eq] using Metric.mem_ball.mp hs_ball
    rcases eq_or_lt_of_le hs.1 with hsa_eq | hsa
    · simpa [pulledSincRaw, hsa_eq] using hε
    · have hsb : s < b := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsa)] at hs_dist
        linarith [min_le_right δ (b - a)]
      simpa [pulledSincRaw, mem_Ioo.mpr ⟨hsa, hsb⟩] using
        hU_sub ⟨hball (hs_dist.trans_le (min_le_left _ _)), hsa⟩
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hval : pulledSincRaw a b ψInv k h ⟨t, ht⟩ = 0 := by simp [pulledSincRaw, htb_eq]
      rw [ContinuousAt, hval, Metric.tendsto_nhds]; intro ε hε
      have hlim0 := (tendsto_basis_atTop hh.ne' k).comp hlim_b
      rw [Metric.tendsto_nhds] at hlim0
      obtain ⟨U, hU_open, hbU, hU_sub⟩ := mem_nhdsWithin.mp (hlim0 ε hε)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open b hbU
      filter_upwards [Metric.ball_mem_nhds (⟨t, ht⟩ : Icc a b) (lt_min hδ_pos (sub_pos.mpr hab))]
        with ⟨s, hs⟩ hs_ball
      have hs_dist : dist s b < min δ (b - a) := by
        simpa [Subtype.dist_eq, htb_eq] using Metric.mem_ball.mp hs_ball
      rcases eq_or_lt_of_le hs.2 with hsb_eq | hsb
      · simpa [pulledSincRaw, hsb_eq] using hε
      · have hsa : a < s := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)] at hs_dist
          linarith [min_le_right δ (b - a)]
        simpa [pulledSincRaw, mem_Ioo.mpr ⟨hsa, hsb⟩] using
          hU_sub ⟨hball (hs_dist.trans_le (min_le_left _ _)), hsb⟩
    · have ht_ioo : t ∈ Ioo a b := ⟨hta, htb⟩
      have hcont_at : ContinuousAt (fun s : ℝ ↦ basis k h (ψInv s)) t :=
        ((continuous_basis k h).continuousAt).comp
          ((hinv_cont t ht_ioo).continuousAt (isOpen_Ioo.mem_nhds ht_ioo))
      have hcomp : ContinuousAt ((fun s : ℝ ↦ basis k h (ψInv s)) ∘ Subtype.val)
          (⟨t, ht⟩ : Icc a b) :=
        ContinuousAt.comp hcont_at continuous_subtypeVal.continuousAt
      refine hcomp.congr ?_
      filter_upwards [(isOpen_Ioo.preimage continuous_subtypeVal).mem_nhds ht_ioo] with s hs
      rcases hs with ⟨hs1, hs2⟩
      simp [pulledSincRaw, hs1, hs2]

private def pulledSincC (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (k : ℤ) {h : ℝ} (hh : 0 < h) : C(Icc a b, 𝕜) :=
  ⟨fun t ↦ (pulledSincRaw a b ψInv k h t : 𝕜),
    RCLike.continuous_ofReal.comp
      (continuous_pulledSincRaw hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh)⟩

private def omegaLeftC (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) : C(Icc a b, 𝕜) :=
  ⟨fun t ↦ (((b - (t : ℝ)) / (b - a) : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp
      ((continuous_const.sub continuous_subtypeVal).div_const (b - a))⟩

private def omegaRightC (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) : C(Icc a b, 𝕜) :=
  ⟨fun t ↦ ((((t : ℝ) - a) / (b - a) : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp
      ((continuous_subtypeVal.sub continuous_const).div_const (b - a))⟩

/-! ### Section 2: Boundary-corrected generalized Sinc cardinal basis and projector -/

/-- Collocation nodes `t_i = ψ(i h) ∈ [a, b]` for generalized Sinc cardinal interpolation indexed
by `Finset.Icc (-(N : ℤ)) N`. -/
def genSincNode {a b : ℝ} {ψ : ℝ → ℝ} (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b) (N : ℕ) (h : ℝ)
    (i : Finset.Icc (-(N : ℤ)) N) : Icc a b :=
  ⟨ψ ((i : ℤ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩

/-- Definitional unfolding of `Sinc.genSincNode`. -/
theorem genSincNode_def {a b : ℝ} {ψ : ℝ → ℝ} (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b) (N : ℕ) (h : ℝ)
    (i : Finset.Icc (-(N : ℤ)) N) :
    genSincNode hψ_mem N h i = ⟨ψ ((i : ℤ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ := by
  unfold genSincNode; rfl

/-- Underlying real coordinate of `Sinc.genSincNode`. -/
@[simp, grind =]
theorem genSincNode_val {a b : ℝ} {ψ : ℝ → ℝ} (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b) (N : ℕ) (h : ℝ)
    (i : Finset.Icc (-(N : ℤ)) N) :
    ((genSincNode hψ_mem N h i : Icc a b) : ℝ) = ψ ((i : ℤ) * h) := by
  rw [genSincNode_def]

/-- Boundary-corrected continuous generalized Sinc cardinal basis on `C(Set.Icc a b, 𝕜)` indexed by
`Finset.Icc (-(N : ℤ)) N`. For interior indices `j ∉ {-N, N}`, it is the pulled-back Sinc cardinal
function `t ↦ S(j, h)(ψ⁻¹(t))` extended continuously by `0` at `a` and `b`; for `j = -N` and
`j = N`, affine endpoint corrections are added so that nodal Kronecker exactness holds at every
`genSincNode` while reproducing endpoint values at `a` and `b`. -/
def genSincBasis (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) : C(Icc a b, 𝕜) :=
  let S : ℤ → C(Icc a b, 𝕜) :=
    fun k ↦ pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh
  let corrL : C(Icc a b, 𝕜) :=
    omegaLeftC 𝕜 a b -
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) • S k
  let corrR : C(Icc a b, 𝕜) :=
    omegaRightC 𝕜 a b -
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) • S k
  S (j : ℤ) + (if (j : ℤ) = -(N : ℤ) then corrL else 0) +
    (if (j : ℤ) = (N : ℤ) then corrR else 0)

/-- Kronecker delta property of `Sinc.genSincBasis` at the collocation nodes `Sinc.genSincNode`. -/
theorem genSincBasis_node (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh j
        (genSincNode hψ_mem N h i) = if i = j then 1 else 0 := by
  have hS_node : ∀ k : ℤ,
      pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh
        (genSincNode hψ_mem N h i) = if (i : ℤ) = k then 1 else 0 := fun k ↦ by
    simp only [pulledSincC, pulledSincRaw, ContinuousMap.coe_mk, genSincNode_val, hψ_mem,
      ↓reduceIte, hleft, basis_node hh.ne']
    split_ifs <;> simp
  have hcorrL : (omegaLeftC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) •
        pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh)
      (genSincNode hψ_mem N h i) = 0 := by
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, hS_node, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, i.property, ↓reduceIte, omegaLeftC, ContinuousMap.coe_mk, genSincNode_val,
      sub_self]
  have hcorrR : (omegaRightC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) •
        pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh)
      (genSincNode hψ_mem N h i) = 0 := by
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, hS_node, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, i.property, ↓reduceIte, omegaRightC, ContinuousMap.coe_mk, genSincNode_val,
      sub_self]
  dsimp only [genSincBasis]
  rw [add_apply, add_apply, hS_node]
  have hL0 : (if (j : ℤ) = -(N : ℤ) then
      omegaLeftC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) •
          pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh else 0)
      (genSincNode hψ_mem N h i) = 0 := by
    by_cases hj : (j : ℤ) = -(N : ℤ)
    · simp only [hj, ↓reduceIte]; exact hcorrL
    · simp only [hj, ↓reduceIte]; rfl
  have hR0 : (if (j : ℤ) = (N : ℤ) then
      omegaRightC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) •
          pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh else 0)
      (genSincNode hψ_mem N h i) = 0 := by
    by_cases hj : (j : ℤ) = (N : ℤ)
    · simp only [hj, ↓reduceIte]; exact hcorrR
    · simp only [hj, ↓reduceIte]; rfl
  rw [hL0, hR0, add_zero, add_zero]
  by_cases hij : i = j
  · simp [hij]
  · have : (i : ℤ) ≠ (j : ℤ) := fun h' ↦ hij (Subtype.ext h')
    simp [hij, this]

/-- Left-endpoint value of `Sinc.genSincBasis`: at `t = a`, only the `j = -N` basis element is
nonzero (equal to `1`). -/
theorem genSincBasis_apply_left (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) :
    genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh j ⟨a, le_rfl, hab.le⟩ =
      if j = ⟨-(N : ℤ), by simp⟩ then 1 else 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [genSincBasis]; rw [add_apply, add_apply]
  have hS0 : ∀ k : ℤ, pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh
      ⟨a, le_rfl, hab.le⟩ = 0 := fun k ↦ by simp [pulledSincC, pulledSincRaw]
  have hL : (if (j : ℤ) = -(N : ℤ) then
      omegaLeftC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) •
          pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh else 0)
      ⟨a, le_rfl, hab.le⟩ = if j = ⟨-(N : ℤ), by simp⟩ then 1 else 0 := by
    by_cases hj : (j : ℤ) = -(N : ℤ)
    · have hj' : j = ⟨-(N : ℤ), by simp⟩ := Subtype.ext hj
      simp only [hj', ↓reduceIte, sub_apply, omegaLeftC, ContinuousMap.coe_mk,
        div_self hba, map_one, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        hS0, smul_zero, Finset.sum_const_zero, sub_zero]
    · have hj' : j ≠ ⟨-(N : ℤ), by simp⟩ := fun h' ↦ hj (congrArg Subtype.val h')
      simp [hj, hj']
  have hR : (if (j : ℤ) = (N : ℤ) then
      omegaRightC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) •
          pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh else 0)
      ⟨a, le_rfl, hab.le⟩ = 0 := by split_ifs <;> simp [omegaRightC, hS0]
  rw [hS0, hL, hR, zero_add, add_zero]

/-- Right-endpoint value of `Sinc.genSincBasis`: at `t = b`, only the `j = N` basis element is
nonzero (equal to `1`). -/
theorem genSincBasis_apply_right (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) :
    genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh j ⟨b, hab.le, le_rfl⟩ =
      if j = ⟨(N : ℤ), by simp⟩ then 1 else 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [genSincBasis]; rw [add_apply, add_apply]
  have hS0 : ∀ k : ℤ, pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh
      ⟨b, hab.le, le_rfl⟩ = 0 := fun k ↦ by simp [pulledSincC, pulledSincRaw]
  have hL : (if (j : ℤ) = -(N : ℤ) then
      omegaLeftC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) •
          pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh else 0)
      ⟨b, hab.le, le_rfl⟩ = 0 := by split_ifs <;> simp [omegaLeftC, hS0]
  have hR : (if (j : ℤ) = (N : ℤ) then
      omegaRightC 𝕜 a b - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) •
          pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh else 0)
      ⟨b, hab.le, le_rfl⟩ = if j = ⟨(N : ℤ), by simp⟩ then 1 else 0 := by
    by_cases hj : (j : ℤ) = (N : ℤ)
    · have hj' : j = ⟨(N : ℤ), by simp⟩ := Subtype.ext hj
      simp only [hj', ↓reduceIte, sub_apply, omegaRightC, ContinuousMap.coe_mk,
        div_self hba, map_one, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        hS0, smul_zero, Finset.sum_const_zero, sub_zero]
    · have hj' : j ≠ ⟨(N : ℤ), by simp⟩ := fun h' ↦ hj (congrArg Subtype.val h')
      simp [hj, hj']
  rw [hS0, hL, hR, zero_add, zero_add]

/-- Interior evaluation of `Sinc.genSincBasis` at `t ∈ Set.Ioo a b`. -/
theorem genSincBasis_apply_Ioo (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) {t : ℝ} (ht : t ∈ Ioo a b) :
    genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh j ⟨t, ht.1.le, ht.2.le⟩ =
      (basis (j : ℤ) h (ψInv t) : 𝕜) +
        (if (j : ℤ) = -(N : ℤ) then
          (((b - t) / (b - a) : ℝ) : 𝕜) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)
        else 0) +
        (if (j : ℤ) = (N : ℤ) then
          (((t - a) / (b - a) : ℝ) : 𝕜) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)
        else 0) := by
  have hS : ∀ k : ℤ, pulledSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b k hh
      ⟨t, ht.1.le, ht.2.le⟩ = (basis k h (ψInv t) : 𝕜) := fun k ↦ by
    simp only [pulledSincC, pulledSincRaw, ContinuousMap.coe_mk, ht, ↓reduceIte]
  dsimp only [genSincBasis]
  rw [add_apply, add_apply, hS]
  congr 1
  · congr 1
    by_cases hj : (j : ℤ) = -(N : ℤ)
    · simp only [hj, ↓reduceIte, sub_apply, omegaLeftC, ContinuousMap.coe_mk,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hS]
    · simp only [hj, ↓reduceIte]; rfl
  · by_cases hj : (j : ℤ) = (N : ℤ)
    · simp only [hj, ↓reduceIte, sub_apply, omegaRightC, ContinuousMap.coe_mk,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hS]
    · simp only [hj, ↓reduceIte]; rfl

/-- Generalized boundary-corrected Sinc cardinal projector on `C(Set.Icc a b, 𝕜)`, constructed as
`IntegralEquation.cardinalProjectorCLM (genSincNode ...) (genSincBasis ...)`. -/
def genSincProjectorCLM (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜) :=
  IntegralEquation.cardinalProjectorCLM (genSincNode hψ_mem N h)
    (genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh)

/-- Definitional unfolding of `Sinc.genSincProjectorCLM`. -/
theorem genSincProjectorCLM_def (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh =
      IntegralEquation.cardinalProjectorCLM (genSincNode hψ_mem N h)
        (genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) := by
  unfold genSincProjectorCLM; rfl

/-- `Sinc.genSincProjectorCLM` interpolates `f` exactly at every collocation node `genSincNode`. -/
@[simp, grind =]
theorem genSincProjectorCLM_node (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Icc a b, 𝕜)) (i : Finset.Icc (-(N : ℤ)) N) :
    genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh f
        (genSincNode hψ_mem N h i) = f (genSincNode hψ_mem N h i) := by
  rw [genSincProjectorCLM_def]
  exact IntegralEquation.cardinalProjectorCLM_node
    (genSincBasis_node 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) f i

/-- `Sinc.genSincProjectorCLM` is a compact operator on `C(Set.Icc a b, 𝕜)`. -/
theorem isCompactOperator_genSincProjectorCLM (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    IsCompactOperator
      (genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) := by
  rw [genSincProjectorCLM_def]; exact IntegralEquation.isCompactOperator_cardinalProjectorCLM _ _

/-- `Sinc.genSincProjectorCLM` is idempotent (`P ∘ P = P`). -/
theorem genSincProjectorCLM_comp_self (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh).comp
        (genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) =
      genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh := by
  rw [genSincProjectorCLM_def]
  exact IntegralEquation.cardinalProjectorCLM_comp_self
    (genSincBasis_node 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh)

/-- Left-endpoint evaluation of `IntegralEquation.cardinalExpand` on `Sinc.genSincBasis`: at
`t = a`, the expansion equals `c ⟨-N, _⟩`. -/
theorem cardinalExpand_genSincBasis_apply_left (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → 𝕜) :
    IntegralEquation.cardinalExpand
        (genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) c
        ⟨a, le_rfl, hab.le⟩ = c ⟨-(N : ℤ), by simp⟩ := by
  rw [IntegralEquation.cardinalExpand_apply]
  simp_rw [genSincBasis_apply_left 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh,
    mul_ite, mul_one, mul_zero]
  simp

/-- Right-endpoint evaluation of `IntegralEquation.cardinalExpand` on `Sinc.genSincBasis`: at
`t = b`, the expansion equals `c ⟨N, _⟩`. -/
theorem cardinalExpand_genSincBasis_apply_right (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → 𝕜) :
    IntegralEquation.cardinalExpand
        (genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) c
        ⟨b, hab.le, le_rfl⟩ = c ⟨(N : ℤ), by simp⟩ := by
  rw [IntegralEquation.cardinalExpand_apply]
  simp_rw [genSincBasis_apply_right 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh,
    mul_ite, mul_one, mul_zero]
  simp

/-- Interior evaluation formula for `IntegralEquation.cardinalExpand` on `Sinc.genSincBasis`:
for every `t ∈ Set.Ioo a b`, `cardinalExpand (genSincBasis ...) c ⟨t, _⟩` equals
`c (-N) * ω_a(t) + ∑ j, (c j - c (-N) * ω_a(ψ(j h)) - c N * ω_b(ψ(j h))) * S(j, h)(ψInv t) +
c N * ω_b(t)`. -/
theorem cardinalExpand_genSincBasis_apply_Ioo (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → 𝕜)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    IntegralEquation.cardinalExpand
        (genSincBasis 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) c
        ⟨t, ht.1.le, ht.2.le⟩ =
      c ⟨-(N : ℤ), by simp⟩ * (((b - t) / (b - a) : ℝ) : 𝕜) +
        (∑ j : Finset.Icc (-(N : ℤ)) N,
          (c j - c ⟨-(N : ℤ), by simp⟩ * (((b - ψ ((j : ℤ) * h)) / (b - a) : ℝ) : 𝕜) -
            c ⟨(N : ℤ), by simp⟩ * (((ψ ((j : ℤ) * h) - a) / (b - a) : ℝ) : 𝕜)) *
            (basis (j : ℤ) h (ψInv t) : 𝕜)) +
        c ⟨(N : ℤ), by simp⟩ * (((t - a) / (b - a) : ℝ) : 𝕜) := by
  let idxL : Finset.Icc (-(N : ℤ)) N := ⟨-(N : ℤ), by simp⟩
  let idxR : Finset.Icc (-(N : ℤ)) N := ⟨(N : ℤ), by simp⟩
  rw [IntegralEquation.cardinalExpand_apply]
  simp_rw [genSincBasis_apply_Ioo 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh _ ht,
    mul_add, Finset.sum_add_distrib]
  have h1 : ∑ j : Finset.Icc (-(N : ℤ)) N,
      c j * (if (j : ℤ) = -(N : ℤ) then
        (((b - t) / (b - a) : ℝ) : 𝕜) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)
      else 0) =
      c idxL * (((b - t) / (b - a) : ℝ) : 𝕜) - ∑ j : Finset.Icc (-(N : ℤ)) N,
        c idxL * (((b - ψ ((j : ℤ) * h)) / (b - a) : ℝ) : 𝕜) *
          (basis (j : ℤ) h (ψInv t) : 𝕜) := by
    have hite : ∀ j : Finset.Icc (-(N : ℤ)) N,
        c j * (if (j : ℤ) = -(N : ℤ) then
          (((b - t) / (b - a) : ℝ) : 𝕜) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)
        else 0) =
        if j = idxL then c idxL * ((((b - t) / (b - a) : ℝ) : 𝕜) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (((b - ψ (k * h)) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)) else 0 := fun j ↦ by
      by_cases hj : j = idxL
      · subst hj; simp [idxL]
      · have hj' : (j : ℤ) ≠ -(N : ℤ) := fun h' ↦ hj (Subtype.ext h')
        simp [hj, hj']
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_sub, Finset.mul_sum, ← Finset.sum_attach (Finset.Icc (-(N : ℤ)) N)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Finset.Icc (-(N : ℤ)) N,
      c j * (if (j : ℤ) = (N : ℤ) then
        (((t - a) / (b - a) : ℝ) : 𝕜) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)
      else 0) =
      c idxR * (((t - a) / (b - a) : ℝ) : 𝕜) - ∑ j : Finset.Icc (-(N : ℤ)) N,
        c idxR * (((ψ ((j : ℤ) * h) - a) / (b - a) : ℝ) : 𝕜) *
          (basis (j : ℤ) h (ψInv t) : 𝕜) := by
    have hite : ∀ j : Finset.Icc (-(N : ℤ)) N,
        c j * (if (j : ℤ) = (N : ℤ) then
          (((t - a) / (b - a) : ℝ) : 𝕜) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)
        else 0) =
        if j = idxR then c idxR * ((((t - a) / (b - a) : ℝ) : 𝕜) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (((ψ (k * h) - a) / (b - a) : ℝ) : 𝕜) * (basis k h (ψInv t) : 𝕜)) else 0 := fun j ↦ by
      by_cases hj : j = idxR
      · subst hj; simp [idxR]
      · have hj' : (j : ℤ) ≠ (N : ℤ) := fun h' ↦ hj (Subtype.ext h')
        simp [hj, hj']
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_sub, Finset.mul_sum, ← Finset.sum_attach (Finset.Icc (-(N : ℤ)) N)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  simp only [sub_mul, Finset.sum_sub_distrib, idxL, idxR]; ring

/-- Left-endpoint evaluation of `Sinc.genSincProjectorCLM`:
`genSincProjectorCLM ... f ⟨a, _⟩ = f ⟨ψ (-N * h), _⟩`. -/
theorem genSincProjectorCLM_apply_left (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Icc a b, 𝕜)) :
    genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh f
        ⟨a, le_rfl, hab.le⟩ = f ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ := by
  rw [genSincProjectorCLM_def, IntegralEquation.cardinalProjectorCLM_eq_cardinalExpand,
    cardinalExpand_genSincBasis_apply_left 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh]
  simp [genSincNode_def]

/-- Right-endpoint evaluation of `Sinc.genSincProjectorCLM`:
`genSincProjectorCLM ... f ⟨b, _⟩ = f ⟨ψ (N * h), _⟩`. -/
theorem genSincProjectorCLM_apply_right (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Icc a b, 𝕜)) :
    genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh f
        ⟨b, hab.le, le_rfl⟩ = f ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ := by
  rw [genSincProjectorCLM_def, IntegralEquation.cardinalProjectorCLM_eq_cardinalExpand,
    cardinalExpand_genSincBasis_apply_right 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh]
  simp [genSincNode_def]

/-- Interior boundary-corrected evaluation formula for `Sinc.genSincProjectorCLM`: for every
`t ∈ Set.Ioo a b`, `genSincProjectorCLM ... f ⟨t, _⟩` equals
`f ⟨ψ (-N * h), _⟩ * ((b - t) / (b - a) : 𝕜) + f ⟨ψ (N * h), _⟩ * ((t - a) / (b - a) : 𝕜) +
∑ j ∈ Finset.Icc (-(N : ℤ)) N, (f ⟨ψ (j * h), _⟩ -
f ⟨ψ (-N * h), _⟩ * ((b - ψ (j * h)) / (b - a) : 𝕜) -
f ⟨ψ (N * h), _⟩ * ((ψ (j * h) - a) / (b - a) : 𝕜)) * (Sinc.basis j h (ψInv t) : 𝕜)`. -/
theorem genSincProjectorCLM_apply_Ioo (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Icc a b, 𝕜))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh f
        ⟨t, ht.1.le, ht.2.le⟩ =
      f ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ *
          (((b - t) / (b - a) : ℝ) : 𝕜) +
        f ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ *
          (((t - a) / (b - a) : ℝ) : 𝕜) +
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (f ⟨ψ ((j : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ -
            f ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ *
              (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : 𝕜) -
            f ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ *
              (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : 𝕜)) *
            (basis j h (ψInv t) : 𝕜) := by
  rw [genSincProjectorCLM_def, IntegralEquation.cardinalProjectorCLM_eq_cardinalExpand,
    cardinalExpand_genSincBasis_apply_Ioo 𝕜 hab hψ_cont hψ_mem hright hleft
      hlim_a hlim_b N hh _ ht]
  have hsum_eq : (∑ j : Finset.Icc (-(N : ℤ)) N,
      (f (genSincNode hψ_mem N h j) -
        f (genSincNode hψ_mem N h ⟨-(N : ℤ), by simp⟩) *
          (((b - ψ ((j : ℤ) * h)) / (b - a) : ℝ) : 𝕜) -
        f (genSincNode hψ_mem N h ⟨(N : ℤ), by simp⟩) *
          (((ψ ((j : ℤ) * h) - a) / (b - a) : ℝ) : 𝕜)) *
        (basis (j : ℤ) h (ψInv t) : 𝕜)) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (f ⟨ψ ((j : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ -
           f ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ *
            (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : 𝕜) -
          f ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ *
            (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : 𝕜)) *
          (basis j h (ψInv t) : 𝕜) := by
    rw [← Finset.sum_attach (Finset.Icc (-(N : ℤ)) N)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [genSincNode_def]
  rw [hsum_eq]; simp only [genSincNode_def, Int.cast_neg, Int.cast_natCast]; ring

/-- **Universal logarithmic operator-norm stability of `Sinc.genSincProjectorCLM`**: there exists a
universal constant `C > 0` independent of `𝕜`, `a`, `b`, `ψ`, `ψInv`, `N`, and `h` such that for
every `[RCLike 𝕜]`, `a < b`, conformal bijection `(ψ, ψInv)`, `N ≥ 1`, and `h > 0`,
`‖genSincProjectorCLM 𝕜 ...‖ ≤ C * Real.log (N + 1)`. -/
theorem exists_opNorm_genSincProjectorCLM_le_log :
    ∃ C > 0, ∀ (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
      (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
      (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
      (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
      {N : ℕ}, 1 ≤ N → ∀ {h : ℝ} (hh : 0 < h),
      ‖genSincProjectorCLM 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh‖ ≤
        C * Real.log (N + 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sum_abs_basis_le_log
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / Real.log 2 + 2 * C₀, by positivity,
    fun 𝕜 _ a b hab ψ ψInv hψ_cont hψ_mem hright hleft hlim_a hlim_b N hN h hh ↦ ?_⟩
  have hN1_ge2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log zero_lt_two hN1_ge2
  have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := hlog2.trans_le hlog_ge
  have hone_le : 1 ≤ (1 / Real.log 2) * Real.log ((N : ℝ) + 1) :=
    (one_div_mul_cancel hlog2.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
  have hconst_ge1 : 1 ≤ (1 / Real.log 2 + 2 * C₀) * Real.log ((N : ℝ) + 1) := by
    nlinarith [mul_nonneg hC₀_pos.le hlog_pos.le]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨t, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · rw [genSincProjectorCLM_apply_left 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh]
    exact (ContinuousMap.norm_coe_le_norm f _).trans (by nlinarith [norm_nonneg f])
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [genSincProjectorCLM_apply_right 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh]
    exact (ContinuousMap.norm_coe_le_norm f _).trans (by nlinarith [norm_nonneg f])
  rw [genSincProjectorCLM_apply_Ioo 𝕜 hab hψ_cont hψ_mem hright hleft
    hlim_a hlim_b N hh f ⟨hta, htb⟩]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let pL : Icc a b := ⟨ψ (-(N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩
  let pR : Icc a b := ⟨ψ ((N : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩
  have haff : ∀ s ∈ Icc a b,
      ‖f pL * (((b - s) / (b - a) : ℝ) : 𝕜) + f pR * (((s - a) / (b - a) : ℝ) : 𝕜)‖ ≤ ‖f‖ :=
    fun s hs ↦ by
      have h1 : 0 ≤ (b - s) / (b - a) := div_nonneg (sub_nonneg.mpr hs.2) hba_pos.le
      have h2 : 0 ≤ (s - a) / (b - a) := div_nonneg (sub_nonneg.mpr hs.1) hba_pos.le
      have hsum : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by
        rw [← add_div]; field_simp [hba_pos.ne']; ring
      calc ‖f pL * (((b - s) / (b - a) : ℝ) : 𝕜) + f pR * (((s - a) / (b - a) : ℝ) : 𝕜)‖
          ≤ ‖f pL‖ * ((b - s) / (b - a)) + ‖f pR‖ * ((s - a) / (b - a)) :=
            (norm_add_le _ _).trans_eq (by
              rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                abs_of_nonneg h1, abs_of_nonneg h2])
        _ ≤ ‖f‖ * ((b - s) / (b - a)) + ‖f‖ * ((s - a) / (b - a)) :=
            add_le_add (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f pL) h1)
              (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f pR) h2)
        _ = ‖f‖ := by rw [← mul_add, hsum, mul_one]
  have hsum_le :
      ‖∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (f ⟨ψ ((j : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ -
          f pL * (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : 𝕜) -
          f pR * (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : 𝕜)) *
          (basis j h (ψInv t) : 𝕜)‖ ≤ (2 * ‖f‖) * (C₀ * Real.log ((N : ℝ) + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          ‖(f ⟨ψ ((j : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ -
            f pL * (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : 𝕜) -
            f pR * (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : 𝕜)) * (basis j h (ψInv t) : 𝕜)‖
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (2 * ‖f‖) * |basis j h (ψInv t)| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, RCLike.norm_ofReal]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [sub_sub]
          have hmem_j : ψ ((j : ℝ) * h) ∈ Icc a b := ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩
          exact (norm_sub_le _ _).trans (by
            linarith [ContinuousMap.norm_coe_le_norm f ⟨ψ ((j : ℝ) * h), hmem_j⟩, haff _ hmem_j])
      _ = (2 * ‖f‖) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h (ψInv t)| := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * ‖f‖) * (C₀ * Real.log ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hC₀ N hN h hh (ψInv t)) (by positivity)
  have htot := (norm_add_le _ _).trans (add_le_add (haff t ht) hsum_le)
  change ‖f pL * (((b - t) / (b - a) : ℝ) : 𝕜) + f pR * (((t - a) / (b - a) : ℝ) : 𝕜) +
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (f ⟨ψ ((j : ℝ) * h), (hψ_mem _).1.le, (hψ_mem _).2.le⟩ -
          f pL * (((b - ψ ((j : ℝ) * h)) / (b - a) : ℝ) : 𝕜) -
          f pR * (((ψ ((j : ℝ) * h) - a) / (b - a) : ℝ) : 𝕜)) * (basis j h (ψInv t) : 𝕜)‖ ≤ _
  nlinarith [norm_nonneg f]

/-! ### Section 3: Pulled-back Sinc indefinite integration basis on `C(Set.Icc a b, 𝕜)` -/

private def pulledIndefSincRaw (a b : ℝ) (ψInv : ℝ → ℝ) (j : ℤ) (h : ℝ) (t : Icc a b) : ℝ :=
  if (t : ℝ) ∈ Ioo a b then indefBasis j h (ψInv t)
  else if (t : ℝ) = a then 0 else h

private lemma continuous_pulledIndefSincRaw {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) : Continuous (pulledIndefSincRaw a b ψInv j h) := by
  have hinv_cont := continuousOn_psiInv_Ioo hψ_cont hψ_mem hright hleft
  rw [continuous_iff_continuousAt]; intro ⟨t, ht⟩
  rcases eq_or_lt_of_le ht.1 with hta_eq | hta
  · have hval : pulledIndefSincRaw a b ψInv j h ⟨t, ht⟩ = 0 := by
      simp [pulledIndefSincRaw, hta_eq]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]; intro ε hε
    have hlim0 := (tendsto_indefBasis_atBot hh j).comp hlim_a
    rw [Metric.tendsto_nhds] at hlim0
    obtain ⟨U, hU_open, haU, hU_sub⟩ := mem_nhdsWithin.mp (hlim0 ε hε)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open a haU
    filter_upwards [Metric.ball_mem_nhds (⟨t, ht⟩ : Icc a b) (lt_min hδ_pos (sub_pos.mpr hab))]
      with ⟨s, hs⟩ hs_ball
    have hs_dist : dist s a < min δ (b - a) := by
      simpa [Subtype.dist_eq, hta_eq] using Metric.mem_ball.mp hs_ball
    rcases eq_or_lt_of_le hs.1 with hsa_eq | hsa
    · simpa [pulledIndefSincRaw, hsa_eq] using hε
    · have hsb : s < b := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsa)] at hs_dist
        linarith [min_le_right δ (b - a)]
      simpa [pulledIndefSincRaw, mem_Ioo.mpr ⟨hsa, hsb⟩] using
        hU_sub ⟨hball (hs_dist.trans_le (min_le_left _ _)), hsa⟩
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hval : pulledIndefSincRaw a b ψInv j h ⟨t, ht⟩ = h := by
        simp [pulledIndefSincRaw, htb_eq, hab.ne']
      rw [ContinuousAt, hval, Metric.tendsto_nhds]; intro ε hε
      have hlimh := (tendsto_indefBasis_atTop hh j).comp hlim_b
      rw [Metric.tendsto_nhds] at hlimh
      obtain ⟨U, hU_open, hbU, hU_sub⟩ := mem_nhdsWithin.mp (hlimh ε hε)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open b hbU
      filter_upwards [Metric.ball_mem_nhds (⟨t, ht⟩ : Icc a b) (lt_min hδ_pos (sub_pos.mpr hab))]
        with ⟨s, hs⟩ hs_ball
      have hs_dist : dist s b < min δ (b - a) := by
        simpa [Subtype.dist_eq, htb_eq] using Metric.mem_ball.mp hs_ball
      rcases eq_or_lt_of_le hs.2 with hsb_eq | hsb
      · simpa [pulledIndefSincRaw, hsb_eq, hab.ne'] using hε
      · have hsa : a < s := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)] at hs_dist
          linarith [min_le_right δ (b - a)]
        simpa [pulledIndefSincRaw, mem_Ioo.mpr ⟨hsa, hsb⟩] using
          hU_sub ⟨hball (hs_dist.trans_le (min_le_left _ _)), hsb⟩
    · have ht_ioo : t ∈ Ioo a b := ⟨hta, htb⟩
      have hcont_at : ContinuousAt (fun s : ℝ ↦ indefBasis j h (ψInv s)) t :=
        ((continuous_indefBasis j h).continuousAt).comp
          ((hinv_cont t ht_ioo).continuousAt (isOpen_Ioo.mem_nhds ht_ioo))
      have hcomp : ContinuousAt ((fun s : ℝ ↦ indefBasis j h (ψInv s)) ∘ Subtype.val)
          (⟨t, ht⟩ : Icc a b) :=
        ContinuousAt.comp hcont_at continuous_subtypeVal.continuousAt
      refine hcomp.congr ?_
      filter_upwards [(isOpen_Ioo.preimage continuous_subtypeVal).mem_nhds ht_ioo] with s hs
      rcases hs with ⟨hs1, hs2⟩
      simp [pulledIndefSincRaw, hs1, hs2]

/-- Continuous pulled-back Sinc indefinite integration basis element on `C(Set.Icc a b, 𝕜)`,
extending `t ↦ (Sinc.indefBasis j h (ψInv t) : 𝕜)` from `Set.Ioo a b` continuously to
`Set.Icc a b` by `0` at `a` and `(h : 𝕜)` at `b`. -/
def pulledIndefSincC (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) : C(Icc a b, 𝕜) :=
  ⟨fun t ↦ if (t : ℝ) ∈ Ioo a b then (indefBasis j h (ψInv t) : 𝕜)
      else if (t : ℝ) = a then 0 else (h : 𝕜),
    (RCLike.continuous_ofReal.comp
      (continuous_pulledIndefSincRaw hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh)).congr
      fun t ↦ by dsimp [pulledIndefSincRaw]; split_ifs <;> simp⟩

/-- Pointwise definitional unfolding of `Sinc.pulledIndefSincC`. -/
theorem pulledIndefSincC_def (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) (t : Icc a b) :
    pulledIndefSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh t =
      if (t : ℝ) ∈ Ioo a b then (indefBasis j h (ψInv t) : 𝕜)
      else if (t : ℝ) = a then 0 else (h : 𝕜) := by
  unfold pulledIndefSincC; rfl

/-- Left-endpoint value of `Sinc.pulledIndefSincC`: at `t = a`, `pulledIndefSincC` vanishes. -/
@[simp, grind =]
theorem pulledIndefSincC_apply_left (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) :
    pulledIndefSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh
      ⟨a, le_rfl, hab.le⟩ = 0 := by
  rw [pulledIndefSincC_def]; simp

/-- Right-endpoint value of `Sinc.pulledIndefSincC`: at `t = b`, `pulledIndefSincC` equals
`(h : 𝕜)`. -/
@[simp, grind =]
theorem pulledIndefSincC_apply_right (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) :
    pulledIndefSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh
      ⟨b, hab.le, le_rfl⟩ = (h : 𝕜) := by
  rw [pulledIndefSincC_def]; simp [hab.ne']

/-- Interior evaluation of `Sinc.pulledIndefSincC`: for `t ∈ Set.Ioo a b`, `pulledIndefSincC`
equals `(Sinc.indefBasis j h (ψInv t) : 𝕜)`. -/
theorem pulledIndefSincC_apply_Ioo (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Ioo a b) :
    pulledIndefSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh
      ⟨t, ht.1.le, ht.2.le⟩ = (indefBasis j h (ψInv t) : 𝕜) := by
  rw [pulledIndefSincC_def]; simp [ht]

/-- Evaluation of `Sinc.pulledIndefSincC` at a collocation node `Sinc.genSincNode`:
`pulledIndefSincC ... (genSincNode hψ_mem N h i) = (Sinc.indefBasis j h (i * h) : 𝕜)`. -/
@[simp, grind =]
theorem pulledIndefSincC_node (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (N : ℕ) (j : ℤ) {h : ℝ} (hh : 0 < h) (i : Finset.Icc (-(N : ℤ)) N) :
    pulledIndefSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh
      (genSincNode hψ_mem N h i) = (indefBasis j h ((i : ℤ) * h) : 𝕜) := by
  rw [genSincNode_def, pulledIndefSincC_apply_Ioo 𝕜 hab hψ_cont hψ_mem hright hleft
    hlim_a hlim_b j hh (hψ_mem _), hleft]

/-- Uniform supremum-norm bound `‖Sinc.pulledIndefSincC ...‖ ≤ (11 / 10) * h` on
`C(Set.Icc a b, 𝕜)`. -/
theorem norm_pulledIndefSincC_le (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b)
    {ψ ψInv : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Ioo a b)
    (hright : ∀ t ∈ Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (j : ℤ) {h : ℝ} (hh : 0 < h) :
    ‖pulledIndefSincC 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh‖ ≤
      (11 / 10) * h := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨t, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · rw [pulledIndefSincC_apply_left, norm_zero]; positivity
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [pulledIndefSincC_apply_right, RCLike.norm_ofReal, abs_of_pos hh]; linarith
  · rw [pulledIndefSincC_apply_Ioo 𝕜 hab hψ_cont hψ_mem hright hleft hlim_a hlim_b j hh ⟨hta, htb⟩,
      RCLike.norm_ofReal]
    exact abs_indefBasis_le hh.le j (ψInv t)

/-! ### Section 4: Hyperbolic tangent conformal map -/

/-- Verification of the generalized Sinc projector conformal-map hypotheses on `[-1, 1]` for
`ψ(x) = Real.tanh x` and `ψInv(t) = (1 / 2) * Real.log ((1 + t) / (1 - t))`. -/
theorem tanh_genSinc_hypotheses :
    let ψ : ℝ → ℝ := Real.tanh
    let ψInv : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log ((1 + t) / (1 - t))
    Continuous ψ ∧ (∀ x : ℝ, ψ x ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, ψ (ψInv t) = t) ∧ (∀ x : ℝ, ψInv (ψ x) = x) ∧
      Tendsto ψInv (𝓝[>] (-1 : ℝ)) atBot ∧ Tendsto ψInv (𝓝[<] (1 : ℝ)) atTop := by
  intro ψ ψInv
  have hcont : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have hmem : ∀ x : ℝ, Real.tanh x ∈ Ioo (-1 : ℝ) 1 := fun x ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < (Real.exp x + Real.exp (-x)) / 2 := by positivity
    exact ⟨(lt_div_iff₀ hpos).mpr (by linarith [Real.exp_pos x]),
      (div_lt_iff₀ hpos).mpr (by linarith [Real.exp_pos (-x)])⟩
  refine ⟨hcont, hmem, fun t ht ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hq : 0 < (1 + t) / (1 - t) := div_pos h1p h1m
    dsimp [ψ, ψInv]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he1 : Real.exp ((1 / 2) * Real.log ((1 + t) / (1 - t))) =
        Real.sqrt ((1 + t) / (1 - t)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hq, Real.sqrt_eq_rpow]
    rw [Real.exp_neg, he1]
    set s : ℝ := Real.sqrt ((1 + t) / (1 - t))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
    have hsq : s ^ 2 = (1 + t) / (1 - t) := Real.sq_sqrt hq.le
    rw [show (s - s⁻¹) / 2 / ((s + s⁻¹) / 2) = (s ^ 2 - 1) / (s ^ 2 + 1) by
      field_simp [hs_pos.ne', (by positivity : (s + s⁻¹) / 2 ≠ 0)], hsq]
    field_simp [h1m.ne']; ring
  · dsimp [ψ, ψInv]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hden : 0 < (Real.exp x + Real.exp (-x)) / 2 := by positivity
    have hratio : (1 + ((Real.exp x - Real.exp (-x)) / 2) / ((Real.exp x + Real.exp (-x)) / 2)) /
        (1 - ((Real.exp x - Real.exp (-x)) / 2) / ((Real.exp x + Real.exp (-x)) / 2)) =
        Real.exp (2 * x) := by
      have h1 : Real.exp x / Real.exp (-x) = Real.exp (2 * x) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hne : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
      rw [← h1]; field_simp [hden.ne', hne]; ring
    rw [hratio, Real.log_exp]; ring
  · have hq0 : Tendsto (fun t : ℝ ↦ (1 + t) / (1 - t)) (𝓝 (-1 : ℝ)) (𝓝 0) := by
      have hd : Tendsto ((fun t : ℝ ↦ 1 + t) / (fun t : ℝ ↦ 1 - t))
          (𝓝 (-1 : ℝ)) (𝓝 ((1 + (-1 : ℝ)) / (1 - (-1 : ℝ)))) :=
        (((by fun_prop : Continuous fun t : ℝ ↦ 1 + t).continuousAt (x := -1)).div
          ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousAt (x := -1))
          (by norm_num)).tendsto
      norm_num at hd
      exact hd.congr fun _ ↦ rfl
    have hq : Tendsto (fun t : ℝ ↦ (1 + t) / (1 - t)) (𝓝[>] (-1 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hq0.mono_left nhdsWithin_le_nhds,
         by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with t ht
            exact div_pos (by linarith [ht.1]) (by linarith [ht.2])⟩
    exact (Real.tendsto_log_nhdsGT_zero.comp hq).const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2)
  · have hq : Tendsto (fun t : ℝ ↦ (1 + t) / (1 - t)) (𝓝[<] (1 : ℝ)) atTop := by
      have hnum : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
        simpa [one_add_one_eq_two] using
          ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t).tendsto 1).mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).tendsto 1).mono_left
                nhdsWithin_le_nhds,
           by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht⟩
      exact hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden)
    exact (Real.tendsto_log_atTop.comp hq).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)

end Sinc

end
