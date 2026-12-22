module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Outer Approximation Convergence in Variational Analysis

This module develops a general outer-approximation convergence framework for semi-infinite
constrained optimization problems of the form
$$\min_{w \in C} \psi_0(w) \quad \text{subject to} \quad \psi_i(w) \le 0 \quad (i \in S)$$
on a pseudometric space `W`. Given a family of constraint functions `ψ : I → W → ℝ` that is
equicontinuous on `C` across `i ∈ S` (`IsEquicontinuousFamilyOn`) and a sequence of outer
approximations `(Sseq k, w k, z k, ε k, δ k)` satisfying `IsOuterApproxSeq`, every cluster point
`w₀` of `(w k)` along a strictly monotone subsequence `φ` is feasible (`w₀ ∈ C` and
`∀ i ∈ S, ψ i w₀ ≤ 0`), minimizes `ψ₀` on the feasible set when `ψ₀` is continuous on `C`, and
drives the objective values along the subsequence to both `ψ₀ w₀` and the extended-real optimal
value `⨅ w' ∈ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0}, (ψ₀ w' : EReal)`.

## Main declarations

- `VariationalAnalysis.IsEquicontinuousFamilyOn`,
  `VariationalAnalysis.isEquicontinuousFamilyOn_def`,
  `VariationalAnalysis.isEquicontinuousFamilyOn_iff`,
  `VariationalAnalysis.isEquicontinuousFamilyOn_iff_equicontinuous`,
  `VariationalAnalysis.isEquicontinuousFamilyOn_of_lipschitzOnWith`.
- `VariationalAnalysis.IsOuterApproxSeq`.
- `VariationalAnalysis.IsOuterApproxSeq.mem_and_forall_le_zero_of_tendsto`,
  `VariationalAnalysis.IsOuterApproxSeq.isMinOn_of_tendsto`,
  `VariationalAnalysis.IsOuterApproxSeq.iInf_ereal_eq_of_tendsto`,
  `VariationalAnalysis.IsOuterApproxSeq.tendsto_obj_of_tendsto`.
- Positive and negative witnesses on `ℝ` (`outerApprox_real_pos_equicontinuous`,
  `outerApprox_real_pos_isOuterApproxSeq`, `outerApprox_real_pos_isMinOn`,
  `outerApprox_real_neg_not_equicontinuous`, `outerApprox_real_neg_isOuterApproxSeq`,
  `outerApprox_real_neg_violates_limit`).

## References

* Johannes O. Royset, *On Stability in Optimistic Bilevel Optimization*, arXiv:2408.13323 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

/-! ### Equicontinuous Families on a Subset -/

section EquicontinuousFamily

variable {I W : Type*} [PseudoMetricSpace W]

/-- A family of real-valued functions `ψ : I → W → ℝ` indexed by `S : Set I` is equicontinuous
on `C : Set W` if at every `w ∈ C` and for every `ε > 0`, there is `δ > 0` such that
`|ψ i w' - ψ i w| ≤ ε` uniformly for all `i ∈ S` whenever `w' ∈ C` and `dist w' w < δ`. -/
def IsEquicontinuousFamilyOn (ψ : I → W → ℝ) (S : Set I) (C : Set W) : Prop :=
  ∀ w ∈ C, ∀ ε > 0, ∃ δ > 0, ∀ w' ∈ C, dist w' w < δ → ∀ i ∈ S, |ψ i w' - ψ i w| ≤ ε

/-- Definitional equality for `IsEquicontinuousFamilyOn`. -/
theorem isEquicontinuousFamilyOn_def (ψ : I → W → ℝ) (S : Set I) (C : Set W) :
    IsEquicontinuousFamilyOn ψ S C =
      (∀ w ∈ C, ∀ ε > 0, ∃ δ > 0, ∀ w' ∈ C, dist w' w < δ → ∀ i ∈ S, |ψ i w' - ψ i w| ≤ ε) :=
  rfl

/-- Unfolding equivalence for `IsEquicontinuousFamilyOn`. -/
@[simp, grind =]
theorem isEquicontinuousFamilyOn_iff {ψ : I → W → ℝ} {S : Set I} {C : Set W} :
    IsEquicontinuousFamilyOn ψ S C ↔
      ∀ w ∈ C, ∀ ε > 0, ∃ δ > 0, ∀ w' ∈ C, dist w' w < δ → ∀ i ∈ S, |ψ i w' - ψ i w| ≤ ε :=
  Iff.rfl

/-- Equivalence between `IsEquicontinuousFamilyOn` and Mathlib's `Equicontinuous` on the
restricted family `fun (i : S) (w : C) ↦ ψ i.1 w.1`. -/
theorem isEquicontinuousFamilyOn_iff_equicontinuous {ψ : I → W → ℝ} {S : Set I} {C : Set W} :
    IsEquicontinuousFamilyOn ψ S C ↔ Equicontinuous (fun (i : S) (w : C) ↦ ψ i.val w.val) := by
  simp only [Equicontinuous, Metric.equicontinuousAt_iff, Subtype.forall, Subtype.dist_eq,
    Real.dist_eq]
  constructor
  · intro h w hw ε hε
    obtain ⟨δ, hδ, hball⟩ := h w hw (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun w' hw' hdist i hi ↦ ?_⟩
    rw [abs_sub_comm]
    exact (hball w' hw' hdist i hi).trans_lt (half_lt_self hε)
  · intro h w hw ε hε
    obtain ⟨δ, hδ, hball⟩ := h w hw ε hε
    refine ⟨δ, hδ, fun w' hw' hdist i hi ↦ ?_⟩
    rw [abs_sub_comm]
    exact (hball w' hw' hdist i hi).le

/-- Monotonicity of `IsEquicontinuousFamilyOn` in the index set. -/
theorem IsEquicontinuousFamilyOn.mono_left {ψ : I → W → ℝ} {S₁ S₂ : Set I} {C : Set W}
    (h : IsEquicontinuousFamilyOn ψ S₂ C) (hS : S₁ ⊆ S₂) :
    IsEquicontinuousFamilyOn ψ S₁ C := by
  intro w hw ε hε
  obtain ⟨δ, hδ, hball⟩ := h w hw ε hε
  exact ⟨δ, hδ, fun w' hw' hdist i hi ↦ hball w' hw' hdist i (hS hi)⟩

/-- Monotonicity of `IsEquicontinuousFamilyOn` in the domain set. -/
theorem IsEquicontinuousFamilyOn.mono_right {ψ : I → W → ℝ} {S : Set I} {C₁ C₂ : Set W}
    (h : IsEquicontinuousFamilyOn ψ S C₂) (hC : C₁ ⊆ C₂) :
    IsEquicontinuousFamilyOn ψ S C₁ := by
  intro w hw ε hε
  obtain ⟨δ, hδ, hball⟩ := h w (hC hw) ε hε
  exact ⟨δ, hδ, fun w' hw' hdist i hi ↦ hball w' (hC hw') hdist i hi⟩

/-- Each constraint function `ψ i` with `i ∈ S` is continuous on `C` when `ψ` is
equicontinuous on `C` across `S`. -/
theorem IsEquicontinuousFamilyOn.continuousOn {ψ : I → W → ℝ} {S : Set I} {C : Set W}
    (h : IsEquicontinuousFamilyOn ψ S C) {i : I} (hi : i ∈ S) :
    ContinuousOn (ψ i) C := by
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  obtain ⟨δ, hδ, hball⟩ := h w hw (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun w' hw' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hball w' hw' hdist i hi).trans_lt (half_lt_self hε)

/-- Any family of functions on `C` sharing a uniform Lipschitz constant `K` across `S` is
equicontinuous on `C`. -/
theorem isEquicontinuousFamilyOn_of_lipschitzOnWith {ψ : I → W → ℝ} {S : Set I} {C : Set W}
    (K : NNReal) (hlip : ∀ i ∈ S, LipschitzOnWith K (ψ i) C) :
    IsEquicontinuousFamilyOn ψ S C := by
  intro w hw ε hε
  refine ⟨ε / (K + 1), div_pos hε (by positivity), fun w' hw' hdist i hi ↦ ?_⟩
  have hle := (hlip i hi).dist_le_mul w' hw' w hw
  rw [Real.dist_eq] at hle
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  calc
    |ψ i w' - ψ i w| ≤ (K : ℝ) * dist w' w := hle
    _ ≤ ((K : ℝ) + 1) * dist w' w := by gcongr; linarith
    _ ≤ ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

end EquicontinuousFamily

/-! ### Outer Approximation Sequences and Convergence -/

section OuterApproximation

/-- An outer-approximation sequence `(Sseq, w, z, ε, δ)` for minimizing `ψ₀` over `w ∈ C` subject
to `∀ i ∈ S, ψ i w ≤ 0`: at step `k`, `Sseq k ⊆ S` is a growing active index set, `w k ∈ C` is an
`ε k`-minimizer of the `Sseq k`-relaxed subproblem, `z (k + 1) ∈ Sseq (k + 1)` gives a `δ (k + 1)`
approximate supremum of `i ↦ ψ i (w k)` over `S`, and both tolerances `ε, δ` vanish. -/
structure IsOuterApproxSeq {I W : Type*} (ψ₀ : W → ℝ) (ψ : I → W → ℝ) (C : Set W)
    (S : Set I) (Sseq : ℕ → Set I) (w : ℕ → W) (z : ℕ → I) (ε δ : ℕ → ℝ) : Prop where
  /-- The approximating index sets are nested (`Sseq k₁ ⊆ Sseq k₂` for `k₁ ≤ k₂`). -/
  Sseq_mono : Monotone Sseq
  /-- Each approximating index set is contained in the full constraint index set `S`. -/
  Sseq_subset : ∀ k, Sseq k ⊆ S
  /-- Every iterate `w k` belongs to the ground constraint set `C`. -/
  w_mem : ∀ k, w k ∈ C
  /-- The cut index `z (k + 1)` selected after step `k` lies in `Sseq (k + 1)`. -/
  z_mem : ∀ k, z (k + 1) ∈ Sseq (k + 1)
  /-- Cut selection: `ψ (z (k + 1)) (w k)` approximates `sup_{i ∈ S} ψ i (w k)` up to
  `δ (k + 1)`. -/
  cut_approx : ∀ k, ∀ i ∈ S, ψ i (w k) ≤ ψ (z (k + 1)) (w k) + δ (k + 1)
  /-- Subproblem feasibility: `w k` satisfies every constraint indexed by `Sseq k`. -/
  subprob_feas : ∀ k, ∀ i ∈ Sseq k, ψ i (w k) ≤ 0
  /-- Subproblem `ε k`-optimality: `ψ₀ (w k) ≤ ψ₀ w' + ε k` for every `Sseq k`-feasible
  `w' ∈ C`. -/
  subprob_epsMin : ∀ k, ∀ w' ∈ C, (∀ i ∈ Sseq k, ψ i w' ≤ 0) → ψ₀ (w k) ≤ ψ₀ w' + ε k
  /-- Nonnegativity of the subproblem optimality tolerance `ε k`. -/
  eps_nonneg : ∀ k, 0 ≤ ε k
  /-- The subproblem optimality tolerances `ε k` converge to `0`. -/
  eps_tendsto : Tendsto ε atTop (𝓝 0)
  /-- The cut-selection tolerances `δ k` converge to `0`. -/
  delta_tendsto : Tendsto δ atTop (𝓝 0)

section Convergence

variable {I W : Type*} [PseudoMetricSpace W]

/-- Feasibility of cluster points for outer approximation: if `C` is closed, `ψ` is
equicontinuous on `C` across `S`, and `(w (φ j))` converges to `w₀` along a strictly monotone
subsequence `φ`, then `w₀ ∈ C` and `ψ i w₀ ≤ 0` for all `i ∈ S`. -/
theorem IsOuterApproxSeq.mem_and_forall_le_zero_of_tendsto
    {ψ₀ : W → ℝ} {ψ : I → W → ℝ} {C : Set W} {S : Set I}
    {Sseq : ℕ → Set I} {w : ℕ → W} {z : ℕ → I} {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {w₀ : W}
    (hseq : IsOuterApproxSeq ψ₀ ψ C S Sseq w z ε δ)
    (hC : IsClosed C) (hequi : IsEquicontinuousFamilyOn ψ S C)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ w (φ j)) atTop (𝓝 w₀)) :
    w₀ ∈ C ∧ ∀ i ∈ S, ψ i w₀ ≤ 0 := by
  have hw₀_mem : w₀ ∈ C :=
    hC.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hseq.w_mem (φ j))
  refine ⟨hw₀_mem, fun i hi ↦ ?_⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rw [zero_add]
  obtain ⟨ρ, hρ, hball⟩ := hequi w₀ hw₀_mem (η / 4) (by positivity)
  have hdist_ev : ∀ᶠ j in atTop, dist (w (φ j)) w₀ < ρ :=
    (Metric.tendsto_nhds.1 hlim) ρ hρ
  have hdist_succ_ev : ∀ᶠ j in atTop, dist (w (φ (j + 1))) w₀ < ρ :=
    (tendsto_add_atTop_nat 1).eventually hdist_ev
  have hφ_succ_tendsto : Tendsto (fun j ↦ φ j + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun j hj ↦ hj.trans ((hφ.id_le j).trans (Nat.le_succ _))⟩
  have hδ_ev : ∀ᶠ j in atTop, δ (φ j + 1) < η / 4 :=
    hφ_succ_tendsto.eventually (hseq.delta_tendsto (Iio_mem_nhds (by positivity)))
  obtain ⟨j, hj1, hj2, hjδ⟩ := (hdist_ev.and (hdist_succ_ev.and hδ_ev)).exists
  have hz_mem_Sseq : z (φ j + 1) ∈ Sseq (φ (j + 1)) :=
    hseq.Sseq_mono (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self j))) (hseq.z_mem (φ j))
  have hz_mem_S : z (φ j + 1) ∈ S :=
    hseq.Sseq_subset (φ (j + 1)) hz_mem_Sseq
  have h1 : ψ i w₀ ≤ ψ i (w (φ j)) + η / 4 := by
    have habs := hball (w (φ j)) (hseq.w_mem (φ j)) hj1 i hi
    linarith [(abs_le.1 habs).1]
  have h2 : ψ i (w (φ j)) ≤ ψ (z (φ j + 1)) (w (φ j)) + δ (φ j + 1) :=
    hseq.cut_approx (φ j) i hi
  have h3 : ψ (z (φ j + 1)) (w (φ j)) ≤ ψ (z (φ j + 1)) w₀ + η / 4 := by
    have habs := hball (w (φ j)) (hseq.w_mem (φ j)) hj1 (z (φ j + 1)) hz_mem_S
    linarith [(abs_le.1 habs).2]
  have h4 : ψ (z (φ j + 1)) w₀ ≤ ψ (z (φ j + 1)) (w (φ (j + 1))) + η / 4 := by
    have habs := hball (w (φ (j + 1))) (hseq.w_mem (φ (j + 1))) hj2 (z (φ j + 1)) hz_mem_S
    linarith [(abs_le.1 habs).1]
  have h5 : ψ (z (φ j + 1)) (w (φ (j + 1))) ≤ 0 :=
    hseq.subprob_feas (φ (j + 1)) (z (φ j + 1)) hz_mem_Sseq
  linarith

/-- Optimality of cluster points for outer approximation: adding `ContinuousOn ψ₀ C`, any
cluster point `w₀` of `(w (φ j))` is a global minimizer of `ψ₀` on the full feasible set
`{w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0}`. -/
theorem IsOuterApproxSeq.isMinOn_of_tendsto
    {ψ₀ : W → ℝ} {ψ : I → W → ℝ} {C : Set W} {S : Set I}
    {Sseq : ℕ → Set I} {w : ℕ → W} {z : ℕ → I} {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {w₀ : W}
    (hseq : IsOuterApproxSeq ψ₀ ψ C S Sseq w z ε δ)
    (hC : IsClosed C) (hequi : IsEquicontinuousFamilyOn ψ S C) (hcont : ContinuousOn ψ₀ C)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ w (φ j)) atTop (𝓝 w₀)) :
    IsMinOn ψ₀ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0} w₀ := by
  have hw₀_mem : w₀ ∈ C :=
    (hseq.mem_and_forall_le_zero_of_tendsto hC hequi hφ hlim).1
  have hψ₀_lim : Tendsto (fun j ↦ ψ₀ (w (φ j))) atTop (𝓝 (ψ₀ w₀)) :=
    (hcont w₀ hw₀_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j ↦ hseq.w_mem (φ j)⟩)
  have hε_lim : Tendsto (fun j ↦ ε (φ j)) atTop (𝓝 0) :=
    hseq.eps_tendsto.comp hφ.tendsto_atTop
  intro w' ⟨hw'C, hw'ψ⟩
  have hbound : ∀ j, ψ₀ (w (φ j)) ≤ ψ₀ w' + ε (φ j) := fun j ↦
    hseq.subprob_epsMin (φ j) w' hw'C fun i hi ↦ hw'ψ i (hseq.Sseq_subset (φ j) hi)
  have hrhs : Tendsto (fun j ↦ ψ₀ w' + ε (φ j)) atTop (𝓝 (ψ₀ w')) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε_lim
  exact le_of_tendsto_of_tendsto hψ₀_lim hrhs (Eventually.of_forall hbound)

/-- Value attainment in `EReal`: at any cluster point `w₀`, the extended-real infimum of `ψ₀` over
the full feasible set `{w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0}` equals `(ψ₀ w₀ : EReal)`. -/
theorem IsOuterApproxSeq.iInf_ereal_eq_of_tendsto
    {ψ₀ : W → ℝ} {ψ : I → W → ℝ} {C : Set W} {S : Set I}
    {Sseq : ℕ → Set I} {w : ℕ → W} {z : ℕ → I} {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {w₀ : W}
    (hseq : IsOuterApproxSeq ψ₀ ψ C S Sseq w z ε δ)
    (hC : IsClosed C) (hequi : IsEquicontinuousFamilyOn ψ S C) (hcont : ContinuousOn ψ₀ C)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ w (φ j)) atTop (𝓝 w₀)) :
    (⨅ w' ∈ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0}, (ψ₀ w' : EReal)) = (ψ₀ w₀ : EReal) := by
  have hfeas : w₀ ∈ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0} :=
    hseq.mem_and_forall_le_zero_of_tendsto hC hequi hφ hlim
  have hmin : IsMinOn ψ₀ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0} w₀ :=
    hseq.isMinOn_of_tendsto hC hequi hcont hφ hlim
  refine le_antisymm (iInf₂_le w₀ hfeas) ?_
  exact le_iInf₂ fun w' hw' ↦ EReal.coe_le_coe_iff.2 (hmin hw')

/-- Objective-value convergence along a convergent subsequence: under `ContinuousOn ψ₀ C`,
`ψ₀ (w (φ j)) → ψ₀ w₀` in `ℝ` and `(ψ₀ (w (φ j)) : EReal)` converges to the optimal value
`⨅ w' ∈ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0}, (ψ₀ w' : EReal)`. -/
theorem IsOuterApproxSeq.tendsto_obj_of_tendsto
    {ψ₀ : W → ℝ} {ψ : I → W → ℝ} {C : Set W} {S : Set I}
    {Sseq : ℕ → Set I} {w : ℕ → W} {z : ℕ → I} {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {w₀ : W}
    (hseq : IsOuterApproxSeq ψ₀ ψ C S Sseq w z ε δ)
    (hC : IsClosed C) (hequi : IsEquicontinuousFamilyOn ψ S C) (hcont : ContinuousOn ψ₀ C)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ w (φ j)) atTop (𝓝 w₀)) :
    Tendsto (fun j ↦ ψ₀ (w (φ j))) atTop (𝓝 (ψ₀ w₀)) ∧
      Tendsto (fun j ↦ (ψ₀ (w (φ j)) : EReal)) atTop
        (𝓝 (⨅ w' ∈ {w' ∈ C | ∀ i ∈ S, ψ i w' ≤ 0}, (ψ₀ w' : EReal))) := by
  have hw₀_mem : w₀ ∈ C :=
    (hseq.mem_and_forall_le_zero_of_tendsto hC hequi hφ hlim).1
  have hψ₀_lim : Tendsto (fun j ↦ ψ₀ (w (φ j))) atTop (𝓝 (ψ₀ w₀)) :=
    (hcont w₀ hw₀_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j ↦ hseq.w_mem (φ j)⟩)
  refine ⟨hψ₀_lim, ?_⟩
  rw [hseq.iInf_ereal_eq_of_tendsto hC hequi hcont hφ hlim]
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp hψ₀_lim

end Convergence

end OuterApproximation

/-! ### Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Equicontinuity witness on `ℝ`: `ψ i w = i - w` is equicontinuous on `C = [-1, 1]` across
`S = [0, 1]`. -/
theorem outerApprox_real_pos_equicontinuous :
    IsEquicontinuousFamilyOn (fun i w : ℝ ↦ i - w) (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  refine isEquicontinuousFamilyOn_of_lipschitzOnWith 1 fun i _ ↦ ?_
  intro x _ y _
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have habs : |(i - x) - (i - y)| = |x - y| := by
    rw [show (i - x) - (i - y) = -(x - y) by ring, abs_neg]
  rw [habs]

/-- Non-vacuity witness on `ℝ`: minimizing `ψ₀ w = w` on `C = [-1, 1]` subject to `i - w ≤ 0` for
`i ∈ S = [0, 1]` admits an explicit `IsOuterApproxSeq` converging to `w₀ = 1`. -/
theorem outerApprox_real_pos_isOuterApproxSeq :
    IsOuterApproxSeq (fun w : ℝ ↦ w) (fun i w : ℝ ↦ i - w) (Set.Icc (-1 : ℝ) 1)
      (Set.Icc (0 : ℝ) 1)
      (fun k : ℕ ↦ if k = 0 then (∅ : Set ℝ) else Set.Icc (0 : ℝ) (1 - 1 / ((k : ℝ) + 1)))
      (fun k : ℕ ↦ if k = 0 then (-1 : ℝ) else 1 - 1 / ((k : ℝ) + 1))
      (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) (fun _ : ℕ ↦ 0) (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∧
      Tendsto (fun k : ℕ ↦ if k = 0 then (-1 : ℝ) else 1 - 1 / ((k : ℝ) + 1))
        atTop (𝓝 (1 : ℝ)) := by
  let Sseq : ℕ → Set ℝ :=
    fun k ↦ if k = 0 then (∅ : Set ℝ) else Set.Icc (0 : ℝ) (1 - 1 / ((k : ℝ) + 1))
  let w : ℕ → ℝ := fun k ↦ if k = 0 then (-1 : ℝ) else 1 - 1 / ((k : ℝ) + 1)
  let z : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 1)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hSseq_mono : Monotone Sseq := by
    intro a b hab
    cases a with
    | zero => simp [Sseq]
    | succ a =>
      have hb0 : b ≠ 0 := by omega
      simp only [Sseq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hb0]
      intro i hi
      refine ⟨hi.1, hi.2.trans ?_⟩
      have hab' : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hpos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) + 1 := by positivity
      linarith [one_div_le_one_div_of_le hpos (by linarith : ((a + 1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) + 1)]
  have hSseq_sub : ∀ k, Sseq k ⊆ Set.Icc (0 : ℝ) 1 := by
    intro k
    cases k with
    | zero => simp [Sseq]
    | succ k =>
      simp only [Sseq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      intro i hi
      exact ⟨hi.1, hi.2.trans (sub_le_self 1 (by positivity))⟩
  have hw_mem : ∀ k, w k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    cases k with
    | zero => simp [w]
    | succ k =>
      simp only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Set.mem_Icc]
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      have hdiv : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 := (div_le_one hk).2 (by linarith)
      exact ⟨by linarith, sub_le_self 1 (by positivity)⟩
  have hz_mem : ∀ k, z (k + 1) ∈ Sseq (k + 1) := by
    intro k
    simp only [z, Sseq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Set.mem_Icc]
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 := (div_le_one hk).2 (by linarith)
    exact ⟨by linarith, le_rfl⟩
  have hcut : ∀ k, ∀ i ∈ Set.Icc (0 : ℝ) 1,
      i - w k ≤ z (k + 1) - w k + δ (k + 1) := by
    intro k i hi
    simp only [z, δ]
    linarith [hi.2]
  have hfeas : ∀ k, ∀ i ∈ Sseq k, i - w k ≤ 0 := by
    intro k i hi
    cases k with
    | zero => simp [Sseq] at hi
    | succ k =>
      simp only [Sseq, w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Set.mem_Icc] at hi ⊢
      linarith [hi.2]
  have hepsMin : ∀ k, ∀ w' ∈ Set.Icc (-1 : ℝ) 1,
      (∀ i ∈ Sseq k, i - w' ≤ 0) → w k ≤ w' + 0 := by
    intro k w' hw' hsub
    cases k with
    | zero =>
      simp only [w, ↓reduceIte, add_zero]
      exact hw'.1
    | succ k =>
      have hmem : 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) ∈ Sseq (k + 1) := hz_mem k
      have hle := hsub _ hmem
      simp only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      linarith
  have hdelta : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    simpa only [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))
  have hw_lim : Tendsto w atTop (𝓝 (1 : ℝ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h_eq : (fun k : ℕ ↦ w (k + 1)) = (fun k : ℕ ↦ 1 - δ (k + 1)) := by
      ext k
      simp [w, δ]
    rw [h_eq]
    have hδ_shift : Tendsto (fun k : ℕ ↦ δ (k + 1)) atTop (𝓝 (0 : ℝ)) :=
      hdelta.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_zero] using tendsto_const_nhds.sub hδ_shift
  exact ⟨⟨hSseq_mono, hSseq_sub, hw_mem, hz_mem, hcut, hfeas, hepsMin,
    fun _ ↦ le_rfl, tendsto_const_nhds, hdelta⟩, hw_lim⟩

/-- The positive witness on `ℝ` achieves optimality at `w₀ = 1` via
`IsOuterApproxSeq.isMinOn_of_tendsto`. -/
theorem outerApprox_real_pos_isMinOn :
    IsMinOn (fun w : ℝ ↦ w) {w' ∈ Set.Icc (-1 : ℝ) 1 | ∀ i ∈ Set.Icc (0 : ℝ) 1, i - w' ≤ 0} 1 :=
  outerApprox_real_pos_isOuterApproxSeq.1.isMinOn_of_tendsto isClosed_Icc
    outerApprox_real_pos_equicontinuous continuousOn_id strictMono_id
    outerApprox_real_pos_isOuterApproxSeq.2

/-- Non-equicontinuity witness on `ℝ`: the family `ψ i w = if i ≤ 0 then 1 else max 0 (min 1
(w / i - 1))` fails `IsEquicontinuousFamilyOn` on `C = [0, 1]` across `S = [0, 1]`. -/
theorem outerApprox_real_neg_not_equicontinuous :
    ¬ IsEquicontinuousFamilyOn (fun i w : ℝ ↦ if i ≤ 0 then 1 else max 0 (min 1 (w / i - 1)))
        (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro hequi
  obtain ⟨δ, hδ, hball⟩ := hequi 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) (by norm_num)
  let w' : ℝ := min 1 (δ / 2)
  have hw'_pos : 0 < w' := lt_min zero_lt_one (half_pos hδ)
  have hw'_mem : w' ∈ Set.Icc (0 : ℝ) 1 := ⟨hw'_pos.le, min_le_left _ _⟩
  have hw'_dist : dist w' 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hw'_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  let i : ℝ := w' / 2
  have hi_pos : 0 < i := half_pos hw'_pos
  have hi_mem : i ∈ Set.Icc (0 : ℝ) 1 := ⟨hi_pos.le, (half_le_self hw'_pos.le).trans hw'_mem.2⟩
  have hle := hball w' hw'_mem hw'_dist i hi_mem
  have hnot : ¬ i ≤ 0 := not_le_of_gt hi_pos
  have hdiv : w' / i = 2 := by
    dsimp only [i]
    field_simp [hw'_pos.ne']
  have hzero : 0 / i - 1 = -1 := by simp
  simp only [hnot, ↓reduceIte, hdiv, hzero] at hle
  norm_num at hle

/-- Sharpness witness on `ℝ`: for the non-equicontinuous family of
`outerApprox_real_neg_not_equicontinuous` with `ψ₀ w = -w`, all hypotheses of `IsOuterApproxSeq`
hold and `w k = (1 / 2) ^ k → 0`, yet `w₀ = 0` violates `∀ i ∈ S, ψ i 0 ≤ 0`. -/
theorem outerApprox_real_neg_isOuterApproxSeq :
    IsOuterApproxSeq (fun w : ℝ ↦ -w)
      (fun i w : ℝ ↦ if i ≤ 0 then 1 else max 0 (min 1 (w / i - 1)))
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (fun k ↦ Set.Icc ((1 / 2 : ℝ) ^ k) 1)
      (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ (1 / 2 : ℝ) ^ k) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 (0 : ℝ)) := by
  let ψ : ℝ → ℝ → ℝ := fun i w ↦ if i ≤ 0 then 1 else max 0 (min 1 (w / i - 1))
  let Sseq : ℕ → Set ℝ := fun k ↦ Set.Icc ((1 / 2 : ℝ) ^ k) 1
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hpow_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ k := fun k ↦ pow_pos (by norm_num) k
  have hpow_le_one : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have hSseq_mono : Monotone Sseq := by
    intro a b hab i hi
    refine ⟨le_trans ?_ hi.1, hi.2⟩
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hSseq_sub : ∀ k, Sseq k ⊆ Set.Icc (0 : ℝ) 1 := fun k i hi ↦
    ⟨(hpow_pos k).le.trans hi.1, hi.2⟩
  have hw_mem : ∀ k, w k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hpow_pos k).le, hpow_le_one k⟩
  have hz_mem : ∀ k, w (k + 1) ∈ Sseq (k + 1) := fun k ↦ ⟨le_rfl, hpow_le_one (k + 1)⟩
  have hcut : ∀ k, ∀ i ∈ Set.Icc (0 : ℝ) 1, ψ i (w k) ≤ ψ (w (k + 1)) (w k) + 0 := by
    intro k i _
    have hle_one : ψ i (w k) ≤ 1 := by
      dsimp only [ψ]
      split_ifs
      · exact le_rfl
      · exact max_le (by norm_num) (min_le_left _ _)
    have hnot : ¬ w (k + 1) ≤ 0 := not_le_of_gt (hpow_pos (k + 1))
    have hdiv : w k / w (k + 1) = 2 := by
      dsimp only [w]
      rw [pow_succ]
      field_simp [(hpow_pos k).ne']
    have hval : ψ (w (k + 1)) (w k) = 1 := by
      simp only [ψ, hnot, ↓reduceIte, hdiv]
      norm_num
    linarith
  have hfeas : ∀ k, ∀ i ∈ Sseq k, ψ i (w k) ≤ 0 := by
    intro k i hi
    have hi_pos : 0 < i := lt_of_lt_of_le (hpow_pos k) hi.1
    have hnot : ¬ i ≤ 0 := not_le_of_gt hi_pos
    have hdiv : w k / i ≤ 1 := (div_le_one hi_pos).2 hi.1
    simp only [ψ, hnot, ↓reduceIte]
    exact max_le le_rfl (min_le_of_right_le (sub_nonpos.2 hdiv))
  have hepsMin : ∀ k, ∀ w' ∈ Set.Icc (0 : ℝ) 1,
      (∀ i ∈ Sseq k, ψ i w' ≤ 0) → -(w k) ≤ -w' + 0 := by
    intro k w' _ hsub
    have hle := hsub (w k) ⟨le_rfl, hpow_le_one k⟩
    have hnot : ¬ w k ≤ 0 := not_le_of_gt (hpow_pos k)
    simp only [ψ, hnot, ↓reduceIte] at hle
    have hmin : min 1 (w' / w k - 1) ≤ 0 := (max_le_iff.1 hle).2
    have hdiv : w' / w k - 1 ≤ 0 := by
      rcases min_le_iff.1 hmin with h1 | h2
      · linarith
      · exact h2
    have hwk : w' ≤ w k := (div_le_one (hpow_pos k)).1 (sub_nonpos.1 hdiv)
    linarith
  have hw_lim : Tendsto w atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨⟨hSseq_mono, hSseq_sub, hw_mem, hz_mem, hcut, hfeas, hepsMin,
    fun _ ↦ le_rfl, tendsto_const_nhds, tendsto_const_nhds⟩, hw_lim⟩

/-- The limit `w₀ = 0` of the non-equicontinuous witness violates `∀ i ∈ S, ψ i w₀ ≤ 0` at
`i = 0 ∈ [0, 1]`. -/
theorem outerApprox_real_neg_violates_limit :
    ¬ (∀ i ∈ Set.Icc (0 : ℝ) 1,
        (if i ≤ 0 then (1 : ℝ) else max 0 (min 1 ((0 : ℝ) / i - 1))) ≤ 0) := by
  intro h
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  norm_num at h0

end Witnesses

end VariationalAnalysis
