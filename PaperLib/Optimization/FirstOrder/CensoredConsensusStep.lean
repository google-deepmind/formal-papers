/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.GraphLaplacianOperators
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Monoid

/-!
# Communication-Censored Consensus ADMM Step, Optimality, and Quasi-Fejér Tools

Core algorithmic primitives and analytical building blocks for Communication-Censored Consensus
ADMM (CC-ADMM) on a finite undirected graph $G = (V, E)$ with real inner product space $E$:

* Deterministic quasi-Fejér convergence lemmas (`tendsto_of_quasiFejer_mul`,
  `quasiFejer_of_one_sub_le`) for multiplicative and additive error bounds.
* Consensus optimality (`IsConsensusMin`), consensus KKT saddle-point conditions
  (`IsConsensusKKT`, `IsConsensusKKT.isConsensusMin`), the CC-ADMM iterate (`CcAdmmIterate`),
  local primal subproblem (`ccAdmmPrimalObj`, `ccAdmmPrimalUpdate`,
  `isMin_ccAdmmPrimalObj_iff_eq_ccAdmmPrimalUpdate`), censored step operator (`ccAdmmStep`),
  iteration sequence (`ccAdmmIter`, `ccAdmmIter_nu_sum_eq_zero`), and Lyapunov function
  (`ccAdmmLyapunov`, `ccAdmmLyapunov_nonneg`).
* One-step censoring error bound (`ccAdmmStep_censor_error_norm_le`) and proximal
  subdifferential inclusion (`ccAdmmStep_subdifferential`).

## References

* Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin,
  *Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids*,
  arXiv:2207.12664 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Deterministic quasi-Fejér convergence lemmas -/

section QuasiFejer

/-- Deterministic multiplicative quasi-Fejér lemma: if `V k ≥ 0`, `a k ≥ 0`, `Summable η`,
`Summable β` (`η k, β k ≥ 0`), and `V (k + 1) + a (k + 1) ≤ (1 + η k) * V k + β k` for all
`k ≥ K₀`, then `V` converges to a finite limit and `Summable a`. -/
theorem tendsto_of_quasiFejer_mul {V a η β : ℕ → ℝ} {K₀ : ℕ}
    (hV : ∀ k, 0 ≤ V k) (ha : ∀ k, 0 ≤ a k) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ k, 0 ≤ β k)
    (hη_sum : Summable η) (hβ_sum : Summable β)
    (hstep : ∀ k ≥ K₀, V (k + 1) + a (k + 1) ≤ (1 + η k) * V k + β k) :
    (∃ L : ℝ, Tendsto V atTop (𝓝 L)) ∧ Summable a := by
  let P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.Ico K₀ k, (1 + η j)
  have hP_pos : ∀ k, 0 < P k := fun k ↦
    Finset.prod_pos fun j _ ↦ by linarith [hη j]
  have hP_ge_one : ∀ k, 1 ≤ P k := fun k ↦
    Finset.one_le_prod₀ fun j _ ↦ by linarith [hη j]
  have hP_mono : Monotone P := fun m n hmn ↦
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Ico_subset_Ico_right hmn)
      (fun j _ ↦ by linarith [hη j]) (fun j _ _ ↦ by linarith [hη j])
  have hP_bdd : ∀ k, P k ≤ Real.exp (∑' j, η j) := fun k ↦ by
    calc P k ≤ ∏ j ∈ Finset.Ico K₀ k, Real.exp (η j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hη j])
            fun j _ ↦ by linarith [Real.add_one_le_exp (η j)]
      _ = Real.exp (∑ j ∈ Finset.Ico K₀ k, η j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' j, η j) :=
          Real.exp_le_exp.mpr (hη_sum.sum_le_tsum _ fun j _ ↦ hη j)
  have hP_succ : ∀ k ≥ K₀, P (k + 1) = (1 + η k) * P k := fun k hk ↦ by
    dsimp only [P]
    rw [Finset.prod_Ico_succ_top hk, mul_comm]
  let tailβ : ℕ → ℝ := fun k ↦ ∑' j, β (j + k)
  have htail_sum : ∀ k, (∑ j ∈ Finset.range k, β j) + tailβ k = ∑' j, β j := fun k ↦
    hβ_sum.sum_add_tsum_nat_add k
  have htail_eq : ∀ k, tailβ k = β k + tailβ (k + 1) := fun k ↦ by
    have h1 := htail_sum k
    have h2 := htail_sum (k + 1)
    rw [Finset.sum_range_succ] at h2
    linarith
  have htail_nn : ∀ k, 0 ≤ tailβ k := fun k ↦ tsum_nonneg fun j ↦ hβ _
  let W : ℕ → ℝ := fun k ↦ V k / P k + tailβ k
  have hW_step : ∀ k ≥ K₀, W (k + 1) + a (k + 1) / P (k + 1) ≤ W k := fun k hk ↦ by
    have hdiv : V (k + 1) / P (k + 1) + a (k + 1) / P (k + 1) ≤
        V k / P k + β k / P (k + 1) := by
      have hst := div_le_div_of_nonneg_right (hstep k hk) (hP_pos (k + 1)).le
      rw [add_div, add_div] at hst
      conv at hst => rhs; lhs; rw [hP_succ k hk]
      rw [mul_div_mul_left _ _ (by linarith [hη k])] at hst
      exact hst
    have hβle : β k / P (k + 1) ≤ β k := div_le_self (hβ k) (hP_ge_one (k + 1))
    dsimp only [W]; rw [htail_eq k]; linarith
  have hW_anti : Antitone (fun m ↦ W (m + K₀)) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hm := hW_step (m + K₀) (Nat.le_add_left K₀ m)
      have hnn : 0 ≤ a (m + K₀ + 1) / P (m + K₀ + 1) :=
        div_nonneg (ha _) (hP_pos _).le
      rw [show m + 1 + K₀ = m + K₀ + 1 by omega]
      linarith
  have hW_bdd : BddBelow (range (fun m ↦ W (m + K₀))) :=
    ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ add_nonneg (div_nonneg (hV _) (hP_pos _).le) (htail_nn _)⟩
  have hW_tend : Tendsto (fun m ↦ W (m + K₀)) atTop (𝓝 (⨅ m, W (m + K₀))) :=
    tendsto_atTop_ciInf hW_anti hW_bdd
  have htail_tend : Tendsto tailβ atTop (𝓝 0) := by
    have hsub : tailβ = fun k ↦ (∑' j, β j) - ∑ j ∈ Finset.range k, β j :=
      funext fun k ↦ eq_sub_of_add_eq' (htail_sum k)
    rw [hsub]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j, β j)).sub hβ_sum.hasSum.tendsto_sum_nat
  have hP_tend : Tendsto P atTop (𝓝 (⨆ k, P k)) :=
    tendsto_atTop_ciSup hP_mono ⟨Real.exp (∑' j, η j), fun _ ⟨k, hk⟩ ↦ hk ▸ hP_bdd k⟩
  have hV_tend_shift : Tendsto (fun m ↦ V (m + K₀)) atTop
      (𝓝 (((⨅ m, W (m + K₀)) - 0) * (⨆ k, P k))) := by
    have hdiv_tend : Tendsto (fun m ↦ V (m + K₀) / P (m + K₀)) atTop
        (𝓝 ((⨅ m, W (m + K₀)) - 0)) := by
      have heq : (fun m ↦ V (m + K₀) / P (m + K₀)) =
          fun m ↦ W (m + K₀) - tailβ (m + K₀) := by ext m; dsimp only [W]; ring
      rw [heq]
      exact hW_tend.sub (htail_tend.comp (tendsto_add_atTop_nat K₀))
    have hmul := hdiv_tend.mul (hP_tend.comp (tendsto_add_atTop_nat K₀))
    refine hmul.congr fun m ↦ ?_
    change V (m + K₀) / P (m + K₀) * P (m + K₀) = V (m + K₀)
    rw [div_mul_cancel₀ _ (hP_pos (m + K₀)).ne']
  have hV_tend : Tendsto V atTop (𝓝 (((⨅ m, W (m + K₀)) - 0) * (⨆ k, P k))) :=
    (tendsto_add_atTop_iff_nat K₀).mp hV_tend_shift
  have ha_sum_shift : Summable (fun m ↦ a (m + (K₀ + 1))) := by
    let M := Real.exp (∑' j, η j)
    have hM_pos : 0 < M := Real.exp_pos _
    refine summable_of_sum_range_le (c := M * W K₀) (fun m ↦ ha _) fun K ↦ ?_
    have hsum_div : ∑ m ∈ Finset.range K, a (m + (K₀ + 1)) / P (m + (K₀ + 1)) ≤ W K₀ := by
      have htel : ∑ m ∈ Finset.range K, a (m + (K₀ + 1)) / P (m + (K₀ + 1)) ≤
          W K₀ - W (K + K₀) := by
        induction K with
        | zero => simp
        | succ K ih =>
          have hs := hW_step (K + K₀) (Nat.le_add_left K₀ K)
          rw [Finset.sum_range_succ, show K + 1 + K₀ = K + K₀ + 1 by omega,
            show K + (K₀ + 1) = K + K₀ + 1 by omega]
          linarith
      have hWK : 0 ≤ W (K + K₀) :=
        add_nonneg (div_nonneg (hV _) (hP_pos _).le) (htail_nn _)
      linarith
    have hle : ∑ m ∈ Finset.range K, a (m + (K₀ + 1)) ≤
        M * ∑ m ∈ Finset.range K, a (m + (K₀ + 1)) / P (m + (K₀ + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← mul_div_assoc, le_div_iff₀ (hP_pos _), mul_comm (a _)]
      exact mul_le_mul_of_nonneg_right (hP_bdd _) (ha _)
    exact hle.trans (mul_le_mul_of_nonneg_left hsum_div hM_pos.le)
  exact ⟨⟨_, hV_tend⟩, (summable_nat_add_iff (K₀ + 1)).mp ha_sum_shift⟩

/-- Multiplicative-perturbation quasi-Fejér wrapper for `(1 - δ k) * V (k + 1) + a (k + 1) ≤
V k + β k` with `Summable δ` (`0 ≤ δ k`). -/
theorem quasiFejer_of_one_sub_le {V a δ β : ℕ → ℝ}
    (hV : ∀ k, 0 ≤ V k) (ha : ∀ k, 0 ≤ a k) (hδ : ∀ k, 0 ≤ δ k) (hβ : ∀ k, 0 ≤ β k)
    (hδ_sum : Summable δ) (hβ_sum : Summable β)
    (hstep : ∀ k, (1 - δ k) * V (k + 1) + a (k + 1) ≤ V k + β k) :
    (∃ L : ℝ, Tendsto V atTop (𝓝 L)) ∧ Summable a := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hδ_sum.tendsto_atTop_zero.eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2))
  have h2δ : Summable fun k ↦ 2 * δ k := by
    simpa only [smul_eq_mul] using hδ_sum.const_smul (2 : ℝ)
  have h2β : Summable fun k ↦ 2 * β k := by
    simpa only [smul_eq_mul] using hβ_sum.const_smul (2 : ℝ)
  refine tendsto_of_quasiFejer_mul (K₀ := K₀) hV ha (fun k ↦ mul_nonneg zero_le_two (hδ k))
    (fun k ↦ mul_nonneg zero_le_two (hβ k)) h2δ h2β fun k hk ↦ ?_
  have hδk : δ k ≤ 1 / 2 := hK₀ k hk
  have hpos : 0 < 1 - δ k := by linarith
  have hinv_nn : 0 ≤ (1 - δ k)⁻¹ := inv_nonneg.mpr hpos.le
  have hmul : V (k + 1) + (1 - δ k)⁻¹ * a (k + 1) ≤ (1 - δ k)⁻¹ * (V k + β k) := by
    have h := mul_le_mul_of_nonneg_left (hstep k) hinv_nn
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h
  have hinv_ge_one : 1 ≤ (1 - δ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]; linarith [hδ k]
  have ha_le : a (k + 1) ≤ (1 - δ k)⁻¹ * a (k + 1) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_ge_one (ha (k + 1))
  have hinv_le : (1 - δ k)⁻¹ ≤ 1 + 2 * δ k := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    have hsq : 0 ≤ δ k * (1 - 2 * δ k) := mul_nonneg (hδ k) (by linarith)
    linarith
  have hinv2 : (1 - δ k)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith
  have hrhs : (1 - δ k)⁻¹ * (V k + β k) ≤ (1 + 2 * δ k) * V k + 2 * β k := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hinv_le (hV k))
      (mul_le_mul_of_nonneg_right hinv2 (hβ k))
  linarith

end QuasiFejer

/-! ### 2. CC-ADMM iterate, consensus KKT conditions, and iteration operator -/

section CcAdmmDefs

/-- Iterate of Communication-Censored Consensus ADMM on graph `V` with local vectors in `E`:
primal iterates `x`, last broadcast states `xHat`, and local dual multipliers `nu`. -/
@[ext]
structure CcAdmmIterate (V E : Type*) where
  /-- Local primal iterates `x v`. -/
  x : V → E
  /-- Last broadcast states `xHat v`. -/
  xHat : V → E
  /-- Local dual multipliers `nu v`. -/
  nu : V → E

/-- Consensus optimality for $\min \sum_v f_v(z)$ over $z \in E$: `xStar` achieves minimum total
cost among all constant tuples. -/
def IsConsensusMin {V E : Type*} [Fintype V] (f : V → E → EReal) (xStar : E) : Prop :=
  ∀ z : E, ∑ v : V, f v xStar ≤ ∑ v : V, f v z

theorem isConsensusMin_def {V E : Type*} [Fintype V] (f : V → E → EReal) (xStar : E) :
    IsConsensusMin f xStar = (∀ z : E, ∑ v : V, f v xStar ≤ ∑ v : V, f v z) := by
  rfl

@[simp, grind =]
theorem isConsensusMin_iff {V E : Type*} [Fintype V] (f : V → E → EReal) (xStar : E) :
    IsConsensusMin f xStar ↔ ∀ z : E, ∑ v : V, f v xStar ≤ ∑ v : V, f v z := by
  rfl

section InnerProductDefs

variable {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Consensus KKT saddle-point condition: balanced dual multipliers $\sum_v \nu^*_v = 0$ and
$-\nu^*_v \in \partial f_v(x^*)$ for every $v \in V$. -/
def IsConsensusKKT (f : V → E → EReal) (xStar : E) (nuStar : V → E) : Prop :=
  ∑ v : V, nuStar v = 0 ∧ ∀ v : V, -nuStar v ∈ TauCeti.subdifferential (innerₗ E) (f v) xStar

theorem isConsensusKKT_def (f : V → E → EReal) (xStar : E) (nuStar : V → E) :
    IsConsensusKKT f xStar nuStar =
      (∑ v : V, nuStar v = 0 ∧
        ∀ v : V, -nuStar v ∈ TauCeti.subdifferential (innerₗ E) (f v) xStar) := by
  rfl

@[simp, grind =]
theorem isConsensusKKT_iff (f : V → E → EReal) (xStar : E) (nuStar : V → E) :
    IsConsensusKKT f xStar nuStar ↔
      ∑ v : V, nuStar v = 0 ∧
        ∀ v : V, -nuStar v ∈ TauCeti.subdifferential (innerₗ E) (f v) xStar := by
  rfl

/-- Any consensus KKT pair `(xStar, nuStar)` globally minimizes the consensus objective
`z ↦ ∑ v, f v z`. -/
theorem IsConsensusKKT.isConsensusMin {f : V → E → EReal} {xStar : E} {nuStar : V → E}
    (hkkt : IsConsensusKKT f xStar nuStar) : IsConsensusMin f xStar := by
  intro z
  have hle : ∀ v : V, f v xStar + (⟪z - xStar, -nuStar v⟫ : EReal) ≤ f v z := fun v ↦ by
    have h := TauCeti.add_le_of_mem_subdifferential (innerₗ E) (hkkt.2 v) z
    rwa [innerₗ_apply_apply] at h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hle v
  have hbot_star : ∀ v : V, f v xStar ≠ ⊥ := fun v ↦
    TauCeti.ne_bot_of_mem_subdifferential _ (hkkt.2 v)
  have htop_star : ∀ v : V, f v xStar ≠ ⊤ := fun v ↦
    TauCeti.ne_top_of_mem_subdifferential _ (hkkt.2 v)
  have hadd_sum : ∑ v : V, (f v xStar + (⟪z - xStar, -nuStar v⟫ : EReal)) =
      (∑ v : V, f v xStar) + ((∑ v : V, ⟪z - xStar, -nuStar v⟫ : ℝ) : EReal) := by
    have hcoe : ∀ v : V, f v xStar = ((f v xStar).toReal : EReal) := fun v ↦
      (EReal.coe_toReal (htop_star v) (hbot_star v)).symm
    conv_lhs => arg 2; ext v; rw [hcoe v, ← EReal.coe_add]
    rw [← EReal.coe_finsetSum, Finset.sum_add_distrib, EReal.coe_add, EReal.coe_finsetSum,
      EReal.coe_finsetSum]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ (hcoe v).symm
  have hzero : ∑ v : V, ⟪z - xStar, -nuStar v⟫ = 0 := by
    rw [← inner_sum, Finset.sum_neg_distrib, hkkt.1, neg_zero, inner_zero_right]
  rw [hadd_sum, hzero, EReal.coe_zero, add_zero] at hsum
  exact hsum

/-- Local augmented subproblem objective for node `v` in CC-ADMM with step size `c`. -/
def ccAdmmPrimalObj (f : V → E → EReal) (c : ℝ) (s : CcAdmmIterate V E) (v : V) (z : E) :
    EReal :=
  f v z + ((⟪s.nu v - c • graphSignlessLapOp G s.xHat v, z⟫ +
    c * (G.degree v : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)

theorem ccAdmmPrimalObj_def (f : V → E → EReal) (c : ℝ) (s : CcAdmmIterate V E) (v : V)
    (z : E) :
    ccAdmmPrimalObj G f c s v z = f v z + ((⟪s.nu v - c • graphSignlessLapOp G s.xHat v, z⟫ +
      c * (G.degree v : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem ccAdmmPrimalObj_apply (f : V → E → EReal) (c : ℝ) (s : CcAdmmIterate V E) (v : V)
    (z : E) :
    ccAdmmPrimalObj G f c s v z =
      f v z + ((⟪s.nu v - c • ∑ u ∈ G.neighborFinset v, (s.xHat v + s.xHat u), z⟫ +
        c * (G.degree v : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [ccAdmmPrimalObj_def, graphSignlessLapOp_apply]

/-- Closed-form proximal evaluation of the CC-ADMM local primal update at node `v`. -/
def ccAdmmPrimalUpdate (f : V → E → EReal) (c : ℝ) (s : CcAdmmIterate V E) (v : V) : E :=
  let d : ℝ := G.degree v
  TauCeti.proximalMap (f v) (Real.toNNReal (1 / (2 * c * d)))
    ((1 / (2 * d)) • graphSignlessLapOp G s.xHat v - (1 / (2 * c * d)) • s.nu v)

theorem ccAdmmPrimalUpdate_def (f : V → E → EReal) (c : ℝ) (s : CcAdmmIterate V E) (v : V) :
    ccAdmmPrimalUpdate G f c s v =
      TauCeti.proximalMap (f v) (Real.toNNReal (1 / (2 * c * (G.degree v : ℝ))))
        ((1 / (2 * (G.degree v : ℝ))) • graphSignlessLapOp G s.xHat v -
          (1 / (2 * c * (G.degree v : ℝ))) • s.nu v) := by
  rfl

/-- Exact global minimality characterization for `ccAdmmPrimalObj` via `ccAdmmPrimalUpdate`
when `0 < c` and `0 < G.degree v`. -/
theorem isMin_ccAdmmPrimalObj_iff_eq_ccAdmmPrimalUpdate [CompleteSpace E] {f : V → E → EReal}
    {c : ℝ} {s : CcAdmmIterate V E} {v : V} (hf_prop : TauCeti.IsProper (f v))
    (hf_conv : Convex ℝ {p : E × ℝ | f v p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous (f v)) (hc : 0 < c) (hdeg : 0 < G.degree v) (z' : E) :
    (∀ z : E, ccAdmmPrimalObj G f c s v z' ≤ ccAdmmPrimalObj G f c s v z) ↔
      z' = ccAdmmPrimalUpdate G f c s v := by
  let d : ℝ := G.degree v
  have hd : 0 < d := Nat.cast_pos.mpr hdeg
  let τ : ℝ≥0 := Real.toNNReal (1 / (2 * c * d))
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (by positivity)
  let p : E := s.nu v - c • graphSignlessLapOp G s.xHat v
  let q : E := (1 / (2 * d)) • graphSignlessLapOp G s.xHat v - (1 / (2 * c * d)) • s.nu v
  have hq_eq : q = (-(1 / (2 * c * d))) • p := by
    dsimp only [q, p]
    rw [neg_smul, smul_sub, smul_smul]
    have hmul : (1 / (2 * c * d)) * c = 1 / (2 * d) := by field_simp [hc.ne', hd.ne']
    rw [hmul]; abel
  have hτ_val : (τ : ℝ) = 1 / (2 * c * d) := Real.coe_toNNReal _ (by positivity)
  have hshift : ∀ z : E, ⟪p, z⟫ + c * d * ‖z‖ ^ 2 =
      ‖q - z‖ ^ 2 / (2 * (τ : ℝ)) - c * d * ‖q‖ ^ 2 := fun z ↦ by
    have hcoef : (2 * (τ : ℝ))⁻¹ = c * d := by rw [hτ_val]; field_simp [hc.ne', hd.ne']
    rw [div_eq_mul_inv, hcoef, norm_sub_sq_real]
    have hpq : ⟪p, z⟫ = -(2 * c * d) * ⟪q, z⟫ := by
      have hp_eq : p = (-(2 * c * d)) • q := by
        rw [hq_eq, smul_smul]
        have h1 : (-(2 * c * d)) * (-(1 / (2 * c * d))) = 1 := by field_simp [hc.ne', hd.ne']
        rw [h1, one_smul]
      conv_lhs => rw [hp_eq, real_inner_smul_left]
    rw [hpq, real_inner_comm z q]; ring
  let const : ℝ := -(c * d * ‖q‖ ^ 2)
  have hobj : ∀ z : E, ccAdmmPrimalObj G f c s v z =
      (f v z + ((‖q - z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) + (const : EReal) := fun z ↦ by
    rw [ccAdmmPrimalObj_def]
    change f v z + ((⟪p, z⟫ + c * d * ‖z‖ ^ 2 : ℝ) : EReal) = _
    rw [hshift z, sub_eq_add_neg, show -(c * d * ‖q‖ ^ 2) = const from rfl, EReal.coe_add]
    induction f v z using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.bot_add, EReal.bot_add]
    | top => simp
    | coe r => simp only [← EReal.coe_add, add_assoc]
  have hcancel : ∀ a b : EReal, a + (const : EReal) ≤ b + (const : EReal) ↔ a ≤ b := fun a b ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
    have h1 := add_le_add h (le_refl ((-const : ℝ) : EReal))
    have hc' : ∀ w : EReal, w + (const : EReal) + ((-const : ℝ) : EReal) = w := fun w ↦ by
      induction w using EReal.rec with
      | bot | top => simp
      | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rwa [hc', hc'] at h1
  have heq : (∀ z : E, ccAdmmPrimalObj G f c s v z' ≤ ccAdmmPrimalObj G f c s v z) ↔
      z' ∈ TauCeti.moreauYosidaResolvent (f v) τ q := by
    simp only [hobj, hcancel]
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    exact forall_congr' fun z ↦ by
      simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
  rw [heq, ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hτ,
    ccAdmmPrimalUpdate_def, eq_comm]

/-- Single Communication-Censored Consensus ADMM step at censoring threshold `δ`. -/
def ccAdmmStep (f : V → E → EReal) (c δ : ℝ) (s : CcAdmmIterate V E) : CcAdmmIterate V E :=
  let xNext : V → E := fun v ↦ ccAdmmPrimalUpdate G f c s v
  let xHatNext : V → E := fun v ↦ if δ ≤ ‖s.xHat v - xNext v‖ then xNext v else s.xHat v
  let nuNext : V → E := s.nu + c • graphLapOp G xHatNext
  ⟨xNext, xHatNext, nuNext⟩

theorem ccAdmmStep_def (f : V → E → EReal) (c δ : ℝ) (s : CcAdmmIterate V E) :
    ccAdmmStep G f c δ s =
      let xNext : V → E := fun v ↦ ccAdmmPrimalUpdate G f c s v
      let xHatNext : V → E := fun v ↦ if δ ≤ ‖s.xHat v - xNext v‖ then xNext v else s.xHat v
      ⟨xNext, xHatNext, s.nu + c • graphLapOp G xHatNext⟩ := by
  rfl

@[simp, grind =]
theorem ccAdmmStep_x (f : V → E → EReal) (c δ : ℝ) (s : CcAdmmIterate V E) (v : V) :
    (ccAdmmStep G f c δ s).x v = ccAdmmPrimalUpdate G f c s v := by
  rfl

@[simp, grind =]
theorem ccAdmmStep_xHat (f : V → E → EReal) (c δ : ℝ) (s : CcAdmmIterate V E) (v : V) :
    (ccAdmmStep G f c δ s).xHat v =
      if δ ≤ ‖s.xHat v - ccAdmmPrimalUpdate G f c s v‖ then
        ccAdmmPrimalUpdate G f c s v
      else s.xHat v := by
  rfl

@[simp, grind =]
theorem ccAdmmStep_nu (f : V → E → EReal) (c δ : ℝ) (s : CcAdmmIterate V E) :
    (ccAdmmStep G f c δ s).nu = s.nu + c • graphLapOp G (ccAdmmStep G f c δ s).xHat := by
  rfl

/-- CC-ADMM iteration sequence with threshold schedule `δ : ℕ → ℝ` starting at `s₀`. -/
def ccAdmmIter (f : V → E → EReal) (c : ℝ) (δ : ℕ → ℝ) (s₀ : CcAdmmIterate V E) :
    ℕ → CcAdmmIterate V E
  | 0 => s₀
  | k + 1 => ccAdmmStep G f c (δ k) (ccAdmmIter f c δ s₀ k)

@[simp]
theorem ccAdmmIter_zero (f : V → E → EReal) (c : ℝ) (δ : ℕ → ℝ) (s₀ : CcAdmmIterate V E) :
    ccAdmmIter G f c δ s₀ 0 = s₀ := by
  rfl

@[simp, grind =]
theorem ccAdmmIter_succ (f : V → E → EReal) (c : ℝ) (δ : ℕ → ℝ) (s₀ : CcAdmmIterate V E)
    (k : ℕ) :
    ccAdmmIter G f c δ s₀ (k + 1) =
      ccAdmmStep G f c (δ k) (ccAdmmIter G f c δ s₀ k) := by
  rfl

/-- Dual multiplier balance $\sum_v \nu_v^{(k)} = 0$ is preserved along all CC-ADMM iterates. -/
theorem ccAdmmIter_nu_sum_eq_zero (f : V → E → EReal) (c : ℝ) (δ : ℕ → ℝ)
    {s₀ : CcAdmmIterate V E} (hnu₀ : ∑ v : V, s₀.nu v = 0) (k : ℕ) :
    ∑ v : V, (ccAdmmIter G f c δ s₀ k).nu v = 0 := by
  induction k with
  | zero => exact hnu₀
  | succ k ih =>
    simp only [ccAdmmIter_succ, ccAdmmStep_nu, Pi.add_apply, Pi.smul_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum, ih, sum_graphLapOp_eq_zero, smul_zero, add_zero]

/-- Lyapunov energy measuring squared primal-dual distance from `(xStar, qStar)` in
CC-ADMM: $\frac{1}{4c} \sum_d \|q_d - q^*_d\|^2 + \frac{c}{2} \langle L_+(\hat{x} - x^*),
\hat{x} - x^* \rangle$. -/
def ccAdmmLyapunov (c : ℝ) (xStar : E) (qStar : G.Dart → E) (xHat : V → E)
    (q : G.Dart → E) : ℝ :=
  (1 / (4 * c)) * (∑ d : G.Dart, ‖q d - qStar d‖ ^ 2) +
    (c / 2) * ∑ v : V, ⟪graphSignlessLapOp G (fun w ↦ xHat w - xStar) v, xHat v - xStar⟫

theorem ccAdmmLyapunov_def (c : ℝ) (xStar : E) (qStar : G.Dart → E) (xHat : V → E)
    (q : G.Dart → E) :
    ccAdmmLyapunov G c xStar qStar xHat q =
      (1 / (4 * c)) * (∑ d : G.Dart, ‖q d - qStar d‖ ^ 2) +
        (c / 2) * ∑ v : V, ⟪graphSignlessLapOp G (fun w ↦ xHat w - xStar) v, xHat v - xStar⟫ := by
  rfl

@[simp, grind =]
theorem ccAdmmLyapunov_apply (c : ℝ) (xStar : E) (qStar : G.Dart → E) (xHat : V → E)
    (q : G.Dart → E) :
    ccAdmmLyapunov G c xStar qStar xHat q =
      (1 / (4 * c)) * (∑ d : G.Dart, ‖q d - qStar d‖ ^ 2) +
        (c / 2) * ∑ v : V,
          ⟪∑ u ∈ G.neighborFinset v, ((xHat v - xStar) + (xHat u - xStar)),
            xHat v - xStar⟫ := by
  rw [ccAdmmLyapunov_def]
  simp_rw [graphSignlessLapOp_apply]

theorem ccAdmmLyapunov_nonneg {c : ℝ} (hc : 0 ≤ c) (xStar : E) (qStar : G.Dart → E)
    (xHat : V → E) (q : G.Dart → E) :
    0 ≤ ccAdmmLyapunov G c xStar qStar xHat q := by
  rw [ccAdmmLyapunov_def, sum_inner_graphSignlessLapOp]
  positivity

/-- Censoring discrepancy bound: after one CC-ADMM step at threshold `δ ≥ 0`, every vertex
satisfies `‖s'.xHat v - s'.x v‖ ≤ δ`. -/
theorem ccAdmmStep_censor_error_norm_le {f : V → E → EReal} {c δ : ℝ} (hδ : 0 ≤ δ)
    (s : CcAdmmIterate V E) (v : V) :
    ‖(ccAdmmStep G f c δ s).xHat v - (ccAdmmStep G f c δ s).x v‖ ≤ δ := by
  simp only [ccAdmmStep_xHat, ccAdmmStep_x]
  split_ifs with h
  · simpa [sub_self, norm_zero] using hδ
  · exact (not_le.mp h).le

/-- Subdifferential inclusion for one CC-ADMM step: with `s' = ccAdmmStep G f c δ s` and
censoring error `e = s'.xHat - s'.x`, the perturbed negative dual vector belongs to
`∂(f v)(s'.x v)`. -/
theorem ccAdmmStep_subdifferential [CompleteSpace E] {f : V → E → EReal}
    (hf_prop : ∀ v, TauCeti.IsProper (f v))
    (hf_conv : ∀ v, Convex ℝ {p : E × ℝ | f v p.1 ≤ p.2})
    (hf_lsc : ∀ v, LowerSemicontinuous (f v))
    {c : ℝ} (hc : 0 < c) (hdeg : ∀ v : V, 0 < G.degree v)
    (δ : ℝ) (s : CcAdmmIterate V E) (v : V) :
    let s' := ccAdmmStep G f c δ s;
    let e := s'.xHat - s'.x;
    -s'.nu v - c • graphSignlessLapOp G (s'.xHat - s.xHat) v + (2 * c) • graphDegOp G e v ∈
      TauCeti.subdifferential (innerₗ E) (f v) (s'.x v) := by
  have hd_pos : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
  let τ : ℝ≥0 := Real.toNNReal (1 / (2 * c * (G.degree v : ℝ)))
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (by positivity)
  let p : E := (1 / (2 * (G.degree v : ℝ))) • graphSignlessLapOp G s.xHat v -
    (1 / (2 * c * (G.degree v : ℝ))) • s.nu v
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (hf_prop v) (hf_conv v)
    (hf_lsc v) hτ p
  have hτ_inv : ((τ : ℝ))⁻¹ = 2 * c * (G.degree v : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hc.ne', hd_pos.ne']
  have hx' : (ccAdmmStep G f c δ s).x v = TauCeti.proximalMap (f v) τ p := by
    rw [ccAdmmStep_x, ccAdmmPrimalUpdate_def]
  have hvec : (τ : ℝ)⁻¹ • (p - (ccAdmmStep G f c δ s).x v) =
      -(ccAdmmStep G f c δ s).nu v -
        c • graphSignlessLapOp G ((ccAdmmStep G f c δ s).xHat - s.xHat) v +
        (2 * c) • graphDegOp G
          ((ccAdmmStep G f c δ s).xHat - (ccAdmmStep G f c δ s).x) v := by
    have hnu' : (ccAdmmStep G f c δ s).nu v =
        s.nu v + c • graphLapOp G (ccAdmmStep G f c δ s).xHat v := by
      simp [ccAdmmStep_nu]
    rw [hτ_inv, smul_sub, smul_sub, smul_smul, smul_smul,
      show 2 * c * (G.degree v : ℝ) * (1 / (2 * (G.degree v : ℝ))) = c by
        field_simp [hd_pos.ne'],
      show 2 * c * (G.degree v : ℝ) * (1 / (2 * c * (G.degree v : ℝ))) = 1 by
        field_simp [hc.ne', hd_pos.ne'], one_smul]
    have h2D : (2 * c * (G.degree v : ℝ)) • (ccAdmmStep G f c δ s).x v =
        c • ((2 : ℝ) • graphDegOp G (ccAdmmStep G f c δ s).x v) := by
      simp only [graphDegOp_apply, smul_smul]; ring_nf
    have hdeg_split := congr_fun (two_smul_graphDegOp_eq G (ccAdmmStep G f c δ s).xHat) v
    simp only [Pi.smul_apply, Pi.add_apply] at hdeg_split
    have hdeg_e : (2 * c) • graphDegOp G
        ((ccAdmmStep G f c δ s).xHat - (ccAdmmStep G f c δ s).x) v =
        c • ((2 : ℝ) • graphDegOp G (ccAdmmStep G f c δ s).xHat v) -
          c • ((2 : ℝ) • graphDegOp G (ccAdmmStep G f c δ s).x v) := by
      simp only [graphDegOp_apply, Pi.sub_apply]
      module
    rw [hnu', h2D, hdeg_e, hdeg_split]
    simp only [graphSignlessLapOp_sub, Pi.sub_apply, smul_add, smul_sub]
    abel
  rwa [← hx', hvec] at hsub

end InnerProductDefs

end CcAdmmDefs

end Optimization
