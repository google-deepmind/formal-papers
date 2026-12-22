/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.VariableMetricProx

import PaperLib.Analysis.Variational.InfimalConvolution
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Multi-Block ADMM: KKT Duality, Subproblems, and 2-Block Convergence

General Hilbert-space theory of the alternating direction method of multipliers (ADMM) for linearly
constrained separable convex optimization on finite products of real Hilbert spaces:
$$\min_{x} \sum_{c=0}^{C-1} f_c(x_c) \qquad \text{s.t.} \quad \sum_{c=0}^{C-1} A_c x_c = b$$
where $f_c \colon E_c \to \overline{\mathbb{R}}$, $A_c \colon E_c \to_{\mathrm{cont}} F$,
$b \in F$, and penalty parameter $\rho > 0$. The Han–Yuan strongly convex multi-block convergence
theorem and concrete non-vacuity / sharpness witnesses live in the companion module
`PaperLib.Optimization.FirstOrder.HanYuanAdmm`.

## Main declarations

* **Primal, dual, KKT optimality & augmented Lagrangian**: `Optimization.multiBlockObj`,
  `Optimization.multiBlockResidual`, `Optimization.IsMultiBlockFeasible`,
  `Optimization.IsMultiBlockMin`, `Optimization.multiBlockDualObj`,
  `Optimization.IsMultiBlockDualMin`, `Optimization.IsMultiBlockKKT`,
  `Optimization.IsMultiBlockKKT.isMultiBlockMin`,
  `Optimization.IsMultiBlockKKT.isMultiBlockDualMin`,
  `Optimization.zero_le_multiBlockObj_add_multiBlockDualObj`,
  `Optimization.eq_of_isMultiBlockMin_of_strongConvex`, `Optimization.multiBlockAugLag`.
* **Block subproblems & ADMM iteration**: `Optimization.multiBlockPartialResidual`,
  `Optimization.add_multiBlockPartialResidual_eq_residual_add`, `Optimization.multiBlockSubObj`,
  `Optimization.IsMultiBlockSubMin`, `Optimization.isMultiBlockSubMin_iff_mem_subdifferential`,
  `Optimization.existsUnique_isMultiBlockSubMin_of_injective`,
  `Optimization.existsUnique_isMultiBlockSubMin_of_strongConvex`,
  `Optimization.existsUnique_isMultiBlockSubMin`, `Optimization.IsMultiBlockAdmmSeq`,
  `Optimization.multiBlockAdmmStep`, `Optimization.multiBlockAdmmIter`,
  `Optimization.isMultiBlockAdmmSeq_multiBlockAdmmIter`, `Optimization.exists_isMultiBlockAdmmSeq`.
* **Subdifferential closedness & 2-block convergence**:
  `Optimization.mem_subdifferential_of_tendsto`, `Optimization.twoBlockAdmmLyapunov`,
  `Optimization.twoBlockAdmmLyapunov_step_le`, `Optimization.antitone_twoBlockAdmmLyapunov`, and
  `Optimization.tendsto_of_isMultiBlockAdmmSeq_two` (2-block ADMM convergence under injectivity).

## References

* João F. C. Mota, *Communication-Efficient Algorithms For Distributed Optimization*,
  arXiv:1312.0263 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### Private algebraic, analytic, and Lyapunov helpers -/

section PrivateHelpers

private lemma coe_sum_ereal {C : ℕ} (g : Fin C → ℝ) :
    ((∑ c : Fin C, g c : ℝ) : EReal) = ∑ c : Fin C, (g c : EReal) := by
  classical
  suffices ∀ s : Finset (Fin C), ((∑ c ∈ s, g c : ℝ) : EReal) = ∑ c ∈ s, (g c : EReal) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, EReal.coe_add, ih]

private lemma sum_eq_top_of_mem_ereal {C : ℕ} {g : Fin C → EReal} {c : Fin C}
    (hbot : ∀ d, g d ≠ ⊥) (hc : g c = ⊤) : ∑ d : Fin C, g d = ⊤ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ c), hc, EReal.top_add_of_ne_bot]
  suffices ∀ s : Finset (Fin C), ∑ d ∈ s, g d ≠ ⊥ from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert d s hd ih => rw [Finset.sum_insert hd]; exact EReal.add_ne_bot_iff.mpr ⟨hbot d, ih⟩

private lemma sum_inner_neg_adjoint {C : ℕ} {E : Fin C → Type*} {F : Type*}
    [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)] [∀ c, CompleteSpace (E c)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : ∀ c : Fin C, E c →L[ℝ] F) (u : ∀ c : Fin C, E c) (lam : F) :
    (∑ c : Fin C, ⟪u c, -(A c).adjoint lam⟫_ℝ) = -⟪∑ c : Fin C, A c (u c), lam⟫_ℝ := by
  simp_rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, Finset.sum_neg_distrib]
  rw [← sum_inner]

private lemma mem_subdifferential_innerₗ_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x v : H} :
    v ∈ TauCeti.subdifferential (innerₗ H) φ x ↔
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ y : H, φ x + (⟪y - x, v⟫_ℝ : EReal) ≤ φ y := by
  simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply]

private lemma subdifferential_innerₗ_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x₁ x₂ v₁ v₂ : H}
    (h₁ : v₁ ∈ TauCeti.subdifferential (innerₗ H) φ x₁)
    (h₂ : v₂ ∈ TauCeti.subdifferential (innerₗ H) φ x₂) :
    0 ≤ ⟪x₁ - x₂, v₁ - v₂⟫_ℝ := by
  have hm := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) h₂ h₁
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hm
  rw [inner_sub_right]; linarith

private lemma exists_pos_mul_norm_sq_le_norm_sq_of_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : E →L[ℝ] F}
    (hinj : Function.Injective A) : ∃ σ : ℝ, 0 < σ ∧ ∀ u : E, σ * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 := by
  let S : Set E := Metric.sphere (0 : E) 1
  by_cases hSne : S.Nonempty
  · obtain ⟨u₀, hu₀S, hu₀min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hSne ((A.continuous.norm).pow 2).continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀S; norm_num at hu₀S
    have hAu₀ : A u₀ ≠ 0 := fun h0 ↦ hu₀_ne (hinj (h0.trans (map_zero A).symm))
    refine ⟨‖A u₀‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hAu₀), fun u ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hvS : (‖u‖⁻¹ • u) ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
      have hminv : ‖A u₀‖ ^ 2 ≤ ‖A (‖u‖⁻¹ • u)‖ ^ 2 := hu₀min hvS
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow,
        inv_pow] at hminv
      have hmul := mul_le_mul_of_nonneg_right hminv (sq_nonneg ‖u‖)
      rwa [mul_comm ((‖u‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hnpos).ne',
        mul_one] at hmul
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    have hu0 : u = 0 := by
      by_contra hne
      have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
      exact hSne ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']⟩
    simp [hu0]

private lemma tendsto_of_norm_sq_le {H : Type*} [NormedAddCommGroup H] {u : ℕ → H} {W : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c) (hW : Tendsto W atTop (𝓝 0)) (hle : ∀ k, c * ‖u k‖ ^ 2 ≤ W k) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ c⁻¹ * W k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hW.const_mul c⁻¹
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hmul
    rw [← div_eq_inv_mul, le_div_iff₀' hc]; exact hle k
  have hsqrt : Tendsto (fun k ↦ √(‖u k‖ ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

private lemma norm_le_of_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H] {u u₀ : H} {c B : ℝ}
    (hc : 0 < c) (hle : c * ‖u - u₀‖ ^ 2 ≤ B) : ‖u‖ ≤ √(B / c) + ‖u₀‖ := by
  have hsq : ‖u - u₀‖ ^ 2 ≤ B / c := by rwa [le_div_iff₀' hc]
  linarith [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add u u₀]

private lemma tendsto_zero_of_lyapunov_step {V g : ℕ → ℝ} (hVnn : ∀ k, 0 ≤ V k)
    (hgnn : ∀ k, 0 ≤ g k) (hstep : ∀ k, V (k + 1) + g k ≤ V k) : Tendsto g atTop (𝓝 0) := by
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k ≤ V 0 := fun K ↦ by
    have htel : ∑ k ∈ Finset.range K, g k ≤ V 0 - V K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ]; linarith only [ih, hstep K]
    linarith only [htel, hVnn K]
  exact (summable_of_sum_range_le hgnn hbound).tendsto_atTop_zero

private lemma isProper_add_coe {H : Type*} {φ : H → EReal} {h : H → ℝ}
    (hφ : TauCeti.IsProper φ) : TauCeti.IsProper (fun u ↦ φ u + (h u : EReal)) :=
  let ⟨u₀, hu₀⟩ := hφ.exists_ne_top
  TauCeti.isProper_iff.mpr ⟨fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hφ.ne_bot u, EReal.coe_ne_bot _⟩,
    ⟨u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩⟩

private lemma lowerSemicontinuous_add_coe {H : Type*} [TopologicalSpace H] {φ : H → EReal}
    {h : H → ℝ} (hφ : LowerSemicontinuous φ) (hh : Continuous h) :
    LowerSemicontinuous (fun u ↦ φ u + (h u : EReal)) := by
  intro u r hr
  induction r using EReal.rec with
  | bot =>
    have hbot : ⊥ < φ u := bot_lt_iff_ne_bot.mpr fun h0 ↦ by simp [h0] at hr
    filter_upwards [hφ u ⊥ hbot] with y hy
    rcases eq_or_ne (φ y) ⊤ with hyt | hyt
    · simp [hyt]
    · rw [← EReal.coe_toReal hyt (bot_lt_iff_ne_bot.mp hy), ← EReal.coe_add]
      exact EReal.bot_lt_coe _
  | top => exact (not_top_lt hr).elim
  | coe a =>
    rcases eq_or_ne (φ u) ⊤ with hut | hut
    · filter_upwards [hφ u _ (hut ▸ EReal.coe_lt_top (a - h u + 1)),
        hh.continuousAt.eventually (Ioi_mem_nhds (sub_one_lt (h u)))] with y hy1 hy2
      rcases eq_or_ne (φ y) ⊤ with hyt | hyt
      · simp [hyt]
      · have hyb : φ y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hy1.le
        rw [gt_iff_lt, ← EReal.coe_toReal hyt hyb, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        rw [gt_iff_lt, ← EReal.coe_toReal hyt hyb, EReal.coe_lt_coe_iff] at hy1; linarith
    · have hub : φ u ≠ ⊥ := fun h0 ↦ by simp [h0] at hr
      change (a : EReal) < φ u + (h u : EReal) at hr
      rw [← EReal.coe_toReal hut hub, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
      let ε : ℝ := ((φ u).toReal + h u - a) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have h1 : (((φ u).toReal - ε : ℝ) : EReal) < φ u := by
        rw [← EReal.coe_toReal hut hub, EReal.coe_lt_coe_iff]; exact sub_lt_self _ hε
      filter_upwards [hφ u _ h1,
        hh.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self _ hε))] with y hy1 hy2
      rcases eq_or_ne (φ y) ⊤ with hyt | hyt
      · simp [hyt]
      · have hyb : φ y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hy1.le
        rw [gt_iff_lt, ← EReal.coe_toReal hyt hyb, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        rw [gt_iff_lt, ← EReal.coe_toReal hyt hyb, EReal.coe_lt_coe_iff] at hy1
        dsimp only [ε] at hy1 hy2; linarith

private lemma convex_epigraph_add_coe {H : Type*} [AddCommMonoid H] [Module ℝ H] {φ : H → EReal}
    {h : H → ℝ} (hbot : ∀ u, φ u ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hh : ConvexOn ℝ univ h) : Convex ℝ {p : H × ℝ | φ p.1 + (h p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_top : φ p.1 ≠ ⊤ := fun htop ↦ by simp [htop] at hp
  have hq_top : φ q.1 ≠ ⊤ := fun htop ↦ by simp [htop] at hq
  have hp_real : (φ p.1).toReal + h p.1 ≤ p.2 := by
    rwa [← EReal.coe_toReal hp_top (hbot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
  have hq_real : (φ q.1).toReal + h q.1 ≤ q.2 := by
    rwa [← EReal.coe_toReal hq_top (hbot q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  have hh_le := hh.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hh_le
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hconv hp_top hq_top ha hb hab)
    (EReal.coe_le_coe_iff.mpr hh_le)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

private lemma norm_sq_convex_comb_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  rw [show b = 1 - a by linarith]; ring

private lemma quad_convexOn_of_nonneg {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F)
    (r_other lam : F) {ρ δ : ℝ} (hnonneg : ∀ w : E, δ * ‖w‖ ^ 2 ≤ (ρ / 2) * ‖A w‖ ^ 2) :
    ConvexOn ℝ univ (fun u : E ↦
      ⟪lam, A u + r_other⟫_ℝ + (ρ / 2) * ‖A u + r_other‖ ^ 2 - δ * ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have haff : A (a • u + b • v) + r_other = a • (A u + r_other) + b • (A v + r_other) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    calc a • A u + b • A v + r_other = a • A u + b • A v + (a + b) • r_other := by
          rw [hab, one_smul]
      _ = a • A u + a • r_other + (b • A v + b • r_other) := by rw [add_smul]; abel
  have hnormA := norm_sq_convex_comb_diff (A u + r_other) (A v + r_other) hab
  rw [← haff, show (A u + r_other) - (A v + r_other) = A (u - v) by rw [map_sub]; abel] at hnormA
  have hnormu := norm_sq_convex_comb_diff u v hab
  have hlin : ⟪lam, A (a • u + b • v) + r_other⟫_ℝ =
      a * ⟪lam, A u + r_other⟫_ℝ + b * ⟪lam, A v + r_other⟫_ℝ := by
    rw [haff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := congrArg ((ρ / 2) * ·) hnormA
  have h2 := congrArg (δ * ·) hnormu
  have hq : 0 ≤ a * b * ((ρ / 2) * ‖A (u - v)‖ ^ 2 - δ * ‖u - v‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (hnonneg (u - v)))
  rw [hlin]; linarith [h1, h2, hq]
end PrivateHelpers

/-! ### 1. Multi-block problem, dual, KKT optimality, and augmented Lagrangian -/

section ProblemDefs
variable {C : ℕ} {E : Fin C → Type*}
/-- Separable multi-block objective `∑ c, f c (x c)`. -/
def multiBlockObj (f : ∀ c : Fin C, E c → EReal) (x : ∀ c : Fin C, E c) : EReal :=
  ∑ c : Fin C, f c (x c)

/-- Definitional formula for `Optimization.multiBlockObj`. -/
theorem multiBlockObj_def (f : ∀ c : Fin C, E c → EReal) (x : ∀ c : Fin C, E c) :
    multiBlockObj f x = ∑ c : Fin C, f c (x c) := rfl

/-- Evaluating `multiBlockObj` on real-valued functions coerced to `EReal`. -/
theorem multiBlockObj_coe (g : ∀ c : Fin C, E c → ℝ) (x : ∀ c : Fin C, E c) :
    multiBlockObj (fun c u ↦ (g c u : EReal)) x = ((∑ c : Fin C, g c (x c) : ℝ) : EReal) :=
  (coe_sum_ereal fun c ↦ g c (x c)).symm
end ProblemDefs

section FeasibilityDefs
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, NormedSpace ℝ (E c)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Linear equality residual `(∑ c, A c (x c)) - b`. -/
def multiBlockResidual (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F) (x : ∀ c : Fin C, E c) : F :=
  (∑ c : Fin C, A c (x c)) - b

/-- Definitional formula for `Optimization.multiBlockResidual`. -/
theorem multiBlockResidual_def (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F) (x : ∀ c : Fin C, E c) :
    multiBlockResidual A b x = (∑ c : Fin C, A c (x c)) - b := rfl

/-- Feasibility predicate `∑ c, A c (x c) = b` for the multi-block linear constraint. -/
def IsMultiBlockFeasible (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (x : ∀ c : Fin C, E c) : Prop := ∑ c : Fin C, A c (x c) = b

/-- Definitional formula for `Optimization.IsMultiBlockFeasible`. -/
theorem isMultiBlockFeasible_def (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (x : ∀ c : Fin C, E c) : IsMultiBlockFeasible A b x ↔ ∑ c : Fin C, A c (x c) = b := Iff.rfl

/-- Equivalence characterization for `Optimization.IsMultiBlockFeasible`. -/
@[simp, grind =]
theorem isMultiBlockFeasible_iff {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {x : ∀ c : Fin C, E c} :
    IsMultiBlockFeasible A b x ↔ ∑ c : Fin C, A c (x c) = b := Iff.rfl

/-- Feasibility holds iff `multiBlockResidual A b x = 0`. -/
theorem isMultiBlockFeasible_iff_residual_eq_zero {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F}
    {x : ∀ c : Fin C, E c} : IsMultiBlockFeasible A b x ↔ multiBlockResidual A b x = 0 := by
  rw [isMultiBlockFeasible_def, multiBlockResidual_def, sub_eq_zero]

/-- Primal global optimality for the linearly constrained multi-block problem. -/
def IsMultiBlockMin (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (x : ∀ c : Fin C, E c) : Prop :=
  IsMultiBlockFeasible A b x ∧
    ∀ y : ∀ c : Fin C, E c, IsMultiBlockFeasible A b y → multiBlockObj f x ≤ multiBlockObj f y

/-- Definitional formula for `Optimization.IsMultiBlockMin`. -/
theorem isMultiBlockMin_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (x : ∀ c : Fin C, E c) :
    IsMultiBlockMin f A b x ↔ IsMultiBlockFeasible A b x ∧
      ∀ y : ∀ c : Fin C, E c, IsMultiBlockFeasible A b y →
        multiBlockObj f x ≤ multiBlockObj f y := Iff.rfl

/-- Equivalence characterization for `Optimization.IsMultiBlockMin`. -/
@[simp, grind =]
theorem isMultiBlockMin_iff {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    {b : F} {x : ∀ c : Fin C, E c} :
    IsMultiBlockMin f A b x ↔ IsMultiBlockFeasible A b x ∧
      ∀ y : ∀ c : Fin C, E c, IsMultiBlockFeasible A b y →
        multiBlockObj f x ≤ multiBlockObj f y := Iff.rfl
end FeasibilityDefs

section DualAndKKT
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)] [∀ c, CompleteSpace (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Multi-block dual objective `⟪b, lam⟫_ℝ + ∑ c, (f c)⋆(-(A c).adjoint lam)`. -/
def multiBlockDualObj (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (lam : F) : EReal :=
  ((⟪b, lam⟫_ℝ : ℝ) : EReal) +
    ∑ c : Fin C, TauCeti.fenchelConjugate (innerₗ (E c)) (f c) (-(A c).adjoint lam)

/-- Definitional formula for `Optimization.multiBlockDualObj`. -/
theorem multiBlockDualObj_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (lam : F) :
    multiBlockDualObj f A b lam = ((⟪b, lam⟫_ℝ : ℝ) : EReal) +
      ∑ c : Fin C, TauCeti.fenchelConjugate (innerₗ (E c)) (f c) (-(A c).adjoint lam) := rfl

/-- Dual global optimality for `multiBlockDualObj`. -/
def IsMultiBlockDualMin (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (lam : F) : Prop :=
  ∀ lam' : F, multiBlockDualObj f A b lam ≤ multiBlockDualObj f A b lam'

/-- Definitional formula for `Optimization.IsMultiBlockDualMin`. -/
theorem isMultiBlockDualMin_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (lam : F) :
    IsMultiBlockDualMin f A b lam ↔
      ∀ lam' : F, multiBlockDualObj f A b lam ≤ multiBlockDualObj f A b lam' := Iff.rfl

/-- Equivalence characterization for `Optimization.IsMultiBlockDualMin`. -/
@[simp, grind =]
theorem isMultiBlockDualMin_iff {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {lam : F} :
    IsMultiBlockDualMin f A b lam ↔
      ∀ lam' : F, multiBlockDualObj f A b lam ≤ multiBlockDualObj f A b lam' := Iff.rfl

/-- Karush–Kuhn–Tucker saddle-point condition for the multi-block linearly constrained problem. -/
def IsMultiBlockKKT (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (x : ∀ c : Fin C, E c) (lam : F) : Prop :=
  IsMultiBlockFeasible A b x ∧
    ∀ c : Fin C, -(A c).adjoint lam ∈ TauCeti.subdifferential (innerₗ (E c)) (f c) (x c)

/-- Definitional formula for `Optimization.IsMultiBlockKKT`. -/
theorem isMultiBlockKKT_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (x : ∀ c : Fin C, E c) (lam : F) :
    IsMultiBlockKKT f A b x lam ↔ IsMultiBlockFeasible A b x ∧
      ∀ c : Fin C, -(A c).adjoint lam ∈ TauCeti.subdifferential (innerₗ (E c)) (f c) (x c) :=
  Iff.rfl

/-- Equivalence characterization for `Optimization.IsMultiBlockKKT`. -/
@[simp, grind =]
theorem isMultiBlockKKT_iff {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    {b : F} {x : ∀ c : Fin C, E c} {lam : F} :
    IsMultiBlockKKT f A b x lam ↔ IsMultiBlockFeasible A b x ∧
      ∀ c : Fin C, -(A c).adjoint lam ∈ TauCeti.subdifferential (innerₗ (E c)) (f c) (x c) :=
  Iff.rfl

/-- Any KKT pair satisfies primal feasibility. -/
theorem IsMultiBlockKKT.feasible {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    {b : F} {x : ∀ c : Fin C, E c} {lam : F} (h : IsMultiBlockKKT f A b x lam) :
    IsMultiBlockFeasible A b x := h.1

/-- Any KKT pair satisfies the blockwise subdifferential inclusion. -/
theorem IsMultiBlockKKT.mem_subdifferential {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {x : ∀ c : Fin C, E c} {lam : F}
    (h : IsMultiBlockKKT f A b x lam) (c : Fin C) :
    -(A c).adjoint lam ∈ TauCeti.subdifferential (innerₗ (E c)) (f c) (x c) := h.2 c

/-- **Weak duality** for multi-block convex optimization: when each `f c` is proper and `x` is
feasible, `0 ≤ multiBlockObj f x + multiBlockDualObj f A b lam` for every `lam : F`. -/
theorem zero_le_multiBlockObj_add_multiBlockDualObj {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} (hprop : ∀ c, TauCeti.IsProper (f c))
    {x : ∀ c : Fin C, E c} (hx : IsMultiBlockFeasible A b x) (lam : F) :
    (0 : EReal) ≤ multiBlockObj f x + multiBlockDualObj f A b lam := by
  have hterm : ∀ c : Fin C, (⟪x c, -(A c).adjoint lam⟫_ℝ : EReal) ≤
      f c (x c) + TauCeti.fenchelConjugate (innerₗ (E c)) (f c) (-(A c).adjoint lam) := fun c ↦ by
    obtain ⟨u₀, hu₀⟩ := (hprop c).exists_ne_top
    simpa only [innerₗ_apply_apply] using TauCeti.le_add_fenchelConjugate (innerₗ (E c))
      ((hprop c).ne_bot (x c)) (TauCeti.fenchelConjugate_ne_bot (innerₗ (E c)) hu₀ _)
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hterm c
  rw [← coe_sum_ereal, sum_inner_neg_adjoint, hx, Finset.sum_add_distrib, ← multiBlockObj_def]
    at hsum
  have hadd := add_le_add_left hsum ((⟪b, lam⟫_ℝ : ℝ) : EReal)
  rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero] at hadd
  exact hadd.trans_eq
    (by rw [multiBlockDualObj_def, add_assoc, add_comm _ ((⟪b, lam⟫_ℝ : ℝ) : EReal)])

/-- **KKT implies primal optimality**: every KKT pair `(x, lam)` yields a primal global
minimizer `x`. -/
theorem IsMultiBlockKKT.isMultiBlockMin {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {x : ∀ c : Fin C, E c} {lam : F}
    (h : IsMultiBlockKKT f A b x lam) : IsMultiBlockMin f A b x := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ by
    simpa only [innerₗ_apply_apply] using
      TauCeti.add_le_of_mem_subdifferential (innerₗ (E c)) (h.2 c) (y c)
  have hfx_coe : ∀ c : Fin C, f c (x c) = ((f c (x c)).toReal : EReal) := fun c ↦
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ (E c)) (h.2 c))
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ (E c)) (h.2 c))).symm
  have hzero : (∑ c : Fin C, ⟪y c - x c, -(A c).adjoint lam⟫_ℝ) = 0 := by
    rw [sum_inner_neg_adjoint]
    have hdiff : (∑ c : Fin C, A c (y c - x c)) = 0 := by
      simp_rw [map_sub, Finset.sum_sub_distrib]; rw [hy, h.1, sub_self]
    rw [hdiff, inner_zero_left, neg_zero]
  have hlhs : (∑ c : Fin C, (f c (x c) + (⟪y c - x c, -(A c).adjoint lam⟫_ℝ : EReal))) =
      multiBlockObj f x := by
    calc ∑ c : Fin C, (f c (x c) + (⟪y c - x c, -(A c).adjoint lam⟫_ℝ : EReal))
        = ∑ c : Fin C, (((f c (x c)).toReal + ⟪y c - x c, -(A c).adjoint lam⟫_ℝ : ℝ) : EReal) :=
          Finset.sum_congr rfl fun c _ ↦ by conv_lhs => rw [hfx_coe c, ← EReal.coe_add]
      _ = ((∑ c : Fin C, ((f c (x c)).toReal + ⟪y c - x c, -(A c).adjoint lam⟫_ℝ) : ℝ) : EReal) :=
          (coe_sum_ereal _).symm
      _ = ∑ c : Fin C, ((f c (x c)).toReal : EReal) := by
          rw [Finset.sum_add_distrib, hzero, add_zero, coe_sum_ereal]
      _ = multiBlockObj f x := Finset.sum_congr rfl fun c _ ↦ (hfx_coe c).symm
  rwa [hlhs, ← multiBlockObj_def] at hsum

/-- **KKT implies dual optimality**: every KKT pair `(x, lam)` yields a dual global
minimizer `lam`. -/
theorem IsMultiBlockKKT.isMultiBlockDualMin {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {x : ∀ c : Fin C, E c} {lam : F}
    (h : IsMultiBlockKKT f A b x lam) : IsMultiBlockDualMin f A b lam := by
  intro lam'
  have hfx_coe : ∀ c : Fin C, f c (x c) = ((f c (x c)).toReal : EReal) := fun c ↦
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ (E c)) (h.2 c))
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ (E c)) (h.2 c))).symm
  have hconj_eq : ∀ c : Fin C,
      TauCeti.fenchelConjugate (innerₗ (E c)) (f c) (-(A c).adjoint lam) =
        ((⟪x c, -(A c).adjoint lam⟫_ℝ - (f c (x c)).toReal : ℝ) : EReal) := fun c ↦ by
    rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (E c)) (h.2 c),
      innerₗ_apply_apply]
    conv_lhs => rw [hfx_coe c, ← EReal.coe_sub]
  have hconj_le : ∀ c : Fin C,
      ((⟪x c, -(A c).adjoint lam'⟫_ℝ - (f c (x c)).toReal : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ (E c)) (f c) (-(A c).adjoint lam') := fun c ↦ by
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (E c)) (f c) (x c) (-(A c).adjoint lam')
    rw [innerₗ_apply_apply] at hsub
    conv_lhs at hsub => rw [hfx_coe c, ← EReal.coe_sub]
    exact hsub
  have hdual_val : multiBlockDualObj f A b lam =
      ((-(∑ c : Fin C, (f c (x c)).toReal) : ℝ) : EReal) := by
    rw [multiBlockDualObj_def, Finset.sum_congr rfl fun c _ ↦ hconj_eq c, ← coe_sum_ereal,
      ← EReal.coe_add, Finset.sum_sub_distrib, sum_inner_neg_adjoint, h.1]
    congr 1; ring
  rw [hdual_val, multiBlockDualObj_def]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hconj_le c
  rw [← coe_sum_ereal, Finset.sum_sub_distrib, sum_inner_neg_adjoint, h.1] at hsum
  have hadd := add_le_add_left hsum ((⟪b, lam'⟫_ℝ : ℝ) : EReal)
  rw [← EReal.coe_add, add_comm _ ((⟪b, lam'⟫_ℝ : ℝ) : EReal)] at hadd
  refine le_trans ?_ hadd
  rw [EReal.coe_le_coe_iff]; linarith

/-- Under positive strong convexity of every block objective, any KKT primal point `xStar` is the
unique global primal minimizer. -/
theorem eq_of_isMultiBlockMin_of_strongConvex {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {μ : Fin C → ℝ} (hμ : ∀ c, 0 < μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) {xStar : ∀ c : Fin C, E c}
    {lam₀ : F} (hkkt : IsMultiBlockKKT f A b xStar lam₀) {y : ∀ c : Fin C, E c}
    (hy : IsMultiBlockMin f A b y) : y = xStar := by
  have hy_le : multiBlockObj f y ≤ multiBlockObj f xStar := hy.2 xStar hkkt.1
  have hy_top : ∀ c : Fin C, f c (y c) ≠ ⊤ := fun c hc ↦ by
    have hx_coe : ∀ d : Fin C, f d (xStar d) = ((f d (xStar d)).toReal : EReal) := fun d ↦
      (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ (E d)) (hkkt.2 d))
        (TauCeti.ne_bot_of_mem_subdifferential (innerₗ (E d)) (hkkt.2 d))).symm
    have hx_top : multiBlockObj f xStar ≠ ⊤ := by
      rw [multiBlockObj_def, Finset.sum_congr rfl fun d _ ↦ hx_coe d, ← coe_sum_ereal]
      exact EReal.coe_ne_top _
    rw [multiBlockObj_def, sum_eq_top_of_mem_ereal (fun d ↦ (hstrong d).1 (y d)) hc, top_le_iff]
      at hy_le
    exact hx_top hy_le
  have hsum_sc := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
    TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential (hstrong c)
      (hkkt.2 c) (hy_top c)
  have hzero : (∑ c : Fin C, ⟪y c - xStar c, -(A c).adjoint lam₀⟫_ℝ) = 0 := by
    rw [sum_inner_neg_adjoint]
    have hdiff : (∑ c : Fin C, A c (y c - xStar c)) = 0 := by
      simp_rw [map_sub, Finset.sum_sub_distrib]; rw [hy.1, hkkt.1, sub_self]
    rw [hdiff, inner_zero_left, neg_zero]
  have hy_le_real : ∑ c : Fin C, (f c (y c)).toReal ≤ ∑ c : Fin C, (f c (xStar c)).toReal := by
    have h1 : ∀ d : Fin C, f d (y d) = ((f d (y d)).toReal : EReal) := fun d ↦
      (EReal.coe_toReal (hy_top d) ((hstrong d).1 (y d))).symm
    have h2 : ∀ d : Fin C, f d (xStar d) = ((f d (xStar d)).toReal : EReal) := fun d ↦
      (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ (E d)) (hkkt.2 d))
        (TauCeti.ne_bot_of_mem_subdifferential (innerₗ (E d)) (hkkt.2 d))).symm
    rw [multiBlockObj_def, multiBlockObj_def, Finset.sum_congr rfl fun d _ ↦ h1 d,
      Finset.sum_congr rfl fun d _ ↦ h2 d, ← coe_sum_ereal, ← coe_sum_ereal,
      EReal.coe_le_coe_iff] at hy_le
    exact hy_le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero, add_zero] at hsum_sc
  have hquad_nn : ∀ c : Fin C, 0 ≤ (μ c / 2) * ‖y c - xStar c‖ ^ 2 := fun c ↦
    mul_nonneg (half_pos (hμ c)).le (sq_nonneg _)
  have hquad_eq : ∑ c : Fin C, (μ c / 2) * ‖y c - xStar c‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun c _ ↦ hquad_nn c)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ hquad_nn c)] at hquad_eq
  ext c
  have hc := hquad_eq c (Finset.mem_univ c)
  have hnorm0 : ‖y c - xStar c‖ = 0 := by
    by_contra hne
    have hpos : 0 < (μ c / 2) * ‖y c - xStar c‖ ^ 2 :=
      mul_pos (half_pos (hμ c)) (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
end DualAndKKT

section AugLagDefs
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, NormedSpace ℝ (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The `ρ`-augmented Lagrangian `∑ c, f c (x c) + (⟪lam, r x⟫_ℝ + (ρ / 2) * ‖r x‖ ^ 2)`. -/
def multiBlockAugLag (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (ρ : ℝ) (x : ∀ c : Fin C, E c) (lam : F) : EReal :=
  multiBlockObj f x +
    ((⟪lam, multiBlockResidual A b x⟫_ℝ + (ρ / 2) * ‖multiBlockResidual A b x‖ ^ 2 : ℝ) : EReal)

/-- Definitional formula for `Optimization.multiBlockAugLag`. -/
theorem multiBlockAugLag_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (ρ : ℝ) (x : ∀ c : Fin C, E c) (lam : F) :
    multiBlockAugLag f A b ρ x lam = multiBlockObj f x +
      ((⟪lam, multiBlockResidual A b x⟫_ℝ +
        (ρ / 2) * ‖multiBlockResidual A b x‖ ^ 2 : ℝ) : EReal) := rfl

/-- At a feasible point, `multiBlockAugLag` collapses to `multiBlockObj`. -/
theorem multiBlockAugLag_of_feasible {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {x : ∀ c : Fin C, E c}
    (hx : IsMultiBlockFeasible A b x) (ρ : ℝ) (lam : F) :
    multiBlockAugLag f A b ρ x lam = multiBlockObj f x := by
  rw [multiBlockAugLag_def, isMultiBlockFeasible_iff_residual_eq_zero.mp hx]; simp
end AugLagDefs

/-! ### 2. Multi-block ADMM subproblems and Gauss–Seidel iteration -/

section SubproblemDefs
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, NormedSpace ℝ (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Partial residual seen by block `c` during the Gauss–Seidel sweep from `xOld` to `xNew`. -/
def multiBlockPartialResidual (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (xOld xNew : ∀ c : Fin C, E c) (c : Fin C) : F :=
  (∑ j : Fin C, if j < c then A j (xNew j) else if c < j then A j (xOld j) else 0) - b

/-- Definitional formula for `Optimization.multiBlockPartialResidual`. -/
theorem multiBlockPartialResidual_def (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (xOld xNew : ∀ c : Fin C, E c) (c : Fin C) :
    multiBlockPartialResidual A b xOld xNew c =
      (∑ j : Fin C, if j < c then A j (xNew j) else if c < j then A j (xOld j) else 0) - b := rfl

/-- Decomposition of the block-`c` sweep residual into the full post-sweep residual plus the
trailing block differences `∑ j > c, A j (xOld j - xNew j)`. -/
theorem add_multiBlockPartialResidual_eq_residual_add (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (xOld xNew : ∀ c : Fin C, E c) (c : Fin C) :
    A c (xNew c) + multiBlockPartialResidual A b xOld xNew c =
      multiBlockResidual A b xNew + ∑ j : Fin C, if c < j then A j (xOld j - xNew j) else 0 := by
  rw [multiBlockPartialResidual_def, multiBlockResidual_def]
  have hAc : A c (xNew c) = ∑ j : Fin C, if j = c then A j (xNew j) else 0 := by simp
  rw [← add_sub_assoc, hAc, ← Finset.sum_add_distrib, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j c with hlt | rfl | hgt
  · simp [hlt, hlt.ne, not_lt_of_gt hlt]
  · simp
  · simp [hgt, hgt.ne', not_lt_of_gt hgt, map_sub]

/-- Block-`c` ADMM subproblem objective. -/
def multiBlockSubObj (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (ρ : ℝ) (r_other lam : F) (c : Fin C) (u : E c) : EReal :=
  f c u + ((⟪lam, A c u + r_other⟫_ℝ + (ρ / 2) * ‖A c u + r_other‖ ^ 2 : ℝ) : EReal)

/-- Definitional formula for `Optimization.multiBlockSubObj`. -/
theorem multiBlockSubObj_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (ρ : ℝ) (r_other lam : F) (c : Fin C) (u : E c) :
    multiBlockSubObj f A ρ r_other lam c u =
      f c u + ((⟪lam, A c u + r_other⟫_ℝ + (ρ / 2) * ‖A c u + r_other‖ ^ 2 : ℝ) : EReal) := rfl

/-- Minimality predicate for the block-`c` ADMM subproblem. -/
def IsMultiBlockSubMin (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (ρ : ℝ) (r_other lam : F) (c : Fin C) (u : E c) : Prop :=
  ∀ u' : E c, multiBlockSubObj f A ρ r_other lam c u ≤ multiBlockSubObj f A ρ r_other lam c u'

/-- Definitional formula for `Optimization.IsMultiBlockSubMin`. -/
theorem isMultiBlockSubMin_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (ρ : ℝ) (r_other lam : F) (c : Fin C) (u : E c) :
    IsMultiBlockSubMin f A ρ r_other lam c u ↔
      ∀ u' : E c,
        multiBlockSubObj f A ρ r_other lam c u ≤ multiBlockSubObj f A ρ r_other lam c u' :=
  Iff.rfl

/-- Equivalence characterization for `Optimization.IsMultiBlockSubMin`. -/
@[simp, grind =]
theorem isMultiBlockSubMin_iff {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    {ρ : ℝ} {r_other lam : F} {c : Fin C} {u : E c} :
    IsMultiBlockSubMin f A ρ r_other lam c u ↔
      ∀ u' : E c,
        multiBlockSubObj f A ρ r_other lam c u ≤ multiBlockSubObj f A ρ r_other lam c u' :=
  Iff.rfl
end SubproblemDefs

section SubproblemTheory
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)] [∀ c, CompleteSpace (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
private lemma subQuad_diff {A : ∀ c : Fin C, E c →L[ℝ] F} (ρ : ℝ) (r_other lam : F)
    (c : Fin C) (u u' : E c) :
    (⟪lam, A c u' + r_other⟫_ℝ + (ρ / 2) * ‖A c u' + r_other‖ ^ 2) -
        (⟪lam, A c u + r_other⟫_ℝ + (ρ / 2) * ‖A c u + r_other‖ ^ 2) =
      ⟪u' - u, (A c).adjoint (lam + ρ • (A c u + r_other))⟫_ℝ +
        (ρ / 2) * ‖A c (u' - u)‖ ^ 2 := by
  have hsplit : A c u' + r_other = (A c u + r_other) + A c (u' - u) := by rw [map_sub]; abel
  rw [hsplit, inner_add_right, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_right,
    inner_add_right (A c (u' - u)), real_inner_smul_right,
    real_inner_comm (A c (u' - u)) (A c u + r_other), real_inner_comm (A c (u' - u)) lam]; ring

/-- **First-order subdifferential characterization of the block-`c` ADMM subproblem**:
for proper convex `f c` and `0 < ρ`, `u` minimizes `multiBlockSubObj f A ρ r_other lam c` iff
`-(A c).adjoint (lam + ρ • (A c u + r_other)) ∈ TauCeti.subdifferential (innerₗ (E c)) (f c) u`.
-/
theorem isMultiBlockSubMin_iff_mem_subdifferential {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {c : Fin C} (hprop : TauCeti.IsProper (f c))
    (hconv : Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2}) {ρ : ℝ} (hρ : 0 < ρ)
    {r_other lam : F} {u : E c} :
    IsMultiBlockSubMin f A ρ r_other lam c u ↔
      -(A c).adjoint (lam + ρ • (A c u + r_other)) ∈
        TauCeti.subdifferential (innerₗ (E c)) (f c) u := by
  let g : E c := (A c).adjoint (lam + ρ • (A c u + r_other))
  let q : E c → ℝ := fun z ↦ ⟪lam, A c z + r_other⟫_ℝ + (ρ / 2) * ‖A c z + r_other‖ ^ 2
  have hq_diff : ∀ z, q z - q u = ⟪z - u, g⟫_ℝ + (ρ / 2) * ‖A c (z - u)‖ ^ 2 := fun z ↦
    subQuad_diff ρ r_other lam c u z
  constructor
  · intro hmin
    obtain ⟨u₀, hu₀⟩ := hprop.exists_ne_top
    have hu_top : f c u ≠ ⊤ := fun hut ↦ by
      have h0 := hmin u₀
      rw [multiBlockSubObj_def, multiBlockSubObj_def, hut,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h0
      exact EReal.add_ne_top hu₀ (EReal.coe_ne_top _) (top_le_iff.mp h0)
    rw [mem_subdifferential_innerₗ_iff]
    refine ⟨hprop.ne_bot u, hu_top, fun u' ↦ ?_⟩
    rcases eq_or_ne (f c u') ⊤ with hu'_top | hu'_top
    · rw [hu'_top]; exact le_top
    have hu_coe : f c u = ((f c u).toReal : EReal) :=
      (EReal.coe_toReal hu_top (hprop.ne_bot u)).symm
    have hu'_coe : f c u' = ((f c u').toReal : EReal) :=
      (EReal.coe_toReal hu'_top (hprop.ne_bot u')).symm
    rw [hu_coe, hu'_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
    by_contra! hgt
    let δ : ℝ := (f c u).toReal + ⟪u' - u, -g⟫_ℝ - (f c u').toReal
    have hδ : 0 < δ := sub_pos.mpr hgt
    let K : ℝ := ρ * ‖A c (u' - u)‖ ^ 2 + 1
    have hK : 0 < K := by positivity
    let t : ℝ := min (1 / 2) (δ / (2 * K))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hδ (by positivity))
    let ut : E c := (1 - t) • u + t • u'
    have hut_f := TauCeti.le_coe_of_convex_epigraph hconv hu_top hu'_top
      (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))) ht_pos.le (sub_add_cancel 1 t)
    have hmin_ut := hmin ut; rw [multiBlockSubObj_def, multiBlockSubObj_def] at hmin_ut
    have hle_real : (((f c u).toReal + q u : ℝ) : EReal) ≤
        (((1 - t) * (f c u).toReal + t * (f c u').toReal + q ut : ℝ) : EReal) := by
      rw [EReal.coe_add, ← hu_coe]; refine hmin_ut.trans ?_
      rw [EReal.coe_add]; exact add_le_add hut_f le_rfl
    rw [EReal.coe_le_coe_iff] at hle_real
    have hqt := hq_diff ut
    rw [show ut - u = t • (u' - u) by dsimp only [ut]; rw [sub_smul, one_smul, smul_sub]; abel,
      map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, real_inner_smul_left] at hqt
    have ht_le_K : t * K ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
    have hdiff_f : (1 - t) * (f c u).toReal + t * (f c u').toReal - (f c u).toReal =
        -t * δ - t * ⟪u' - u, g⟫_ℝ := by dsimp only [δ]; rw [inner_neg_right]; ring
    have hquad_eq : t * (t * (ρ / 2 * ‖A c (u' - u)‖ ^ 2)) =
        ρ / 2 * (t ^ 2 * ‖A c (u' - u)‖ ^ 2) := by ring
    have hδ_le := le_of_mul_le_mul_left (show t * δ ≤ t * (t * (ρ / 2 * ‖A c (u' - u)‖ ^ 2)) by
      rw [hquad_eq]; linarith [hle_real, hqt, hdiff_f]) ht_pos
    have hK_bound : ρ / 2 * ‖A c (u' - u)‖ ^ 2 ≤ K := by
      dsimp only [K]; linarith [mul_nonneg hρ.le (sq_nonneg ‖A c (u' - u)‖)]
    nlinarith
  · intro hsub u'
    rw [multiBlockSubObj_def, multiBlockSubObj_def]
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ (E c)) hsub u'
    rw [innerₗ_apply_apply, inner_neg_right] at hle
    have hq_le : (q u : EReal) + (⟪u' - u, g⟫_ℝ : EReal) ≤ (q u' : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hqt := hq_diff u'
      have hpen : 0 ≤ (ρ / 2) * ‖A c (u' - u)‖ ^ 2 := by positivity
      linarith
    have hsum := add_le_add hle hq_le
    have hcancel : (f c u + ((-⟪u' - u, g⟫_ℝ : ℝ) : EReal)) +
        ((q u : EReal) + (⟪u' - u, g⟫_ℝ : EReal)) = f c u + (q u : EReal) := by
      rw [EReal.coe_neg]; induction f c u using EReal.rec with
      | bot | top => simp
      | coe r => norm_cast; ring
    rwa [hcancel] at hsum

end SubproblemTheory

section SubproblemExistence
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)] [∀ c, CompleteSpace (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma existsUnique_isMultiBlockSubMin_of_prox {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {ρ : ℝ} {r_other lam : F} {c : Fin C}
    {ψ : E c → EReal} (hprop : TauCeti.IsProper ψ)
    (hconv : Convex ℝ {p : E c × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ u : E c, multiBlockSubObj f A ρ r_other lam c u =
      ψ u + ((δ * ‖u‖ ^ 2 : ℝ) : EReal)) :
    ∃! u : E c, IsMultiBlockSubMin f A ρ r_other lam c u := by
  let τ : NNReal := Real.toNNReal (2 * δ)⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr (by positivity))
  have hpen : ∀ u : E c, ((edist (0 : E c) u ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) =
      ((δ * ‖u‖ ^ 2 : ℝ) : EReal) := fun u ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, zero_sub, norm_neg,
      Real.coe_toNNReal _ (inv_nonneg.mpr (by positivity))]
    congr 1; field_simp [hδ.ne']
  have hiff : ∀ u : E c,
      IsMultiBlockSubMin f A ρ r_other lam c u ↔ u ∈ TauCeti.moreauYosidaResolvent ψ τ 0 :=
    fun u ↦ by
      rw [isMultiBlockSubMin_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
      exact forall_congr' fun u' ↦ by rw [heq u, heq u', hpen u, hpen u']
  obtain ⟨u, hu, huniq⟩ := TauCeti.existsUnique_mem_moreauYosidaResolvent hprop hconv hlsc hτ 0
  exact ⟨u, (hiff u).mpr hu, fun v hv ↦ huniq v ((hiff v).mp hv)⟩

/-- Existence and uniqueness of the block-`c` ADMM minimizer when `A c` is injective on a
finite-dimensional space `E c`. -/
theorem existsUnique_isMultiBlockSubMin_of_injective {c : Fin C} [FiniteDimensional ℝ (E c)]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    (hprop : TauCeti.IsProper (f c)) (hconv : Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (f c)) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : Function.Injective (A c)) (r_other lam : F) :
    ∃! u : E c, IsMultiBlockSubMin f A ρ r_other lam c u := by
  obtain ⟨σ, hσ, hcoerc⟩ := exists_pos_mul_norm_sq_le_norm_sq_of_injective hinj
  let δ : ℝ := (ρ / 2) * σ
  have hδ : 0 < δ := mul_pos (half_pos hρ) hσ
  let h : E c → ℝ := fun u ↦
    ⟪lam, A c u + r_other⟫_ℝ + (ρ / 2) * ‖A c u + r_other‖ ^ 2 - δ * ‖u‖ ^ 2
  have hh_conv : ConvexOn ℝ univ h := quad_convexOn_of_nonneg (A c) r_other lam fun w ↦ by
    dsimp only [δ]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoerc w) (half_pos hρ).le
  refine existsUnique_isMultiBlockSubMin_of_prox (isProper_add_coe hprop)
    (convex_epigraph_add_coe hprop.ne_bot hconv hh_conv)
    (lowerSemicontinuous_add_coe hlsc (by dsimp only [h]; fun_prop)) hδ fun u ↦ ?_
  rw [multiBlockSubObj_def]; dsimp only [h]
  induction f c u using EReal.rec with
  | bot => simp
  | top => iterate 3 rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r => norm_cast; ring

/-- Existence and uniqueness of the block-`c` ADMM minimizer when `f c` is `μ`-strongly convex
with `0 < μ`. -/
theorem existsUnique_isMultiBlockSubMin_of_strongConvex {c : Fin C}
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    (hprop : TauCeti.IsProper (f c)) (hlsc : LowerSemicontinuous (f c)) {μ : ℝ} (hμ : 0 < μ)
    (hstrong : TauCeti.IsStrongConvexEReal μ (f c)) {ρ : ℝ} (hρ : 0 < ρ)
    (r_other lam : F) :
    ∃! u : E c, IsMultiBlockSubMin f A ρ r_other lam c u := by
  let δ : ℝ := μ / 2
  have hδ : 0 < δ := half_pos hμ
  let g : E c → EReal := fun u ↦ f c u + ((-(δ * ‖u‖ ^ 2) : ℝ) : EReal)
  have hg_conv_on : ConvexOn ℝ {u : E c | f c u ≠ ⊤} (fun u ↦ (f c u).toReal - δ * ‖u‖ ^ 2) := by
    simpa only [δ] using strongConvexOn_iff_convex.mp hstrong.2
  have hg_conv : Convex ℝ {p : E c × ℝ | g p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, g] at hp hq ⊢
    have hp_top : f c p.1 ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp
      exact not_top_lt ((EReal.coe_lt_top _).trans_le' hp)
    have hq_top : f c q.1 ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hq
      exact not_top_lt ((EReal.coe_lt_top _).trans_le' hq)
    rw [← EReal.coe_toReal hp_top (hprop.ne_bot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
    rw [← EReal.coe_toReal hq_top (hprop.ne_bot q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    have hdom := hg_conv_on.1 hp_top hq_top ha hb hab
    have hle := hg_conv_on.2 hp_top hq_top ha hb hab; simp only [smul_eq_mul] at hle
    rw [← EReal.coe_toReal hdom (hprop.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
  let q : E c → ℝ := fun u ↦ ⟪lam, A c u + r_other⟫_ℝ + (ρ / 2) * ‖A c u + r_other‖ ^ 2
  have hq_conv : ConvexOn ℝ univ q := by
    simpa only [q, zero_mul, sub_zero] using
      quad_convexOn_of_nonneg (A c) r_other lam (δ := 0) fun _ ↦ by simp only [zero_mul]; positivity
  have hg_prop := isProper_add_coe hprop (h := fun u ↦ -(δ * ‖u‖ ^ 2))
  have hg_lsc := lowerSemicontinuous_add_coe hlsc
    (by fun_prop : Continuous fun u : E c ↦ -(δ * ‖u‖ ^ 2))
  refine existsUnique_isMultiBlockSubMin_of_prox (isProper_add_coe hg_prop)
    (convex_epigraph_add_coe hg_prop.ne_bot hg_conv hq_conv)
    (lowerSemicontinuous_add_coe hg_lsc (by dsimp only [q]; fun_prop)) hδ fun u ↦ ?_
  rw [multiBlockSubObj_def]; dsimp only [g, q]
  induction f c u using EReal.rec with
  | bot => simp
  | top => iterate 4 rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r => norm_cast; ring

/-- Existence and uniqueness of the block-`c` ADMM minimizer whenever `f c` is proper, lower
semicontinuous, has convex epigraph, `0 < ρ`, and either `A c` is injective (on finite-dimensional
`E c`) or `f c` is `μ`-strongly convex (`0 < μ`). -/
theorem existsUnique_isMultiBlockSubMin {c : Fin C} [FiniteDimensional ℝ (E c)]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    (hprop : TauCeti.IsProper (f c)) (hconv : Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (f c)) {ρ : ℝ} (hρ : 0 < ρ)
    (hreg : Function.Injective (A c) ∨ ∃ μ > 0, TauCeti.IsStrongConvexEReal μ (f c))
    (r_other lam : F) :
    ∃! u : E c, IsMultiBlockSubMin f A ρ r_other lam c u := by
  rcases hreg with hinj | ⟨μ, hμ, hstrong⟩
  · exact existsUnique_isMultiBlockSubMin_of_injective hprop hconv hlsc hρ hinj r_other lam
  · exact existsUnique_isMultiBlockSubMin_of_strongConvex hprop hlsc hμ hstrong hρ r_other lam
end SubproblemExistence

section AdmmIteration
variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, NormedSpace ℝ (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Multi-block ADMM sequence predicate: at each step `k`, every block `c : Fin C` minimizes its
sequential Gauss–Seidel subproblem and the dual multiplier updates by `ρ • residual`. -/
def IsMultiBlockAdmmSeq (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (ρ : ℝ) (x : ℕ → ∀ c : Fin C, E c) (lam : ℕ → F) : Prop :=
  ∀ k : ℕ, (∀ c : Fin C, IsMultiBlockSubMin f A ρ
      (multiBlockPartialResidual A b (x k) (x (k + 1)) c) (lam k) c (x (k + 1) c)) ∧
    lam (k + 1) = lam k + ρ • multiBlockResidual A b (x (k + 1))

/-- Definitional formula for `Optimization.IsMultiBlockAdmmSeq`. -/
theorem isMultiBlockAdmmSeq_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (ρ : ℝ) (x : ℕ → ∀ c : Fin C, E c) (lam : ℕ → F) :
    IsMultiBlockAdmmSeq f A b ρ x lam ↔ ∀ k : ℕ,
      (∀ c : Fin C, IsMultiBlockSubMin f A ρ
        (multiBlockPartialResidual A b (x k) (x (k + 1)) c) (lam k) c (x (k + 1) c)) ∧
      lam (k + 1) = lam k + ρ • multiBlockResidual A b (x (k + 1)) := Iff.rfl

/-- Equivalence characterization for `Optimization.IsMultiBlockAdmmSeq`. -/
@[simp, grind =]
theorem isMultiBlockAdmmSeq_iff {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F}
    {b : F} {ρ : ℝ} {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} :
    IsMultiBlockAdmmSeq f A b ρ x lam ↔ ∀ k : ℕ,
      (∀ c : Fin C, IsMultiBlockSubMin f A ρ
        (multiBlockPartialResidual A b (x k) (x (k + 1)) c) (lam k) c (x (k + 1) c)) ∧
      lam (k + 1) = lam k + ρ • multiBlockResidual A b (x (k + 1)) := Iff.rfl

/-- Sequential Gauss–Seidel sweep prefix updating the first `m` blocks of `xOld` with dual
multiplier `lam`. -/
def multiBlockAdmmSweep (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (ρ : ℝ) (xOld : ∀ c : Fin C, E c) (lam : F) : ℕ → ∀ c : Fin C, E c
  | 0 => xOld
  | m + 1 => by
    classical
    let xCur := multiBlockAdmmSweep f A b ρ xOld lam m
    exact if hm : m < C then
      let c : Fin C := ⟨m, hm⟩
      let u := if h : ∃ u : E c,
        IsMultiBlockSubMin f A ρ (multiBlockPartialResidual A b xOld xCur c) lam c u
        then h.choose else xCur c
      Function.update xCur c u
    else xCur

private lemma multiBlockAdmmSweep_eq_of_lt {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ} {xOld : ∀ c : Fin C, E c} {lam : F}
    {m n : ℕ} (hmn : m ≤ n) {j : Fin C} (hj : j.val < m) :
    multiBlockAdmmSweep f A b ρ xOld lam n j = multiBlockAdmmSweep f A b ρ xOld lam m j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · rw [← ih (Nat.lt_succ_iff.mp hlt)]; dsimp only [multiBlockAdmmSweep]
      by_cases hkm : k < C
      · rw [dite_eq_left hkm]
        exact Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)) _ _
      · rw [dite_eq_right hkm]

/-- Single Gauss–Seidel primal sweep `xOld ↦ xNew` followed by dual multiplier update. -/
def multiBlockAdmmStep (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (ρ : ℝ) (s : (∀ c : Fin C, E c) × F) : (∀ c : Fin C, E c) × F :=
  let xNew := multiBlockAdmmSweep f A b ρ s.1 s.2 C
  (xNew, s.2 + ρ • multiBlockResidual A b xNew)

/-- Definitional formula for `Optimization.multiBlockAdmmStep`. -/
theorem multiBlockAdmmStep_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (ρ : ℝ) (s : (∀ c : Fin C, E c) × F) :
    multiBlockAdmmStep f A b ρ s = let xNew := multiBlockAdmmSweep f A b ρ s.1 s.2 C
      (xNew, s.2 + ρ • multiBlockResidual A b xNew) := rfl

/-- Sequence of multi-block ADMM iterates starting from `(x₀, lam₀)`. -/
def multiBlockAdmmIter (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F) (b : F)
    (ρ : ℝ) (x₀ : ∀ c : Fin C, E c) (lam₀ : F) (k : ℕ) : (∀ c : Fin C, E c) × F :=
  (multiBlockAdmmStep f A b ρ)^[k] (x₀, lam₀)

/-- Definitional formula for `Optimization.multiBlockAdmmIter`. -/
theorem multiBlockAdmmIter_def (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (ρ : ℝ) (x₀ : ∀ c : Fin C, E c) (lam₀ : F) (k : ℕ) :
    multiBlockAdmmIter f A b ρ x₀ lam₀ k = (multiBlockAdmmStep f A b ρ)^[k] (x₀, lam₀) := rfl

/-- Base case (`k = 0`) of `Optimization.multiBlockAdmmIter`. -/
@[simp, grind =]
theorem multiBlockAdmmIter_zero (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (ρ : ℝ) (x₀ : ∀ c : Fin C, E c) (lam₀ : F) :
    multiBlockAdmmIter f A b ρ x₀ lam₀ 0 = (x₀, lam₀) := rfl

/-- Inductive step (`k + 1`) of `Optimization.multiBlockAdmmIter`. -/
@[simp, grind =]
theorem multiBlockAdmmIter_succ (f : ∀ c : Fin C, E c → EReal) (A : ∀ c : Fin C, E c →L[ℝ] F)
    (b : F) (ρ : ℝ) (x₀ : ∀ c : Fin C, E c) (lam₀ : F) (k : ℕ) :
    multiBlockAdmmIter f A b ρ x₀ lam₀ (k + 1) =
      multiBlockAdmmStep f A b ρ (multiBlockAdmmIter f A b ρ x₀ lam₀ k) :=
  Function.iterate_succ_apply' _ k (x₀, lam₀)

/-- Whenever every block subproblem admits a minimizer, `multiBlockAdmmIter` satisfies
`IsMultiBlockAdmmSeq`. -/
theorem isMultiBlockAdmmSeq_multiBlockAdmmIter {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    (hex : ∀ (c : Fin C) (r_other lam : F), ∃ u : E c, IsMultiBlockSubMin f A ρ r_other lam c u)
    (x₀ : ∀ c : Fin C, E c) (lam₀ : F) :
    IsMultiBlockAdmmSeq f A b ρ (fun k ↦ (multiBlockAdmmIter f A b ρ x₀ lam₀ k).1)
      (fun k ↦ (multiBlockAdmmIter f A b ρ x₀ lam₀ k).2) := by
  classical
  intro k; dsimp only; rw [multiBlockAdmmIter_succ, multiBlockAdmmStep_def]; dsimp only
  refine ⟨fun c ↦ ?_, rfl⟩
  let xOld := (multiBlockAdmmIter f A b ρ x₀ lam₀ k).1
  let lamOld := (multiBlockAdmmIter f A b ρ x₀ lam₀ k).2
  let xNew := multiBlockAdmmSweep f A b ρ xOld lamOld C
  let xCur := multiBlockAdmmSweep f A b ρ xOld lamOld c.val
  have hpartial :
      multiBlockPartialResidual A b xOld xNew c = multiBlockPartialResidual A b xOld xCur c := by
    rw [multiBlockPartialResidual_def, multiBlockPartialResidual_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjc : j < c
    · rw [ite_eq_left hjc, ite_eq_left hjc]; dsimp only [xNew, xCur]
      rw [multiBlockAdmmSweep_eq_of_lt (Nat.le_of_lt c.isLt) hjc]
    · rw [ite_eq_right hjc, ite_eq_right hjc]
  have hstep := multiBlockAdmmSweep_eq_of_lt (f := f) (A := A) (b := b) (ρ := ρ)
    (xOld := xOld) (lam := lamOld) (m := c.val + 1) (n := C) c.isLt (j := c)
    (Nat.lt_succ_self c.val)
  change IsMultiBlockSubMin f A ρ (multiBlockPartialResidual A b xOld xNew c) lamOld c (xNew c)
  rw [hpartial]; dsimp only [xNew]; rw [hstep]; dsimp only [multiBlockAdmmSweep]
  rw [dite_eq_left c.isLt, Fin.eta c c.isLt, Function.update_self]
  have hchoose := hex c (multiBlockPartialResidual A b xOld xCur c) lamOld
  rw [dite_eq_left hchoose]; exact hchoose.choose_spec

/-- Existence of a multi-block ADMM sequence from any initial `(x₀, lam₀)` when every block
subproblem admits a unique minimizer. -/
theorem exists_isMultiBlockAdmmSeq {f : ∀ c : Fin C, E c → EReal}
    {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    (huniq : ∀ (c : Fin C) (r_other lam : F),
      ∃! u : E c, IsMultiBlockSubMin f A ρ r_other lam c u)
    (x₀ : ∀ c : Fin C, E c) (lam₀ : F) :
    ∃ (x : ℕ → ∀ c : Fin C, E c) (lam : ℕ → F),
      x 0 = x₀ ∧ lam 0 = lam₀ ∧ IsMultiBlockAdmmSeq f A b ρ x lam :=
  ⟨fun k ↦ (multiBlockAdmmIter f A b ρ x₀ lam₀ k).1,
   fun k ↦ (multiBlockAdmmIter f A b ρ x₀ lam₀ k).2, rfl, rfl,
   isMultiBlockAdmmSeq_multiBlockAdmmIter (fun c r lam ↦ (huniq c r lam).exists) x₀ lam₀⟩

end AdmmIteration

/-! ### 3. Closedness of the subdifferential graph and 2-block ADMM convergence -/

section SubdiffClosed

/-- **Closedness of the subdifferential graph**: for a proper lower semicontinuous extended-real
functional `φ : H → EReal` on a real inner product space, if `u n → uBar`, `v n → vBar`, and
`v n ∈ ∂φ(u n)` for all `n`, then `vBar ∈ ∂φ(uBar)`. -/
theorem mem_subdifferential_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hprop : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) {u v : ℕ → H} {uBar vBar : H}
    (hu : Tendsto u atTop (𝓝 uBar)) (hv : Tendsto v atTop (𝓝 vBar))
    (hmem : ∀ n : ℕ, v n ∈ TauCeti.subdifferential (innerₗ H) φ (u n)) :
    vBar ∈ TauCeti.subdifferential (innerₗ H) φ uBar := by
  have huBar_top : φ uBar ≠ ⊤ := by
    intro htop; obtain ⟨w₀, hw₀⟩ := hprop.exists_ne_top
    let M : ℝ := (φ w₀).toReal - ⟪w₀ - uBar, vBar⟫_ℝ + 2
    have h1 : ∀ᶠ n in atTop, (M : EReal) < φ (u n) :=
      hu.eventually (hlsc uBar (M : EReal)
        (show (M : EReal) < φ uBar by rw [htop]; exact EReal.coe_lt_top M))
    have h2 : ∀ᶠ n in atTop, ⟪w₀ - uBar, vBar⟫_ℝ - 1 < ⟪w₀ - u n, v n⟫_ℝ :=
      ((tendsto_const_nhds.sub hu).inner hv).eventually (Ioi_mem_nhds (sub_one_lt _))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hmem n) hw₀
    rw [innerₗ_apply_apply] at hsub
    rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hmem n))
      (hprop.ne_bot (u n)), EReal.coe_lt_coe_iff] at hn1
    dsimp only [M] at hn1; linarith
  rw [mem_subdifferential_innerₗ_iff]
  refine ⟨hprop.ne_bot uBar, huBar_top, fun w ↦ ?_⟩
  rcases eq_or_ne (φ w) ⊤ with hwt | hwt
  · rw [hwt]; exact le_top
  rw [← EReal.coe_toReal huBar_top (hprop.ne_bot uBar),
    ← EReal.coe_toReal hwt (hprop.ne_bot w), ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 : ∀ᶠ n in atTop, (((φ uBar).toReal - ε / 2 : ℝ) : EReal) < φ (u n) :=
    hu.eventually (hlsc uBar _ (show (((φ uBar).toReal - ε / 2 : ℝ) : EReal) < φ uBar by
      conv_rhs => rw [← EReal.coe_toReal huBar_top (hprop.ne_bot uBar)]
      rw [EReal.coe_lt_coe_iff]; linarith))
  have h2 : ∀ᶠ n in atTop, ⟪w - uBar, vBar⟫_ℝ - ε / 2 < ⟪w - u n, v n⟫_ℝ :=
    ((tendsto_const_nhds.sub hu).inner hv).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hmem n) hwt
  rw [innerₗ_apply_apply] at hsub
  rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hmem n))
    (hprop.ne_bot (u n)), EReal.coe_lt_coe_iff] at hn1
  linarith

end SubdiffClosed

section TwoBlockAdmm

variable {E : Fin 2 → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Lyapunov potential `(1 / (2 * ρ)) * ‖lam_k - lamStar‖^2 + (ρ / 2) * ‖A 1 (x_k 1 - xStar 1)‖^2`
for 2-block ADMM. -/
def twoBlockAdmmLyapunov (A : ∀ c : Fin 2, E c →L[ℝ] F) (ρ : ℝ) (xStar : ∀ c : Fin 2, E c)
    (lamStar : F) (x_k : ∀ c : Fin 2, E c) (lam_k : F) : ℝ :=
  (1 / (2 * ρ)) * ‖lam_k - lamStar‖ ^ 2 + (ρ / 2) * ‖A 1 (x_k 1 - xStar 1)‖ ^ 2

/-- Definitional formula for `Optimization.twoBlockAdmmLyapunov`. -/
theorem twoBlockAdmmLyapunov_def (A : ∀ c : Fin 2, E c →L[ℝ] F) (ρ : ℝ)
    (xStar : ∀ c : Fin 2, E c) (lamStar : F) (x_k : ∀ c : Fin 2, E c) (lam_k : F) :
    twoBlockAdmmLyapunov A ρ xStar lamStar x_k lam_k =
      (1 / (2 * ρ)) * ‖lam_k - lamStar‖ ^ 2 + (ρ / 2) * ‖A 1 (x_k 1 - xStar 1)‖ ^ 2 := rfl

/-- Nonnegativity of `Optimization.twoBlockAdmmLyapunov` whenever `0 < ρ`. -/
theorem twoBlockAdmmLyapunov_nonneg (A : ∀ c : Fin 2, E c →L[ℝ] F) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : ∀ c : Fin 2, E c) (lamStar : F) (x_k : ∀ c : Fin 2, E c) (lam_k : F) :
    0 ≤ twoBlockAdmmLyapunov A ρ xStar lamStar x_k lam_k := by
  rw [twoBlockAdmmLyapunov_def]; positivity

private lemma twoBlock_subgradients [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin 2, E c → EReal} {A : ∀ c : Fin 2, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2}) (hρ : 0 < ρ)
    {x : ℕ → ∀ c : Fin 2, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam)
    (k : ℕ) :
    -(A 0).adjoint (lam (k + 1) + ρ • A 1 (x k 1 - x (k + 1) 1)) ∈
        TauCeti.subdifferential (innerₗ (E 0)) (f 0) (x (k + 1) 0) ∧
      -(A 1).adjoint (lam (k + 1)) ∈
        TauCeti.subdifferential (innerₗ (E 1)) (f 1) (x (k + 1) 1) := by
  obtain ⟨hsub, hlam⟩ := hseq k
  have h0 : A 0 (x (k + 1) 0) + multiBlockPartialResidual A b (x k) (x (k + 1)) 0 =
      multiBlockResidual A b (x (k + 1)) + A 1 (x k 1 - x (k + 1) 1) := by
    rw [add_multiBlockPartialResidual_eq_residual_add, Fin.sum_univ_two]
    simp only [lt_self_iff_false, ↓reduceIte, Fin.zero_lt_one, zero_add]
  have h1 : A 1 (x (k + 1) 1) + multiBlockPartialResidual A b (x k) (x (k + 1)) 1 =
      multiBlockResidual A b (x (k + 1)) := by
    rw [add_multiBlockPartialResidual_eq_residual_add, Fin.sum_univ_two]
    have hnot : ¬ ((1 : Fin 2) < 0) := by decide
    simp only [hnot, lt_self_iff_false, ↓reduceIte, add_zero]
  have hm0 := (isMultiBlockSubMin_iff_mem_subdifferential (hprop 0) (hconv 0) hρ).mp (hsub 0)
  have hm1 := (isMultiBlockSubMin_iff_mem_subdifferential (hprop 1) (hconv 1) hρ).mp (hsub 1)
  rw [h0, smul_add, ← add_assoc, ← hlam] at hm0; rw [h1, ← hlam] at hm1
  exact ⟨hm0, hm1⟩

/-- One-step Lyapunov descent inequality for 2-block ADMM (`k + 1 ↦ k + 2`). -/
theorem twoBlockAdmmLyapunov_step_le [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin 2, E c → EReal} {A : ∀ c : Fin 2, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2}) (hρ : 0 < ρ)
    {xStar : ∀ c : Fin 2, E c} {lamStar : F} (hkkt : IsMultiBlockKKT f A b xStar lamStar)
    {x : ℕ → ∀ c : Fin 2, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam)
    (k : ℕ) :
    twoBlockAdmmLyapunov A ρ xStar lamStar (x (k + 2)) (lam (k + 2)) +
        (ρ / 2) * ‖multiBlockResidual A b (x (k + 2))‖ ^ 2 +
        (ρ / 2) * ‖A 1 (x (k + 1) 1 - x (k + 2) 1)‖ ^ 2 ≤
      twoBlockAdmmLyapunov A ρ xStar lamStar (x (k + 1)) (lam (k + 1)) := by
  obtain ⟨hg0, hg1⟩ := twoBlock_subgradients hprop hconv hρ hseq (k + 1)
  have hg1_prev := (twoBlock_subgradients hprop hconv hρ hseq k).2
  set r := multiBlockResidual A b (x (k + 2))
  set u0 := A 0 (x (k + 2) 0 - xStar 0)
  set u1 := A 1 (x (k + 2) 1 - xStar 1)
  set u1_prev := A 1 (x (k + 1) 1 - xStar 1)
  set d1 := A 1 (x (k + 1) 1 - x (k + 2) 1)
  have hu_sum : u0 + u1 = r := by
    dsimp only [u0, u1, r]
    rw [multiBlockResidual_def, map_sub, map_sub, ← hkkt.1, Fin.sum_univ_two, Fin.sum_univ_two]
    abel
  have hd1_eq : u1_prev - u1 = d1 := by dsimp only [u1_prev, u1, d1]; rw [← map_sub]; congr 1; abel
  have hm0 := subdifferential_innerₗ_monotone hg0 (hkkt.2 0)
  have hm1 := subdifferential_innerₗ_monotone hg1 (hkkt.2 1)
  have hm_step := subdifferential_innerₗ_monotone hg1 hg1_prev
  have hi0 : 0 ≤ -⟪u0, lam (k + 2) - lamStar⟫_ℝ - ρ * ⟪u0, d1⟫_ℝ := by
    rw [show -(A 0).adjoint (lam (k + 2) + ρ • d1) - -(A 0).adjoint lamStar =
        -(A 0).adjoint ((lam (k + 2) - lamStar) + ρ • d1) by
        simp only [map_add, map_sub, map_smul]; abel,
      inner_neg_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
      real_inner_smul_right] at hm0
    linarith
  have hi1 : 0 ≤ -⟪u1, lam (k + 2) - lamStar⟫_ℝ := by
    rw [show -(A 1).adjoint (lam (k + 2)) - -(A 1).adjoint lamStar =
        -(A 1).adjoint (lam (k + 2) - lamStar) by rw [map_sub]; abel,
      inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hm1
    exact hm1
  have histep : 0 ≤ ρ * ⟪r, d1⟫_ℝ := by
    have hlam2 : lam (k + 2) = lam (k + 1) + ρ • r := (hseq (k + 1)).2
    rw [show -(A 1).adjoint (lam (k + 2)) - -(A 1).adjoint (lam (k + 1)) =
        -(A 1).adjoint (lam (k + 2) - lam (k + 1)) by rw [map_sub]; abel,
      hlam2, add_sub_cancel_left, map_smul, inner_neg_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, map_sub,
      show A 1 (x (k + 2) 1) - A 1 (x (k + 1) 1) = -d1 by dsimp only [d1]; rw [map_sub]; abel,
      inner_neg_left, mul_neg, neg_neg, real_inner_comm] at hm_step
    exact hm_step
  have hlam_id : (1 / (2 * ρ)) * ‖lam (k + 1) - lamStar‖ ^ 2 -
      (1 / (2 * ρ)) * ‖lam (k + 2) - lamStar‖ ^ 2 =
      -⟪r, lam (k + 2) - lamStar⟫_ℝ + (ρ / 2) * ‖r‖ ^ 2 := by
    have hlam2 : lam (k + 1) - lamStar = (lam (k + 2) - lamStar) - ρ • r := by
      rw [(hseq (k + 1)).2]; abel
    rw [hlam2, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le,
      mul_pow, real_inner_comm (lam (k + 2) - lamStar) r]
    field_simp [hρ.ne']; ring
  have hu1_id : (ρ / 2) * ‖u1_prev‖ ^ 2 - (ρ / 2) * ‖u1‖ ^ 2 =
      ρ * ⟪u1, d1⟫_ℝ + (ρ / 2) * ‖d1‖ ^ 2 := by
    rw [show u1_prev = u1 + d1 by rw [← hd1_eq]; abel, norm_add_sq_real]; ring
  have hsum_hi : ρ * ⟪r, d1⟫_ℝ ≤ -⟪r, lam (k + 2) - lamStar⟫_ℝ + ρ * ⟪u1, d1⟫_ℝ := by
    have hu0_eq : u0 = r - u1 := eq_sub_of_add_eq hu_sum
    have h1 : ⟪u0, lam (k + 2) - lamStar⟫_ℝ + ⟪u1, lam (k + 2) - lamStar⟫_ℝ =
        ⟪r, lam (k + 2) - lamStar⟫_ℝ := by rw [← inner_add_left, hu_sum]
    have h2 : ρ * ⟪u0, d1⟫_ℝ = ρ * ⟪r, d1⟫_ℝ - ρ * ⟪u1, d1⟫_ℝ := by
      rw [hu0_eq, inner_sub_left, mul_sub]
    linarith
  rw [twoBlockAdmmLyapunov_def, twoBlockAdmmLyapunov_def]
  change (1 / (2 * ρ)) * ‖lam (k + 2) - lamStar‖ ^ 2 + (ρ / 2) * ‖u1‖ ^ 2 +
      (ρ / 2) * ‖r‖ ^ 2 + (ρ / 2) * ‖d1‖ ^ 2 ≤
    (1 / (2 * ρ)) * ‖lam (k + 1) - lamStar‖ ^ 2 + (ρ / 2) * ‖u1_prev‖ ^ 2
  linarith

/-- Antitonicity of `k ↦ twoBlockAdmmLyapunov A ρ xStar lamStar (x (k + 1)) (lam (k + 1))`
along any 2-block ADMM sequence. -/
theorem antitone_twoBlockAdmmLyapunov [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin 2, E c → EReal} {A : ∀ c : Fin 2, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2}) (hρ : 0 < ρ)
    {xStar : ∀ c : Fin 2, E c} {lamStar : F} (hkkt : IsMultiBlockKKT f A b xStar lamStar)
    {x : ℕ → ∀ c : Fin 2, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam) :
    Antitone (fun k : ℕ ↦ twoBlockAdmmLyapunov A ρ xStar lamStar (x (k + 1)) (lam (k + 1))) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hstep := twoBlockAdmmLyapunov_step_le hprop hconv hρ hkkt hseq k
    have h1 : 0 ≤ (ρ / 2) * ‖multiBlockResidual A b (x (k + 2))‖ ^ 2 := by positivity
    have h2 : 0 ≤ (ρ / 2) * ‖A 1 (x (k + 1) 1 - x (k + 2) 1)‖ ^ 2 := by positivity
    linarith

/-- **2-Block ADMM Global Convergence** (Mota et al. 2011 / Boyd et al. 2011): for `C = 2`,
proper lower semicontinuous convex block objectives `f 0, f 1`, injective linear maps `A 0, A 1`
on finite-dimensional real Hilbert spaces, `0 < ρ`, and nonempty KKT set, any 2-block ADMM
sequence `(x, lam)` converges to a KKT point `(xStar, lamStar)` (which is both primal and dual
globally optimal). -/
theorem tendsto_of_isMultiBlockAdmmSeq_two [∀ c, FiniteDimensional ℝ (E c)] [FiniteDimensional ℝ F]
    {f : ∀ c : Fin 2, E c → EReal} (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2})
    (hlsc : ∀ c, LowerSemicontinuous (f c)) {A : ∀ c : Fin 2, E c →L[ℝ] F}
    (hinj : ∀ c, Function.Injective (A c)) {b : F} {ρ : ℝ} (hρ : 0 < ρ)
    (hkkt : ∃ x₀ lam₀, IsMultiBlockKKT f A b x₀ lam₀)
    {x : ℕ → ∀ c : Fin 2, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ xStar lamStar, IsMultiBlockKKT f A b xStar lamStar ∧
      IsMultiBlockMin f A b xStar ∧ IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  obtain ⟨x₀, lam₀, hkkt₀⟩ := hkkt
  let V₀ : ℕ → ℝ := fun k ↦ twoBlockAdmmLyapunov A ρ x₀ lam₀ (x (k + 1)) (lam (k + 1))
  let g_r : ℕ → ℝ := fun k ↦ (ρ / 2) * ‖multiBlockResidual A b (x (k + 2))‖ ^ 2
  let g_d : ℕ → ℝ := fun k ↦ (ρ / 2) * ‖A 1 (x (k + 1) 1 - x (k + 2) 1)‖ ^ 2
  have hstep₀ : ∀ k, V₀ (k + 1) + (g_r k + g_d k) ≤ V₀ k := fun k ↦ by
    simpa only [V₀, g_r, g_d, add_assoc] using
      twoBlockAdmmLyapunov_step_le hprop hconv hρ hkkt₀ hseq k
  have hgd_zero := tendsto_zero_of_lyapunov_step (V := V₀) (g := fun k ↦ g_r k + g_d k)
    (fun k ↦ twoBlockAdmmLyapunov_nonneg A hρ _ _ _ _) (fun k ↦ by positivity) hstep₀
  have hr2_zero : Tendsto (fun k ↦ multiBlockResidual A b (x (k + 2))) atTop (𝓝 0) :=
    tendsto_of_norm_sq_le (half_pos hρ) hgd_zero fun k ↦
      le_add_of_nonneg_right (by dsimp only [g_d]; positivity)
  have hr1_zero : Tendsto (fun k ↦ multiBlockResidual A b (x (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hr2_zero
  have hd1_zero : Tendsto (fun k ↦ A 1 (x (k + 1) 1 - x (k + 2) 1)) atTop (𝓝 0) :=
    tendsto_of_norm_sq_le (half_pos hρ) hgd_zero fun k ↦
      le_add_of_nonneg_left (by dsimp only [g_r]; positivity)
  obtain ⟨σ₀, hσ₀, hcoerc₀⟩ := exists_pos_mul_norm_sq_le_norm_sq_of_injective (hinj 0)
  obtain ⟨σ₁, hσ₁, hcoerc₁⟩ := exists_pos_mul_norm_sq_le_norm_sq_of_injective (hinj 1)
  have hanti₀ : Antitone V₀ := antitone_twoBlockAdmmLyapunov hprop hconv hρ hkkt₀ hseq
  obtain ⟨Rr, hRr⟩ := (hr1_zero.norm).bddAbove_range
  have hlam_bdd : ∀ k, ‖lam (k + 1)‖ ≤ √(V₀ 0 / (1 / (2 * ρ))) + ‖lam₀‖ := fun k ↦
    norm_le_of_mul_norm_sq_le (by positivity) (by
      have hV := hanti₀ (Nat.zero_le k); dsimp only [V₀] at hV; rw [twoBlockAdmmLyapunov_def] at hV
      linarith [(by positivity : 0 ≤ (ρ / 2) * ‖A 1 (x (k + 1) 1 - x₀ 1)‖ ^ 2)])
  have hx1_bdd : ∀ k, ‖x (k + 1) 1‖ ≤ √(V₀ 0 / (ρ / 2) / σ₁) + ‖x₀ 1‖ := fun k ↦ by
    have hV := hanti₀ (Nat.zero_le k); dsimp only [V₀] at hV; rw [twoBlockAdmmLyapunov_def] at hV
    have hle : (ρ / 2) * ‖A 1 (x (k + 1) 1 - x₀ 1)‖ ^ 2 ≤ V₀ 0 := by
      linarith [(by positivity : 0 ≤ (1 / (2 * ρ)) * ‖lam (k + 1) - lam₀‖ ^ 2)]
    have hsqA : ‖A 1 (x (k + 1) 1 - x₀ 1)‖ ^ 2 ≤ V₀ 0 / (ρ / 2) :=
      (le_div_iff₀' (half_pos hρ)).mpr hle
    exact norm_le_of_mul_norm_sq_le hσ₁ ((hcoerc₁ _).trans hsqA)
  let B₀ : ℝ := Rr + ‖b‖ + ‖A 1‖ * (√(V₀ 0 / (ρ / 2) / σ₁) + ‖x₀ 1‖)
  have hx0_bdd : ∀ k, ‖x (k + 1) 0‖ ≤ √(B₀ ^ 2 / σ₀) := fun k ↦ by
    have hA0_eq : A 0 (x (k + 1) 0) =
        multiBlockResidual A b (x (k + 1)) + b - A 1 (x (k + 1) 1) := by
      rw [multiBlockResidual_def, Fin.sum_univ_two]; abel
    have hRr_k : ‖multiBlockResidual A b (x (k + 1))‖ ≤ Rr := hRr ⟨k, rfl⟩
    have hA0_le : ‖A 0 (x (k + 1) 0)‖ ≤ B₀ := by
      rw [hA0_eq]
      calc ‖multiBlockResidual A b (x (k + 1)) + b - A 1 (x (k + 1) 1)‖
          ≤ ‖multiBlockResidual A b (x (k + 1))‖ + ‖b‖ + ‖A 1‖ * ‖x (k + 1) 1‖ := by
            linarith [norm_sub_le (multiBlockResidual A b (x (k + 1)) + b) (A 1 (x (k + 1) 1)),
              norm_add_le (multiBlockResidual A b (x (k + 1))) b, (A 1).le_opNorm (x (k + 1) 1)]
        _ ≤ B₀ := by dsimp only [B₀]; gcongr; exact hx1_bdd k
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hσ₀).mpr
      ((hcoerc₀ _).trans (pow_le_pow_left₀ (norm_nonneg _) hA0_le 2)))
  let R : ℝ := max (max (√(B₀ ^ 2 / σ₀)) (√(V₀ 0 / (ρ / 2) / σ₁) + ‖x₀ 1‖))
    (√(V₀ 0 / (1 / (2 * ρ))) + ‖lam₀‖)
  have hball : ∀ k : ℕ, (x (k + 1), lam (k + 1)) ∈
      Metric.closedBall (0 : (∀ c : Fin 2, E c) × F) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c ↦ ?_,
      (hlam_bdd k).trans (le_max_right _ _)⟩
    fin_cases c
    · exact (hx0_bdd k).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hx1_bdd k).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨⟨xStar, lamStar⟩, _, κ, hκ_mono, hsub⟩ :=
    (isCompact_closedBall (0 : (∀ c : Fin 2, E c) × F) R).tendsto_subseq hball
  have hsub_x : Tendsto (fun j ↦ x (κ j + 1)) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hsub
  have hsub_lam : Tendsto (fun j ↦ lam (κ j + 1)) atTop (𝓝 lamStar) :=
    continuous_snd.continuousAt.tendsto.comp hsub
  have hsub_x0 := (tendsto_pi_nhds.mp hsub_x) 0
  have hsub_x1 := (tendsto_pi_nhds.mp hsub_x) 1
  have hkktStar : IsMultiBlockKKT f A b xStar lamStar := by
    have hfeas : IsMultiBlockFeasible A b xStar := by
      rw [isMultiBlockFeasible_iff_residual_eq_zero]
      have hrc : Tendsto (fun j ↦ multiBlockResidual A b (x (κ j + 1))) atTop
          (𝓝 (multiBlockResidual A b xStar)) := by
        simp_rw [multiBlockResidual_def, Fin.sum_univ_two]
        exact ((((A 0).continuous.tendsto _).comp hsub_x0).add
          (((A 1).continuous.tendsto _).comp hsub_x1)).sub tendsto_const_nhds
      exact tendsto_nhds_unique hrc (hr1_zero.comp hκ_mono.tendsto_atTop)
    have hsub0 :
        -(A 0).adjoint lamStar ∈ TauCeti.subdifferential (innerₗ (E 0)) (f 0) (xStar 0) := by
      let κ' : ℕ → ℕ := fun j ↦ κ (j + 1) - 1
      have hκ'_eq : ∀ j : ℕ, κ (j + 1) = κ' j + 1 := fun j ↦ by
        have hge : 1 ≤ κ (j + 1) := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one
          ((Nat.succ_le_succ (Nat.zero_le j)).trans (hκ_mono.id_le (j + 1))))
        dsimp only [κ']; exact (Nat.sub_add_cancel hge).symm
      have hκ'_tend : Tendsto κ' atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
        ⟨N + 1, fun j hj ↦ by
          have hle : j + 1 ≤ κ (j + 1) := hκ_mono.id_le (j + 1)
          dsimp only [κ']; omega⟩
      have hd_shift : Tendsto (fun j ↦ A 1 (x (κ (j + 1)) 1 - x (κ (j + 1) + 1) 1))
          atTop (𝓝 0) := by
        have heq : (fun j ↦ A 1 (x (κ (j + 1)) 1 - x (κ (j + 1) + 1) 1)) =
            fun j ↦ A 1 (x (κ' j + 1) 1 - x (κ' j + 2) 1) := by
          funext j; congr 3
          · exact hκ'_eq j
          · rw [hκ'_eq j]
        rw [heq]; exact hd1_zero.comp hκ'_tend
      have hv0 : Tendsto (fun j ↦ -(A 0).adjoint (lam (κ (j + 1) + 1) +
            ρ • A 1 (x (κ (j + 1)) 1 - x (κ (j + 1) + 1) 1)))
          atTop (𝓝 (-(A 0).adjoint lamStar)) := by
        have harg : Tendsto (fun j ↦ lam (κ (j + 1) + 1) +
            ρ • A 1 (x (κ (j + 1)) 1 - x (κ (j + 1) + 1) 1)) atTop (𝓝 lamStar) := by
          simpa only [Function.comp_def, smul_zero, add_zero] using
            (hsub_lam.comp (tendsto_add_atTop_nat 1)).add (hd_shift.const_smul ρ)
        exact (((A 0).adjoint.continuous.neg).tendsto _).comp harg
      exact mem_subdifferential_of_tendsto (hprop 0) (hlsc 0)
        (hsub_x0.comp (tendsto_add_atTop_nat 1)) hv0
        fun j ↦ (twoBlock_subgradients hprop hconv hρ hseq (κ (j + 1))).1
    have hsub1 :
        -(A 1).adjoint lamStar ∈ TauCeti.subdifferential (innerₗ (E 1)) (f 1) (xStar 1) :=
      mem_subdifferential_of_tendsto (hprop 1) (hlsc 1) hsub_x1
        ((((A 1).adjoint.continuous.neg).tendsto _).comp hsub_lam)
        fun j ↦ (twoBlock_subgradients hprop hconv hρ hseq (κ j)).2
    refine ⟨hfeas, fun c ↦ ?_⟩
    fin_cases c
    · exact hsub0
    · exact hsub1
  let VStar : ℕ → ℝ := fun k ↦ twoBlockAdmmLyapunov A ρ xStar lamStar (x (k + 1)) (lam (k + 1))
  have hVStar_lim : Tendsto VStar atTop (𝓝 (⨅ k, VStar k)) := tendsto_atTop_ciInf
    (antitone_twoBlockAdmmLyapunov hprop hconv hρ hkktStar hseq)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact twoBlockAdmmLyapunov_nonneg A hρ _ _ _ _⟩
  have hVStar_sub : Tendsto (fun j ↦ VStar (κ j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ (1 / (2 * ρ)) * ‖lam (κ j + 1) - lamStar‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using
        ((hsub_lam.sub (tendsto_const_nhds (x := lamStar))).norm.pow 2).const_mul (1 / (2 * ρ))
    have h2 : Tendsto (fun j ↦ (ρ / 2) * ‖A 1 (x (κ j + 1) 1 - xStar 1)‖ ^ 2) atTop (𝓝 0) := by
      have hA1 : Tendsto (fun j ↦ A 1 (x (κ j + 1) 1 - xStar 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, map_zero] using
          ((A 1).continuous.tendsto _).comp (hsub_x1.sub (tendsto_const_nhds (x := xStar 1)))
      simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
        (hA1.norm.pow 2).const_mul (ρ / 2)
    simpa only [VStar, twoBlockAdmmLyapunov_def, add_zero] using h1.add h2
  have hVStar_zero : Tendsto VStar atTop (𝓝 0) := by
    have hinf : (⨅ k, VStar k) = 0 :=
      tendsto_nhds_unique (hVStar_lim.comp hκ_mono.tendsto_atTop) hVStar_sub
    rwa [hinf] at hVStar_lim
  have hlam_conv : Tendsto lam atTop (𝓝 lamStar) := by
    rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_sub_nhds_zero_iff]
    exact tendsto_of_norm_sq_le (c := 1 / (2 * ρ)) (by positivity) hVStar_zero fun k ↦ by
      dsimp only [VStar]; rw [twoBlockAdmmLyapunov_def]
      linarith [(by positivity : 0 ≤ (ρ / 2) * ‖A 1 (x (k + 1) 1 - xStar 1)‖ ^ 2)]
  have hA1_conv : Tendsto (fun k ↦ A 1 (x (k + 1) 1 - xStar 1)) atTop (𝓝 0) :=
    tendsto_of_norm_sq_le (half_pos hρ) hVStar_zero fun k ↦ by
      dsimp only [VStar]; rw [twoBlockAdmmLyapunov_def]
      linarith [(by positivity : 0 ≤ (1 / (2 * ρ)) * ‖lam (k + 1) - lamStar‖ ^ 2)]
  have hx1_conv : Tendsto (fun k ↦ x k 1) atTop (𝓝 (xStar 1)) := by
    rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_sub_nhds_zero_iff]
    have hW : Tendsto (fun k ↦ ‖A 1 (x (k + 1) 1 - xStar 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow two_ne_zero] using hA1_conv.norm.pow 2
    exact tendsto_of_norm_sq_le hσ₁ hW fun k ↦ hcoerc₁ _
  have hx0_conv : Tendsto (fun k ↦ x k 0) atTop (𝓝 (xStar 0)) := by
    rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_sub_nhds_zero_iff]
    have hA0_conv : Tendsto (fun k ↦ A 0 (x (k + 1) 0 - xStar 0)) atTop (𝓝 0) := by
      have heq : (fun k ↦ A 0 (x (k + 1) 0 - xStar 0)) =
          fun k ↦ multiBlockResidual A b (x (k + 1)) - A 1 (x (k + 1) 1 - xStar 1) := by
        funext k; rw [multiBlockResidual_def, map_sub, map_sub, ← hkktStar.1, Fin.sum_univ_two,
          Fin.sum_univ_two]; abel
      rw [heq]; simpa only [sub_zero] using hr1_zero.sub hA1_conv
    have hW : Tendsto (fun k ↦ ‖A 0 (x (k + 1) 0 - xStar 0)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow two_ne_zero] using hA0_conv.norm.pow 2
    exact tendsto_of_norm_sq_le hσ₀ hW fun k ↦ hcoerc₀ _
  refine ⟨xStar, lamStar, hkktStar, hkktStar.isMultiBlockMin, hkktStar.isMultiBlockDualMin,
    tendsto_pi_nhds.mpr fun c ↦ ?_, hlam_conv⟩
  fin_cases c
  · exact hx0_conv
  · exact hx1_conv

end TwoBlockAdmm

end Optimization

end

end
