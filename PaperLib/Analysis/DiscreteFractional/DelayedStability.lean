/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DiscreteFractional.DelayedBoundary
public import PaperLib.Analysis.DiscreteFractional.LinearStability

import PaperLib.Analysis.Fourier.WienerAlgebra
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Resolvent, Variation of Constants, and Linearized Stability for Delayed Fractional Systems

Develops the causal $\ell^1(\mathbb{N})$ resolvent calculus, variation-of-constants formula, and
linearized asymptotic stability theory for scalar discrete fractional Volterra equations of order
$0 < \alpha \le 1$ with unit-step linear feedback delay under standard Lean axioms:

1. **Delayed characteristic coefficients and closed-disk power series**:
   `DiscreteFractional.delayedCharCoeff`, its reduction at $b = 0$ to
   `DiscreteFractional.volterraCharCoeff`, $\ell^1(\mathbb{N})$ absolute summability, and uniform
   closed-unit-disk power-series identity converging to `DiscreteFractional.delayedCharSymbol`.
2. **Causal $\ell^1(\mathbb{N})$ delayed resolvent via the Wiener algebra**:
   `DiscreteFractional.exists_delayed_causal_resolvent` and
   `DiscreteFractional.delayedResolventCoeff` on `DiscreteFractional.delayedStabilityRegion` via
   Wiener's $1/f$ theorem on `AddLpOneAlgebra ℤ` and Cauchy power series on the open unit disk.
3. **Delayed fundamental solution and variation of constants**:
   `DiscreteFractional.delayedLinearFund`, uniform $\ell^1(\mathbb{N})$ boundedness and decay to
   zero across all $0 < \alpha \le 1$, and `DiscreteFractional.delayed_variation_of_constants`.
4. **Linearized asymptotic stability and boundary sharpness**:
   `DiscreteFractional.delayedLinearOrbit_eq_mul_fund`,
   `DiscreteFractional.tendsto_delayedLinearOrbit_zero`,
   `DiscreteFractional.nonautonomous_delayed_asymptotically_stable`,
   `DiscreteFractional.isDelayedAsymptoticallyStable_zero_of_mem_delayedStabilityRegion`, and
   sharpness/stabilization witnesses at $(b, a) = (0, 1)$, $(\alpha, b, a) = (1, 1, 0)$ (period-6
   oscillation), and $(\alpha, b, a) = (1/2, 1, -1)$.

## References

* Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade, *Dynamical Analysis Of Fractional Order
  Generalized Logistic Map*, arXiv:2409.07174 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace DiscreteFractional

/-! ### Delayed Characteristic Coefficients and Closed-Disk Power Series -/

section CharacteristicKernel

/-- The $m$-th characteristic coefficient $c_m(\alpha, a, b)$ of the unit-delay linear discrete
fractional Volterra equation of order $\alpha$ with instantaneous multiplier $a$ and feedback
gain $b$, satisfying $\sum_{m=0}^\infty c_m z^m = (1 - b z)(1 - z)^\alpha - (a - 1) z$ on
$\|z\| \le 1$. -/
@[expose]
noncomputable def delayedCharCoeff (α a b : ℝ) (m : ℕ) : ℝ :=
  Ring.multichoose (-α) m - (if 1 ≤ m then b * Ring.multichoose (-α) (m - 1) else 0) -
    if m = 1 then a - 1 else 0

/-- Definitional unfolding of `DiscreteFractional.delayedCharCoeff`. -/
theorem delayedCharCoeff_def (α a b : ℝ) (m : ℕ) :
    delayedCharCoeff α a b m = Ring.multichoose (-α) m -
      (if 1 ≤ m then b * Ring.multichoose (-α) (m - 1) else 0) -
      if m = 1 then a - 1 else 0 := rfl

/-- At index $m = 0$, `DiscreteFractional.delayedCharCoeff α a b 0 = 1`. -/
@[simp, grind =]
theorem delayedCharCoeff_zero (α a b : ℝ) : delayedCharCoeff α a b 0 = 1 := by
  simp [delayedCharCoeff_def]

/-- At index $m = 1$, `DiscreteFractional.delayedCharCoeff α a b 1 = 1 - α - a - b`. -/
@[simp, grind =]
theorem delayedCharCoeff_one (α a b : ℝ) : delayedCharCoeff α a b 1 = 1 - α - a - b := by
  simp only [delayedCharCoeff_def, le_refl, ↓reduceIte, tsub_self,
    Ring.multichoose_one_right, Ring.multichoose_zero_right]; ring

/-- For $m \ge 2$, `DiscreteFractional.delayedCharCoeff α a b m` equals
$\mathrm{multichoose}(-\alpha, m) - b\,\mathrm{multichoose}(-\alpha, m - 1)$. -/
theorem delayedCharCoeff_of_two_le (α a b : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    delayedCharCoeff α a b m = Ring.multichoose (-α) m - b * Ring.multichoose (-α) (m - 1) := by
  simp [delayedCharCoeff_def, show 1 ≤ m by omega, show m ≠ 1 by omega]

/-- At vanishing feedback gain $b = 0$, `DiscreteFractional.delayedCharCoeff` reduces to
`DiscreteFractional.volterraCharCoeff`. -/
theorem delayedCharCoeff_zero_right (α a : ℝ) (m : ℕ) :
    delayedCharCoeff α a 0 m = volterraCharCoeff α a m := by
  simp [delayedCharCoeff_def, volterraCharCoeff_def]

/-- Absolute $\ell^1(\mathbb{N})$ summability of `DiscreteFractional.delayedCharCoeff α a b` for
$0 < \alpha \le 1$. -/
theorem summable_abs_delayedCharCoeff {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a b : ℝ) :
    Summable fun k : ℕ ↦ |delayedCharCoeff α a b k| := by
  have hmc := summable_abs_multichoose_neg h0 h1
  have hshift : Summable fun k : ℕ ↦
      |(if 1 ≤ k then b * Ring.multichoose (-α) (k - 1) else 0 : ℝ)| := by
    rw [← summable_nat_add_iff 1]
    exact (hmc.mul_left |b|).congr fun k ↦ by simp [abs_mul]
  have hfin : Summable fun k : ℕ ↦ |(if k = 1 then a - 1 else 0 : ℝ)| :=
    summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp at hk; simp [hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) ((hmc.add hshift).add hfin)
  rw [delayedCharCoeff_def]; exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)

/-- Power-series identity on the closed unit disk: for $0 < \alpha \le 1$ and every
$z \in \mathbb{C}$ with $\|z\| \le 1$,
$\sum_{k=0}^\infty c_k(\alpha, a, b)\,z^k = P_{\alpha, a, b}(z)$. -/
theorem hasSum_delayedCharCoeff_mul_zpow {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a b : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ ((delayedCharCoeff α a b k : ℝ) : ℂ) * z ^ k)
      (delayedCharSymbol α a b z) := by
  have hbin := hasSum_multichoose_neg_mul_zpow h0 h1 hz
  let g : ℕ → ℂ := fun k ↦
    ((if 1 ≤ k then b * Ring.multichoose (-α) (k - 1) else 0 : ℝ) : ℂ) * z ^ k
  have hg_succ : HasSum (fun k : ℕ ↦ g (k + 1)) (((b : ℂ) * z) * (1 - z) ^ (α : ℂ)) :=
    (hbin.mul_left ((b : ℂ) * z)).congr_fun fun k ↦ by
      simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_mul, pow_succ]
      ring
  have hshift : HasSum g (((b : ℂ) * z) * (1 - z) ^ (α : ℂ)) := by
    rw [← hasSum_nat_add_iff' 1]; simpa [g] using hg_succ
  have hlin : HasSum (fun k : ℕ ↦ ((if k = 1 then a - 1 else 0 : ℝ) : ℂ) * z ^ k)
      (((a - 1 : ℝ) : ℂ) * z) := by
    rw [show (fun k : ℕ ↦ ((if k = 1 then a - 1 else 0 : ℝ) : ℂ) * z ^ k) =
      fun k : ℕ ↦ if k = 1 then ((a - 1 : ℝ) : ℂ) * z else 0 from funext fun k ↦ by
        split_ifs with hk <;> simp [hk]]
    exact hasSum_ite_eq 1 (((a - 1 : ℝ) : ℂ) * z)
  have hcomb := (hbin.sub hshift).sub hlin
  rw [show (1 - z) ^ (α : ℂ) - (b : ℂ) * z * (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z =
    delayedCharSymbol α a b z by rw [delayedCharSymbol_apply]; ring] at hcomb
  exact hcomb.congr_fun fun k ↦ by simp only [g, delayedCharCoeff_def, Complex.ofReal_sub, sub_mul]

end CharacteristicKernel

/-! ### Causal $\ell^1(\mathbb{N})$ Delayed Resolvent via the Wiener Algebra -/

section Resolvent

private lemma norm_fourierCoeff_sub_le_aux (f g : UnitAddCircle → ℂ) (hf : Continuous f)
    (hg : Continuous g) (n : ℤ) {ε : ℝ} (hε : ∀ x : UnitAddCircle, ‖f x - g x‖ ≤ ε) :
    ‖AddCircle.fourierCoeff f n - AddCircle.fourierCoeff g n‖ ≤ ε := by
  have h1 : MeasureTheory.Integrable f AddCircle.haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : MeasureTheory.Integrable g AddCircle.haarAddCircle :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : AddCircle.fourierCoeff f n - AddCircle.fourierCoeff g n =
      AddCircle.fourierCoeff (fun x ↦ f x - g x) n := by
    rw [show (fun x : UnitAddCircle ↦ f x - g x) = f + -g from funext fun _ ↦ sub_eq_add_neg _ _,
      congrFun (AddCircle.fourierCoeff_add h1 h2.neg) n, Pi.add_apply,
      show AddCircle.fourierCoeff (-g) n = -AddCircle.fourierCoeff g n by
        simpa using AddCircle.fourierCoeff_const_smul g (-1 : ℂ) n, sub_eq_add_neg]
  rw [hsub, AddCircle.fourierCoeff]
  have hbound : ∀ᵐ x ∂(AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle),
      ‖AddCircle.fourier (-n) x • (f x - g x)‖ ≤ ε := Filter.Eventually.of_forall fun x ↦ by
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact hε x
  exact (MeasureTheory.norm_integral_le_of_norm_le_const hbound).trans_eq (by simp)

private lemma hasSum_int_of_nat_of_neg_zero_aux {f : ℤ → ℂ} {L : ℂ}
    (hpos : HasSum (fun m : ℕ ↦ f (m : ℤ)) L) (hneg : ∀ m : ℕ, f (-(m + 1 : ℤ)) = 0) :
    HasSum f L := by
  let e : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun n ↦ match n with | Int.ofNat m => Sum.inl m | Int.negSucc m => Sum.inr m
      invFun := fun s ↦ match s with | Sum.inl m => Int.ofNat m | Sum.inr m => Int.negSucc m
      left_inv := fun n ↦ by cases n <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  rw [← e.symm.hasSum_iff]
  have hzero : HasSum (fun m : ℕ ↦ f (e.symm (Sum.inr m))) 0 := by
    rw [show (fun m : ℕ ↦ f (e.symm (Sum.inr m))) = fun _ ↦ 0 from funext hneg]; exact hasSum_zero
  have hsum := HasSum.sum (f := fun s : ℕ ⊕ ℕ ↦ f (e.symm s)) hpos hzero
  rwa [add_zero] at hsum

private lemma continuousOn_delayedCharSymbol_closedBall_aux {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (a b : ℝ) : ContinuousOn (delayedCharSymbol α a b) (Metric.closedBall 0 1) := by
  let term : ℕ → ℂ → ℂ := fun k z ↦ ((delayedCharCoeff α a b k : ℝ) : ℂ) * z ^ k
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' k : ℕ, term k z) (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      (summable_abs_delayedCharCoeff h0 h1 a b) fun k z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    dsimp [term]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  refine hcont.congr fun z hz ↦ ?_
  exact (hasSum_delayedCharCoeff_mul_zpow h0 h1 a b
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).tsum_eq.symm

/-- Existence of a real causal $\ell^1(\mathbb{N})$ convolution inverse for
`DiscreteFractional.delayedCharCoeff α a b` whenever $0 < \alpha \le 1$ and
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$. -/
theorem exists_delayed_causal_resolvent {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) :
    ∃ r : ℕ → ℝ, Summable (fun k ↦ |r k|) ∧
      ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), delayedCharCoeff α a b m * r (n - m) =
        if n = 0 then 1 else 0 := by
  let cSeq : ℤ → ℂ := fun n ↦
    match n with | Int.ofNat m => (delayedCharCoeff α a b m : ℂ) | Int.negSucc _ => 0
  have hcMem : Memℓp cSeq 1 := by
    refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
    have hnat : Summable fun m : ℕ ↦ ‖cSeq (m : ℤ)‖ := by
      simpa [cSeq, Complex.norm_real, Real.norm_eq_abs] using
        summable_abs_delayedCharCoeff h0 h1 a b
    have hneg : Summable fun m : ℕ ↦ ‖cSeq (-↑m)‖ := by
      rw [← summable_nat_add_iff 1, show (fun m : ℕ ↦ ‖cSeq (-↑(m + 1))‖) = fun _ ↦ 0 from
        funext fun m ↦ by change ‖cSeq (Int.negSucc m)‖ = 0; simp [cSeq]]
      exact summable_zero
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩
  let C : DiscreteConvolution.AddLpOneAlgebra ℤ :=
    DiscreteConvolution.AddLpOneAlgebra.toConv ⟨cSeq, hcMem⟩
  let g : ℂ → ℂ := delayedCharSymbol α a b
  have hC_synth : ∀ x : UnitAddCircle,
      AddCircle.fourierSynthesis 1 C x = g (AddCircle.toCircle x : ℂ) := fun x ↦ by
    rw [AddCircle.fourierSynthesis_apply]
    have hpos : HasSum (fun m : ℕ ↦ C.ofConv (m : ℤ) * AddCircle.fourier (T := 1) (m : ℤ) x)
        (g (AddCircle.toCircle x : ℂ)) :=
      (hasSum_delayedCharCoeff_mul_zpow h0 h1 a b (Circle.norm_coe _).le).congr_fun fun m ↦ by
        rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast, Circle.coe_pow]
        rfl
    exact (hasSum_int_of_nat_of_neg_zero_aux hpos fun m ↦ by
      rw [show (-(m + 1 : ℤ)) = Int.negSucc m by omega,
        show C.ofConv (Int.negSucc m) = 0 from rfl, zero_mul]).tsum_eq
  obtain ⟨u, hu⟩ :=
    (AddCircle.isUnit_iff_forall_fourierSynthesis_ne_zero 1 (a := C)).mpr fun x ↦ by
      rw [hC_synth x]
      exact delayedCharSymbol_ne_zero_of_mem_delayedStabilityRegion h0 h1 hmem
        (Circle.norm_coe _).le
  let R : DiscreteConvolution.AddLpOneAlgebra ℤ := ↑u⁻¹
  have hCR : C * R = 1 := hu ▸ Units.mul_inv u
  have hR_real : ∀ n : ℤ, (R.ofConv n).im = 0 := by
    have hconj_mem : Memℓp (fun n : ℤ ↦ starRingEnd ℂ (R.ofConv n)) 1 := by
      refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one, Complex.norm_conj]
      simpa using R.summable_norm_ofConv
    let Rc : DiscreteConvolution.AddLpOneAlgebra ℤ :=
      DiscreteConvolution.AddLpOneAlgebra.toConv ⟨_, hconj_mem⟩
    have hCRc : C * Rc = 1 := by
      ext n; rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply]
      have hCn : ∀ k : ℤ, starRingEnd ℂ (C.ofConv k) = C.ofConv k := fun k ↦ by
        cases k <;> simp [C, cSeq]
      have hsum : (∑' k : ℤ, C.ofConv k * Rc.ofConv (n - k)) =
          starRingEnd ℂ (∑' k : ℤ, C.ofConv k * R.ofConv (n - k)) := by
        rw [Complex.conj_tsum]; exact tsum_congr fun k ↦ by rw [map_mul, hCn k]; rfl
      rw [hsum, ← DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply, hCR]
      by_cases hn : n = 0 <;> simp [hn]
    have hReq : R = Rc := by
      calc R = R * (C * Rc) := by rw [hCRc, mul_one]
        _ = (C * R) * Rc := by rw [← mul_assoc, mul_comm R C]
        _ = Rc := by rw [hCR, one_mul]
    intro n
    have him : (R.ofConv n).im = -(R.ofConv n).im := by
      simpa [Rc] using congrArg Complex.im
        (congrArg (fun q : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ q.ofConv n) hReq)
    linarith
  have hg_cont := continuousOn_delayedCharSymbol_closedBall_aux h0 h1 a b
  have hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0 := fun z hz ↦
    delayedCharSymbol_ne_zero_of_mem_delayedStabilityRegion h0 h1 hmem
      (by simpa [dist_zero_right] using hz)
  let h : ℂ → ℂ := fun z ↦ (g z)⁻¹
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1) := hg_cont.inv₀ hg_ne
  have hh_ucont := isCompact_closedBall (0 : ℂ) 1 |>.uniformContinuousOn_of_continuous hh_cont
  have hR_synth : ∀ x : UnitAddCircle,
      AddCircle.fourierSynthesis 1 R x = h (AddCircle.toCircle x : ℂ) := fun x ↦ by
    have hmul : AddCircle.fourierSynthesis 1 C x * AddCircle.fourierSynthesis 1 R x = 1 := by
      rw [← mul_apply, ← AddCircle.fourierSynthesis_mul, hCR,
        AddCircle.fourierSynthesis_one, one_apply]
    rw [hC_synth x] at hmul; exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hR_causal : ∀ n : ℤ, n < 0 → R.ofConv n = 0 := fun n hn ↦ by
    rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨δ, _, hδ⟩ := Metric.uniformContinuousOn_iff.mp hh_ucont (ε / 2) (half_pos hε)
    obtain ⟨ρ, hρ0, hρ1, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - ρ < δ :=
      ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith),
        by linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]⟩
    let ρ' : ℝ := (1 + ρ) / 2; have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
    have hh_diff : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) ρ') := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hre_pos : 0 < (1 - z).re := by
        have := Complex.re_le_norm z; simp only [Complex.sub_re, Complex.one_re]; linarith
      have hcp := (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))).hasDerivAt.differentiableAt.comp z
        ((differentiableAt_const _).sub differentiableAt_id)
      have hl1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (b : ℂ) * w) z :=
        (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
      have hl2 : DifferentiableAt ℂ (fun w : ℂ ↦ ((a - 1 : ℝ) : ℂ) * w) z :=
        (differentiableAt_const _).mul differentiableAt_id
      have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall hρ'1.le
        (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz))
      have hg_d : DifferentiableAt ℂ g z := by
        dsimp [g]; rw [delayedCharSymbol_def]; exact (hl1.mul hcp).sub hl2
      exact (hg_d.inv (hg_ne z hz1)).differentiableWithinAt
    let Rnn : NNReal := ⟨ρ', by dsimp [ρ']; linarith⟩
    let r' : NNReal := ⟨(ρ + ρ') / 2, by dsimp [ρ']; linarith⟩
    have hr'R : (r' : ENNReal) < (Rnn : ENNReal) := ENNReal.coe_lt_coe.mpr
      (NNReal.coe_lt_coe.mpr (by change (ρ + ρ') / 2 < ρ'; dsimp [ρ']; linarith))
    have hRnn0 : (0 : NNReal) < Rnn := NNReal.coe_lt_coe.mpr
      (by change (0 : ℝ) < ρ'; dsimp [ρ']; linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      Metric.tendstoUniformlyOn_iff.mp
        ((hh_diff.hasFPowerSeriesOnBall hRnn0).tendstoUniformlyOn hr'R) (ε / 2) (half_pos hε)
    let p := cauchyPowerSeries h 0 Rnn
    let fρ : UnitAddCircle → ℂ := fun x ↦ h ((ρ : ℂ) * (AddCircle.toCircle x : ℂ))
    let fterm : ℕ → UnitAddCircle → ℂ :=
      fun k x ↦ (p.coeff k * (ρ : ℂ) ^ k) * AddCircle.fourier (T := 1) (k : ℤ) x
    let P : UnitAddCircle → ℂ := fun x ↦ ∑ k ∈ Finset.range N, fterm k x
    have hfρ_mem : ∀ x : UnitAddCircle,
        (ρ : ℂ) * (AddCircle.toCircle x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun x ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]; exact hρ1.le
    have hfρ_cont : Continuous fρ := hh_cont.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) hfρ_mem
    have hP_cont : Continuous P := by
      have hM : ∀ M : ℕ, Continuous fun x : UnitAddCircle ↦
          ∑ k ∈ Finset.range M, fterm k x := fun M ↦ by
        induction M with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
        | succ M ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (continuous_const.mul (AddCircle.fourier (T := 1) (M : ℤ)).continuous)
      exact hM N
    have hfρ_P : ∀ x : UnitAddCircle, ‖fρ x - P x‖ ≤ ε / 2 := fun x ↦ by
      set w : ℂ := (ρ : ℂ) * (AddCircle.toCircle x : ℂ)
      have hw_ball : w ∈ Metric.ball (0 : ℂ) (r' : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
        change ρ < (ρ + ρ') / 2; dsimp [ρ']; linarith
      have hsum_eq : p.partialSum N w = P x := by
        simp only [FormalMultilinearSeries.partialSum, P, fterm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmap : p k (fun _ : Fin k ↦ w) = (w ^ k) • p.coeff k := by
          have hm := (p k).map_smul_univ (fun _ : Fin k ↦ w) (fun _ : Fin k ↦ (1 : ℂ))
          simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin] at hm
          exact hm
        rw [hmap, smul_eq_mul, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast,
          Circle.coe_pow]
        dsimp [w]; rw [mul_pow]; ring
      have hdist := (hN N le_rfl w hw_ball).le
      rw [zero_add] at hdist; rw [← hsum_eq, ← dist_eq_norm]; exact hdist
    have hP_coeff : AddCircle.fourierCoeff P n = 0 := by
      have hint : ∀ k ∈ Finset.range N,
          MeasureTheory.Integrable (fterm k) AddCircle.haarAddCircle := fun k _ ↦
        (continuous_const.mul
          (AddCircle.fourier (T := 1) (k : ℤ)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [show P = ∑ k ∈ Finset.range N, fterm k by ext x; simp [P],
        congrFun (AddCircle.fourierCoeff_sum (Finset.range N) fterm hint) n, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hsm := AddCircle.fourierCoeff_const_smul
        (fun x : UnitAddCircle ↦ AddCircle.fourier (T := 1) (k : ℤ) x)
        (p.coeff k * (ρ : ℂ) ^ k) n
      rw [smul_eq_mul] at hsm
      rw [show fterm k = (p.coeff k * (ρ : ℂ) ^ k) • fun x : UnitAddCircle ↦
          AddCircle.fourier (T := 1) (k : ℤ) x from rfl, hsm,
        congrFun (AddCircle.fourierCoeff_fourier (T := 1) (k : ℤ)) n]
      simp [Pi.single_eq_of_ne (by omega : n ≠ (k : ℤ))]
    have hfρ_coeff : ‖AddCircle.fourierCoeff fρ n‖ ≤ ε / 2 := by
      simpa [hP_coeff] using norm_fourierCoeff_sub_le_aux fρ P hfρ_cont hP_cont n hfρ_P
    have hS_fρ : ∀ x : UnitAddCircle, ‖AddCircle.fourierSynthesis 1 R x - fρ x‖ ≤ ε / 2 :=
      fun x ↦ by
        rw [hR_synth x, ← dist_eq_norm]
        refine (hδ _ (by simp) _ (hfρ_mem x) ?_).le
        rw [dist_eq_norm, show (AddCircle.toCircle x : ℂ) -
            (ρ : ℂ) * (AddCircle.toCircle x : ℂ) =
            ((1 - ρ : ℝ) : ℂ) * (AddCircle.toCircle x : ℂ) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hρ1).le,
          Circle.norm_coe, mul_one]
        exact hρδ
    have hb2 := norm_fourierCoeff_sub_le_aux (AddCircle.fourierSynthesis 1 R) fρ
      (AddCircle.fourierSynthesis 1 R).continuous hfρ_cont n hS_fρ
    rw [AddCircle.fourierCoeff_fourierSynthesis R n] at hb2
    calc ‖R.ofConv n‖
        = ‖(R.ofConv n - AddCircle.fourierCoeff fρ n) + AddCircle.fourierCoeff fρ n‖ := by
          ring_nf
      _ ≤ ‖R.ofConv n - AddCircle.fourierCoeff fρ n‖ + ‖AddCircle.fourierCoeff fρ n‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hb2 hfρ_coeff
      _ = ε := add_halves ε
  refine ⟨fun k ↦ (R.ofConv (k : ℤ)).re, ?_, fun n ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (R.summable_norm_ofConv.comp_injective Int.ofNat_injective)
    have hre : R.ofConv (k : ℤ) = (((R.ofConv (k : ℤ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hR_real (k : ℤ)])
    change |(R.ofConv (k : ℤ)).re| ≤ ‖R.ofConv (Int.ofNat k)‖
    conv_rhs => rw [show Int.ofNat k = (k : ℤ) from rfl, hre]
    simp [Complex.norm_real, Real.norm_eq_abs]
  · have hconv := congrArg Complex.re
      (congrArg (fun q : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ q.ofConv (n : ℤ)) hCR)
    rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply] at hconv
    have hsupp : ∀ k : ℤ, k ∉ (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ) →
        C.ofConv k * R.ofConv ((n : ℤ) - k) = 0 := fun k hk ↦ by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk
      cases k with
      | ofNat m =>
        have hmn : n < m := by
          by_contra hle; push Not at hle; exact hk m (Nat.lt_succ_of_le hle) rfl
        change C.ofConv (m : ℤ) * R.ofConv ((n : ℤ) - (m : ℤ)) = 0
        rw [hR_causal ((n : ℤ) - (m : ℤ)) (by omega), mul_zero]
      | negSucc m => exact zero_mul _
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
      Complex.re_sum] at hconv
    have hre_sum : (∑ m ∈ Finset.range (n + 1),
          (C.ofConv (m : ℤ) * R.ofConv ((n : ℤ) - (m : ℤ))).re) =
        ∑ m ∈ Finset.range (n + 1),
          delayedCharCoeff α a b m * (R.ofConv ((n - m : ℕ) : ℤ)).re :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hmn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hRm : R.ofConv ((n - m : ℕ) : ℤ) = (((R.ofConv ((n - m : ℕ) : ℤ)).re : ℝ) : ℂ) :=
          Complex.ext rfl (by simp [hR_real _])
        rw [show (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) by omega,
          show C.ofConv (m : ℤ) = (delayedCharCoeff α a b m : ℂ) from rfl, hRm,
          ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    rw [hre_sum] at hconv; rw [hconv]; by_cases hn : n = 0 <;> simp [hn]

/-- Causal $\ell^1(\mathbb{N})$ resolvent coefficients $r_k(\alpha, a, b)$ of the delayed
characteristic symbol $(1 - b z)(1 - z)^\alpha - (a - 1) z$ for $0 < \alpha \le 1$ and
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$, returning $0$ outside the stability domain.
-/
noncomputable def delayedResolventCoeff (α a b : ℝ) : ℕ → ℝ := by
  classical
  exact if h : 0 < α ∧ α ≤ 1 ∧ (b, a) ∈ delayedStabilityRegion α then
    Classical.choose (exists_delayed_causal_resolvent h.1 h.2.1 h.2.2)
  else 0

/-- Absolute $\ell^1(\mathbb{N})$ summability of `DiscreteFractional.delayedResolventCoeff`. -/
theorem summable_norm_delayedResolventCoeff (α a b : ℝ) :
    Summable fun k : ℕ ↦ |delayedResolventCoeff α a b k| := by
  classical
  simp only [delayedResolventCoeff]; split_ifs with h
  · exact (Classical.choose_spec (exists_delayed_causal_resolvent h.1 h.2.1 h.2.2)).1
  · simp [summable_zero]

/-- Finite causal convolution inversion identity: for $0 < \alpha \le 1$ and
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$,
$\sum_{m=0}^n c_m(\alpha, a, b)\,r_{n - m}(\alpha, a, b) = \mathbf{1}_{n = 0}$. -/
theorem sum_delayedChar_mul_resolvent {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      delayedCharCoeff α a b m * delayedResolventCoeff α a b (n - m) =
        if n = 0 then 1 else 0 := by
  have hval : delayedResolventCoeff α a b =
      (exists_delayed_causal_resolvent h0 h1 hmem).choose := by
    ext k; simp [delayedResolventCoeff, h0, h1, hmem]
  rw [hval]; exact (Classical.choose_spec (exists_delayed_causal_resolvent h0 h1 hmem)).2 n

/-- Uniqueness of the causal convolution inverse of `DiscreteFractional.delayedCharCoeff α a b`
on the stability region: any sequence `r : ℕ → ℝ` satisfying the causal inversion identity
coincides with `DiscreteFractional.delayedResolventCoeff α a b`. -/
theorem eq_delayedResolventCoeff_of_sum_delayedChar_mul {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) {r : ℕ → ℝ}
    (hr : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), delayedCharCoeff α a b m * r (n - m) =
      if n = 0 then 1 else 0) :
    r = delayedResolventCoeff α a b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1eq := hr n
    have h2eq := sum_delayedChar_mul_resolvent h0 h1 hmem n
    rw [Finset.sum_range_succ', Nat.sub_zero, delayedCharCoeff_zero, one_mul] at h1eq h2eq
    have hsum : ∑ k ∈ Finset.range n, delayedCharCoeff α a b (k + 1) * r (n - (k + 1)) =
        ∑ k ∈ Finset.range n,
          delayedCharCoeff α a b (k + 1) * delayedResolventCoeff α a b (n - (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [hsum] at h1eq
    exact add_left_cancel (h1eq.trans h2eq.symm)

/-- Initial delayed resolvent coefficient: for $0 < \alpha \le 1$ and
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$,
`DiscreteFractional.delayedResolventCoeff α a b 0 = 1`. -/
@[simp, grind =]
theorem delayedResolventCoeff_zero {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) : delayedResolventCoeff α a b 0 = 1 := by
  simpa using sum_delayedChar_mul_resolvent h0 h1 hmem 0

/-- Strict positivity of the $\ell^1(\mathbb{N})$ norm of the delayed resolvent for
$0 < \alpha \le 1$ and $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$. -/
theorem tsum_norm_delayedResolventCoeff_pos {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) :
    0 < ∑' k : ℕ, |delayedResolventCoeff α a b k| := by
  linarith [show 1 ≤ ∑' k : ℕ, |delayedResolventCoeff α a b k| by
    simpa [delayedResolventCoeff_zero h0 h1 hmem] using
      (summable_norm_delayedResolventCoeff α a b).le_tsum 0 fun _ _ ↦ abs_nonneg _]

end Resolvent

/-! ### Delayed Fundamental Solution and Variation of Constants -/

section VariationOfConstants

/-- Fundamental homogeneous solution
$G_{\alpha, a, b}(t) = \sum_{k=0}^t r_k(\alpha, a, b)\,\mathrm{multichoose}(1 - \alpha, t - k)$
of the unit-delay linear fractional Volterra equation. -/
@[expose]
noncomputable def delayedLinearFund (α a b : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), delayedResolventCoeff α a b k * Ring.multichoose (1 - α) (t - k)

/-- Definitional unfolding of `DiscreteFractional.delayedLinearFund`. -/
theorem delayedLinearFund_def (α a b : ℝ) (t : ℕ) : delayedLinearFund α a b t =
    ∑ k ∈ Finset.range (t + 1), delayedResolventCoeff α a b k * Ring.multichoose (1 - α) (t - k) :=
  rfl

/-- Initial value of the delayed fundamental solution:
`DiscreteFractional.delayedLinearFund α a b 0 = 1` on the stability region. -/
@[simp, grind =]
theorem delayedLinearFund_zero {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) : delayedLinearFund α a b 0 = 1 := by
  simp [delayedLinearFund_def, delayedResolventCoeff_zero h0 h1 hmem]

/-- Uniform $\ell^1(\mathbb{N})$ bound on `DiscreteFractional.delayedLinearFund α a b`:
$|G_{\alpha, a, b}(t)| \le \sum_{k=0}^\infty |r_k(\alpha, a, b)|$. -/
theorem abs_delayedLinearFund_le {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a b : ℝ) (t : ℕ) :
    |delayedLinearFund α a b t| ≤ ∑' k : ℕ, |delayedResolventCoeff α a b k| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    ((summable_norm_delayedResolventCoeff α a b).sum_le_tsum _ fun _ _ ↦ abs_nonneg _))
  rw [abs_mul, abs_of_nonneg (multichoose_one_sub_nonneg h0 h1 (t - k))]
  exact mul_le_of_le_one_right (abs_nonneg _) (multichoose_one_sub_le_one h0 h1 (t - k))

private lemma abs_sum_mul_le_sum_abs_mul_aux {ι : Type*} (s : Finset ι) (r g : ι → ℝ) {M : ℝ}
    (hM : ∀ j ∈ s, |g j| ≤ M) : |∑ j ∈ s, r j * g j| ≤ (∑ j ∈ s, |r j|) * M := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM j hj) (abs_nonneg _)

private lemma sum_Ico_abs_le_tsum_sub_range_aux {r : ℕ → ℝ} (hr : Summable fun k ↦ |r k|)
    {K t : ℕ} (hKt : K ≤ t) :
    ∑ k ∈ Finset.Ico K t, |r k| ≤ (∑' k : ℕ, |r k|) - ∑ k ∈ Finset.range K, |r k| := by
  have hs := Finset.sum_range_add_sum_Ico (fun k ↦ |r k|) hKt
  linarith [hr.sum_le_tsum (Finset.range t) fun _ _ ↦ abs_nonneg _]

private lemma tendsto_conv_zero_of_summable_of_tendsto_zero_aux {r u : ℕ → ℝ}
    (hr : Summable fun k ↦ |r k|) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range (t + 1), r k * u (t - k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢; obtain ⟨M, hM⟩ := hu 1 zero_lt_one
  let B : ℝ := 1 + ∑ m ∈ Finset.range M, |u m|
  have hBpos : 0 < B := by
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range M) ↦ abs_nonneg (u m)]
  have huB : ∀ m : ℕ, |u m| ≤ B := fun m ↦ by
    by_cases hm : m < M
    · linarith [Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hm)]
    · have h1 := hM m (Nat.le_of_not_lt hm); rw [Real.dist_eq, sub_zero] at h1
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range M) ↦ abs_nonneg (u k)]
  intro ε hε; let C : ℝ := ∑' k : ℕ, |r k|
  have hCnn : 0 ≤ C := tsum_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hr.hasSum.tendsto_sum_nat (ε / (2 * B))
    (div_pos hε (by positivity))
  have hCK : C - ∑ k ∈ Finset.range K, |r k| < ε / (2 * B) :=
    (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hK K le_rfl)).2
  obtain ⟨N, hN⟩ := hu (ε / (2 * (C + 1))) (div_pos hε (by positivity))
  refine ⟨K + N, fun t ht ↦ ?_⟩; rw [Real.dist_eq, sub_zero]; have hKt : K ≤ t + 1 := by omega
  have habs : |∑ k ∈ Finset.range (t + 1), r k * u (t - k)| ≤
      |∑ k ∈ Finset.range K, r k * u (t - k)| +
        |∑ k ∈ Finset.Ico K (t + 1), r k * u (t - k)| := by
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ r k * u (t - k)) hKt]; exact abs_add_le _ _
  have hhead : |∑ k ∈ Finset.range K, r k * u (t - k)| < ε / 2 := by
    have hle1 := abs_sum_mul_le_sum_abs_mul_aux (Finset.range K) r (fun k ↦ u (t - k))
      (M := ε / (2 * (C + 1))) fun k hk ↦ by
        have := Finset.mem_range.mp hk
        simpa [Real.dist_eq] using (hN (t - k) (by omega)).le
    have hle2 := mul_le_mul_of_nonneg_right (hr.sum_le_tsum (Finset.range K) fun _ _ ↦ abs_nonneg _)
      (by positivity : 0 ≤ ε / (2 * (C + 1)))
    have hdiv : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hlt3 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      rw [show C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) by field_simp]; nlinarith
    linarith
  have htail : |∑ k ∈ Finset.Ico K (t + 1), r k * u (t - k)| < ε / 2 := by
    have hle1 := abs_sum_mul_le_sum_abs_mul_aux (Finset.Ico K (t + 1)) r (fun k ↦ u (t - k))
      fun k _ ↦ huB (t - k)
    have hlt2 := mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (sum_Ico_abs_le_tsum_sub_range_aux hr hKt) hCK) hBpos
    have hEq : (ε / (2 * B)) * B = ε / 2 := by field_simp [hBpos.ne']
    linarith
  linarith

/-- Decay of the delayed fundamental solution: for all $0 < \alpha \le 1$,
`DiscreteFractional.delayedLinearFund α a b t → 0` as $t \to \infty$. -/
theorem delayedLinearFund_tendsto_zero {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a b : ℝ) :
    Tendsto (delayedLinearFund α a b) atTop (𝓝 0) :=
  tendsto_conv_zero_of_summable_of_tendsto_zero_aux (summable_norm_delayedResolventCoeff α a b)
    (tendsto_multichoose_one_sub_zero h0 h1)

private lemma multichoose_zero_of_pos_aux (n : ℕ) (hn : 1 ≤ n) :
    Ring.multichoose (0 : ℝ) n = 0 := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih => cases m with
    | zero => simp
    | succ m => rw [multichoose_succ_right, ih (Nat.succ_pos m), zero_mul, zero_div]

private lemma sum_range_triangle_swap_del (n : ℕ) (h : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1), h j s =
      ∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc s n, h j s := by
  have h1 : (∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1), h j s) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1),
        h p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [← Finset.sum_filter]; congr 1; ext s
    simp only [Finset.mem_range, Finset.mem_filter]; omega
  have h2 : (∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc s n, h j s) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1),
        h p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); rw [← Finset.sum_filter]; congr 1; ext j
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]; omega
  exact h1.trans h2.symm

private lemma sum_Icc_shift_del (s n : ℕ) (h : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc s n, h (j - s) = ∑ k ∈ Finset.range (n + 1 - s), h k := by
  by_cases hsn : s ≤ n
  · exact Finset.sum_bij (fun j _ ↦ j - s)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ hj₁ _ hj₂ _ ↦ by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun k hk ↦ ⟨s + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩) (fun _ _ ↦ rfl)
  · simp [Finset.Icc_eq_empty (by omega), show n + 1 - s = 0 by omega]

private lemma sum_Icc_one_eq_sum_range_del (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, g j = ∑ j ∈ Finset.range t, g (j + 1) := by
  cases t with
  | zero => simp
  | succ t =>
    exact Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ hj₁ _ hj₂ _ ↦ by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩) (fun j hj ↦ by have := Finset.mem_Icc.mp hj; congr 1; omega)

/-- **Delayed variation-of-constants formula**: for $0 < \alpha \le 1$,
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$, and $x, R : \mathbb{N} \to \mathbb{R}$
satisfying
$x(t) = x(0) + b\,x(t - 1) + \sum_{j=1}^t K_\alpha(t - j)\,((a - 1) x(j - 1) + R(j - 1))$ for all
$t \ge 1$, one has
$x(t) = x(0)\,G_{\alpha, a, b}(t) + \sum_{j=0}^{t - 1} r_{t - 1 - j}(\alpha, a, b)\,R(j)$ for every
$t \in \mathbb{N}$. -/
theorem delayed_variation_of_constants {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) (x R : ℕ → ℝ)
    (hx : ∀ t : ℕ, 1 ≤ t → x t = x 0 + b * x (t - 1) +
      ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * ((a - 1) * x (j - 1) + R (j - 1)))
    (t : ℕ) :
    x t = x 0 * delayedLinearFund α a b t +
      ∑ j ∈ Finset.range t, delayedResolventCoeff α a b (t - 1 - j) * R j := by
  let S : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc 1 k, fracKernel α (k - j) * ((a - 1) * x (j - 1) + R (j - 1))
  have hxS : ∀ k : ℕ, x k = x 0 + (if 1 ≤ k then b * x (k - 1) else 0) + S k := fun k ↦ by
    cases k with
    | zero => simp [S]
    | succ k => simpa [S, Nat.succ_pos k] using hx (k + 1) (Nat.succ_pos k)
  have hchar_eq : ∀ s : ℕ,
      ∑ k ∈ Finset.range (s + 1), delayedCharCoeff α a b (s - k) * x k =
        x 0 * Ring.multichoose (1 - α) s + if s = 0 then 0 else R (s - 1) := by
    intro s; cases s with
    | zero => simp
    | succ m =>
      have hdecomp : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * x k =
          (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * x 0) +
            (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) *
              (if 1 ≤ k then b * x (k - 1) else 0)) +
            ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * S k := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_lhs => rw [hxS k]
        ring
      have hpart0 : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * x 0 =
          x 0 * Ring.multichoose (1 - α) (m + 1) := by
        rw [← Finset.sum_mul, ← sum_multichoose_neg_eq α (m + 1),
          ← Finset.sum_range_reflect (fun k ↦ Ring.multichoose (-α) k) (m + 2), mul_comm]; rfl
      have hpart_delay : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) *
            (if 1 ≤ k then b * x (k - 1) else 0) =
          ∑ k ∈ Finset.range (m + 2),
            (if 1 ≤ m + 1 - k then b * Ring.multichoose (-α) (m + 1 - k - 1) else 0) * x k := by
        conv_lhs => rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ]
        rw [show (if 1 ≤ 0 then b * x (0 - 1) else 0) = 0 by simp,
          show (if 1 ≤ m + 1 - (m + 1) then b * Ring.multichoose (-α) (m + 1 - (m + 1) - 1)
            else 0) = 0 by simp, mul_zero, zero_mul, add_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ j + 1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ m + 1 - j) h,
          Nat.add_sub_cancel, show m + 1 - (j + 1) = m - j by omega,
          show m + 1 - j - 1 = m - j by omega]; ring
      have hpart1 : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * S k =
          (a - 1) * x m + R m := by
        dsimp [S]; rw [Finset.sum_range_succ']
        simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, mul_zero, add_zero]
        have hre : ∑ p ∈ Finset.range (m + 1), Ring.multichoose (-α) (m + 1 - (p + 1)) *
              ∑ j ∈ Finset.Icc 1 (p + 1),
                fracKernel α (p + 1 - j) * ((a - 1) * x (j - 1) + R (j - 1)) =
            ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (p + 1),
              Ring.multichoose (-α) (m - p) *
                (Ring.multichoose α (p - q) * ((a - 1) * x q + R q)) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [show m + 1 - (p + 1) = m - p by omega, sum_Icc_one_eq_sum_range_del,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by
              rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel, fracKernel_eq_multichoose h0]
        rw [hre, sum_range_triangle_swap_del]
        have hswap : ∑ q ∈ Finset.range (m + 1), ∑ p ∈ Finset.Icc q m,
              Ring.multichoose (-α) (m - p) *
                (Ring.multichoose α (p - q) * ((a - 1) * x q + R q)) =
            ∑ q ∈ Finset.range (m + 1), if q = m then (a - 1) * x q + R q else 0 :=
          Finset.sum_congr rfl fun q hq ↦ by
            have hqm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            have hfact : ∑ p ∈ Finset.Icc q m,
                  Ring.multichoose (-α) (m - p) *
                    (Ring.multichoose α (p - q) * ((a - 1) * x q + R q)) =
                (∑ p ∈ Finset.Icc q m,
                  Ring.multichoose (-α) (m - p) * Ring.multichoose α (p - q)) *
                  ((a - 1) * x q + R q) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            have hcon : ∑ p ∈ Finset.Icc q m,
                  Ring.multichoose (-α) (m - p) * Ring.multichoose α (p - q) =
                ∑ p ∈ Finset.Icc q m,
                  Ring.multichoose (-α) (m - q - (p - q)) * Ring.multichoose α (p - q) :=
              Finset.sum_congr rfl fun p hp ↦ by have := Finset.mem_Icc.mp hp; congr 2; omega
            have hker : ∑ u ∈ Finset.range (m - q + 1),
                  Ring.multichoose (-α) (m - q - u) * Ring.multichoose α u =
                Ring.multichoose (0 : ℝ) (m - q) := by
              have hconv := sum_multichoose_mul_multichoose (-α) α (m - q)
              rw [neg_add_cancel] at hconv
              rw [← hconv, ← Finset.sum_range_reflect
                (fun u ↦ Ring.multichoose (-α) u * Ring.multichoose α (m - q - u)) (m - q + 1)]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
              rw [show m - q + 1 - 1 - u = m - q - u by omega,
                show m - q - (m - q - u) = u by omega, mul_comm]
            rw [hfact, hcon, sum_Icc_shift_del q m
              (fun u ↦ Ring.multichoose (-α) (m - q - u) * Ring.multichoose α u),
              show m + 1 - q = m - q + 1 by omega, hker]
            by_cases hq_eq : q = m
            · subst hq_eq; simp
            · rw [multichoose_zero_of_pos_aux (m - q) (by omega), zero_mul,
                ite_eq_right_iff.mpr fun h ↦ absurd h hq_eq]
        rw [hswap, Finset.sum_ite_eq' (Finset.range (m + 1)) m (fun q ↦ (a - 1) * x q + R q),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h]
      have hdiff : ∑ k ∈ Finset.range (m + 2), delayedCharCoeff α a b (m + 1 - k) * x k =
          (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * x k) -
            (∑ k ∈ Finset.range (m + 2),
              (if 1 ≤ m + 1 - k then b * Ring.multichoose (-α) (m + 1 - k - 1) else 0) * x k) -
            (a - 1) * x m := by
        have hsub_term : ∑ k ∈ Finset.range (m + 2), delayedCharCoeff α a b (m + 1 - k) * x k =
            (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * x k) -
              (∑ k ∈ Finset.range (m + 2),
                (if 1 ≤ m + 1 - k then b * Ring.multichoose (-α) (m + 1 - k - 1) else 0) * x k) -
              ∑ k ∈ Finset.range (m + 2), if k = m then (a - 1) * x k else 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have := Finset.mem_range.mp hk; rw [delayedCharCoeff_def, sub_mul, sub_mul]
          by_cases hkm : k = m
          · rw [show m + 1 - k = 1 by omega]; simp [hkm]
          · rw [ite_eq_right_iff.mpr (fun h : m + 1 - k = 1 ↦ absurd (by omega) hkm),
              ite_eq_right_iff.mpr fun h ↦ absurd h hkm]; simp
        rw [hsub_term, Finset.sum_ite_eq' (Finset.range (m + 2)) m (fun k ↦ (a - 1) * x k),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
      rw [hdiff, hdecomp, hpart0, hpart_delay, hpart1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hLHS : (∑ s ∈ Finset.range (t + 1), delayedResolventCoeff α a b (t - s) *
      ∑ k ∈ Finset.range (s + 1), delayedCharCoeff α a b (s - k) * x k) = x t := by
    rw [show (∑ s ∈ Finset.range (t + 1), delayedResolventCoeff α a b (t - s) *
          ∑ k ∈ Finset.range (s + 1), delayedCharCoeff α a b (s - k) * x k) =
        ∑ s ∈ Finset.range (t + 1), ∑ k ∈ Finset.range (s + 1),
          delayedResolventCoeff α a b (t - s) * (delayedCharCoeff α a b (s - k) * x k) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, sum_range_triangle_swap_del]
    have hswap : ∑ k ∈ Finset.range (t + 1), ∑ s ∈ Finset.Icc k t,
          delayedResolventCoeff α a b (t - s) * (delayedCharCoeff α a b (s - k) * x k) =
        ∑ k ∈ Finset.range (t + 1), if k = t then x k else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hfact : ∑ s ∈ Finset.Icc k t,
              delayedResolventCoeff α a b (t - s) * (delayedCharCoeff α a b (s - k) * x k) =
            (∑ s ∈ Finset.Icc k t,
              delayedCharCoeff α a b (s - k) * delayedResolventCoeff α a b (t - k - (s - k))) *
              x k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
          have := Finset.mem_Icc.mp hs; rw [show t - k - (s - k) = t - s by omega]; ring
        rw [hfact, sum_Icc_shift_del k t
          (fun u ↦ delayedCharCoeff α a b u * delayedResolventCoeff α a b (t - k - u)),
          show t + 1 - k = t - k + 1 by omega, sum_delayedChar_mul_resolvent h0 h1 hmem (t - k)]
        by_cases hkt_eq : k = t
        · subst hkt_eq; simp
        · simp [show t - k ≠ 0 by omega, hkt_eq]
    rw [hswap, Finset.sum_ite_eq' (Finset.range (t + 1)) t x,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) h]
  have hRHS : (∑ s ∈ Finset.range (t + 1), delayedResolventCoeff α a b (t - s) *
        (x 0 * Ring.multichoose (1 - α) s + if s = 0 then 0 else R (s - 1))) =
      x 0 * delayedLinearFund α a b t +
        ∑ j ∈ Finset.range t, delayedResolventCoeff α a b (t - 1 - j) * R j := by
    have hsplit : (∑ s ∈ Finset.range (t + 1), delayedResolventCoeff α a b (t - s) *
          (x 0 * Ring.multichoose (1 - α) s + if s = 0 then 0 else R (s - 1))) =
        x 0 * (∑ s ∈ Finset.range (t + 1),
            delayedResolventCoeff α a b (t - s) * Ring.multichoose (1 - α) s) +
          ∑ s ∈ Finset.range (t + 1),
            delayedResolventCoeff α a b (t - s) * (if s = 0 then 0 else R (s - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfund : (∑ s ∈ Finset.range (t + 1),
          delayedResolventCoeff α a b (t - s) * Ring.multichoose (1 - α) s) =
        delayedLinearFund α a b t := by
      rw [delayedLinearFund_def, ← Finset.sum_range_reflect
        (fun k ↦ delayedResolventCoeff α a b k * Ring.multichoose (1 - α) (t - k)) (t + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact congrArg₂ (· * ·) (congrArg (delayedResolventCoeff α a b) (by omega))
        (congrArg (Ring.multichoose (1 - α)) (by omega))
    have hrem : ∑ s ∈ Finset.range (t + 1),
          delayedResolventCoeff α a b (t - s) * (if s = 0 then 0 else R (s - 1)) =
        ∑ j ∈ Finset.range t, delayedResolventCoeff α a b (t - 1 - j) * R j := by
      rw [Finset.sum_range_succ']; simp only [↓reduceIte, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [show t - (j + 1) = t - 1 - j by omega]
    rw [hsplit, hfund, hrem]
  have heq_sums : (∑ s ∈ Finset.range (t + 1), delayedResolventCoeff α a b (t - s) *
        ∑ k ∈ Finset.range (s + 1), delayedCharCoeff α a b (s - k) * x k) =
      ∑ s ∈ Finset.range (t + 1), delayedResolventCoeff α a b (t - s) *
        (x 0 * Ring.multichoose (1 - α) s + if s = 0 then 0 else R (s - 1)) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [hchar_eq s]
  rw [hLHS, hRHS] at heq_sums; exact heq_sums

end VariationOfConstants

/-! ### Linear and Nonlinear Asymptotic Stability of Delayed Volterra Systems -/

section Stability

private lemma sum_reflect_le_Ico_del {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {p q K t : ℕ}
    (h1 : q ≤ t) (h2 : K ≤ t - q) :
    ∑ j ∈ Finset.Ico p q, r (t - 1 - j) ≤ ∑ k ∈ Finset.Ico K (t - p), r k := by
  have hinj : Set.InjOn (fun j ↦ t - 1 - j) (Finset.Ico p q) := fun _ hj₁ _ hj₂ heq ↦ by
    dsimp only at heq; have := (Finset.mem_Ico.mp hj₁).2; have := (Finset.mem_Ico.mp hj₂).2; omega
  have hsub : (Finset.Ico p q).image (fun j ↦ t - 1 - j) ⊆ Finset.Ico K (t - p) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_image hinj]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hr _

/-- Representation of linear delayed Volterra trajectories via the delayed fundamental solution:
for $0 < \alpha \le 1$ and $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$,
`DiscreteFractional.delayedVolterraOrbit α b (fun u ↦ a * u) x₀ t` equals
`x₀ * DiscreteFractional.delayedLinearFund α a b t`. -/
theorem delayedLinearOrbit_eq_mul_fund {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) (x₀ : ℝ) (t : ℕ) :
    delayedVolterraOrbit α b (fun u ↦ a * u) x₀ t = x₀ * delayedLinearFund α a b t := by
  let x : ℕ → ℝ := delayedVolterraOrbit α b (fun u ↦ a * u) x₀
  have hsol : delayedVolterraSol α b (fun u ↦ a * u) x :=
    delayedVolterraSol_iff_eq_delayedVolterraOrbit.mpr (by simp [x])
  rw [delayedVolterraSol_def] at hsol
  have hx : ∀ s : ℕ, 1 ≤ s → x s = x 0 + b * x (s - 1) +
      ∑ j ∈ Finset.Icc 1 s, fracKernel α (s - j) * ((a - 1) * x (j - 1) + 0) := fun s hs ↦ by
    rw [hsol s hs]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [x] using delayed_variation_of_constants h0 h1 hmem x 0 hx t

/-- **Linear asymptotic stability of delayed fractional Volterra equations**: for
$0 < \alpha \le 1$, $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$, and every initial value
$x_0 \in \mathbb{R}$, `DiscreteFractional.delayedVolterraOrbit α b (fun u ↦ a * u) x₀ t → 0` as
$t \to \infty$. -/
theorem tendsto_delayedLinearOrbit_zero {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) (x₀ : ℝ) :
    Tendsto (delayedVolterraOrbit α b (fun u ↦ a * u) x₀) atTop (𝓝 0) := by
  rw [show delayedVolterraOrbit α b (fun u ↦ a * u) x₀ =
    fun t ↦ x₀ * delayedLinearFund α a b t from
      funext (delayedLinearOrbit_eq_mul_fund h0 h1 hmem x₀)]
  simpa only [mul_zero] using (delayedLinearFund_tendsto_zero h0 h1 a b).const_mul x₀

/-- **Nonautonomous small-perturbation asymptotic stability for delayed Volterra systems**: for
$0 < \alpha \le 1$, $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$, and a perturbation
$R : \mathbb{N} \times \mathbb{R} \to \mathbb{R}$ satisfying $|R_j(u)| \le \eta |u|$ on $|u| < \rho$
with $\eta \sum_{k=0}^\infty |r_k(\alpha, a, b)| < 1$, both uniform Lyapunov trapping and
convergence $x(t) \to 0$ hold across all solutions $x$ of the perturbed delayed equation. -/
theorem nonautonomous_delayed_asymptotically_stable {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) (R : ℕ → ℝ → ℝ) {ρ η : ℝ} (hρ : 0 < ρ)
    (hη0 : 0 ≤ η) (hηC : η * (∑' k : ℕ, |delayedResolventCoeff α a b k|) < 1)
    (hR : ∀ j : ℕ, ∀ u : ℝ, |u| < ρ → |R j u| ≤ η * |u|) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ,
      (∀ t : ℕ, 1 ≤ t → x t = x 0 + b * x (t - 1) + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * x (j - 1) + R (j - 1) (x (j - 1)))) →
      |x 0| < δ → ∀ t : ℕ, |x t| < ε) ∧
    (∃ δ₀ > 0, ∀ x : ℕ → ℝ,
      (∀ t : ℕ, 1 ≤ t → x t = x 0 + b * x (t - 1) + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * x (j - 1) + R (j - 1) (x (j - 1)))) →
      |x 0| < δ₀ → (∀ t : ℕ, |x t| < ρ) ∧ Tendsto x atTop (𝓝 0)) := by
  let C : ℝ := ∑' k : ℕ, |delayedResolventCoeff α a b k|
  have hCpos : 0 < C := tsum_norm_delayedResolventCoeff_pos h0 h1 hmem
  have hC1 : 1 ≤ C := by
    simpa [C, delayedResolventCoeff_zero h0 h1 hmem] using
      (summable_norm_delayedResolventCoeff α a b).le_tsum 0 fun _ _ ↦ abs_nonneg _
  let θ : ℝ := η * C; have hθ0 : 0 ≤ θ := mul_nonneg hη0 hCpos.le
  have h1θ : 0 < 1 - θ := sub_pos.mpr hηC
  have htrap : ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ,
      (∀ t : ℕ, 1 ≤ t → x t = x 0 + b * x (t - 1) + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * x (j - 1) + R (j - 1) (x (j - 1)))) →
      |x 0| < δ → ∀ t : ℕ, |x t| < min ε ρ := fun ε hε ↦ by
    let ε' : ℝ := min ε ρ; have hε' : 0 < ε' := lt_min hε hρ
    let δ : ℝ := (1 - θ) * ε' / (C + 1); have hδpos : 0 < δ := by positivity
    let B : ℝ := C * δ / (1 - θ)
    have hB_lt : B < ε' := by
      have hCdiv : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [show B = ε' * (C / (C + 1)) by dsimp [B, δ]; field_simp [h1θ.ne']]; nlinarith
    refine ⟨δ, hδpos, fun x hx h0x t ↦ lt_trans (?_ : |x t| < B) hB_lt⟩
    induction t using Nat.strong_induction_on with
    | ind m ih => cases m with
      | zero =>
        have hge1 : 1 ≤ C / (1 - θ) := (one_le_div h1θ).mpr (by linarith)
        rw [show B = δ * (C / (1 - θ)) by dsimp [B]; ring]
        linarith [le_mul_of_one_le_right hδpos.le hge1]
      | succ m =>
        have hvoc := delayed_variation_of_constants h0 h1 hmem x (fun k ↦ R k (x k)) hx (m + 1)
        have hG : |x 0 * delayedLinearFund α a b (m + 1)| < C * δ := by
          rw [abs_mul, mul_comm]
          exact (mul_le_mul_of_nonneg_right (abs_delayedLinearFund_le h0 h1 a b (m + 1))
            (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h0x hCpos)
        have hle1 := abs_sum_mul_le_sum_abs_mul_aux (Finset.range (m + 1))
          (fun j ↦ delayedResolventCoeff α a b (m - j)) (fun j ↦ R j (x j)) (M := η * B)
          fun j hj ↦ (hR j (x j) (lt_of_lt_of_le (lt_trans (ih j (Finset.mem_range.mp hj)) hB_lt)
            (min_le_right ε ρ))).trans (mul_le_mul_of_nonneg_left
              (ih j (Finset.mem_range.mp hj)).le hη0)
        have hleC : ∑ j ∈ Finset.range (m + 1), |delayedResolventCoeff α a b (m - j)| ≤ C := by
          rw [Finset.range_eq_Ico]
          exact (sum_reflect_le_Ico_del (fun _ ↦ abs_nonneg _) (p := 0) (q := m + 1) (K := 0)
            (t := m + 1) le_rfl (by omega)).trans (by
              rw [← Finset.range_eq_Ico]
              exact (summable_norm_delayedResolventCoeff α a b).sum_le_tsum _
                fun _ _ ↦ abs_nonneg _)
        have hsum_bd : |∑ j ∈ Finset.range (m + 1),
            delayedResolventCoeff α a b (m - j) * R j (x j)| ≤ θ * B :=
          hle1.trans ((mul_le_mul_of_nonneg_right hleC (mul_nonneg hη0
            (div_nonneg (mul_nonneg hCpos.le hδpos.le) h1θ.le))).trans_eq (by dsimp [θ]; ring))
        have htri : |x (m + 1)| ≤ |x 0 * delayedLinearFund α a b (m + 1)| +
            |∑ j ∈ Finset.range (m + 1), delayedResolventCoeff α a b (m - j) * R j (x j)| := by
          rw [hvoc, Nat.add_sub_cancel]; exact abs_add_le _ _
        have hB_eq : C * δ + θ * B = B := by dsimp [B]; field_simp [h1θ.ne']; ring
        linarith
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := htrap ε hε
    exact ⟨δ, hδ, fun x hx h0x t ↦ lt_of_lt_of_le (h x hx h0x t) (min_le_left ε ρ)⟩
  · obtain ⟨δ₀, hδ₀, hbd⟩ := htrap ρ hρ; refine ⟨δ₀, hδ₀, fun x hx h0x ↦ ?_⟩
    have hρbd : ∀ t : ℕ, |x t| < ρ := fun t ↦ lt_of_lt_of_le (hbd x hx h0x t) (min_le_right ρ ρ)
    refine ⟨hρbd, ?_⟩
    let θ' : ℝ := (θ + 1) / 2
    have hθθ' : θ < θ' := by dsimp [θ']; linarith
    have hθ'0 : 0 ≤ θ' := by dsimp [θ']; linarith
    have hθ'1 : θ' < 1 := by dsimp [θ']; linarith
    have hshrink : ∀ n : ℕ, ∃ T : ℕ, ∀ t ≥ T, |x t| ≤ θ' ^ n * ρ := fun n ↦ by
      induction n with
      | zero => exact ⟨0, fun t _ ↦ by simpa using (hρbd t).le⟩
      | succ n ih =>
        obtain ⟨Tn, hTn⟩ := ih
        let gap : ℝ := (θ' - θ) * θ' ^ n * ρ
        have hgap : 0 < gap := mul_pos (mul_pos (sub_pos.mpr hθθ') (pow_pos (by linarith) n)) hρ
        have hGlim : Tendsto (fun t : ℕ ↦ x 0 * delayedLinearFund α a b t) atTop (𝓝 0) := by
          simpa using (delayedLinearFund_tendsto_zero h0 h1 a b).const_mul (x 0)
        obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hGlim (gap / 2) (half_pos hgap)
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
          (summable_norm_delayedResolventCoeff α a b).hasSum.tendsto_sum_nat
          (gap / (2 * (η * ρ + 1))) (div_pos hgap (by positivity))
        have hCK : C - ∑ k ∈ Finset.range K, |delayedResolventCoeff α a b k| <
            gap / (2 * (η * ρ + 1)) :=
          (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hK K le_rfl)).2
        refine ⟨max T₁ (Tn + K), fun t ht ↦ ?_⟩
        have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
        have htK : Tn + K ≤ t := le_trans (le_max_right _ _) ht
        have hvoc := delayed_variation_of_constants h0 h1 hmem x (fun k ↦ R k (x k)) hx t
        have hGbd : |x 0 * delayedLinearFund α a b t| ≤ gap / 2 := by
          simpa [Real.dist_eq] using (hT₁ t ht1).le
        have hsplit := (Finset.sum_range_add_sum_Ico
          (fun j ↦ delayedResolventCoeff α a b (t - 1 - j) * R j (x j)) (by omega : Tn ≤ t)).symm
        have hhead :
            |∑ j ∈ Finset.range Tn, delayedResolventCoeff α a b (t - 1 - j) * R j (x j)| ≤
              gap / 2 := by
          have hle1 := abs_sum_mul_le_sum_abs_mul_aux (Finset.range Tn)
            (fun j ↦ delayedResolventCoeff α a b (t - 1 - j)) (fun j ↦ R j (x j)) (M := η * ρ)
            fun j _ ↦ (hR j (x j) (hρbd j)).trans (mul_le_mul_of_nonneg_left (hρbd j).le hη0)
          have hsub_sum : ∑ j ∈ Finset.range Tn, |delayedResolventCoeff α a b (t - 1 - j)| ≤
              ∑ k ∈ Finset.Ico K t, |delayedResolventCoeff α a b k| := by
            rw [Finset.range_eq_Ico]
            exact sum_reflect_le_Ico_del (fun _ ↦ abs_nonneg _) (p := 0) (q := Tn) (K := K)
              (t := t) (by omega) (by omega)
          have hico := sum_Ico_abs_le_tsum_sub_range_aux
            (summable_norm_delayedResolventCoeff α a b) (by omega : K ≤ t)
          have hnn1 : 0 ≤ C - ∑ k ∈ Finset.range K, |delayedResolventCoeff α a b k| := by
            linarith [(summable_norm_delayedResolventCoeff α a b).sum_le_tsum (Finset.range K)
              fun _ _ ↦ abs_nonneg _]
          have h1' := (mul_le_mul_of_nonneg_left (by linarith : η * ρ ≤ η * ρ + 1) hnn1).trans
            (mul_le_mul_of_nonneg_right hCK.le (by positivity))
          rw [show (gap / (2 * (η * ρ + 1))) * (η * ρ + 1) = gap / 2 by
            field_simp [show η * ρ + 1 ≠ 0 by positivity]] at h1'
          exact hle1.trans ((mul_le_mul_of_nonneg_right (hsub_sum.trans hico)
            (mul_nonneg hη0 hρ.le)).trans h1')
        have htail :
            |∑ j ∈ Finset.Ico Tn t, delayedResolventCoeff α a b (t - 1 - j) * R j (x j)| ≤
              θ * (θ' ^ n * ρ) := by
          have hle1 := abs_sum_mul_le_sum_abs_mul_aux (Finset.Ico Tn t)
            (fun j ↦ delayedResolventCoeff α a b (t - 1 - j)) (fun j ↦ R j (x j))
            (M := η * (θ' ^ n * ρ)) fun j hj ↦ (hR j (x j) (hρbd j)).trans
              (mul_le_mul_of_nonneg_left (hTn j (Finset.mem_Ico.mp hj).1) hη0)
          have hsub := sum_reflect_le_Ico_del
            (r := fun k ↦ |delayedResolventCoeff α a b k|) (fun _ ↦ abs_nonneg _)
            (p := Tn) (q := t) (K := 0) (t := t) le_rfl (by omega)
          rw [← Finset.range_eq_Ico] at hsub
          have hleC := hsub.trans ((summable_norm_delayedResolventCoeff α a b).sum_le_tsum _
            fun _ _ ↦ abs_nonneg _)
          exact hle1.trans ((mul_le_mul_of_nonneg_right hleC
            (mul_nonneg hη0 (mul_nonneg (pow_nonneg hθ'0 n) hρ.le))).trans_eq
            (by dsimp [θ]; ring))
        have htri : |x t| ≤ |x 0 * delayedLinearFund α a b t| +
            (|∑ j ∈ Finset.range Tn, delayedResolventCoeff α a b (t - 1 - j) * R j (x j)| +
              |∑ j ∈ Finset.Ico Tn t, delayedResolventCoeff α a b (t - 1 - j) * R j (x j)|) := by
          rw [hvoc, hsplit]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        have hstep_eq : gap / 2 + gap / 2 + θ * (θ' ^ n * ρ) = θ' ^ (n + 1) * ρ := by
          dsimp [gap]; rw [pow_succ']; ring
        linarith
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow_lim : Tendsto (fun n : ℕ ↦ θ' ^ n * ρ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ'0 hθ'1).mul_const ρ
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hpow_lim ε hε
    have hn_lt : θ' ^ n * ρ < ε := by
      have h := hn n le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ'0 n) hρ.le)] at h
    obtain ⟨T, hT⟩ := hshrink n
    exact ⟨T, fun t ht ↦ by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hT t ht) hn_lt⟩

/-- **First-approximation asymptotic stability theorem for unit-delay fractional systems**: if
$0 < \alpha \le 1$, $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$, $f(0) = 0$, and $f$ has
derivative $a$ at $0$, then the zero equilibrium is asymptotically stable for the unit-delay
fractional Volterra system of order $\alpha$ and feedback gain $b$. -/
theorem isDelayedAsymptoticallyStable_zero_of_mem_delayedStabilityRegion {α a b : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hmem : (b, a) ∈ delayedStabilityRegion α)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf' : HasDerivAt f a 0) :
    IsDelayedAsymptoticallyStable α b f 0 := by
  let C : ℝ := ∑' k : ℕ, |delayedResolventCoeff α a b k|
  have hCpos : 0 < C := tsum_norm_delayedResolventCoeff_pos h0 h1 hmem
  let η : ℝ := (2 * C)⁻¹; have hηpos : 0 < η := inv_pos.mpr (by positivity)
  have hηC : η * C < 1 := by
    rw [show η * C = 1 / 2 by dsimp [η]; field_simp [hCpos.ne']]; norm_num
  obtain ⟨ρ, hρ, hR_bd⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hf').bound hηpos)
  let R : ℕ → ℝ → ℝ := fun _ u ↦ f u - a * u
  have hR : ∀ j : ℕ, ∀ u : ℝ, |u| < ρ → |R j u| ≤ η * |u| := fun _ u hu ↦ by
    simpa [R, hf0, Real.norm_eq_abs, smul_eq_mul, mul_comm] using
      hR_bd (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  obtain ⟨hstab, δ₀, hδ₀, hconv⟩ := nonautonomous_delayed_asymptotically_stable
    h0 h1 hmem R hρ hηpos.le hηC hR
  have horb_eq : ∀ x₀ : ℝ, ∀ t : ℕ, 1 ≤ t →
      delayedVolterraOrbit α b f x₀ t =
        delayedVolterraOrbit α b f x₀ 0 + b * delayedVolterraOrbit α b f x₀ (t - 1) +
          ∑ j ∈ Finset.Icc 1 t,
            fracKernel α (t - j) * ((a - 1) * delayedVolterraOrbit α b f x₀ (j - 1) +
              R (j - 1) (delayedVolterraOrbit α b f x₀ (j - 1))) := fun x₀ t ht ↦ by
    have hsol : delayedVolterraSol α b f (delayedVolterraOrbit α b f x₀) :=
      delayedVolterraSol_iff_eq_delayedVolterraOrbit.mpr (by rw [delayedVolterraOrbit_zero])
    rw [delayedVolterraSol_def] at hsol; rw [hsol t ht]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [R]; ring
  rw [isDelayedAsymptoticallyStable_def, isDelayedStable_def]
  refine ⟨⟨delayedVolterraOrbit_zero_of_map_zero hf0, fun ε hε ↦ ?_⟩, δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_bd⟩ := hstab ε hε
    refine ⟨δ, hδ, fun x₀ hx₀ t _ ↦ ?_⟩; rw [sub_zero] at hx₀ ⊢
    exact hδ_bd (delayedVolterraOrbit α b f x₀) (horb_eq x₀)
      (by simpa [delayedVolterraOrbit_zero] using hx₀) t
  · rw [sub_zero] at hx₀
    exact (hconv (delayedVolterraOrbit α b f x₀) (horb_eq x₀)
      (by simpa [delayedVolterraOrbit_zero] using hx₀)).2

end Stability

/-! ### Boundary Sharpness and Delayed-Stabilization Witnesses -/

section Witnesses

/-- At $(b, a) = (0, 1)$ ($f = \mathrm{id}$), the equilibrium $0$ is Lyapunov stable for every
order $\alpha \in \mathbb{R}$. -/
theorem isDelayedStable_id_zero_gain (α : ℝ) : IsDelayedStable α 0 id 0 := by
  rw [isDelayedStable_def]
  refine ⟨fun t ↦ by simp, fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t _ ↦ ?_⟩⟩
  rw [delayedVolterraOrbit_zero_right,
    volterraMapOrbit_of_isEquilibrium (α := α) (f := id) (xStar := x₀) (isEquilibrium_iff.mpr rfl)]
  exact hx₀

/-- Boundary sharpness at $(b, a) = (0, 1) \notin \mathrm{delayedStabilityRegion}(\alpha)$: for
$f = \mathrm{id}$ and $b = 0$, the equilibrium $0$ is never asymptotically stable. -/
theorem not_isDelayedAsymptoticallyStable_id_zero_gain (α : ℝ) :
    ¬ IsDelayedAsymptoticallyStable α 0 id 0 := by
  rw [isDelayedAsymptoticallyStable_def]; rintro ⟨_, δ, hδ, hlim⟩
  have horb : delayedVolterraOrbit α 0 id (δ / 2) = fun _ ↦ δ / 2 := funext fun t ↦ by
    rw [delayedVolterraOrbit_zero_right]
    exact volterraMapOrbit_of_isEquilibrium (α := α) (f := id) (xStar := δ / 2)
      (isEquilibrium_iff.mpr rfl) t
  have hconv := hlim (δ / 2) (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [horb] at hconv
  linarith [tendsto_nhds_unique (tendsto_const_nhds (x := δ / 2)) hconv]

private lemma delayedVolterraOrbit_one_one_zero_rec (x₀ : ℝ) :
    let x := delayedVolterraOrbit 1 1 (fun _ ↦ 0) x₀
    x 0 = x₀ ∧ x 1 = x₀ ∧ x 2 = 0 ∧ ∀ t : ℕ, x (t + 3) = -x t := by
  intro x
  have hx0 : x 0 = x₀ := delayedVolterraOrbit_zero 1 1 (fun _ ↦ 0) x₀
  have hstep : ∀ t : ℕ, x (t + 1) = x₀ + x t - ∑ j ∈ Finset.range (t + 1), x j := fun t ↦ by
    have hs := delayedVolterraOrbit_succ 1 1 (fun _ ↦ 0) x₀ t
    have hsum : ∑ j ∈ Finset.range (t + 1), fracKernel 1 (t - j) * (0 - x j) =
        -(∑ j ∈ Finset.range (t + 1), x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [fracKernel_one]; ring
    change x (t + 1) = x₀ + 1 * x t + ∑ j ∈ Finset.range (t + 1), fracKernel 1 (t - j) * (0 - x j)
      at hs
    rw [hs, hsum]; ring
  have hx1 : x 1 = x₀ := by simpa [hx0] using hstep 0
  have hx2_rec : ∀ t : ℕ, x (t + 2) = x (t + 1) - x t := fun t ↦ by
    have h2 := hstep (t + 1); rw [Finset.sum_range_succ] at h2; linarith [hstep t]
  exact ⟨hx0, hx1, by simpa [hx0, hx1] using hx2_rec 0,
    fun t ↦ by linarith [hx2_rec t, hx2_rec (t + 1)]⟩

/-- Exact period-6 oscillation at integer-order right boundary $(\alpha, b, a) = (1, 1, 0) \notin
\mathrm{delayedStabilityRegion}(1)$: the trajectory of $f \equiv 0$ with $b = 1$ at $\alpha = 1$
satisfies $x(t + 3) = -x(t)$ and $x(t + 6) = x(t)$ for all $t \in \mathbb{N}$. -/
theorem delayedVolterraOrbit_one_one_zero_periodic (x₀ : ℝ) (t : ℕ) :
    delayedVolterraOrbit 1 1 (fun _ ↦ 0) x₀ (t + 3) =
      -delayedVolterraOrbit 1 1 (fun _ ↦ 0) x₀ t ∧
    delayedVolterraOrbit 1 1 (fun _ ↦ 0) x₀ (t + 6) =
      delayedVolterraOrbit 1 1 (fun _ ↦ 0) x₀ t := by
  obtain ⟨_, _, _, h3⟩ := delayedVolterraOrbit_one_one_zero_rec x₀
  exact ⟨h3 t, by rw [show t + 6 = (t + 3) + 3 by omega, h3 (t + 3), h3 t, neg_neg]⟩

/-- At the right boundary $(\alpha, b, a) = (1, 1, 0)$ of $\mathrm{delayedStabilityRegion}(1)$,
the zero equilibrium is Lyapunov stable. -/
theorem isDelayedStable_one_one_const_zero : IsDelayedStable 1 1 (fun _ ↦ 0) 0 := by
  rw [isDelayedStable_def]
  refine ⟨delayedVolterraOrbit_zero_of_map_zero rfl, fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t _ ↦ ?_⟩⟩
  rw [sub_zero] at hx₀ ⊢
  obtain ⟨hx0, hx1, hx2, h3⟩ := delayedVolterraOrbit_one_one_zero_rec x₀
  have hbd : ∀ k : ℕ, |delayedVolterraOrbit 1 1 (fun _ ↦ 0) x₀ k| ≤ |x₀| := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih => match k with
      | 0 => rw [hx0]
      | 1 => rw [hx1]
      | 2 => rw [hx2, abs_zero]; exact abs_nonneg x₀
      | m + 3 => rw [h3 m, abs_neg]; exact ih m (by omega)
  exact (hbd t).trans_lt hx₀

/-- Boundary sharpness at $(\alpha, b, a) = (1, 1, 0) \notin \mathrm{delayedStabilityRegion}(1)$:
despite vanishing nonlinearity $f \equiv 0$, unit feedback $b = 1$ at $\alpha = 1$ prevents
asymptotic stability due to persistent period-6 oscillations. -/
theorem not_isDelayedAsymptoticallyStable_one_one_const_zero :
    ¬ IsDelayedAsymptoticallyStable 1 1 (fun _ ↦ 0) 0 := by
  rw [isDelayedAsymptoticallyStable_def]; rintro ⟨_, δ, hδ, hlim⟩
  have hper : ∀ n : ℕ, delayedVolterraOrbit 1 1 (fun _ ↦ 0) (δ / 2) (6 * n) = δ / 2 := fun n ↦ by
    induction n with
    | zero => simp [delayedVolterraOrbit_zero]
    | succ n ih =>
      rw [show 6 * (n + 1) = 6 * n + 6 by omega,
        (delayedVolterraOrbit_one_one_zero_periodic (δ / 2) (6 * n)).2, ih]
  have hmul6 : StrictMono (fun n : ℕ ↦ 6 * n) := fun _ _ hab ↦ by dsimp only; omega
  have hconv := (hlim (δ / 2) (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith)).comp
    hmul6.tendsto_atTop
  have hconst : Tendsto (fun n : ℕ ↦ delayedVolterraOrbit 1 1 (fun _ ↦ 0) (δ / 2) (6 * n))
      atTop (𝓝 (δ / 2)) := tendsto_const_nhds.congr fun n ↦ (hper n).symm
  linarith [tendsto_nhds_unique hconst hconv]

/-- Non-vacuity and genuine delayed stabilization witness: for fractional order $\alpha = 1/2$ and
nonlinear map $f(x) = -x + x^2$ ($f'(0) = -1 < 1 - \sqrt{2}$, outside the undelayed stability
interval), unit feedback gain $b = 1$ places $(1, -1) \in \mathrm{delayedStabilityRegion}(1/2)$ and
renders $0$ asymptotically stable. -/
theorem isDelayedAsymptoticallyStable_neg_id_add_sq_half_one :
    IsDelayedAsymptoticallyStable (1 / 2) 1 (fun x ↦ -x + x ^ 2) 0 := by
  have hmem : ((1 : ℝ), (-1 : ℝ)) ∈ delayedStabilityRegion (1 / 2) := by
    rw [mem_delayedStabilityRegion_iff]
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
    exact ⟨by linarith, Or.inr ⟨by norm_num, Or.inl ⟨rfl, by norm_num⟩⟩⟩
  have hlin : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hderiv : HasDerivAt (fun x : ℝ ↦ -x + x ^ 2) (-1) 0 := by simpa using hlin.fun_add hsq
  exact isDelayedAsymptoticallyStable_zero_of_mem_delayedStabilityRegion
    (by norm_num) (by norm_num) hmem (by norm_num) hderiv

end Witnesses

end DiscreteFractional
