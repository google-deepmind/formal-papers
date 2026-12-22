module

public import PaperLib.Analysis.ODE.JostSolution
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Growing Jost Branch, Wronskian Basis, and `L²([0, ∞))` Selection

Construction of the sub-threshold growing Jost solution `ODE.jostGrow κ q` via reduction of order
from `ODE.jostDecay κ q`, constant Wronskian `W(f_+, f_-) = -2 κ`, unique fundamental basis
decomposition, asymptotic Wronskian coefficient functional `ODE.jostGrowCoeff`, and `L²([0, ∞))`
characterization for 1D Schrödinger equations `y''(x) = (κ^2 - q(x)) y(x)` (`κ > 0`) with
`q ∈ C(ℝ) ∩ L¹([0, ∞))`.

## Main declarations

* `ODE.jostGrow`, `ODE.contDiff_jostGrow`, `ODE.deriv_deriv_jostGrow`,
  `ODE.schrodingerOp_jostGrow`, `ODE.tendsto_exp_neg_mul_jostGrow`,
  `ODE.tendsto_exp_neg_mul_deriv_jostGrow`, `ODE.wronskian_jostGrow_jostDecay`.
* `ODE.jostGrowCoeff`, `ODE.jostGrowCoeff_def`, `ODE.existsUnique_jost_comb`,
  `ODE.tendsto_jostGrowCoeff_wronskian`, `ODE.jostGrowCoeff_eq_wronskian`,
  `ODE.integrableOn_sq_iff_jostGrowCoeff_eq_zero`, `ODE.memLp_two_iff_jostGrowCoeff_eq_zero`.
* `ODE.jostGrow_zero_pot`, `ODE.jostGrowCoeff_jostGrow_zero_pot`,
  `ODE.jostGrowCoeff_jostDecay_zero_pot`.

## Source correspondence

- Textbooks: E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*,
  McGraw-Hill (1955), Ch. 3, §8; K. Chadan and P. C. Sabatier, *Inverse Problems in Quantum
  Scattering Theory*, 2nd ed., Springer (1989), Ch. I; M. Reed and B. Simon, *Methods of Modern
  Mathematical Physics, Vol. III: Scattering Theory*, Academic Press (1979), §XI.8.

## References

* Mulyanto, Afif Jalu Pradipta, Ardian Nata Atmaja, Bobby Eka Gunara, *Heun Spectrum, Threshold
  Hierarchy, and One-Loop Quantum Mass of the Christ--Lee Kink*, arXiv:2609.27178 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open Real (exp)
open scoped ContDiff Topology intervalIntegral

namespace ODE

/-! ### Internal Propagator and Exponential Integral Helpers -/

private lemma c2Props {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Continuous (deriv y) ∧
      ∀ x, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) y := hy
  obtain ⟨hd, _, hc1⟩ := contDiff_succ_iff_deriv.mp h2
  obtain ⟨hd', _⟩ := contDiff_one_iff_deriv.mp hc1
  exact ⟨hd, hd', hc1.continuous, fun x ↦ ⟨(hd x).hasDerivAt, (hd' x).hasDerivAt⟩⟩

private lemma hd_expMul (c x : ℝ) : HasDerivAt (fun s ↦ exp (c * s)) (c * exp (c * x)) x :=
  ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)

private lemma expAddMul (a b x : ℝ) : exp (a * x) * exp (b * x) = exp ((a + b) * x) := by
  rw [← Real.exp_add, add_mul]

private def companionCLM (Q : ℝ → ℝ) (x : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    Q x • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma companionCLM_apply (Q : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :
    companionCLM Q x p = (p.2, Q x * p.1) := by ext <;> simp [companionCLM]

private lemma contCLM {Q : ℝ → ℝ} (hQ : Continuous Q) : Continuous (companionCLM Q) :=
  continuous_const.add (hQ.smul continuous_const)

private def ext2 (Q : ℝ → ℝ) (x₀ u₀ v₀ x : ℝ) : ℝ :=
  (TauCeti.linearPropagator (companionCLM Q) x x₀ (u₀, v₀)).1

private def ext2' (Q : ℝ → ℝ) (x₀ u₀ v₀ x : ℝ) : ℝ :=
  (TauCeti.linearPropagator (companionCLM Q) x x₀ (u₀, v₀)).2

private lemma hasDerivAt_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ x : ℝ) :
    HasDerivAt (ext2 Q x₀ u₀ v₀) (ext2' Q x₀ u₀ v₀ x) x ∧
      HasDerivAt (ext2' Q x₀ u₀ v₀) (Q x * ext2 Q x₀ u₀ v₀ x) x := by
  have hW := TauCeti.hasDerivAt_linearPropagator_apply (contCLM hQ) x₀ (u₀, v₀) x
  rw [companionCLM_apply] at hW
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hW,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hW⟩

private lemma deriv_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ : ℝ) :
    deriv (ext2 Q x₀ u₀ v₀) = ext2' Q x₀ u₀ v₀ :=
  funext fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).1.deriv

private lemma deriv_deriv_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ x : ℝ) :
    deriv (deriv (ext2 Q x₀ u₀ v₀)) x = Q x * ext2 Q x₀ u₀ v₀ x := by
  rw [deriv_ext2 hQ]; exact (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.deriv

private lemma contDiff_ext2 {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ u₀ v₀ : ℝ) :
    ContDiff ℝ 2 (ext2 Q x₀ u₀ v₀) := by
  have hy : Differentiable ℝ (ext2 Q x₀ u₀ v₀) :=
    fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).1.differentiableAt
  have hy' : Differentiable ℝ (ext2' Q x₀ u₀ v₀) :=
    fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.differentiableAt
  have hc1 : ContDiff ℝ 1 (ext2' Q x₀ u₀ v₀) := contDiff_one_iff_deriv.mpr ⟨hy', by
    rw [show deriv (ext2' Q x₀ u₀ v₀) = fun x ↦ Q x * ext2 Q x₀ u₀ v₀ x from
      funext fun x ↦ (hasDerivAt_ext2 hQ x₀ u₀ v₀ x).2.deriv]; exact hQ.mul hy.continuous⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hy, by simp, by rwa [deriv_ext2 hQ]⟩

private lemma eq_ext2_of_global {Q y : ℝ → ℝ} (hQ : Continuous Q) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = Q x * y x) (x₀ x : ℝ) :
    y x = ext2 Q x₀ (y x₀) (deriv y x₀) x ∧ deriv y x = ext2' Q x₀ (y x₀) (deriv y x₀) x := by
  obtain ⟨_, _, _, hd⟩ := c2Props hy
  have hpair : ∀ t, HasDerivAt (fun s ↦ (y s, deriv y s))
      (companionCLM Q t (y t, deriv y t)) t := fun t ↦ by
    rw [companionCLM_apply, ← hode t]; exact (hd t).1.prodMk (hd t).2
  have heq := TauCeti.eq_linearPropagator_apply (contCLM hQ) hpair x x₀
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma eq_evEq2 {Q y₁ y₂ : ℝ → ℝ} (hQ : Continuous Q)
    (hy₁ : ContDiff ℝ 2 y₁) (h₁ : ∀ x, deriv (deriv y₁) x = Q x * y₁ x)
    (hy₂ : ContDiff ℝ 2 y₂) (h₂ : ∀ x, deriv (deriv y₂) x = Q x * y₂ x)
    {x₀ : ℝ} (hev : y₁ =ᶠ[𝓝 x₀] y₂) (x : ℝ) : y₁ x = y₂ x := by
  rw [(eq_ext2_of_global hQ hy₁ h₁ x₀ x).1, hev.eq_of_nhds, hev.deriv_eq,
    ← (eq_ext2_of_global hQ hy₂ h₂ x₀ x).1]

private lemma eqOn_Ici_ext2 {Q u u' : ℝ → ℝ} {x₀ : ℝ} (hQ : Continuous Q)
    (hu : ∀ x ∈ Ici x₀, HasDerivWithinAt u (u' x) (Ici x₀) x)
    (hu' : ∀ x ∈ Ici x₀, HasDerivWithinAt u' (Q x * u x) (Ici x₀) x) :
    ∀ x ≥ x₀, u x = ext2 Q x₀ (u x₀) (u' x₀) x ∧ u' x = deriv (ext2 Q x₀ (u x₀) (u' x₀)) x := by
  intro x hx
  let y := ext2 Q x₀ (u x₀) (u' x₀); let y' := ext2' Q x₀ (u x₀) (u' x₀)
  let Z : ℝ → ℝ × ℝ := fun t ↦ (u t - y t, u' t - y' t)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := x₀) (b := x)).exists_bound_of_continuousOn (contCLM hQ).continuousOn
  have hZderiv : ∀ t ∈ Icc x₀ x, HasDerivWithinAt Z (companionCLM Q t (Z t)) (Icc x₀ x) t :=
    fun t ht ↦ by
      obtain ⟨hy1, hy2⟩ := hasDerivAt_ext2 hQ x₀ (u x₀) (u' x₀) t
      exact (((hu t ht.1).mono Icc_subset_Ici_self).sub (hy1.hasDerivWithinAt (s := Icc x₀ x))
        |>.prodMk (((hu' t ht.1).mono Icc_subset_Ici_self).sub
        (hy2.hasDerivWithinAt (s := Icc x₀ x)))).congr_deriv
        (by simp [Z, y, y', companionCLM_apply]; ring)
  have hZ0 : Z x₀ = 0 := by
    simp [Z, y, y', ext2, ext2', TauCeti.linearPropagator_self (contCLM hQ) x₀]
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hZderiv
    (fun t ht ↦ (companionCLM Q t).le_opNorm (Z t) |>.trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
    (left_mem_Icc.mpr hx) hZ0 x (right_mem_Icc.mpr hx)
  rw [deriv_ext2 hQ]
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hzero), sub_eq_zero.mp (congrArg Prod.snd hzero)⟩

private lemma setInt_mono {f : ℝ → ℝ} {s t : Set ℝ} (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf : IntegrableOn f t) (h0 : ∀ x ∈ t, 0 ≤ f x) : ∫ x in s, f x ≤ ∫ x in t, f x :=
  setIntegral_mono_set hf (by filter_upwards [ae_restrict_mem ht] with x hx; exact h0 x hx)
    (Eventually.of_forall hst)

private lemma tendsto_expNeg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ exp (-c * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop' hc)).congr fun _ ↦ by dsimp; ring)

private lemma integral_exp_const_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ t in a..b, exp (c * t) = (exp (c * b) - exp (c * a)) / c := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ exp (c * s) / c) (exp (c * t)) t := fun t ↦
    ((hd_expMul c t).div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b),
    sub_div]

private lemma tendsto_expNeg_int_zero {c a : ℝ} {r : ℝ → ℝ} (hc : 0 < c)
    (hr_cont : Continuous r) (hr_lim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun x ↦ exp (-c * x) * ∫ t in a..x, exp (c * t) * r t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hr_lim (c * ε / 4) (by positivity)
  let T := max T₀ a; let C₁ := |∫ t in a..T, exp (c * t) * r t|
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp ((tendsto_order.mp
    (by simpa only [zero_mul] using (tendsto_expNeg_atTop hc).mul_const C₁)).2 (ε / 2)
      (by positivity))
  refine ⟨max T X₁, fun x hx ↦ ?_⟩
  have hTx : T ≤ x := (le_max_left T X₁).trans hx
  have hf_int : ∀ p q : ℝ, IntervalIntegrable (fun t ↦ exp (c * t) * r t) volume p q :=
    fun p q ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hr_cont).intervalIntegrable p q
  rw [Real.dist_eq, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals (hf_int a T)
    (hf_int T x), mul_add]
  have h1 : exp (-c * x) * |∫ t in a..T, exp (c * t) * r t| < ε / 2 :=
    hX₁ x ((le_max_right T X₁).trans hx)
  have h2_int : |∫ t in T..x, exp (c * t) * r t| ≤ ∫ t in T..x, exp (c * t) * (c * ε / 4) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hTx).trans
      (intervalIntegral.integral_mono_on hTx (hf_int T x).norm
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const _
          ).intervalIntegrable T x) fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrt := hT₀ t ((le_max_left T₀ a).trans ht.1); rw [Real.dist_eq, sub_zero] at hrt
    exact mul_le_mul_of_nonneg_left hrt.le (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, integral_exp_const_mul hc.ne'] at h2_int
  have h2 : exp (-c * x) * |∫ t in T..x, exp (c * t) * r t| ≤ ε / 4 := by
    have hdiv : (exp (c * x) - exp (c * T)) / c ≤ exp (c * x) / c :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (c * T)]) hc.le
    have hle_exp : (exp (c * x) - exp (c * T)) / c * (c * ε / 4) ≤ exp (c * x) * (ε / 4) :=
      (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by field_simp [hc.ne'])
    have hex := expAddMul (-c) c x; rw [show (-c + c) * x = 0 by ring, Real.exp_zero] at hex
    nlinarith [mul_le_mul_of_nonneg_left (h2_int.trans hle_exp) (Real.exp_pos (-c * x)).le]
  have habs_le := abs_add_le (exp (-c * x) * ∫ t in a..T, exp (c * t) * r t)
    (exp (-c * x) * ∫ t in T..x, exp (c * t) * r t)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-c * x))] at habs_le; linarith

/-! ### 1. Sub-Threshold Growing Jost Solution (`κ > 0`) and Wronskian Basis -/

private def jCutG (κ : ℝ) (q : ℝ → ℝ) : ℝ := by
  classical exact if h : ∃ N : ℕ, ∀ x ≥ (N : ℝ), 1 / 2 ≤ exp (κ * x) * jostDecay κ q x then
    (Nat.find h : ℝ) else 0

private lemma jCutG_spec {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) :
    0 ≤ jCutG κ q ∧ ∀ x ≥ jCutG κ q, 1 / 2 ≤ exp (κ * x) * jostDecay κ q x := by
  classical
  have hex : ∃ N : ℕ, ∀ x ≥ (N : ℝ), 1 / 2 ≤ exp (κ * x) * jostDecay κ q x := by
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_exp_mul_jostDecay hκ hq_cont hq_int)).1 (1 / 2) (by norm_num))
    obtain ⟨N, hN⟩ := exists_nat_ge X₀; exact ⟨N, fun x hx ↦ (hX₀ x (hN.trans hx)).le⟩
  dsimp [jCutG]; split_ifs with h
  · exact ⟨by positivity, Nat.find_spec h⟩
  · exact (h hex).elim

private lemma jDecay_pos {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) {x : ℝ} (hx : jCutG κ q ≤ x) : 0 < jostDecay κ q x := by
  have h1 := (jCutG_spec hκ hq_cont hq_int).2 x hx; have hexp : 0 < exp (κ * x) := Real.exp_pos _
  by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hexp.le hle]

private def jGrowAux (κ : ℝ) (q : ℝ → ℝ) : ℝ → ℝ :=
  let X₂ := jCutG κ q; let fX := jostDecay κ q X₂; let f'X := deriv (jostDecay κ q) X₂
  ext2 (fun t ↦ κ ^ 2 - q t) X₂ (fX * exp (2 * κ * X₂)) (f'X * exp (2 * κ * X₂) + 2 * κ * fX⁻¹)

/-- The **sub-threshold growing Jost solution** `ODE.jostGrow κ q : ℝ → ℝ` of
`y''(x) = (κ^2 - q(x)) y(x)` for `κ > 0` and `q ∈ C(ℝ) ∩ L¹([0, ∞))`, normalized by
`exp (-κ * x) * jostGrow κ q x → 1` as `x → +∞` (and totalized to `0` outside that domain). -/
def jostGrow (κ : ℝ) (q : ℝ → ℝ) : ℝ → ℝ := by
  classical exact if 0 < κ ∧ Continuous q ∧ IntegrableOn q (Ici 0) then jGrowAux κ q else 0

private lemma jGrow_eqAux {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : jostGrow κ q = jGrowAux κ q := by
  classical simp [jostGrow, hκ, hq_cont, hq_int]

/-- `ODE.jostGrow κ q` is of class `C^2` on `ℝ`. -/
theorem contDiff_jostGrow {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) : ContDiff ℝ 2 (jostGrow κ q) := by
  rw [jGrow_eqAux hκ hq_cont hq_int]; exact contDiff_ext2 (continuous_const.sub hq_cont) _ _ _

/-- `ODE.jostGrow κ q` solves `y''(x) = (κ^2 - q(x)) y(x)` for all `x ∈ ℝ`. -/
theorem deriv_deriv_jostGrow {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    deriv (deriv (jostGrow κ q)) x = (κ ^ 2 - q x) * jostGrow κ q x := by
  rw [jGrow_eqAux hκ hq_cont hq_int]
  exact deriv_deriv_ext2 (continuous_const.sub hq_cont) _ _ _ x

/-- Eigenfunction equation `(H_{-q} f_+)(x) = -κ^2 f_+(x)` for `ODE.jostGrow`. -/
theorem schrodingerOp_jostGrow {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    schrodingerOp (-q) (jostGrow κ q) x = -(κ ^ 2) * jostGrow κ q x := by
  rw [schrodingerOp_def, deriv_deriv_jostGrow hκ hq_cont hq_int]; simp; ring

private lemma jGrow_tail {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) {x : ℝ} (hx : jCutG κ q ≤ x) :
    jostGrow κ q x = jostDecay κ q x *
        (exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹) ∧
      deriv (jostGrow κ q) x = deriv (jostDecay κ q) x *
        (exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹) +
        2 * κ * (jostDecay κ q x)⁻¹ := by
  obtain ⟨_, _, _, hdf⟩ := c2Props (contDiff_jostDecay hκ hq_cont hq_int)
  have hf_ode := deriv_deriv_jostDecay hκ hq_cont hq_int
  have hfc := (contDiff_jostDecay hκ hq_cont hq_int).continuous
  set X₂ := jCutG κ q; set f := jostDecay κ q
  let g := fun t : ℝ ↦ (f (max t X₂) ^ 2)⁻¹
  have hg_cont : Continuous g := ((hfc.comp (continuous_id.max continuous_const)).pow 2).inv₀
    fun t ↦ pow_ne_zero 2 (jDecay_pos hκ hq_cont hq_int (le_max_right t X₂)).ne'
  let H := fun s : ℝ ↦ exp (2 * κ * X₂) + 2 * κ * ∫ t in X₂..s, g t
  have hHd : ∀ s : ℝ, HasDerivAt H (2 * κ * g s) s := fun s ↦
    ((hg_cont.integral_hasStrictDerivAt X₂ s).hasDerivAt.const_mul (2 * κ)).const_add _
  let u := fun s : ℝ ↦ f s * H s; let u' := fun s : ℝ ↦ deriv f s * H s + 2 * κ * (f s)⁻¹
  have hu_d : ∀ s ∈ Ici X₂, HasDerivWithinAt u (u' s) (Ici X₂) s := fun s hs ↦ by
    have hs0 : f s ≠ 0 := (jDecay_pos hκ hq_cont hq_int hs).ne'
    have hg_s : g s = (f s ^ 2)⁻¹ := by simp [g, max_eq_left hs]
    exact (((hdf s).1.mul (hHd s)).congr_deriv
      (by dsimp [u']; rw [hg_s]; field_simp [hs0])).hasDerivWithinAt
  have hu'_d : ∀ s ∈ Ici X₂, HasDerivWithinAt u' ((κ ^ 2 - q s) * u s) (Ici X₂) s := fun s hs ↦ by
    have hs0 : f s ≠ 0 := (jDecay_pos hκ hq_cont hq_int hs).ne'
    have hg_s : g s = (f s ^ 2)⁻¹ := by simp [g, max_eq_left hs]
    refine ((((hdf s).2.mul (hHd s)).add (((hdf s).1.inv hs0).const_mul (2 * κ))).congr_deriv
      ?_).hasDerivWithinAt
    rw [hf_ode s, hg_s]; dsimp [u]; field_simp [hs0]; ring
  obtain ⟨h1, h2⟩ := eqOn_Ici_ext2 (continuous_const.sub hq_cont) hu_d hu'_d x hx
  have hHX₂ : H X₂ = exp (2 * κ * X₂) := by simp [H]
  have hint_eq : ∫ t in X₂..x, g t = ∫ t in X₂..x, (f t ^ 2)⁻¹ :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx] at ht; dsimp [g]; rw [max_eq_left ht.1]
  dsimp only [u, u'] at h1 h2; rw [hHX₂] at h1 h2; dsimp only [H] at h1 h2
  rw [hint_eq] at h1 h2; rw [jGrow_eqAux hκ hq_cont hq_int]; exact ⟨h1.symm, h2.symm⟩

/-- Constant Wronskian `W(f_+, f_-)(x) = -2 κ` on all of `ℝ`. -/
theorem wronskian_jostGrow_jostDecay {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (x : ℝ) :
    TauCeti.scalarWronskian (jostGrow κ q) (deriv (jostGrow κ q))
      (jostDecay κ q) (deriv (jostDecay κ q)) x = -2 * κ := by
  obtain ⟨_, _, _, hd_m⟩ := c2Props (contDiff_jostDecay hκ hq_cont hq_int)
  obtain ⟨_, _, _, hd_p⟩ := c2Props (contDiff_jostGrow hκ hq_cont hq_int)
  have hconst := TauCeti.scalarWronskian_eq_of_hasDerivAt (q := fun t ↦ κ ^ 2 - q t)
    (fun t ↦ (hd_m t).1)
    (fun t ↦ by rw [← deriv_deriv_jostDecay hκ hq_cont hq_int t]; exact (hd_m t).2)
    (fun t ↦ (hd_p t).1)
    (fun t ↦ by rw [← deriv_deriv_jostGrow hκ hq_cont hq_int t]; exact (hd_p t).2) x (jCutG κ q)
  obtain ⟨hg1, hg2⟩ := jGrow_tail hκ hq_cont hq_int (le_rfl : jCutG κ q ≤ _)
  have hf0 : jostDecay κ q (jCutG κ q) ≠ 0 := (jDecay_pos hκ hq_cont hq_int le_rfl).ne'
  rw [hconst, TauCeti.scalarWronskian_apply, hg1, hg2]
  simp only [intervalIntegral.integral_same, mul_zero, add_zero]; field_simp [hf0]; ring

private lemma tendsto_jGrow_fac {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) :
    Tendsto (fun x ↦ exp (-2 * κ * x) *
      (exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹))
      atTop (𝓝 1) := by
  set X₂ := jCutG κ q; set f := jostDecay κ q
  have hg_ne : ∀ t : ℝ, (exp (κ * max t X₂) * f (max t X₂)) ^ 2 ≠ 0 := fun t ↦
    pow_ne_zero 2 (by linarith [(jCutG_spec hκ hq_cont hq_int).2 (max t X₂) (le_max_right t X₂)])
  let r := fun t : ℝ ↦ ((exp (κ * max t X₂) * f (max t X₂)) ^ 2)⁻¹ - 1
  have hr_cont : Continuous r :=
    ((((Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).mul
      ((contDiff_jostDecay hκ hq_cont hq_int).continuous.comp
        (continuous_id.max continuous_const))).pow 2).inv₀ hg_ne).sub continuous_const
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.mpr (by
      simpa using ((tendsto_exp_mul_jostDecay hκ hq_cont hq_int).pow 2).inv₀
        (by norm_num))).congr' ?_
    filter_upwards [eventually_ge_atTop X₂] with t ht; dsimp [r]; rw [max_eq_left ht]
  have h1 : Tendsto (fun x ↦ 1 + 2 * κ * (exp (-(2 * κ) * x) *
      ∫ t in X₂..x, exp (2 * κ * t) * r t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_expNeg_int_zero (a := X₂)
      (by positivity : 0 < 2 * κ) hr_cont hr_lim).const_mul (2 * κ))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop X₂] with x hx
  have hint : ∫ t in X₂..x, (f t ^ 2)⁻¹ =
      (∫ t in X₂..x, exp (2 * κ * t)) + ∫ t in X₂..x, exp (2 * κ * t) * r t := by
    have hcongr : ∫ t in X₂..x, (f t ^ 2)⁻¹ =
        ∫ t in X₂..x, (exp (2 * κ * t) + exp (2 * κ * t) * r t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx] at ht
        have hf0 : f t ≠ 0 := (jDecay_pos hκ hq_cont hq_int ht.1).ne'
        have hexp2 : exp (κ * t) ^ 2 = exp (2 * κ * t) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        dsimp [r]; rw [max_eq_left ht.1, mul_pow, hexp2]
        have he0 : exp (2 * κ * t) ≠ 0 := Real.exp_ne_zero _
        field_simp [hf0, he0]; ring
    rw [hcongr, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t ↦ exp (2 * κ * t)).intervalIntegrable X₂ x)
      ((by fun_prop : Continuous fun t ↦ exp (2 * κ * t) * r t).intervalIntegrable X₂ x)]
  rw [hint, integral_exp_const_mul (by positivity : 2 * κ ≠ 0)]
  have hk_cancel : 2 * κ * ((exp (2 * κ * x) - exp (2 * κ * X₂)) / (2 * κ)) =
      exp (2 * κ * x) - exp (2 * κ * X₂) := mul_div_cancel₀ _ (by positivity)
  have hexp_c : exp (-2 * κ * x) * exp (2 * κ * x) = 1 := by rw [← Real.exp_add]; simp
  rw [show -(2 * κ) * x = -2 * κ * x by ring]
  linear_combination -1 * hexp_c - exp (-2 * κ * x) * hk_cancel

/-- Asymptotic normalization `exp (-κ * x) * jostGrow κ q x → 1` as `x → +∞`. -/
theorem tendsto_exp_neg_mul_jostGrow {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) :
    Tendsto (fun x ↦ exp (-κ * x) * jostGrow κ q x) atTop (𝓝 1) := by
  have hprod : Tendsto (fun x ↦ (exp (κ * x) * jostDecay κ q x) * (exp (-2 * κ * x) *
      (exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹)))
      atTop (𝓝 1) := by
    simpa using
      (tendsto_exp_mul_jostDecay hκ hq_cont hq_int).mul (tendsto_jGrow_fac hκ hq_cont hq_int)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (jCutG κ q)] with x hx
  rw [(jGrow_tail hκ hq_cont hq_int hx).1]
  have hexp : exp (κ * x) * exp (-2 * κ * x) = exp (-κ * x) := by rw [expAddMul]; congr 1; ring
  set Hx := exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹
  linear_combination jostDecay κ q x * Hx * hexp

/-- Derivative asymptotic `exp (-κ * x) * (jostGrow κ q)'(x) → κ` as `x → +∞`. -/
theorem tendsto_exp_neg_mul_deriv_jostGrow {κ : ℝ} {q : ℝ → ℝ} (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) :
    Tendsto (fun x ↦ exp (-κ * x) * deriv (jostGrow κ q) x) atTop (𝓝 κ) := by
  have h1 := (tendsto_exp_mul_deriv_jostDecay hκ hq_cont hq_int).mul
    (tendsto_jGrow_fac hκ hq_cont hq_int)
  have h2 := ((tendsto_exp_mul_jostDecay hκ hq_cont hq_int).inv₀ one_ne_zero).const_mul (2 * κ)
  have hsum : Tendsto (fun x ↦ (exp (κ * x) * deriv (jostDecay κ q) x) * (exp (-2 * κ * x) *
      (exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹)) +
      2 * κ * (exp (κ * x) * jostDecay κ q x)⁻¹) atTop (𝓝 κ) := by
    convert h1.add h2 using 2; ring
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (jCutG κ q)] with x hx
  rw [(jGrow_tail hκ hq_cont hq_int hx).2]
  have hexp1 : exp (κ * x) * exp (-2 * κ * x) = exp (-κ * x) := by rw [expAddMul]; congr 1; ring
  have hexp2 : (exp (κ * x))⁻¹ = exp (-κ * x) := by rw [← Real.exp_neg]; congr 1; ring
  rw [mul_inv, hexp2]
  set Hx := exp (2 * κ * jCutG κ q) + 2 * κ * ∫ t in jCutG κ q..x, (jostDecay κ q t ^ 2)⁻¹
  linear_combination (deriv (jostDecay κ q) x * Hx) * hexp1

/-- The **asymptotic growing-branch functional** extracting the `ODE.jostGrow` coefficient of `y`
as `L → +∞`. -/
def jostGrowCoeff (κ : ℝ) (y : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun L ↦ exp (-κ * L) / (2 * κ) * (deriv y L + κ * y L))

/-- Unfolded definition of `ODE.jostGrowCoeff`. -/
theorem jostGrowCoeff_def (κ : ℝ) (y : ℝ → ℝ) :
    jostGrowCoeff κ y =
      limUnder atTop (fun L ↦ exp (-κ * L) / (2 * κ) * (deriv y L + κ * y L)) := by rfl

/-- Fundamental Jost basis representation: every `C^2` solution of `y'' = (κ^2 - q) y` is a unique
linear combination of `ODE.jostGrow κ q` and `ODE.jostDecay κ q`. -/
theorem existsUnique_jost_comb {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) :
    ∃! p : ℝ × ℝ, ∀ x, y x = p.1 * jostGrow κ q x + p.2 * jostDecay κ q x := by
  let fp := jostGrow κ q; let fm := jostDecay κ q
  have hcp := contDiff_jostGrow hκ hq_cont hq_int
  have hcm := contDiff_jostDecay hκ hq_cont hq_int
  obtain ⟨_, _, _, hdp⟩ := c2Props hcp; obtain ⟨_, _, _, hdm⟩ := c2Props hcm
  have hW0 : fp 0 * deriv fm 0 - deriv fp 0 * fm 0 = -2 * κ := by
    simpa [TauCeti.scalarWronskian_apply, fp, fm] using
      wronskian_jostGrow_jostDecay hκ hq_cont hq_int 0
  have hk0 : 2 * κ ≠ 0 := by positivity
  let A := -(y 0 * deriv fm 0 - deriv y 0 * fm 0) / (2 * κ)
  let B := (y 0 * deriv fp 0 - deriv y 0 * fp 0) / (2 * κ); let z := fun x ↦ A * fp x + B * fm x
  have hz_d : ∀ x, HasDerivAt z (A * deriv fp x + B * deriv fm x) x := fun x ↦
    ((hdp x).1.const_mul A).add ((hdm x).1.const_mul B)
  have hz_d2 : ∀ x, HasDerivAt (fun t ↦ A * deriv fp t + B * deriv fm t)
      ((κ ^ 2 - q x) * z x) x := fun x ↦ by
    refine (((hdp x).2.const_mul A).add ((hdm x).2.const_mul B)).congr_deriv ?_
    rw [deriv_deriv_jostGrow hκ hq_cont hq_int x, deriv_deriv_jostDecay hκ hq_cont hq_int x]
    dsimp [z, fp, fm]; ring
  have hz_c2 : ContDiff ℝ 2 z := (contDiff_const.mul hcp).add (contDiff_const.mul hcm)
  have hz_deriv : deriv z = fun x ↦ A * deriv fp x + B * deriv fm x :=
    funext fun x ↦ (hz_d x).deriv
  have hz_ode : ∀ x, deriv (deriv z) x = (κ ^ 2 - q x) * z x := fun x ↦ by
    rw [hz_deriv]; exact (hz_d2 x).deriv
  have hz0 : z 0 = y 0 := by dsimp [z, A, B]; field_simp [hk0]; linear_combination -y 0 * hW0
  have hz'0 : deriv z 0 = deriv y 0 := by
    rw [hz_deriv]; dsimp [A, B]; field_simp [hk0]; linear_combination -deriv y 0 * hW0
  refine ⟨(A, B), fun x ↦ ?_, fun p hp ↦ ?_⟩
  · have hQ : Continuous fun t ↦ κ ^ 2 - q t := continuous_const.sub hq_cont
    rw [(eq_ext2_of_global hQ hy hode 0 x).1, ← hz0, ← hz'0,
      ← (eq_ext2_of_global hQ hz_c2 hz_ode 0 x).1]
  · have hy0 : y 0 = p.1 * fp 0 + p.2 * fm 0 := hp 0
    have hy'0 : deriv y 0 = p.1 * deriv fp 0 + p.2 * deriv fm 0 := by
      rw [funext hp]; exact (((hdp 0).1.const_mul p.1).add ((hdm 0).1.const_mul p.2)).deriv
    ext
    · dsimp [A]; rw [hy0, hy'0]; field_simp [hk0]; linear_combination p.1 * hW0
    · dsimp [B]; rw [hy0, hy'0]; field_simp [hk0]; linear_combination p.2 * hW0

private lemma jComb_deriv_wronsk {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) :
    ∃ A B : ℝ, (∀ x, y x = A * jostGrow κ q x + B * jostDecay κ q x) ∧
      (∀ x, deriv y x = A * deriv (jostGrow κ q) x + B * deriv (jostDecay κ q) x) ∧
      ∀ x₀, -TauCeti.scalarWronskian y (deriv y) (jostDecay κ q)
        (deriv (jostDecay κ q)) x₀ / (2 * κ) = A := by
  obtain ⟨⟨A, B⟩, hcomb, _⟩ := existsUnique_jost_comb hκ hq_cont hq_int hy hode
  dsimp only at hcomb
  obtain ⟨_, _, _, hdp⟩ := c2Props (contDiff_jostGrow hκ hq_cont hq_int)
  obtain ⟨_, _, _, hdm⟩ := c2Props (contDiff_jostDecay hκ hq_cont hq_int)
  obtain ⟨_, _, _, hdy⟩ := c2Props hy
  have hy' : ∀ L, deriv y L = A * deriv (jostGrow κ q) L + B * deriv (jostDecay κ q) L :=
    fun L ↦ by
      rw [funext hcomb]; exact (((hdp L).1.const_mul A).add ((hdm L).1.const_mul B)).deriv
  have hW0 := wronskian_jostGrow_jostDecay hκ hq_cont hq_int 0
  rw [TauCeti.scalarWronskian_apply] at hW0
  refine ⟨A, B, hcomb, hy', fun x₀ ↦ ?_⟩
  have hW_const := TauCeti.scalarWronskian_eq_of_hasDerivAt (q := fun t ↦ κ ^ 2 - q t)
    (fun t ↦ (hdm t).1)
    (fun t ↦ by rw [← deriv_deriv_jostDecay hκ hq_cont hq_int t]; exact (hdm t).2)
    (fun t ↦ (hdy t).1) (fun t ↦ by rw [← hode t]; exact (hdy t).2) x₀ 0
  rw [hW_const, TauCeti.scalarWronskian_apply, hcomb 0, hy' 0,
    div_eq_iff (by positivity : 2 * κ ≠ 0)]
  linear_combination -A * hW0

/-- Wronskian limit formula for the growing-branch functional:
`exp (-κ * L) / (2 * κ) * (y' L + κ * y L) → -W(y, f_-)(x₀) / (2 * κ)` as `L → +∞`. -/
theorem tendsto_jostGrowCoeff_wronskian {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) (x₀ : ℝ) :
    Tendsto (fun L ↦ exp (-κ * L) / (2 * κ) * (deriv y L + κ * y L)) atTop
      (𝓝 (-TauCeti.scalarWronskian y (deriv y) (jostDecay κ q) (deriv (jostDecay κ q)) x₀ /
        (2 * κ))) := by
  obtain ⟨A, B, hcomb, hy', hA_eq⟩ := jComb_deriv_wronsk hκ hq_cont hq_int hy hode
  rw [hA_eq x₀]
  have hp_lim : Tendsto (fun L ↦ (exp (-κ * L) * deriv (jostGrow κ q) L +
      κ * (exp (-κ * L) * jostGrow κ q L)) / (2 * κ)) atTop (𝓝 1) := by
    have h := ((tendsto_exp_neg_mul_deriv_jostGrow hκ hq_cont hq_int).add
      ((tendsto_exp_neg_mul_jostGrow hκ hq_cont hq_int).const_mul κ)).div_const (2 * κ)
    convert h using 2; field_simp [show 2 * κ ≠ 0 by positivity]; ring
  have hm_lim : Tendsto (fun L ↦ exp (-2 * κ * L) * ((exp (κ * L) * deriv (jostDecay κ q) L +
      κ * (exp (κ * L) * jostDecay κ q L)) / (2 * κ))) atTop (𝓝 0) := by
    simpa using (tendsto_expNeg_atTop (by positivity : 0 < 2 * κ)).mul
      (((tendsto_exp_mul_deriv_jostDecay hκ hq_cont hq_int).add
        ((tendsto_exp_mul_jostDecay hκ hq_cont hq_int).const_mul κ)).div_const (2 * κ))
  have htot : Tendsto (fun L ↦ A * ((exp (-κ * L) * deriv (jostGrow κ q) L +
        κ * (exp (-κ * L) * jostGrow κ q L)) / (2 * κ)) +
      B * (exp (-2 * κ * L) * ((exp (κ * L) * deriv (jostDecay κ q) L +
        κ * (exp (κ * L) * jostDecay κ q L)) / (2 * κ)))) atTop (𝓝 A) := by
    simpa using (hp_lim.const_mul A).add (hm_lim.const_mul B)
  refine htot.congr' (Eventually.of_forall fun L ↦ ?_); dsimp only
  have hexp_split : exp (-2 * κ * L) * exp (κ * L) = exp (-κ * L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hcomb L, hy' L]
  linear_combination B * (deriv (jostDecay κ q) L + κ * jostDecay κ q L) / (2 * κ) * hexp_split

/-- Exact Wronskian identity for `ODE.jostGrowCoeff`. -/
theorem jostGrowCoeff_eq_wronskian {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) (x₀ : ℝ) :
    jostGrowCoeff κ y =
      -TauCeti.scalarWronskian y (deriv y) (jostDecay κ q) (deriv (jostDecay κ q)) x₀ / (2 * κ) :=
  (tendsto_jostGrowCoeff_wronskian hκ hq_cont hq_int hy hode x₀).limUnder_eq

/-- Square-integrability `y^2 ∈ L¹([0, ∞))` holds if and only if `ODE.jostGrowCoeff κ y = 0`. -/
theorem integrableOn_sq_iff_jostGrowCoeff_eq_zero {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) :
    IntegrableOn (fun x ↦ y x ^ 2) (Ici 0) ↔ jostGrowCoeff κ y = 0 := by
  obtain ⟨A, B, hcomb, _, hA_eq⟩ := jComb_deriv_wronsk hκ hq_cont hq_int hy hode
  rw [jostGrowCoeff_eq_wronskian hκ hq_cont hq_int hy hode 0, hA_eq 0]
  refine ⟨fun hint ↦ ?_, fun hA0 ↦ ?_⟩
  · by_contra hA_ne; have hA_pos : 0 < |A| / 2 := by positivity
    have hy_lim : Tendsto (fun x ↦ exp (-κ * x) * y x) atTop (𝓝 A) := by
      have h := ((tendsto_exp_neg_mul_jostGrow hκ hq_cont hq_int).const_mul A).add
        (((tendsto_expNeg_atTop (by positivity : 0 < 2 * κ)).mul
          (tendsto_exp_mul_jostDecay hκ hq_cont hq_int)).const_mul B)
      rw [mul_one, zero_mul, mul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun x ↦ ?_); dsimp only; rw [hcomb x]
      have hexp_s : exp (-(2 * κ) * x) * exp (κ * x) = exp (-κ * x) := by
        rw [expAddMul]; congr 1; ring
      linear_combination B * jostDecay κ q x * hexp_s
    obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hy_lim (|A| / 2) hA_pos
    obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_integral_Ici_zero
      (f := fun x ↦ y x ^ 2) tendsto_id)).2 ((|A| / 2) ^ 2) (by positivity))
    let S := max (max X₀ 0) X₂; have hS0 : 0 ≤ S := (le_max_right X₀ 0).trans (le_max_left _ _)
    have htail_lt : ∫ t in Ici S, y t ^ 2 < (|A| / 2) ^ 2 := hX₂ S (le_max_right _ _)
    have hge : ∀ t ∈ Icc S (S + 1), (|A| / 2) ^ 2 ≤ y t ^ 2 := fun t ht ↦ by
      have hd := hX₀ t (((le_max_left X₀ 0).trans (le_max_left _ _)).trans ht.1)
      rw [Real.dist_eq] at hd
      have habs : |A| / 2 ≤ |exp (-κ * t) * y t| := by
        linarith [abs_sub_abs_le_abs_sub A (exp (-κ * t) * y t),
          abs_sub_comm A (exp (-κ * t) * y t)]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at habs
      have hexp_le : exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hS0.trans ht.1])
      simpa only [sq_abs] using pow_le_pow_left₀ hA_pos.le
        (habs.trans (mul_le_of_le_one_left (abs_nonneg _) hexp_le)) 2
    have hIcc_le : ∫ t in Icc S (S + 1), y t ^ 2 ≤ ∫ t in Ici S, y t ^ 2 :=
      setInt_mono measurableSet_Ici Icc_subset_Ici_self
        (hint.mono_set (Ici_subset_Ici.mpr hS0)) fun _ _ ↦ sq_nonneg _
    have hconst_le : ∫ _ in Icc S (S + 1), (|A| / 2) ^ 2 ≤ ∫ t in Icc S (S + 1), y t ^ 2 :=
      setIntegral_mono_on (integrableOn_const (hs := by simp))
        (hint.mono_set (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hS0))) measurableSet_Icc hge
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
      add_sub_cancel_left, one_mul] at hconst_le; linarith
  · rw [show (fun x ↦ y x ^ 2) = fun x ↦ B ^ 2 * jostDecay κ q x ^ 2 from funext fun x ↦ by
      rw [hcomb x, hA0, zero_mul, zero_add, mul_pow]]
    exact (integrableOn_sq_jostDecay hκ hq_cont hq_int).const_mul (B ^ 2)

/-- `L²([0, ∞))` membership `MemLp y 2` holds if and only if `ODE.jostGrowCoeff κ y = 0`. -/
theorem memLp_two_iff_jostGrowCoeff_eq_zero {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ)
    (hq_cont : Continuous q) (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) :
    MemLp y 2 (volume.restrict (Ici 0)) ↔ jostGrowCoeff κ y = 0 := by
  rw [memLp_two_iff_integrable_sq
    (hy.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
  exact integrableOn_sq_iff_jostGrowCoeff_eq_zero hκ hq_cont hq_int hy hode

/-! ### 2. Free-Particle Growing Base Cases -/

/-- Free-particle growing Jost solution: `jostGrow κ 0 x = exp (κ * x)` for `κ > 0`. -/
theorem jostGrow_zero_pot {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    jostGrow κ 0 x = exp (κ * x) := by
  let y := fun t : ℝ ↦ exp (κ * t)
  have hd1 : ∀ t, HasDerivAt y (κ * y t) t := fun t ↦ hd_expMul κ t
  have hd2 : ∀ t, HasDerivAt (fun s ↦ κ * y s) ((κ ^ 2 - (0 : ℝ → ℝ) t) * y t) t := fun t ↦
    ((hd1 t).const_mul κ).congr_deriv (by simp; ring)
  have hy_ode : ∀ t, deriv (deriv y) t = (κ ^ 2 - (0 : ℝ → ℝ) t) * y t := fun t ↦ by
    rw [show deriv y = fun s ↦ κ * y s from funext fun s ↦ (hd1 s).deriv]; exact (hd2 t).deriv
  let X₂ := jCutG κ 0
  have hev : jostGrow κ 0 =ᶠ[𝓝 (X₂ + 1)] y := by
    filter_upwards [Ioo_mem_nhds (by linarith : X₂ < X₂ + 1) (by linarith : X₂ + 1 < X₂ + 2)]
      with t ht
    rw [(jGrow_tail hκ continuous_zero integrableOn_zero ht.1.le).1, jostDecay_zero_pot hκ]
    have hint : ∫ s in X₂..t, (jostDecay κ 0 s ^ 2)⁻¹ =
        (exp (2 * κ * t) - exp (2 * κ * X₂)) / (2 * κ) := by
      rw [← integral_exp_const_mul (by positivity : 2 * κ ≠ 0)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [jostDecay_zero_pot hκ, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [hint, mul_div_cancel₀ _ (by positivity : 2 * κ ≠ 0)]
    have hexp : exp (-κ * t) * exp (2 * κ * t) = exp (κ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [y]; linear_combination hexp
  exact eq_evEq2 (continuous_const.sub continuous_zero)
    (contDiff_jostGrow hκ continuous_zero integrableOn_zero)
    (deriv_deriv_jostGrow hκ continuous_zero integrableOn_zero)
    (by dsimp [y]; fun_prop) hy_ode hev x

/-- Free-particle growing branch coefficient equals `1`, precluding `L²([0, ∞))`. -/
theorem jostGrowCoeff_jostGrow_zero_pot {κ : ℝ} (hκ : 0 < κ) :
    jostGrowCoeff κ (jostGrow κ 0) = 1 ∧
      ¬MemLp (jostGrow κ 0) 2 (volume.restrict (Ici 0)) := by
  have hc := jostGrowCoeff_eq_wronskian hκ continuous_zero integrableOn_zero
    (contDiff_jostGrow hκ continuous_zero integrableOn_zero)
    (deriv_deriv_jostGrow hκ continuous_zero integrableOn_zero) 0
  rw [wronskian_jostGrow_jostDecay hκ continuous_zero integrableOn_zero 0] at hc
  have hcoeff : jostGrowCoeff κ (jostGrow κ 0) = 1 := by
    rw [hc]; field_simp [show 2 * κ ≠ 0 by positivity]
  refine ⟨hcoeff, fun hmem ↦ ?_⟩
  rw [memLp_two_iff_jostGrowCoeff_eq_zero hκ continuous_zero integrableOn_zero
    (contDiff_jostGrow hκ continuous_zero integrableOn_zero)
    (deriv_deriv_jostGrow hκ continuous_zero integrableOn_zero), hcoeff] at hmem
  exact one_ne_zero hmem

/-- Free-particle decaying branch coefficient vanishes, certifying `L²([0, ∞))`. -/
theorem jostGrowCoeff_jostDecay_zero_pot {κ : ℝ} (hκ : 0 < κ) :
    jostGrowCoeff κ (jostDecay κ 0) = 0 ∧
      MemLp (jostDecay κ 0) 2 (volume.restrict (Ici 0)) := by
  have hc := jostGrowCoeff_eq_wronskian hκ continuous_zero integrableOn_zero
    (contDiff_jostDecay hκ continuous_zero integrableOn_zero)
    (deriv_deriv_jostDecay hκ continuous_zero integrableOn_zero) 0
  rw [TauCeti.scalarWronskian_self] at hc
  have hcoeff : jostGrowCoeff κ (jostDecay κ 0) = 0 := by rw [hc]; ring
  exact ⟨hcoeff, (memLp_two_iff_jostGrowCoeff_eq_zero hκ continuous_zero integrableOn_zero
    (contDiff_jostDecay hκ continuous_zero integrableOn_zero)
    (deriv_deriv_jostDecay hκ continuous_zero integrableOn_zero)).mpr hcoeff⟩

end ODE
