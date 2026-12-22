module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler.MomentBounds
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Strong $L^p$ Convergence of Multidimensional Euler–Maruyama Schemes

One-step increment bounds, uniform $L^p$ integrability and moment bounds for strong solutions of
globally Lipschitz multidimensional Itô stochastic differential equations, strong $L^p$
convergence of the continuous-time and discrete multidimensional Euler–Maruyama schemes
(Kloeden–Platen Theorem 10.2.2) with explicit dimension-dependent constants, and the $O(n^{-1})$
strong $L^p$ convergence rate in the zero-diffusion (deterministic ODE) specialization.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.integral_rpow_norm_matrixEulerCont_sub_grid_le`: one-step $L^p$ increment
  bound (`2 ≤ p`) for `matrixEulerCont` relative to its left mesh endpoint `matrixEulerGrid`.
- `ProbabilityTheory.memLp_isMultidimItoSDESolution`,
  `ProbabilityTheory.integral_rpow_norm_isMultidimItoSDESolution_le`: uniform $L^p$ integrability
  and mesh-independent moment bound (`2 ≤ p`) for strong solutions of globally Lipschitz Itô SDEs.
- `ProbabilityTheory.multidimEulerErrorConst`, `ProbabilityTheory.multidimEulerErrorConst_def`,
  `ProbabilityTheory.multidimEulerErrorConst_nonneg`: explicit strong $L^p$ convergence constant.
- `ProbabilityTheory.integral_rpow_norm_isMultidimItoSDESolution_sub_matrixEulerCont_le`:
  general-mesh strong $L^p$ error bound separating drift $O(h^p)$ and diffusion $O(h^{p/2})$.
- `ProbabilityTheory.multidimEuler_strong_lp_bound`,
  `ProbabilityTheory.multidimEuler_strong_lp_grid_bound`: Kloeden–Platen strong $L^p$ convergence
  rate $O(n^{-p/2})$ on the uniform mesh `multidimUniformMesh T n`.
- `ProbabilityTheory.multidimEulerOdeErrorConst`,
  `ProbabilityTheory.multidimEulerOdeErrorConst_def`,
  `ProbabilityTheory.multidimEulerOdeErrorConst_nonneg`,
  `ProbabilityTheory.multidimEuler_ode_lp_bound`,
  `ProbabilityTheory.multidimEuler_ode_lp_grid_bound`: zero-diffusion (ODE) strong $L^p$ rate
  $O(n^{-p})$.
- `ProbabilityTheory.exists_multidimEuler_strong_lp_bound_witness`: domain-authentic non-vacuity
  witness on `piGluedWienerMeasure (Fin 1)`.

## References

* Paweł Przybyłowicz, Michał Sobieraj, *On the randomized Euler scheme for SDEs with
  integral-form drift*, arXiv:2405.20481 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Set Matrix TauCeti TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Topology Matrix.Norms.Frobenius

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma rpow_add_two_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
  have hj := (convexOn_rpow hp).2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg h2.le p)
  rw [← Real.mul_rpow h2.le (by positivity : 0 ≤ 1 / 2 * x + 1 / 2 * y),
    show 2 * (1 / 2 * x + 1 / 2 * y) = x + y by ring] at hmul
  exact hmul.trans_eq (by rw [Real.rpow_sub h2, Real.rpow_one]; ring)

private lemma rpow_sum_le_card_rpow_mul_sum_rpow'' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ s, f i) ^ q ≤ (max (s.card : ℝ) 1) ^ (q - 1) * ∑ i ∈ s, (f i) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hq0.ne']
  · have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    rw [max_eq_left (by exact_mod_cast hs.card_pos : (1 : ℝ) ≤ (s.card : ℝ))]
    have hj := (convexOn_rpow hq).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hc.le)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) hf
    simp only [smul_eq_mul, ← mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hc.le q)
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (sum_nonneg hf), ← mul_assoc,
      ← Real.mul_rpow hc.le (inv_nonneg.mpr hc.le), mul_inv_cancel₀ hc.ne',
      Real.one_rpow, one_mul] at hmul
    exact hmul.trans_eq (by
      rw [← mul_assoc, ← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hc, sub_eq_add_neg])

private lemma integrable_rpow_norm_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {p : ℝ} (hp0 : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun x ↦ ‖f x‖ ^ p) μ :=
  (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).congr
    (.of_forall fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal hp0.le])

private lemma integrable_abs_rpow_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp0 : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ |f x| ^ p) μ :=
  (integrable_rpow_norm_of_memLp hp0 hf).congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

private lemma lintegral_enorm_rpow_eq_ofReal {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {p : ℝ} (hp0 : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_rpow_norm_of_memLp hp0 hf)
    (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

private lemma integral_rpow_add_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x + g x‖ ^ p ∂μ ≤ 2 ^ (p - 1) * ((∫ x, ‖f x‖ ^ p ∂μ) + ∫ x, ‖g x‖ ^ p ∂μ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hf_int := integrable_rpow_norm_of_memLp hp0 hf
  have hg_int := integrable_rpow_norm_of_memLp hp0 hg
  refine (integral_mono (integrable_rpow_norm_of_memLp hp0 (hf.add hg))
    ((hf_int.add hg_int).const_mul (2 ^ (p - 1))) fun x ↦
    (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
      (rpow_add_two_le (norm_nonneg _) (norm_nonneg _) hp)).trans_eq ?_
  rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hf_int hg_int]

private lemma integral_rpow_comp_linear_growth_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [IsProbabilityMeasure P] {f : E → F} {X : Ω → E} {C p : ℝ}
    (hC : 0 ≤ C) (hp : 1 ≤ p) (hf_growth : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖))
    (hfX_lp : MemLp (fun ω ↦ f (X ω)) (ENNReal.ofReal p) P)
    (hX_lp : MemLp X (ENNReal.ofReal p) P) :
    ∫ ω, ‖f (X ω)‖ ^ p ∂P ≤ C ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖X ω‖ ^ p ∂P) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hX_int := integrable_rpow_norm_of_memLp hp0 hX_lp
  refine (integral_mono (integrable_rpow_norm_of_memLp hp0 hfX_lp)
    (((integrable_const (1 : ℝ)).add hX_int).const_mul (C ^ p * 2 ^ (p - 1))) fun ω ↦ ?_).trans_eq
    (by
      rw [integral_const_mul]; simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hX_int, integral_const, probReal_univ, one_smul])
  have h1 := rpow_add_two_le zero_le_one (norm_nonneg (X ω)) hp; rw [Real.one_rpow] at h1
  exact ((Real.rpow_le_rpow (norm_nonneg _) (hf_growth (X ω)) hp0.le).trans_eq
    (Real.mul_rpow hC (by positivity))).trans
      ((mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC p)).trans_eq (by
        simp only [Pi.add_apply]; ring))

private lemma stronglyMeasurable_comp_matrix' {α : Type*} {mα : MeasurableSpace α} {d m : ℕ}
    {E : Type*} [MeasurableSpace E] {b : E → Matrix (Fin d) (Fin m) ℝ} {X : α → E}
    (hb : Measurable b) (hX : Measurable[mα] X) : StronglyMeasurable[mα] (fun ω ↦ b (X ω)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin m) ℝ) :=
    PseudoEMetricSpace.pseudoMetrizableSpace
  have : SecondCountableTopology (Matrix (Fin d) (Fin m) ℝ) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact (hb.comp hX).stronglyMeasurable

private lemma continuous_matrix_entry {d m : ℕ} (i : Fin d) (j : Fin m) :
    Continuous (fun M : Matrix (Fin d) (Fin m) ℝ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply (A := fun _ : Fin d ↦ Fin m → ℝ) i)

private lemma measurable_of_continuous_matrix {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {d m : ℕ} {b : E → Matrix (Fin d) (Fin m) ℝ} (hb : Continuous b) :
    Measurable b :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((continuous_matrix_entry i j).comp hb).measurable

private lemma memLp_entry_of_memLp_matrix'' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d m : ℕ} {q : ℝ≥0∞} {Φ : α → Matrix (Fin d) (Fin m) ℝ} (hΦ : MemLp Φ q μ)
    (i : Fin d) (j : Fin m) : MemLp (fun a ↦ Φ a i j) q μ :=
  hΦ.norm.mono' ((continuous_matrix_entry i j).comp_aestronglyMeasurable hΦ.aestronglyMeasurable)
    (.of_forall fun a ↦ Matrix.norm_apply_le_frobenius_norm (Φ a) i j)

private lemma memLp_comp_linear_growth' {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [IsFiniteMeasure P] {f : E → F} {X : Ω → E} {C : ℝ} {q : ℝ≥0∞}
    (hfX_aem : AEStronglyMeasurable (fun ω ↦ f (X ω)) P)
    (hf_growth : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)) (hX_lp : MemLp X q P) :
    MemLp (fun ω ↦ f (X ω)) q P :=
  (((memLp_const (1 : ℝ)).add hX_lp.norm).const_mul |C|).mono' hfX_aem (.of_forall fun ω ↦
    (hf_growth (X ω)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))

private lemma continuous_of_norm_lip {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hf x y).continuous

private lemma timeMeasure_Ioc_real' (t u v : ℝ≥0) :
    (timeMeasure t).real (Set.Ioc u v) = max 0 (min (t : ℝ) (v : ℝ) - (u : ℝ)) := by
  rw [Measure.real, timeMeasure_Ioc, ENNReal.toReal_ofReal', max_comm, NNReal.coe_min, min_comm]

private lemma exists_grid_interval {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {u : ℝ≥0} (hu0 : τ 0 < u) (hun : u ≤ τ n) : ∃ k < n, u ∈ Set.Ioc (τ k) (τ (k + 1)) := by
  induction n with
  | zero => exact absurd (hu0.trans_le hun) (lt_irrefl _)
  | succ m ih =>
    by_cases hm : u ≤ τ m
    · obtain ⟨k, hkm, hk⟩ := ih (hτ.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ m))) hm
      exact ⟨k, Nat.lt_succ_of_lt hkm, hk⟩
    · exact ⟨m, Nat.lt_succ_self m, not_le.mp hm, hun⟩

private lemma pairwise_disjoint_grid_Ioc {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) :
    Pairwise fun k₁ k₂ : ℕ ↦
      k₁ < n → k₂ < n → Disjoint (Set.Ioc (τ k₁) (τ (k₁ + 1))) (Set.Ioc (τ k₂) (τ (k₂ + 1))) := by
  intro k₁ k₂ hne hk₁ hk₂
  rw [Set.disjoint_left]; intro s hs₁ hs₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge
      (hs₁.2.trans (hτ (Nat.succ_le_of_lt hk₁) hk₂.le (Nat.succ_le_of_lt hlt))) hs₂.1
  · exact not_lt_of_ge
      (hs₂.2.trans (hτ (Nat.succ_le_of_lt hk₂) hk₁.le (Nat.succ_le_of_lt hgt))) hs₁.1

private lemma multidimUniformMesh_step_le (T : ℝ≥0) (n k : ℕ) :
    (multidimUniformMesh T n (k + 1) : ℝ) - (multidimUniformMesh T n k : ℝ) ≤
      (T : ℝ) / (n : ℝ) := by
  simp only [multidimUniformMesh_apply, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  push_cast; ring_nf; exact le_rfl

private lemma monotoneOn_twoPoint {u v : ℝ≥0} (huv : u ≤ v) :
    MonotoneOn (fun j : ℕ ↦ if j = 0 then u else v) (Set.Iic 1) := by
  intro a ha b hb hab; simp only [Set.mem_Iic] at ha hb
  dsimp only; split_ifs <;> first | exact le_rfl | exact huv | omega

private lemma matrixEulerGrid_eq_cont_last {d m n : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (hn : n ≠ 0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    matrixEulerGrid a b (multidimUniformMesh T n) W X₀ n ω =
      matrixEulerCont a b (multidimUniformMesh T n) n W X₀ T ω := by
  rw [← matrixEulerCont_mesh a b ((monotone_multidimUniformMesh T n).monotoneOn _) le_rfl W X₀ ω,
    multidimUniformMesh_last T hn]

end Helpers

/-! ### 1. One-Step $L^p$ Increment Bound for Continuous Euler–Maruyama Interpolations -/

section OneStepIncrement

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma matrixEulerCont_sub_grid_eq {d m n k : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    (W : Fin m → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin d))
    (hk : k < n) {s : ℝ≥0} (hτk_s : τ k ≤ s) (hs_τk1 : s ≤ τ (k + 1)) (ω : Ω) :
    matrixEulerCont a b τ n W X₀ s ω - matrixEulerGrid a b τ W X₀ k ω =
      ((s : ℝ) - (τ k : ℝ)) • a (matrixEulerGrid a b τ W X₀ k ω) +
        vecSimpleGains (fun j ↦ if j = 0 then τ k else τ (k + 1)) 1
          (fun _ ω' ↦ b (matrixEulerGrid a b τ W X₀ k ω')) W s ω := by
  nth_rw 1 [← matrixEulerCont_mesh a b hτ hk.le W X₀ ω]
  rw [matrixEulerCont_apply, matrixEulerCont_apply]
  let Yg := matrixEulerGrid a b τ W X₀
  have hstep_k : τ k ≤ τ (k + 1) := hτ hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k)
  have hneq_cases {r : ℕ} (hr : r < n) (hrk : r ≠ k) :
      (min (τ (r + 1)) s = min (τ (r + 1)) (τ k) ∧ min (τ r) s = min (τ r) (τ k)) ∨
      (min (τ (r + 1)) s = min (τ r) s ∧ min (τ (r + 1)) (τ k) = min (τ r) (τ k)) := by
    rcases lt_or_gt_of_ne hrk with hlt | hgt
    · have h1 := hτ (Nat.succ_le_of_lt hr) hk.le (Nat.succ_le_of_lt hlt)
      have h2 := hτ hr.le hk.le hlt.le
      exact Or.inl ⟨by simp [min_eq_left (h1.trans hτk_s), min_eq_left h1],
        by simp [min_eq_left (h2.trans hτk_s), min_eq_left h2]⟩
    · have hsr := hs_τk1.trans (hτ (Nat.succ_le_of_lt hk) hr.le (Nat.succ_le_of_lt hgt))
      have hstep := hτ hr.le (Nat.succ_le_of_lt hr) (Nat.le_succ r)
      have hkr := hτk_s.trans hsr
      exact Or.inr ⟨by simp [min_eq_right (hsr.trans hstep), min_eq_right hsr],
        by simp [min_eq_right (hkr.trans hstep), min_eq_right hkr]⟩
  have hdrift :
      (∑ r ∈ range n, ((min (τ (r + 1)) s : ℝ) - (min (τ r) s : ℝ)) • a (Yg r ω)) -
        (∑ r ∈ range n, ((min (τ (r + 1)) (τ k) : ℝ) - (min (τ r) (τ k) : ℝ)) • a (Yg r ω)) =
      ((s : ℝ) - (τ k : ℝ)) • a (Yg k ω) := by
    rw [← sum_sub_distrib, Finset.sum_eq_single k
      (fun r hr hrk ↦ by
        rcases hneq_cases (Finset.mem_range.mp hr) hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [← NNReal.coe_min, h1, h2])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
    simp [min_eq_right (NNReal.coe_le_coe.mpr hs_τk1),
      min_eq_left (NNReal.coe_le_coe.mpr hτk_s), min_eq_right (NNReal.coe_le_coe.mpr hstep_k)]
  have hdiff :
      vecSimpleGains τ n (fun r ω' ↦ b (Yg r ω')) W s ω -
        vecSimpleGains τ n (fun r ω' ↦ b (Yg r ω')) W (τ k) ω =
      vecSimpleGains (fun j ↦ if j = 0 then τ k else τ (k + 1)) 1
        (fun _ ω' ↦ b (Yg k ω')) W s ω := by
    ext i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, vecSimpleGains_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [simpleGains_def, ← sum_sub_distrib]
    rw [Finset.sum_eq_single k
      (fun r hr hrk ↦ by
        rcases hneq_cases (Finset.mem_range.mp hr) hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), Finset.sum_range_one]
    simp [min_eq_right hs_τk1, min_eq_left hτk_s, min_eq_right hstep_k]
  rw [← hdrift, ← hdiff]; abel

private lemma integral_rpow_norm_oneStep_vecSimpleGains_le {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {u v s : ℝ≥0} (hus : u ≤ s) (hsv : s ≤ v) {G : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hG_meas : StronglyMeasurable[ℱ u] G) {p : ℝ} (hp : 2 ≤ p)
    (hG_lp : MemLp G (ENNReal.ofReal p) P) :
    ∫ ω, ‖vecSimpleGains (fun j ↦ if j = 0 then u else v) 1 (fun _ ↦ G) W s ω‖ ^ p ∂P ≤
      multidimBdgConst d m p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) * ∫ ω, ‖G ω‖ ^ p ∂P := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp
  let τ' : ℕ → ℝ≥0 := fun j ↦ if j = 0 then u else v
  have hτ' : MonotoneOn τ' (Set.Iic 1) := monotoneOn_twoPoint (hus.trans hsv)
  have hG_entry_meas (i : Fin d) (j : Fin m) : StronglyMeasurable[ℱ u] (fun ω ↦ G ω i j) :=
    (continuous_matrix_entry i j).comp_stronglyMeasurable hG_meas
  have hG_entry_lp (i : Fin d) (j : Fin m) := memLp_entry_of_memLp_matrix'' hG_lp i j
  have hG_entry_pow_int (i : Fin d) (j : Fin m) :=
    integrable_abs_rpow_of_memLp hp0 (hG_entry_lp i j)
  let H (i : Fin d) (j : Fin m) : ℝ≥0 → Ω → ℝ := simpleHolding τ' 1 (fun _ ω' ↦ G ω' i j)
  have hH_bi (i : Fin d) (j : Fin m) : BrownianIntegrable ℱ P (H i j) :=
    brownianIntegrable_simpleHolding
      (fun k hk ↦ by obtain rfl := Nat.lt_one_iff.mp hk; simpa [τ'] using hG_entry_meas i j)
      (fun k hk ↦ by
        obtain rfl := Nat.lt_one_iff.mp hk; exact (hG_entry_lp i j).mono_exponent hp2_le)
  have hQ_eval (i : Fin d) (j : Fin m) (ω : Ω) :
      (∫ r in Set.Ioc 0 s, (H i j r ω) ^ 2 ∂nnvolume) ^ (p / 2) =
        ((s : ℝ) - (u : ℝ)) ^ (p / 2) * |G ω i j| ^ p := by
    have hH_eq : (fun r : ℝ≥0 ↦ (H i j r ω) ^ 2) =
        (Set.Ioc u v).indicator (fun _ ↦ (G ω i j) ^ 2) := by
      ext r; simp only [H, simpleHolding_def, Finset.sum_range_one, τ', ↓reduceIte]
      by_cases hr : r ∈ Set.Ioc u v <;> simp [hr]
    rw [hH_eq, show nnvolume.restrict (Set.Ioc 0 s) = timeMeasure s by
        rw [timeMeasure_def, nnvolume_def],
      integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, timeMeasure_Ioc_real',
      min_eq_left (NNReal.coe_le_coe.mpr hsv),
      max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hus)),
      Real.mul_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hus)) (sq_nonneg _),
      ← sq_abs, ← Real.rpow_natCast |G ω i j| 2, Nat.cast_ofNat,
      ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
  have hQ_int (i : Fin d) (j : Fin m) :
      Integrable (fun ω ↦ (∫ r in Set.Ioc 0 s, (H i j r ω) ^ 2 ∂nnvolume) ^ (p / 2)) P := by
    simp_rw [hQ_eval]; exact (hG_entry_pow_int i j).const_mul _
  have hcoord_bdg (i : Fin d) (j : Fin m) :
      MemLp (simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s) (ENNReal.ofReal p) P ∧
        ∫ ω, |simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s ω| ^ p ∂P ≤
          brownianBdgConst p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) * ∫ ω, |G ω i j| ^ p ∂P := by
    let hWj := hW.coord_isFilteredPreBrownianReal j
    have hae_eq : hWj.itoIntegral (H i j) s =ᵐ[P]
        simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s :=
      (hWj.itoIntegral_simpleHolding_indist (a := fun _ ω' ↦ G ω' i j) (hW_cont j) hτ'
        (fun k hk ↦ by obtain rfl := Nat.lt_one_iff.mp hk; simpa [τ'] using hG_entry_meas i j)
        (fun k hk ↦ by
          obtain rfl := Nat.lt_one_iff.mp hk; exact (hG_entry_lp i j).mono_exponent hp2_le)).mono
        fun ω hω ↦ hω s
    have hsSup_lp := hWj.memLp_sSup_abs_itoIntegral_ofReal (hW_cont j) (hH_bi i j) s hp (hQ_int i j)
    have hae_le : ∀ᵐ ω ∂P,
        |hWj.itoIntegral (H i j) s ω| ≤
          sSup ((fun r ↦ |hWj.itoIntegral (H i j) r ω|) '' Set.Icc 0 s) := by
      filter_upwards [hWj.ae_continuous_itoIntegral (hW_cont j) (hH_bi i j)] with ω hω
      exact le_csSup (isCompact_Icc.image (continuous_abs.comp hω)).bddAbove
        ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
    have hI_lp : MemLp (hWj.itoIntegral (H i j) s) (ENNReal.ofReal p) P :=
      hsSup_lp.mono' (hWj.memLp_itoIntegral (hW_cont j) (hH_bi i j) s).aestronglyMeasurable
        (hae_le.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
    refine ⟨hI_lp.ae_eq hae_eq, ?_⟩
    have hsSup_int :
        Integrable (fun ω ↦ (sSup ((fun r ↦ |hWj.itoIntegral (H i j) r ω|) '' Set.Icc 0 s)) ^ p)
          P :=
      (integrable_rpow_norm_of_memLp hp0 hsSup_lp).congr (hae_le.mono fun ω hω ↦ by
        dsimp only; rw [Real.norm_of_nonneg ((abs_nonneg _).trans hω)])
    calc ∫ ω, |simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s ω| ^ p ∂P
        = ∫ ω, |hWj.itoIntegral (H i j) s ω| ^ p ∂P :=
          integral_congr_ae (hae_eq.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
      _ ≤ ∫ ω, (sSup ((fun r ↦ |hWj.itoIntegral (H i j) r ω|) '' Set.Icc 0 s)) ^ p ∂P :=
          integral_mono_ae (integrable_abs_rpow_of_memLp hp0 hI_lp) hsSup_int
            (hae_le.mono fun _ hω ↦ Real.rpow_le_rpow (abs_nonneg _) hω hp0.le)
      _ ≤ brownianBdgConst p *
            ∫ ω, (∫ r in Set.Ioc 0 s, (H i j r ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P :=
          hWj.integral_rpow_sSup_abs_itoIntegral_le (hW_cont j) (hH_bi i j) s hp (hQ_int i j)
      _ = brownianBdgConst p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) * ∫ ω, |G ω i j| ^ p ∂P := by
          simp_rw [hQ_eval]; rw [integral_const_mul, mul_assoc]
  have hS_lp := memLp_vecSimpleGains hW hW_cont hτ'
    (fun k hk ↦ by obtain rfl := Nat.lt_one_iff.mp hk; simpa [τ'] using hG_meas) hp
    (fun _ _ ↦ hG_lp) s
  have hsg_int (i : Fin d) (j : Fin m) := integrable_abs_rpow_of_memLp hp0 (hcoord_bdg i j).1
  have hd_nn : 0 ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hm_nn : 0 ≤ (max (m : ℝ) 1) ^ (p - 1) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hconst_nn : 0 ≤ multidimBdgConst d m p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) :=
    mul_nonneg (multidimBdgConst_pos d m (by linarith)).le
      (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hus)) _)
  calc ∫ ω, ‖vecSimpleGains τ' 1 (fun _ ↦ G) W s ω‖ ^ p ∂P
      ≤ ∫ ω, (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
          ∑ i : Fin d, ∑ j : Fin m, |simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s ω| ^ p ∂P :=
        integral_mono (integrable_rpow_norm_of_memLp hp0 hS_lp)
          ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            hsg_int i j).const_mul _) fun ω ↦ by
          have h2 (i : Fin d) : |(vecSimpleGains τ' 1 (fun _ ↦ G) W s ω).ofLp i| ^ p ≤
              (max (m : ℝ) 1) ^ (p - 1) *
                ∑ j : Fin m, |simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s ω| ^ p := by
            rw [vecSimpleGains_apply]
            exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) hp0.le).trans (by
              simpa [card_univ, Fintype.card_fin] using
                rpow_sum_le_card_rpow_mul_sum_rpow'' (Finset.univ : Finset (Fin m))
                  (fun _ _ ↦ abs_nonneg _) hp1)
          exact (norm_rpow_le_sum_abs_rpow _ hp).trans
            ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ h2 i) hd_nn).trans_eq
              (by rw [← mul_sum, mul_assoc]))
    _ = (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
          ∑ i : Fin d, ∑ j : Fin m,
            ∫ ω, |simpleGains τ' 1 (fun _ ω' ↦ G ω' i j) (W j) s ω| ^ p ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hsg_int i j]
        congr 1; exact sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hsg_int i j
    _ ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
          ∑ i : Fin d, ∑ j : Fin m,
            (brownianBdgConst p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) * ∫ ω, |G ω i j| ^ p ∂P) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ (hcoord_bdg i j).2) (mul_nonneg hd_nn hm_nn)
    _ = multidimBdgConst d m p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) *
          ∫ ω, (∑ i : Fin d, ∑ j : Fin m, |G ω i j| ^ p) ∂P := by
        simp_rw [← mul_sum, multidimBdgConst_def]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hG_entry_pow_int i j]
        simp_rw [integral_finsetSum _ fun j _ ↦ hG_entry_pow_int _ j]; ring
    _ ≤ multidimBdgConst d m p * ((s : ℝ) - (u : ℝ)) ^ (p / 2) * ∫ ω, ‖G ω‖ ^ p ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hG_entry_pow_int i j)
          (integrable_rpow_norm_of_memLp hp0 hG_lp) fun ω ↦
          sum_matrix_abs_rpow_le_frobenius_rpow (G ω) hp) hconst_nn

/-- **One-step $L^p$ increment bound (`2 ≤ p`) for continuous Euler–Maruyama interpolations**:
on each subinterval `[τ k, τ (k + 1)] ⊆ [0, T]` with `(s : ℝ) - (τ k : ℝ) ≤ h`, the $L^p$
increment `𝔼[‖Ȳ_s - Y_k‖^p]` is bounded by an explicit `O(h^p + C_b^p h^{p/2})` constant
independent of the mesh size. -/
theorem integral_rpow_norm_matrixEulerCont_sub_grid_le {d m n : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {τ : ℕ → ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {C_a C_b p h : ℝ} {T : ℝ≥0}
    (ha_meas : Measurable a) (hb_meas : Measurable b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hτ : MonotoneOn τ (Set.Iic n)) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX₀_meas : StronglyMeasurable[ℱ (τ 0)] X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {k : ℕ} (hk : k < n) {s : ℝ≥0} (hτk_s : τ k ≤ s) (hs_τk1 : s ≤ τ (k + 1))
    (hτk1_T : τ (k + 1) ≤ T) (hh_nn : 0 ≤ h) (hs_sub : (s : ℝ) - (τ k : ℝ) ≤ h) :
    ∫ ω, ‖matrixEulerCont a b τ n W X₀ s ω - matrixEulerGrid a b τ W X₀ k ω‖ ^ p ∂P ≤
      2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * h ^ p +
        multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * h ^ (p / 2)) *
        (1 + (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) +
          multidimEulerMomentRate d m p (T : ℝ) C_a C_b * (T : ℝ)) *
          Real.exp (multidimEulerMomentRate d m p (T : ℝ) C_a C_b * (T : ℝ))) := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  let Y := matrixEulerCont a b τ n W X₀
  let Yg := matrixEulerGrid a b τ W X₀
  let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
  let τ' : ℕ → ℝ≥0 := fun j ↦ if j = 0 then τ k else τ (k + 1)
  have hYg_sm := stronglyMeasurable_matrixEulerGrid ha_meas hb_meas hτ
    (fun j ↦ (hW.coord_isFilteredPreBrownianReal j).adapted) hX₀_meas hk.le
  have hYg_lp :=
    memLp_matrixEulerGrid ha_meas hb_meas ha_growth hb_growth hτ hW hX₀_meas hp hX₀_lp hk.le
  have haYg_lp := memLp_comp_linear_growth' (f := a)
    (ha_meas.comp (hYg_sm.measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable
    ha_growth hYg_lp
  have hbYg_sm := stronglyMeasurable_comp_matrix' hb_meas hYg_sm.measurable
  have hbYg_lp := memLp_comp_linear_growth' (f := b)
    (stronglyMeasurable_comp_matrix' hb_meas
      (hYg_sm.measurable.mono (ℱ.le (τ k)) le_rfl)).aestronglyMeasurable hb_growth hYg_lp
  let D : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ((s : ℝ) - (τ k : ℝ)) • a (Yg k ω)
  let S : Ω → EuclideanSpace ℝ (Fin d) := vecSimpleGains τ' 1 (fun _ ω' ↦ b (Yg k ω')) W s
  have hsub_nn : 0 ≤ (s : ℝ) - (τ k : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτk_s)
  have h2_le : ∫ ω, ‖Y s ω - Yg k ω‖ ^ p ∂P ≤
      2 ^ (p - 1) * ((∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := by
    rw [show (fun ω ↦ ‖Y s ω - Yg k ω‖ ^ p) = fun ω ↦ ‖D ω + S ω‖ ^ p from
      funext fun ω ↦ by rw [matrixEulerCont_sub_grid_eq a b hτ W X₀ hk hτk_s hs_τk1 ω]]
    exact integral_rpow_add_le hp1
      (haYg_lp.const_smul ((s : ℝ) - (τ k : ℝ)) : MemLp D (ENNReal.ofReal p) P)
      (memLp_vecSimpleGains hW hW_cont (monotoneOn_twoPoint (hτk_s.trans hs_τk1))
        (fun j hj ↦ by obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ'] using hbYg_sm)
        hp (fun _ _ ↦ hbYg_lp) s)
  have hD_le : ∫ ω, ‖D ω‖ ^ p ∂P ≤
      C_a ^ p * 2 ^ (p - 1) * h ^ p * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
    rw [show (fun ω ↦ ‖D ω‖ ^ p) = fun ω ↦ ((s : ℝ) - (τ k : ℝ)) ^ p * ‖a (Yg k ω)‖ ^ p from
      funext fun ω ↦ by
        dsimp only [D]
        rw [norm_smul, Real.norm_of_nonneg hsub_nn, Real.mul_rpow hsub_nn (norm_nonneg _)],
      integral_const_mul]
    exact (mul_le_mul (Real.rpow_le_rpow hsub_nn hs_sub hp0.le)
      (integral_rpow_comp_linear_growth_le hCa hp1 ha_growth haYg_lp hYg_lp)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg hh_nn p)).trans_eq (by ring)
  have hbdg_nn := (multidimBdgConst_pos d m hp_gt1).le
  have hS_le : ∫ ω, ‖S ω‖ ^ p ∂P ≤
      multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * h ^ (p / 2) *
        (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) :=
    (integral_rpow_norm_oneStep_vecSimpleGains_le hW hW_cont hτk_s hs_τk1 hbYg_sm hp
      hbYg_lp).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsub_nn hs_sub (by linarith)) hbdg_nn)
        (integral_rpow_comp_linear_growth_le hCb hp1 hb_growth hbYg_lp hYg_lp)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (mul_nonneg hbdg_nn (Real.rpow_nonneg hh_nn _))).trans_eq (by ring))
  have hYg_bound : ∫ ω, ‖Yg k ω‖ ^ p ∂P ≤
      (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ)) := by
    have hτk_T : τ k ≤ T := (hτk_s.trans hs_τk1).trans hτk1_T
    rw [show (fun ω ↦ ‖Yg k ω‖ ^ p) = fun ω ↦ ‖Y (τ k) ω‖ ^ p from funext fun ω ↦ by
      rw [show Y (τ k) ω = Yg k ω from matrixEulerCont_mesh a b hτ hk.le W X₀ ω]]
    have hB_nn := multidimEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hCa hCb
    exact (integral_rpow_norm_matrixEulerCont_le ha_meas hb_meas hCa hCb ha_growth hb_growth
      hτ hW hW_cont hX₀_meas hp hX₀_lp hτk_T).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hτk_T) hB_nn))
        (add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
          (mul_nonneg hB_nn T.coe_nonneg)))
  exact h2_le.trans (((mul_le_mul_of_nonneg_left (add_le_add hD_le hS_le)
    (Real.rpow_nonneg (by norm_num) _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hYg_bound) (by positivity)))

end OneStepIncrement

/-! ### 2. General-Mesh Error Bound and Uniform $L^p$ Moment Bound for SDE Solutions -/

section SolutionMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral' {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, f s ∂nnvolume = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp [Set.mem_Ioc],
    show (fun s : ℝ≥0 ↦ f s) = fun s : ℝ≥0 ↦ f (s : ℝ).toNNReal by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
      (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc 0 (T : ℝ)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]

private lemma rpow_integral_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ≥0} {p : ℝ} (hp : 2 ≤ p) {f : ℝ≥0 → E}
    (hf_int : Integrable f (timeMeasure s))
    (hf_pow : Integrable (fun u ↦ ‖f u‖ ^ p) (timeMeasure s)) :
    ‖∫ u in Set.Ioc 0 s, f u ∂nnvolume‖ ^ p ≤
      (s : ℝ) ^ (p - 1) * ∫ u in Set.Ioc 0 s, ‖f u‖ ^ p ∂nnvolume := by
  have hp0 : 0 < p := by linarith
  have htm : nnvolume.restrict (Set.Ioc 0 s) = timeMeasure s := by
    rw [timeMeasure_def, nnvolume_def]
  rw [htm]
  have hf : MemLp f (ENNReal.ofReal p) (timeMeasure s) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hf_int.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,
      lintegral_congr fun u ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le],
      ← ofReal_integral_eq_lintegral_ofReal hf_pow
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  have hconj : Real.HolderConjugate p (p / (p - 1)) :=
    Real.holderConjugate_iff.mpr
      ⟨by linarith, by field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun u ↦ norm_nonneg (f u)) (.of_forall fun _ ↦ zero_le_one)
    hf.norm (memLp_const (1 : ℝ))
  have htm_univ : (timeMeasure s).real Set.univ = (s : ℝ) := by
    rw [Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, htm_univ] at hholder
  have hint_nn : 0 ≤ ∫ u, ‖f u‖ ^ p ∂(timeMeasure s) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow := Real.rpow_le_rpow (norm_nonneg _)
    ((norm_integral_le_integral_norm f).trans hholder) hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hint_nn _) (Real.rpow_nonneg s.coe_nonneg _),
    ← Real.rpow_mul hint_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul s.coe_nonneg,
    show 1 / (p / (p - 1)) * p = p - 1 by field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)],
    mul_comm] at hrpow
  exact hrpow

private lemma memLp_indicator_prod_Ioc {E : Type*} [NormedAddCommGroup E]
    [IsProbabilityMeasure P] {u v s : ℝ≥0} {g : Ω → E} {p : ℝ} (hp0 : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) P) :
    MemLp (fun z : ℝ≥0 × Ω ↦ (Set.Ioc u v).indicator (fun _ ↦ g z.2) z.1)
      (ENNReal.ofReal p) ((timeMeasure s).prod P) := by
  have haem : AEStronglyMeasurable
      (fun z : ℝ≥0 × Ω ↦ (Set.Ioc u v).indicator (fun _ ↦ g z.2) z.1) ((timeMeasure s).prod P) := by
    rw [show (fun z : ℝ≥0 × Ω ↦ (Set.Ioc u v).indicator (fun _ ↦ g z.2) z.1) =
        (Set.Ioc u v ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ g z.2) from
      funext fun ⟨r, ω⟩ ↦ by by_cases hr : r ∈ Set.Ioc u v <;> simp [hr]]
    exact hg.aestronglyMeasurable.comp_snd.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top haem, ENNReal.toReal_ofReal hp0.le]
  calc ∫⁻ z, ‖(Set.Ioc u v).indicator (fun _ ↦ g z.2) z.1‖ₑ ^ p ∂((timeMeasure s).prod P)
      ≤ ∫⁻ z, ‖g z.2‖ₑ ^ p ∂((timeMeasure s).prod P) := lintegral_mono fun ⟨r, ω⟩ ↦ by
        by_cases hr : r ∈ Set.Ioc u v <;> simp [hr, ENNReal.zero_rpow_of_pos hp0]
    _ = (∫⁻ ω, ‖g ω‖ₑ ^ p ∂P) * timeMeasure s Set.univ := by
        simp only [lintegral_prod _ (hg.aestronglyMeasurable.comp_snd.eNorm.pow_const p),
          lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top
        (by rw [lintegral_enorm_rpow_eq_ofReal hp0 hg]; exact ENNReal.ofReal_lt_top)
        (by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top)

private lemma memLp_sum_indicator_prod_Ioc {E : Type*} [NormedAddCommGroup E]
    [IsProbabilityMeasure P] {τ : ℕ → ℝ≥0} {n : ℕ} {g : ℕ → Ω → E} {s : ℝ≥0} {p : ℝ}
    (hp0 : 0 < p) (hg : ∀ k < n, MemLp (g k) (ENNReal.ofReal p) P) :
    MemLp (fun z : ℝ≥0 × Ω ↦
      ∑ k ∈ range n, (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ g k z.2) z.1)
      (ENNReal.ofReal p) ((timeMeasure s).prod P) := by
  induction n with
  | zero => simp
  | succ m ih =>
    exact ((ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)).add
      (memLp_indicator_prod_Ioc (u := τ m) (v := τ (m + 1)) (s := s) hp0
        (hg m (Nat.lt_succ_self m)))).ae_eq
      (.of_forall fun ⟨u, ω⟩ ↦ by simp [Finset.sum_range_succ])

section SolutionMomentsCore

variable {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
  {L_a L_b C_a C_b p : ℝ} {T : ℝ≥0}

private lemma integral_rpow_norm_sub_matrixEulerCont_le_of_bdd {n : ℕ}
    {τ : ℕ → ℝ≥0} {h M_X : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hτ : MonotoneOn τ (Set.Iic n)) (hτ0 : τ 0 = 0) (hτn : τ n = T)
    (hh_nn : 0 ≤ h) (hmesh : ∀ k < n, (τ (k + 1) : ℝ) - (τ k : ℝ) ≤ h)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    (hX_bdd : ∀ s ≤ T, MemLp (X s) (ENNReal.ofReal p) P ∧ ∫ ω, ‖X s ω‖ ^ p ∂P ≤ M_X)
    {t : ℝ≥0} (ht : t ≤ T) :
    let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
    let K := 4 ^ (p - 1) *
      ((T : ℝ) ^ (p - 1) * L_a ^ p + multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p)
    let E := 2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * h ^ p +
      multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * h ^ (p / 2)) *
      (1 + (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ)))
    ∫ ω, ‖X t ω - matrixEulerCont a b τ n W X₀ t ω‖ ^ p ∂P ≤
      K * (T : ℝ) * E * Real.exp (K * (t : ℝ)) := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp
  have hp1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]; exact ENNReal.ofReal_le_ofReal hp1
  have ha_cont := continuous_of_norm_lip hLa ha_lip
  have hb_cont := continuous_of_norm_lip hLb hb_lip
  have ha_meas := ha_cont.measurable
  have hb_meas := measurable_of_continuous_matrix hb_cont
  have hX₀_meas : StronglyMeasurable[ℱ (τ 0)] X₀ := hτ0 ▸ hX.stronglyMeasurable_init
  let Y := matrixEulerCont a b τ n W X₀
  let Yg := matrixEulerGrid a b τ W X₀
  let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
  let K := 4 ^ (p - 1) *
    ((T : ℝ) ^ (p - 1) * L_a ^ p + multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p)
  let E := 2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * h ^ p +
    multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * h ^ (p / 2)) *
    (1 + (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ)))
  have hB_nn := multidimEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hCa hCb
  have hbdg_nn := (multidimBdgConst_pos d m hp_gt1).le
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hA_nn : 0 ≤ 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) (mul_nonneg hB_nn T.coe_nonneg)
  have hYg_sm (k : ℕ) (hk : k < n) := stronglyMeasurable_matrixEulerGrid ha_meas hb_meas hτ
    (fun j ↦ (hW.coord_isFilteredPreBrownianReal j).adapted) hX₀_meas hk.le
  have hYg_lp (k : ℕ) (hk : k < n) :=
    memLp_matrixEulerGrid ha_meas hb_meas ha_growth hb_growth hτ hW hX₀_meas hp hX₀_lp hk.le
  have haYg_lp (k : ℕ) (hk : k < n) := memLp_comp_linear_growth' (f := a)
    (ha_cont.comp_aestronglyMeasurable (hYg_lp k hk).aestronglyMeasurable) ha_growth (hYg_lp k hk)
  have hbYg_sm (k : ℕ) (hk : k < n) :=
    stronglyMeasurable_comp_matrix' hb_meas (hYg_sm k hk).measurable
  have hbYg_lp (k : ℕ) (hk : k < n) := memLp_comp_linear_growth' (f := b)
    (hb_cont.comp_aestronglyMeasurable (hYg_lp k hk).aestronglyMeasurable) hb_growth (hYg_lp k hk)
  let Z_grid : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun u ω ↦
    ∑ k ∈ range n, (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ Yg k ω) u
  let A_Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun u ω ↦
    ∑ k ∈ range n, (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ a (Yg k ω)) u
  let B_Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ := fun u ω ↦
    Matrix.of fun i j ↦ simpleHolding τ n (fun k ω' ↦ b (Yg k ω') i j) u ω
  have hdisj := pairwise_disjoint_grid_Ioc hτ
  have hgrid_eval {u : ℝ≥0} (hu : u ∈ Set.Ioc 0 T) (ω : Ω) :
      ∃ k < n, u ∈ Set.Ioc (τ k) (τ (k + 1)) ∧
        Z_grid u ω = Yg k ω ∧ A_Y u ω = a (Yg k ω) ∧ B_Y u ω = b (Yg k ω) := by
    obtain ⟨k, hkn, huk⟩ := exists_grid_interval hτ (hτ0 ▸ hu.1) (hτn ▸ hu.2)
    have hsum {F : Type} [AddCommMonoid F] (f : ℕ → F) :
        ∑ l ∈ range n, (Set.Ioc (τ l) (τ (l + 1))).indicator (fun _ ↦ f l) u = f k := by
      rw [Finset.sum_eq_single k (fun l hl hlk ↦ by
          simp [Set.disjoint_right.mp (hdisj hlk (Finset.mem_range.mp hl) hkn) huk])
        (fun h ↦ absurd (Finset.mem_range.mpr hkn) h)]; simp [huk]
    exact ⟨k, hkn, huk, hsum (fun l ↦ Yg l ω), hsum (fun l ↦ a (Yg l ω)),
      Matrix.ext fun i j ↦ by
        simp only [B_Y, Matrix.of_apply, simpleHolding_def]; exact hsum (fun l ↦ b (Yg l ω) i j)⟩
  have hX_prod_lp (s : ℝ≥0) (hs : s ≤ T) :
      MemLp (Function.uncurry X) (ENNReal.ofReal p) ((timeMeasure s).prod P) := by
    have haem := (hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont s).aestronglyMeasurable
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top haem,
      ENNReal.toReal_ofReal hp0.le]
    have hae_u : ∀ᵐ u ∂(timeMeasure s), ∫⁻ ω, ‖X u ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal M_X := by
      rw [show timeMeasure s = nnvolume.restrict (Set.Ioc 0 s) by
        rw [timeMeasure_def, nnvolume_def]]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have ⟨hXu_lp, hXu_le⟩ := hX_bdd u (hu.2.trans hs)
      rw [lintegral_enorm_rpow_eq_ofReal hp0 hXu_lp]; exact ENNReal.ofReal_le_ofReal hXu_le
    calc ∫⁻ z, ‖Function.uncurry X z‖ₑ ^ p ∂((timeMeasure s).prod P)
        = ∫⁻ u, (∫⁻ ω, ‖X u ω‖ₑ ^ p ∂P) ∂(timeMeasure s) :=
          lintegral_prod _ (haem.eNorm.pow_const p)
      _ ≤ ∫⁻ _, ENNReal.ofReal M_X ∂(timeMeasure s) := lintegral_mono_ae hae_u
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top)
  have hZ_grid_lp (s : ℝ≥0) :
      MemLp (Function.uncurry Z_grid) (ENNReal.ofReal p) ((timeMeasure s).prod P) :=
    memLp_sum_indicator_prod_Ioc (τ := τ) (n := n) (s := s) hp0 hYg_lp
  have hA_Y_lp (s : ℝ≥0) :
      MemLp (Function.uncurry A_Y) (ENNReal.ofReal p) ((timeMeasure s).prod P) :=
    memLp_sum_indicator_prod_Ioc (τ := τ) (n := n) (s := s) hp0 haYg_lp
  have hB_Y_lp (s : ℝ≥0) :
      MemLp (Function.uncurry B_Y) (ENNReal.ofReal p) ((timeMeasure s).prod P) := by
    refine (memLp_sum_indicator_prod_Ioc (τ := τ) (n := n) (s := s) hp0 hbYg_lp).ae_eq
      (.of_forall fun ⟨u, ω⟩ ↦ Matrix.ext fun i j ↦ ?_)
    simp only [Function.uncurry_apply_pair, B_Y, Yg, Matrix.of_apply, simpleHolding_def,
      Matrix.sum_apply]
    exact sum_congr rfl fun k _ ↦ by by_cases hu : u ∈ Set.Ioc (τ k) (τ (k + 1)) <;> simp [hu]
  -- Running supremum `φ` on `[0, T]`
  let M_Y : ℝ := (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ))
  have hY_le_MY (s : ℝ≥0) (hs : s ≤ T) : ∫ ω, ‖Y s ω‖ ^ p ∂P ≤ M_Y :=
    (integral_rpow_norm_matrixEulerCont_le ha_meas hb_meas hCa hCb ha_growth hb_growth
      hτ hW hW_cont hX₀_meas hp hX₀_lp hs).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hB_nn)) hA_nn)
  have hXY_le_M (s : ℝ≥0) (hs : s ≤ T) :
      ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P ≤ 2 ^ (p - 1) * (M_X + M_Y) := by
    have hle := integral_rpow_add_le hp1 (hX_bdd s hs).1 (memLp_matrixEulerCont ha_meas hb_meas
      ha_growth hb_growth hτ hW hW_cont hX₀_meas hp hX₀_lp s).neg
    simp only [← sub_eq_add_neg, Pi.neg_apply, norm_neg] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hX_bdd s hs).2 (hY_le_MY s hs)) (Real.rpow_nonneg (by norm_num) _))
  let φ : ℝ → ℝ := fun r ↦
    sSup ((fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P) '' Set.Icc 0 r.toNNReal)
  have hImg_ne (r : ℝ) :
      ((fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P) '' Set.Icc 0 r.toNNReal).Nonempty :=
    ⟨∫ ω, ‖X 0 ω - Y 0 ω‖ ^ p ∂P, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hImg_bdd (r : ℝ) (hr : r ≤ (T : ℝ)) :
      BddAbove ((fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P) '' Set.Icc 0 r.toNNReal) :=
    ⟨2 ^ (p - 1) * (M_X + M_Y), fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ hXY_le_M s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr))⟩
  have hle_φ (s : ℝ≥0) {r : ℝ} (hsr : s ≤ r.toNNReal) (hr : r ≤ (T : ℝ)) :
      ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P ≤ φ r :=
    le_csSup (hImg_bdd r hr) ⟨s, ⟨zero_le, hsr⟩, rfl⟩
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) (T : ℝ)) := fun r₁ _ r₂ hr₂ h12 ↦
    csSup_le_csSup (hImg_bdd r₂ hr₂.2) (hImg_ne r₁)
      (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal h12)))
  have hφ_bdd : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ 2 ^ (p - 1) * (M_X + M_Y) := fun r hr ↦
    csSup_le (hImg_ne r) fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ hXY_le_M s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  -- Core integral inequality at any `s ≤ T`
  have hdiff_bound (s : ℝ≥0) (hs : s ≤ T) :
      ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P ≤ K * (T : ℝ) * E + K * ∫ u in (0 : ℝ)..(s : ℝ), φ u := by
    let μ := (timeMeasure s).prod P
    have haX_lp := memLp_comp_linear_growth' (f := a)
      (ha_cont.comp_aestronglyMeasurable (hX_prod_lp s hs).aestronglyMeasurable)
      ha_growth (hX_prod_lp s hs)
    have hbX_lp := memLp_comp_linear_growth' (f := b)
      (hb_cont.comp_aestronglyMeasurable (hX_prod_lp s hs).aestronglyMeasurable)
      hb_growth (hX_prod_lp s hs)
    let Φ_a : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun u ω ↦ a (X u ω) - A_Y u ω
    let Φ_b : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ := fun u ω ↦ b (X u ω) - B_Y u ω
    have hΦa_lp : MemLp (Function.uncurry Φ_a) (ENNReal.ofReal p) μ := haX_lp.sub (hA_Y_lp s)
    have hΦb_lp : MemLp (Function.uncurry Φ_b) (ENNReal.ofReal p) μ := hbX_lp.sub (hB_Y_lp s)
    have hBY_bi (i : Fin d) (j : Fin m) : BrownianIntegrable ℱ P (fun u ω ↦ B_Y u ω i j) :=
      brownianIntegrable_simpleHolding
        (fun k hk ↦ (continuous_matrix_entry i j).comp_stronglyMeasurable (hbYg_sm k hk))
        (fun k hk ↦ (memLp_entry_of_memLp_matrix'' (hbYg_lp k hk) i j).mono_exponent hp2_le)
    have hΦb_bi (i : Fin d) (j : Fin m) : BrownianIntegrable ℱ P (fun u ω ↦ Φ_b u ω i j) :=
      (by simpa [matrixColVec_apply] using hX.brownianIntegrable_diff j i :
        BrownianIntegrable ℱ P (fun u ω ↦ b (X u ω) i j)).sub (hBY_bi i j)
    let D_s : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ u in Set.Ioc 0 s, Φ_a u ω ∂nnvolume
    let S_s : Ω → EuclideanSpace ℝ (Fin d) := vecItoIntegral hW Φ_b s
    have htm : nnvolume.restrict (Set.Ioc 0 s) = timeMeasure s := by
      rw [timeMeasure_def, nnvolume_def]
    have hae_decomp : (fun ω ↦ X s ω - Y s ω) =ᵐ[P] fun ω ↦ D_s ω + S_s ω := by
      have hX_ae : ∀ᵐ ω ∂P, ∀ i : Fin d, (X s ω).ofLp i = (X₀ ω).ofLp i +
          (∫ u in Set.Ioc 0 s, (a (X u ω)).ofLp i ∂nnvolume) +
          ∑ j : Fin m, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun u ω' ↦ b (X u ω') i j) s ω :=
        ae_all_iff.mpr fun i ↦ ((hX i).ae_eq s).mono fun ω hω ↦ by
          simpa [matrixColVec_apply] using hω
      have hsg_ae : ∀ᵐ ω ∂P, ∀ (i : Fin d) (j : Fin m),
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦ B_Y u ω' i j) s ω =
            simpleGains τ n (fun k ω' ↦ b (Yg k ω') i j) (W j) s ω :=
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
          ((hW.coord_isFilteredPreBrownianReal j).itoIntegral_simpleHolding_indist (hW_cont j) hτ
            (fun k hk ↦ (continuous_matrix_entry i j).comp_stronglyMeasurable (hbYg_sm k hk))
            (fun k hk ↦ (memLp_entry_of_memLp_matrix'' (hbYg_lp k hk) i j).mono_exponent
              hp2_le)).mono fun ω hω ↦ hω s
      have hsub_ae : ∀ᵐ ω ∂P, ∀ (i : Fin d) (j : Fin m),
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦ Φ_b u ω' i j) s ω =
            (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦ b (X u ω') i j) s ω -
            (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦ B_Y u ω' i j) s ω :=
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
          ((hW.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hW_cont j)
            (by simpa [matrixColVec_apply] using hX.brownianIntegrable_diff j i)
            (hBY_bi i j)).mono fun ω hω ↦ hω s
      filter_upwards [hX_ae, hsg_ae, hsub_ae, (haX_lp.integrable hp1_le).prod_left_ae,
        ((hA_Y_lp s).integrable hp1_le).prod_left_ae] with ω hXω hsgω hsubω haXω hAYω
      ext i
      have hAY_eval : ∫ u in Set.Ioc 0 s, (A_Y u ω).ofLp i ∂nnvolume =
          ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (a (Yg k ω)).ofLp i := by
        have hpt (u : ℝ≥0) : (A_Y u ω).ofLp i = ∑ k ∈ range n,
            (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ (a (Yg k ω)).ofLp i) u := by
          simp only [A_Y, WithLp.ofLp_sum, Finset.sum_apply]
          exact sum_congr rfl fun k _ ↦ by by_cases hu : u ∈ Set.Ioc (τ k) (τ (k + 1)) <;> simp [hu]
        simp_rw [hpt, htm]
        rw [integral_finsetSum (range n) fun k _ ↦ (integrable_const _).indicator measurableSet_Ioc]
        refine sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hstep : τ k ≤ τ (k + 1) := hτ hk'.le (Nat.succ_le_of_lt hk') (Nat.le_succ k)
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, timeMeasure_Ioc_real']
        congr 1
        rcases le_total s (τ k) with hsk | hks
        · have hsk1 : s ≤ τ (k + 1) := hsk.trans hstep
          rw [min_eq_left (NNReal.coe_le_coe.mpr hsk1),
            max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hsk)),
            min_eq_right (NNReal.coe_le_coe.mpr hsk1),
            min_eq_right (NNReal.coe_le_coe.mpr hsk), sub_self]
        · rw [min_eq_left (NNReal.coe_le_coe.mpr hks), min_comm (s : ℝ) (τ (k + 1) : ℝ),
            max_eq_right (sub_nonneg.mpr
              (le_min (NNReal.coe_le_coe.mpr hstep) (NNReal.coe_le_coe.mpr hks)))]
      have hD_coord : (D_s ω).ofLp i =
          (∫ u in Set.Ioc 0 s, (a (X u ω)).ofLp i ∂nnvolume) -
            ∫ u in Set.Ioc 0 s, (A_Y u ω).ofLp i ∂nnvolume := by
        dsimp only [D_s, Φ_a]; rw [htm]
        simpa [PiLp.proj_apply] using
          ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (haXω.sub hAYω)).symm.trans
            (integral_sub ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp haXω)
              ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hAYω))
      have hS_coord : (S_s ω).ofLp i =
          (∑ j : Fin m, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun u ω' ↦ b (X u ω') i j) s ω) -
          (∑ j : Fin m, simpleGains τ n (fun k ω' ↦ b (Yg k ω') i j) (W j) s ω) := by
        simp only [S_s, vecItoIntegral_apply, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by rw [hsubω i j, hsgω i j]
      have hY_coord : (Y s ω).ofLp i = (X₀ ω).ofLp i +
          (∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * (a (Yg k ω)).ofLp i) +
          ∑ j : Fin m, simpleGains τ n (fun k ω' ↦ b (Yg k ω') i j) (W j) s ω := by
        simp [Y, Yg, matrixEulerCont_apply, vecSimpleGains_apply]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply]
      rw [hXω i, hY_coord, hD_coord, hAY_eval, hS_coord]; ring
    have hXZ_pow_int := integrable_rpow_norm_of_memLp hp0 ((hX_prod_lp s hs).sub (hZ_grid_lp s))
    have hΦa_pow_int := integrable_rpow_norm_of_memLp hp0 hΦa_lp
    have hΦb_pow_int := integrable_rpow_norm_of_memLp hp0 hΦb_lp
    have hae_lip_prod : ∀ᵐ z ∂μ,
        ‖Φ_a z.1 z.2‖ ^ p ≤ L_a ^ p * ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p ∧
        ‖Φ_b z.1 z.2‖ ^ p ≤ L_b ^ p * ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p := by
      have hIoc : ∀ᵐ u ∂(timeMeasure s), u ∈ Set.Ioc 0 T := by
        rw [← htm]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact ⟨hu.1, hu.2.trans hs⟩
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hIoc] with ⟨u, ω⟩ hu
      obtain ⟨_, _, _, hZ, hA, hB⟩ := hgrid_eval hu ω
      dsimp only [Φ_a, Φ_b]; rw [hZ, hA, hB]
      exact ⟨(Real.rpow_le_rpow (norm_nonneg _) (ha_lip _ _) hp0.le).trans_eq
          (Real.mul_rpow hLa (norm_nonneg _)),
        (Real.rpow_le_rpow (norm_nonneg _) (hb_lip _ _) hp0.le).trans_eq
          (Real.mul_rpow hLb (norm_nonneg _))⟩
    have hD_pow_le_ae : ∀ᵐ ω ∂P,
        ‖D_s ω‖ ^ p ≤ (T : ℝ) ^ (p - 1) * ∫ u in Set.Ioc 0 s, ‖Φ_a u ω‖ ^ p ∂nnvolume := by
      filter_upwards [(hΦa_lp.integrable hp1_le).prod_left_ae, hΦa_pow_int.prod_left_ae]
        with ω hω_int hω_pow
      exact (rpow_integral_norm_le hp hω_int hω_pow).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow s.coe_nonneg (NNReal.coe_le_coe.mpr hs) (by linarith))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    have hD_sec_int : Integrable (fun ω ↦ ∫ u in Set.Ioc 0 s, ‖Φ_a u ω‖ ^ p ∂nnvolume) P :=
      hΦa_pow_int.integral_prod_right.congr
        (.of_forall fun _ ↦ by dsimp only [Function.uncurry]; rw [htm])
    have hS_lp : MemLp S_s (ENNReal.ofReal p) P :=
      memLp_vecItoIntegral hW hW_cont hΦb_bi s hp hΦb_lp
    have hdiff_lp : MemLp (fun ω ↦ X s ω - Y s ω) (ENNReal.ofReal p) P :=
      (hX_bdd s hs).1.sub (memLp_matrixEulerCont ha_meas hb_meas ha_growth hb_growth
        hτ hW hW_cont hX₀_meas hp hX₀_lp s)
    have hD_pow_int : Integrable (fun ω ↦ ‖D_s ω‖ ^ p) P :=
      (hD_sec_int.const_mul ((T : ℝ) ^ (p - 1))).mono'
        (((hdiff_lp.sub hS_lp).aestronglyMeasurable.congr (hae_decomp.mono fun ω hω ↦ by
          simp only [Pi.sub_apply] at hω ⊢; rw [hω]; abel)).norm.aemeasurable.pow_const
          p).aestronglyMeasurable
        (hD_pow_le_ae.mono fun ω hω ↦ by
          rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)])
    have hD_int_le : ∫ ω, ‖D_s ω‖ ^ p ∂P ≤
        (T : ℝ) ^ (p - 1) * L_a ^ p * ∫ z, ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p ∂μ := by
      have h1 : ∫ ω, ‖D_s ω‖ ^ p ∂P ≤ (T : ℝ) ^ (p - 1) * ∫ z, ‖Φ_a z.1 z.2‖ ^ p ∂μ :=
        (integral_mono_ae hD_pow_int (hD_sec_int.const_mul ((T : ℝ) ^ (p - 1)))
          hD_pow_le_ae).trans_eq (by
            rw [integral_const_mul]; congr 1
            simpa [htm] using (integral_prod_symm (fun z : ℝ≥0 × Ω ↦ ‖Φ_a z.1 z.2‖ ^ p)
              hΦa_pow_int).symm)
      exact h1.trans ((mul_le_mul_of_nonneg_left (integral_mono_ae hΦa_pow_int
        (hXZ_pow_int.const_mul (L_a ^ p)) (hae_lip_prod.mono fun _ h ↦ h.1))
        (Real.rpow_nonneg T.coe_nonneg _)).trans_eq (by
          simp only [Function.uncurry, Pi.sub_apply]; rw [integral_const_mul, mul_assoc]))
    have hS_int_le : ∫ ω, ‖S_s ω‖ ^ p ∂P ≤
        multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p *
          ∫ z, ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p ∂μ :=
      ((integral_rpow_norm_vecItoIntegral_le hW hW_cont hΦb_bi s hp hΦb_lp).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow s.coe_nonneg (NNReal.coe_le_coe.mpr hs) (by linarith)) hbdg_nn)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))).trans
        ((mul_le_mul_of_nonneg_left (integral_mono_ae hΦb_pow_int
          (hXZ_pow_int.const_mul (L_b ^ p)) (hae_lip_prod.mono fun _ h ↦ h.2))
          (mul_nonneg hbdg_nn (Real.rpow_nonneg T.coe_nonneg _))).trans_eq (by
            simp only [Function.uncurry, Pi.sub_apply]; rw [integral_const_mul]; ring))
    have hXZ_le : ∫ z, ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p ∂μ ≤
        2 ^ (p - 1) * ((T : ℝ) * E + ∫ u in (0 : ℝ)..(s : ℝ), φ u) := by
      rw [integral_prod (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p) hXZ_pow_int]
      have hsec_le : ∀ᵐ u ∂(timeMeasure s),
          ∫ ω, ‖X u ω - Z_grid u ω‖ ^ p ∂P ≤ 2 ^ (p - 1) * (E + φ (u : ℝ)) := by
        rw [← htm]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have huT : u ≤ T := hu.2.trans hs
        obtain ⟨k, hkn, huk⟩ := exists_grid_interval hτ (hτ0 ▸ hu.1) (hτn ▸ huT)
        have hZ_all (ω : Ω) : Z_grid u ω = Yg k ω := by
          obtain ⟨k', hkn', huk', hZ', _, _⟩ := hgrid_eval ⟨hu.1, huT⟩ ω
          have hkk' : k' = k := by
            by_contra hne; exact Set.disjoint_left.mp (hdisj hne hkn' hkn) huk' huk
          simpa [hkk'] using hZ'
        have hYu_lp := memLp_matrixEulerCont ha_meas hb_meas ha_growth hb_growth
          hτ hW hW_cont hX₀_meas hp hX₀_lp u
        rw [show (fun ω ↦ ‖X u ω - Z_grid u ω‖ ^ p) =
            fun ω ↦ ‖(Y u ω - Yg k ω) + (X u ω - Y u ω)‖ ^ p from funext fun ω ↦ by
          rw [hZ_all ω, show (Y u ω - Yg k ω) + (X u ω - Y u ω) = X u ω - Yg k ω by abel]]
        exact (integral_rpow_add_le hp1 (hYu_lp.sub (hYg_lp k hkn))
          ((hX_bdd u huT).1.sub hYu_lp)).trans (mul_le_mul_of_nonneg_left (add_le_add
            (integral_rpow_norm_matrixEulerCont_sub_grid_le ha_meas hb_meas hCa hCb ha_growth
              hb_growth hτ hW hW_cont hX₀_meas hp hX₀_lp hkn huk.1.le huk.2
              (hτn ▸ hτ (Nat.succ_le_of_lt hkn) (Set.mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hkn))
              hh_nn ((sub_le_sub_right (NNReal.coe_le_coe.mpr huk.2) (τ k : ℝ)).trans
                (hmesh k hkn)))
            (hle_φ u (by rw [Real.toNNReal_coe]) (NNReal.coe_le_coe.mpr huT)))
          (Real.rpow_nonneg (by norm_num) _))
      have hφ_int_on : Integrable (fun u : ℝ≥0 ↦ φ (u : ℝ)) (timeMeasure s) := by
        have hint_real : IntegrableOn φ (Set.Ioc (0 : ℝ) (s : ℝ)) volume :=
          ((Set.uIcc_of_le s.coe_nonneg ▸ hφ_mono.mono
            (fun r (hr : r ∈ Set.Icc (0 : ℝ) (s : ℝ)) ↦
              ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hs)⟩)).intervalIntegrable).1
        rw [← htm, ← IntegrableOn, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (s : ℝ) = Set.Ioc 0 s
            by ext u; simp [Set.mem_Ioc],
          show (fun u : ℝ≥0 ↦ φ (u : ℝ)) = φ ∘ ((↑) : ℝ≥0 → ℝ) from rfl,
          ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff,
          map_coe_nnvolume, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (s : ℝ)) ↦ hr.1.le]
        exact hint_real
      have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
      have hXZ_mid : ∫ u, (∫ ω, ‖X u ω - Z_grid u ω‖ ^ p ∂P) ∂(timeMeasure s) ≤
          2 ^ (p - 1) * ((s : ℝ) * E + ∫ u in Set.Ioc 0 s, φ (u : ℝ) ∂nnvolume) :=
        (integral_mono_ae hXZ_pow_int.integral_prod_left
          (((integrable_const E).add hφ_int_on).const_mul (2 ^ (p - 1))) hsec_le).trans_eq (by
            rw [integral_const_mul]; simp only [Pi.add_apply]
            rw [integral_add (integrable_const E) hφ_int_on, integral_const, Measure.real,
              timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul, htm])
      exact hXZ_mid.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hs) hE_nn) (by
          rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral']
          exact le_of_eq (intervalIntegral.integral_congr fun r hr ↦ by
            rw [Set.uIcc_of_le s.coe_nonneg] at hr; rw [Real.coe_toNNReal r hr.1])))
        (Real.rpow_nonneg (by norm_num) _))
    have h4 : (2 : ℝ) ^ (p - 1) * 2 ^ (p - 1) = 4 ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hS_int := integrable_rpow_norm_of_memLp hp0 hS_lp
    have h2_le : ∫ ω, ‖X s ω - Y s ω‖ ^ p ∂P ≤
        2 ^ (p - 1) * ((∫ ω, ‖D_s ω‖ ^ p ∂P) + ∫ ω, ‖S_s ω‖ ^ p ∂P) :=
      (integral_mono_ae (integrable_rpow_norm_of_memLp hp0 hdiff_lp)
        ((hD_pow_int.add hS_int).const_mul (2 ^ (p - 1))) (hae_decomp.mono fun ω hω ↦ by
          dsimp only at hω ⊢; rw [hω]
          exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
            (rpow_add_two_le (norm_nonneg _) (norm_nonneg _) hp1))).trans_eq
        (by rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hD_pow_int hS_int])
    have hDS_le : 2 ^ (p - 1) * ((∫ ω, ‖D_s ω‖ ^ p ∂P) + ∫ ω, ‖S_s ω‖ ^ p ∂P) ≤
        2 ^ (p - 1) * ((T : ℝ) ^ (p - 1) * L_a ^ p +
          multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) *
          ∫ z, ‖X z.1 z.2 - Z_grid z.1 z.2‖ ^ p ∂μ :=
      (mul_le_mul_of_nonneg_left (add_le_add hD_int_le hS_int_le)
        (Real.rpow_nonneg (by norm_num) _)).trans_eq (by ring)
    exact (h2_le.trans (hDS_le.trans (mul_le_mul_of_nonneg_left hXZ_le (by positivity)))).trans_eq
      (by dsimp only [K]; rw [← h4]; ring)
  have hφ_nn : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ φ r := fun r hr ↦
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p).trans (hle_φ 0 zero_le hr.2)
  have hφ_le : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ K * (T : ℝ) * E + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    refine csSup_le (hImg_ne r) fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ?_
    have hsr : (s : ℝ) ≤ r := by
      have := NNReal.coe_le_coe.mpr hs.2; rwa [Real.coe_toNNReal r hr.1] at this
    have hφ_int_on : IntegrableOn φ (Set.Ioc 0 r) volume :=
      ((Set.uIcc_of_le hr.1 ▸ hφ_mono.mono
        (fun u (hu : u ∈ Set.Icc (0 : ℝ) r) ↦ ⟨hu.1, hu.2.trans hr.2⟩)).intervalIntegrable).1
    have hint_le : ∫ u in (0 : ℝ)..(s : ℝ), φ u ≤ ∫ u in (0 : ℝ)..r, φ u := by
      rw [intervalIntegral.integral_of_le s.coe_nonneg, intervalIntegral.integral_of_le hr.1]
      refine setIntegral_mono_set hφ_int_on ?_ (.of_forall (Set.Ioc_subset_Ioc_right hsr))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hφ_nn u ⟨hu.1.le, hu.2.trans hr.2⟩
    exact (hdiff_bound s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr.2))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le hK_nn))
  exact (hle_φ t (by rw [Real.toNNReal_coe]) (NNReal.coe_le_coe.mpr ht)).trans
    (le_mul_exp_of_monotoneOn_le_add_mul_integral hK_nn hφ_mono hφ_bdd hφ_le
      (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩)

private lemma memLp_and_integral_rpow_norm_isMultidimItoSDESolution_le
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) {t : ℝ≥0} (ht : t ≤ T) :
    let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
    MemLp (X t) (ENNReal.ofReal p) P ∧
      ∫ ω, ‖X t ω‖ ^ p ∂P ≤
        (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (t : ℝ)) := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have ha_meas := (continuous_of_norm_lip hLa ha_lip).measurable
  have hb_meas := measurable_of_continuous_matrix (continuous_of_norm_lip hLb hb_lip)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) (T : ℝ))
    (hX.isVectorMultiItoProcess.continuous_integral_norm_sq hW_cont).continuousOn
  have hX_bdd2 : ∀ s ≤ T, MemLp (X s) (ENNReal.ofReal 2) P ∧ ∫ ω, ‖X s ω‖ ^ (2 : ℝ) ∂P ≤ M₂ :=
    fun s hs ↦ ⟨by simpa using hX.memLp s, by
      have hle := hM₂ (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), Real.toNNReal_coe] at hle
      simpa [Real.rpow_two] using hle⟩
  have hX₀_lp2 := hX₀_lp.mono_exponent (ENNReal.ofReal_le_ofReal hp)
  let YN (N : ℕ) := matrixEulerCont a b (multidimUniformMesh T (N + 1)) (N + 1) W X₀
  have hX₀_mesh (N : ℕ) : StronglyMeasurable[ℱ (multidimUniformMesh T (N + 1) 0)] X₀ := by
    rw [multidimUniformMesh_zero]; exact hX.stronglyMeasurable_init
  have hYN_err (N : ℕ) := integral_rpow_norm_sub_matrixEulerCont_le_of_bdd
    (h := (T : ℝ) / ((N + 1 : ℕ) : ℝ)) hLa hLb hCa hCb ha_lip hb_lip ha_growth hb_growth
    ((monotone_multidimUniformMesh T (N + 1)).monotoneOn _)
    (multidimUniformMesh_zero T (N + 1)) (multidimUniformMesh_last T (Nat.succ_ne_zero N))
    (div_nonneg T.coe_nonneg (Nat.cast_nonneg (N + 1)))
    (fun k _ ↦ multidimUniformMesh_step_le T (N + 1) k) hW hW_cont hX le_rfl hX₀_lp2 hX_bdd2 ht
  have h_hN_tendsto : Tendsto (fun N : ℕ ↦ (T : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1))).const_mul (T : ℝ)
  have herr_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, ‖X t ω - YN N t ω‖ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    let B₂ := multidimEulerMomentRate d m 2 (T : ℝ) C_a C_b
    let K₂ := (4 : ℝ) ^ ((2 : ℝ) - 1) * ((T : ℝ) ^ ((2 : ℝ) - 1) * L_a ^ (2 : ℝ) +
      multidimBdgConst d m 2 * (T : ℝ) ^ ((2 : ℝ) / 2 - 1) * L_b ^ (2 : ℝ))
    let M₂' := 1 + (3 ^ ((2 : ℝ) - 1) * (∫ ω, ‖X₀ ω‖ ^ (2 : ℝ) ∂P) + B₂ * (T : ℝ)) *
      Real.exp (B₂ * (T : ℝ))
    have hsq : Tendsto (fun N : ℕ ↦ ((T : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (2 : ℝ)) atTop (𝓝 0) := by
      simpa [Real.rpow_two] using h_hN_tendsto.pow 2
    have hlin : Tendsto (fun N : ℕ ↦ ((T : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 2)) atTop (𝓝 0) :=
      by simpa [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using h_hN_tendsto
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hYN_err (by
        simpa [B₂, K₂, M₂', mul_zero, add_zero] using
          ((((hsq.const_mul (C_a ^ (2 : ℝ) * 2 ^ ((2 : ℝ) - 1))).add
            (hlin.const_mul (multidimBdgConst d m 2 * C_b ^ (2 : ℝ) * 2 ^ ((2 : ℝ) - 1)))).const_mul
            ((2 : ℝ) ^ ((2 : ℝ) - 1))).mul_const M₂').const_mul (K₂ * (T : ℝ)) |>.mul_const
            (Real.exp (K₂ * (t : ℝ))))
  have heLp_tendsto : Tendsto (fun N : ℕ ↦ eLpNorm (YN N t - X t) 2 P) atTop (𝓝 0) := by
    have heq (N : ℕ) : eLpNorm (YN N t - X t) 2 P =
        (ENNReal.ofReal (∫ ω, ‖X t ω - YN N t ω‖ ^ (2 : ℝ) ∂P)) ^ ((1 : ℝ) / 2) := by
      have hYN_lp2 : MemLp (YN N t) (ENNReal.ofReal 2) P :=
        memLp_matrixEulerCont ha_meas hb_meas ha_growth hb_growth
          ((monotone_multidimUniformMesh T (N + 1)).monotoneOn _) hW hW_cont (hX₀_mesh N)
          le_rfl hX₀_lp2 t
      have hdiff_lp2 : MemLp (YN N t - X t) (ENNReal.ofReal 2) P :=
        hYN_lp2.sub (by simpa using hX.memLp t)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hdiff_lp2.aestronglyMeasurable, ENNReal.toReal_ofNat,
        lintegral_enorm_rpow_eq_ofReal (by norm_num) hdiff_lp2]
      congr 2; exact integral_congr_ae (.of_forall fun ω ↦ by simp [norm_sub_rev])
    simp_rw [heq]
    simpa [Function.comp_def, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto (0 : ℝ≥0∞)).comp
        (by simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp herr_tendsto)
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp_tendsto).exists_seq_tendsto_ae
  let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
  let R : ℝ := (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (t : ℝ))
  have hB_nn := multidimEulerMomentRate_nonneg d m (by linarith) T.coe_nonneg hCa hCb
  have hR_nn : 0 ≤ R := mul_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) (mul_nonneg hB_nn T.coe_nonneg))
    (Real.exp_pos _).le
  have hYN_lp (k : ℕ) : MemLp (YN (ns k) t) (ENNReal.ofReal p) P :=
    memLp_matrixEulerCont ha_meas hb_meas ha_growth hb_growth
      ((monotone_multidimUniformMesh T (ns k + 1)).monotoneOn _) hW hW_cont
      (hX₀_mesh (ns k)) hp hX₀_lp t
  have hfatou : ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal R :=
    ((lintegral_congr_ae (hns_ae.mono fun ω hω ↦
      ((ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hω)).liminf_eq.symm)).trans_le
      (lintegral_liminf_le' fun k ↦ (hYN_lp k).aestronglyMeasurable.eNorm.pow_const p)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply]; rw [lintegral_enorm_rpow_eq_ofReal hp0 (hYN_lp k)]
        exact ENNReal.ofReal_le_ofReal (integral_rpow_norm_matrixEulerCont_le ha_meas hb_meas
          hCa hCb ha_growth hb_growth ((monotone_multidimUniformMesh T (ns k + 1)).monotoneOn _)
          hW hW_cont (hX₀_mesh (ns k)) hp hX₀_lp ht)).frequently)
  have hXt_lp : MemLp (X t) (ENNReal.ofReal p) P := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      (hX.memLp t).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hXt_lp, (ENNReal.ofReal_le_ofReal_iff hR_nn).mp
    (by rwa [← lintegral_enorm_rpow_eq_ofReal hp0 hXt_lp])⟩

/-- **Uniform $L^p$ integrability (`2 ≤ p`) for strong solutions of globally Lipschitz
multidimensional Itô SDEs**: if `X₀ ∈ L^p(P)` and `a, b` are globally Lipschitz with linear
growth, then `X t ∈ L^p(P)` for every `t ≤ T`. -/
theorem memLp_isMultidimItoSDESolution (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (X t) (ENNReal.ofReal p) P :=
  (memLp_and_integral_rpow_norm_isMultidimItoSDESolution_le hW hW_cont hLa hLb hCa hCb
    ha_lip hb_lip ha_growth hb_growth hX hp hX₀_lp ht).1

/-- **Uniform $L^p$ moment bound (`2 ≤ p`) for strong solutions of globally Lipschitz
multidimensional Itô SDEs**, inherited from the Euler–Maruyama uniform moment bound by
Fatou's lemma along an a.e.-convergent subsequence. -/
theorem integral_rpow_norm_isMultidimItoSDESolution_le (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) {t : ℝ≥0} (ht : t ≤ T) :
    let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
    ∫ ω, ‖X t ω‖ ^ p ∂P ≤
      (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (t : ℝ)) :=
  (memLp_and_integral_rpow_norm_isMultidimItoSDESolution_le hW hW_cont hLa hLb hCa hCb
    ha_lip hb_lip ha_growth hb_growth hX hp hX₀_lp ht).2

end SolutionMomentsCore

end SolutionMoments

/-! ### 3. Explicit Error Constants, Strong $L^p$ Convergence, and Deterministic ODE Rate -/

section StrongConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Explicit constant in the strong $L^p$ error bound for the multidimensional Euler–Maruyama
scheme on a uniform mesh, depending only on `(d, m, p, T, L_a, L_b, C_a, C_b, M₀)`. -/
def multidimEulerErrorConst (d m : ℕ) (p T L_a L_b C_a C_b M₀ : ℝ) : ℝ :=
  let B := multidimEulerMomentRate d m p T C_a C_b
  let K := 4 ^ (p - 1) *
    (T ^ (p - 1) * L_a ^ p + multidimBdgConst d m p * T ^ (p / 2 - 1) * L_b ^ p)
  K * T * (2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * T ^ p +
      multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * T ^ (p / 2)) *
    (1 + (3 ^ (p - 1) * M₀ + B * T) * Real.exp (B * T))) * Real.exp (K * T)

/-- Definitional expansion of `multidimEulerErrorConst`. -/
theorem multidimEulerErrorConst_def (d m : ℕ) (p T L_a L_b C_a C_b M₀ : ℝ) :
    multidimEulerErrorConst d m p T L_a L_b C_a C_b M₀ =
      let B := multidimEulerMomentRate d m p T C_a C_b
      let K := 4 ^ (p - 1) *
        (T ^ (p - 1) * L_a ^ p + multidimBdgConst d m p * T ^ (p / 2 - 1) * L_b ^ p)
      K * T * (2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * T ^ p +
          multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * T ^ (p / 2)) *
        (1 + (3 ^ (p - 1) * M₀ + B * T) * Real.exp (B * T))) * Real.exp (K * T) := by rfl

/-- Nonnegativity of `multidimEulerErrorConst` for `1 < p` and nonnegative parameters. -/
theorem multidimEulerErrorConst_nonneg (d m : ℕ) {p T L_a L_b C_a C_b M₀ : ℝ}
    (hp : 1 < p) (hT : 0 ≤ T) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b) (hM₀ : 0 ≤ M₀) :
    0 ≤ multidimEulerErrorConst d m p T L_a L_b C_a C_b M₀ := by
  rw [multidimEulerErrorConst_def]
  have hB : 0 ≤ multidimEulerMomentRate d m p T C_a C_b :=
    multidimEulerMomentRate_nonneg d m hp hT hCa hCb
  have hbdg : 0 ≤ multidimBdgConst d m p := (multidimBdgConst_pos d m hp).le
  positivity

section StrongConvergenceBounds

variable {d m n : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
  {L_a L_b C_a C_b p : ℝ} {T : ℝ≥0}

/-- **General-mesh strong $L^p$ error bound (`2 ≤ p`)** separating the drift contribution $O(h^p)$
and the diffusion contribution $O(C_b^p h^{p/2})$ on any monotone partition `τ` of `[0, T]` with
maximum step size at most `h`. -/
theorem integral_rpow_norm_isMultidimItoSDESolution_sub_matrixEulerCont_le
    {τ : ℕ → ℝ≥0} {h : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hτ : MonotoneOn τ (Set.Iic n)) (hτ0 : τ 0 = 0) (hτn : τ n = T)
    (hh_nn : 0 ≤ h) (hmesh : ∀ k < n, (τ (k + 1) : ℝ) - (τ k : ℝ) ≤ h)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) {t : ℝ≥0} (ht : t ≤ T) :
    let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
    let K := 4 ^ (p - 1) *
      ((T : ℝ) ^ (p - 1) * L_a ^ p + multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p)
    let E := 2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * h ^ p +
      multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * h ^ (p / 2)) *
      (1 + (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ)))
    ∫ ω, ‖X t ω - matrixEulerCont a b τ n W X₀ t ω‖ ^ p ∂P ≤
      K * (T : ℝ) * E * Real.exp (K * (t : ℝ)) := by
  let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hB_nn := multidimEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hCa hCb
  have hA_nn : 0 ≤ 3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) (mul_nonneg hB_nn T.coe_nonneg)
  refine integral_rpow_norm_sub_matrixEulerCont_le_of_bdd
    (M_X := (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ)))
    hLa hLb hCa hCb ha_lip hb_lip ha_growth hb_growth hτ hτ0 hτn hh_nn hmesh hW hW_cont hX hp
    hX₀_lp (fun s hs ↦ ?_) ht
  have ⟨h1, h2⟩ := memLp_and_integral_rpow_norm_isMultidimItoSDESolution_le hW hW_cont
    hLa hLb hCa hCb ha_lip hb_lip ha_growth hb_growth hX hp hX₀_lp hs
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hB_nn)) hA_nn)⟩

/-- **Strong $L^p$ convergence of the continuous-time multidimensional Euler–Maruyama scheme**
on the uniform mesh `multidimUniformMesh T n` (`0 < n`, `2 ≤ p`), with explicit constant
`multidimEulerErrorConst` and rate $n^{-p/2}$. -/
theorem multidimEuler_strong_lp_bound (hn : 0 < n)
    (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - matrixEulerCont a b (multidimUniformMesh T n) n W X₀ t ω‖ ^ p ∂P ≤
      multidimEulerErrorConst d m p (T : ℝ) L_a L_b C_a C_b (∫ ω, ‖X₀ ω‖ ^ p ∂P) *
        ((n : ℝ) ^ (-(p / 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbase := integral_rpow_norm_isMultidimItoSDESolution_sub_matrixEulerCont_le
    (h := (T : ℝ) / (n : ℝ)) hLa hLb hCa hCb ha_lip hb_lip ha_growth hb_growth
    ((monotone_multidimUniformMesh T n).monotoneOn _) (multidimUniformMesh_zero T n)
    (multidimUniformMesh_last T hn.ne') (div_nonneg T.coe_nonneg hn_pos.le)
    (fun k _ ↦ multidimUniformMesh_step_le T n k) hW hW_cont hX hp hX₀_lp ht
  let B := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
  let K := 4 ^ (p - 1) *
    ((T : ℝ) ^ (p - 1) * L_a ^ p + multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p)
  let M := 1 + (3 ^ (p - 1) * (∫ ω, ‖X₀ ω‖ ^ p ∂P) + B * (T : ℝ)) * Real.exp (B * (T : ℝ))
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hB_nn := multidimEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hCa hCb
  have hbdg_nn := (multidimBdgConst_pos d m hp_gt1).le
  have hM₀_nn : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  have hdiv_p : ((T : ℝ) / (n : ℝ)) ^ p ≤ (T : ℝ) ^ p * (n : ℝ) ^ (-(p / 2)) := by
    rw [Real.div_rpow T.coe_nonneg hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (by linarith)) (Real.rpow_nonneg T.coe_nonneg p)
  have hdiv_p2 : ((T : ℝ) / (n : ℝ)) ^ (p / 2) = (T : ℝ) ^ (p / 2) * (n : ℝ) ^ (-(p / 2)) := by
    rw [Real.div_rpow T.coe_nonneg hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  have hsum_le : C_a ^ p * 2 ^ (p - 1) * ((T : ℝ) / (n : ℝ)) ^ p +
      multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * ((T : ℝ) / (n : ℝ)) ^ (p / 2) ≤
      (C_a ^ p * 2 ^ (p - 1) * (T : ℝ) ^ p +
        multidimBdgConst d m p * C_b ^ p * 2 ^ (p - 1) * (T : ℝ) ^ (p / 2)) *
        (n : ℝ) ^ (-(p / 2)) := by
    rw [hdiv_p2]
    nlinarith [mul_le_mul_of_nonneg_left hdiv_p (mul_nonneg (Real.rpow_nonneg hCa p) h2p_nn)]
  have hE_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_le h2p_nn) hM_nn) (mul_nonneg hK_nn T.coe_nonneg)
  have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK_nn)
  refine hbase.trans ?_; rw [multidimEulerErrorConst_def]
  exact (mul_le_mul hE_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
    (by dsimp only [K, M, B]; ring)

/-- **Strong $L^p$ convergence at the terminal grid point `T`** for the discrete multidimensional
Euler–Maruyama iterate `matrixEulerGrid` on `multidimUniformMesh T n` (`0 < n`, `2 ≤ p`). -/
theorem multidimEuler_strong_lp_grid_bound (hn : 0 < n)
    (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖)) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec (b x) j) X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) :
    ∫ ω, ‖X T ω - matrixEulerGrid a b (multidimUniformMesh T n) W X₀ n ω‖ ^ p ∂P ≤
      multidimEulerErrorConst d m p (T : ℝ) L_a L_b C_a C_b (∫ ω, ‖X₀ ω‖ ^ p ∂P) *
        ((n : ℝ) ^ (-(p / 2))) := by
  simp_rw [matrixEulerGrid_eq_cont_last a b T hn.ne' W X₀]
  exact multidimEuler_strong_lp_bound hn hLa hLb hCa hCb ha_lip hb_lip ha_growth hb_growth
    hW hW_cont hX hp hX₀_lp le_rfl

end StrongConvergenceBounds

/-- Explicit constant in the $O(n^{-p})$ strong $L^p$ error bound for the deterministic
(zero-diffusion) multidimensional Euler scheme on a uniform mesh, depending only on
`(p, T, L_a, C_a, M₀)`. -/
def multidimEulerOdeErrorConst (p T L_a C_a M₀ : ℝ) : ℝ :=
  let B := 6 ^ (p - 1) * (T ^ (p - 1) * C_a ^ p)
  let K := 4 ^ (p - 1) * (T ^ (p - 1) * L_a ^ p)
  K * T * (2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * T ^ p) *
    (1 + (3 ^ (p - 1) * M₀ + B * T) * Real.exp (B * T))) * Real.exp (K * T)

/-- Definitional expansion of `multidimEulerOdeErrorConst`. -/
theorem multidimEulerOdeErrorConst_def (p T L_a C_a M₀ : ℝ) :
    multidimEulerOdeErrorConst p T L_a C_a M₀ =
      let B := 6 ^ (p - 1) * (T ^ (p - 1) * C_a ^ p)
      let K := 4 ^ (p - 1) * (T ^ (p - 1) * L_a ^ p)
      K * T * (2 ^ (p - 1) * (C_a ^ p * 2 ^ (p - 1) * T ^ p) *
        (1 + (3 ^ (p - 1) * M₀ + B * T) * Real.exp (B * T))) * Real.exp (K * T) := by rfl

/-- Nonnegativity of `multidimEulerOdeErrorConst` for nonnegative parameters `T, L_a, C_a, M₀`. -/
theorem multidimEulerOdeErrorConst_nonneg {p T L_a C_a M₀ : ℝ}
    (hT : 0 ≤ T) (hLa : 0 ≤ L_a) (hCa : 0 ≤ C_a) (hM₀ : 0 ≤ M₀) :
    0 ≤ multidimEulerOdeErrorConst p T L_a C_a M₀ := by
  rw [multidimEulerOdeErrorConst_def]; positivity

section OdeConvergenceBounds

variable {d m n : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
  {L_a C_a p : ℝ} {T : ℝ≥0}

/-- **Deterministic (zero-diffusion) $O(n^{-p})$ strong $L^p$ convergence** for the
continuous-time multidimensional Euler scheme on `multidimUniformMesh T n` (`0 < n`, `2 ≤ p`). -/
theorem multidimEuler_ode_lp_bound (hn : 0 < n) (hLa : 0 ≤ L_a) (hCa : 0 ≤ C_a)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) x) j)
      X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - matrixEulerCont a (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
      (multidimUniformMesh T n) n W X₀ t ω‖ ^ p ∂P ≤
      multidimEulerOdeErrorConst p (T : ℝ) L_a C_a (∫ ω, ‖X₀ ω‖ ^ p ∂P) * ((n : ℝ) ^ (-p)) := by
  have hp0 : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase := integral_rpow_norm_isMultidimItoSDESolution_sub_matrixEulerCont_le
    (b := (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ))
    (L_b := 0) (C_b := 0) (h := (T : ℝ) / (n : ℝ)) hLa le_rfl hCa le_rfl ha_lip (by simp)
    ha_growth (by simp) ((monotone_multidimUniformMesh T n).monotoneOn _)
    (multidimUniformMesh_zero T n) (multidimUniformMesh_last T hn.ne')
    (div_nonneg T.coe_nonneg hn_pos.le) (fun k _ ↦ multidimUniformMesh_step_le T n k)
    hW hW_cont hX hp hX₀_lp ht
  have hM₀_nn : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hdiv_p : ((T : ℝ) / (n : ℝ)) ^ p = (T : ℝ) ^ p * (n : ℝ) ^ (-p) := by
    rw [Real.div_rpow T.coe_nonneg hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  have hexp_le := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
      (by positivity : 0 ≤ 4 ^ (p - 1) * ((T : ℝ) ^ (p - 1) * L_a ^ p)))
  simp only [multidimEulerMomentRate_def, Real.zero_rpow hp0.ne', mul_zero, add_zero, zero_mul]
    at hbase
  refine hbase.trans ?_; rw [multidimEulerOdeErrorConst_def, hdiv_p]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)

/-- **Deterministic (zero-diffusion) $O(n^{-p})$ strong $L^p$ convergence at the terminal grid
point `T`** for `matrixEulerGrid` on `multidimUniformMesh T n` (`0 < n`, `2 ≤ p`). -/
theorem multidimEuler_ode_lp_grid_bound (hn : 0 < n) (hLa : 0 ≤ L_a) (hCa : 0 ≤ C_a)
    (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L_a * ‖x - y‖) (ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      a (fun j x ↦ matrixColVec ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) x) j)
      X X₀)
    (hp : 2 ≤ p) (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) :
    ∫ ω, ‖X T ω - matrixEulerGrid a (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
      (multidimUniformMesh T n) W X₀ n ω‖ ^ p ∂P ≤
      multidimEulerOdeErrorConst p (T : ℝ) L_a C_a (∫ ω, ‖X₀ ω‖ ^ p ∂P) * ((n : ℝ) ^ (-p)) := by
  simp_rw [matrixEulerGrid_eq_cont_last a _ T hn.ne' W X₀]
  exact multidimEuler_ode_lp_bound hn hLa hCa ha_lip ha_growth hW hW_cont hX hp hX₀_lp le_rfl

end OdeConvergenceBounds

end StrongConvergence

/-! ### 4. Domain-Authentic Non-Vacuity Witness -/

section Witness

/-- **Non-vacuity witness** for `multidimEuler_strong_lp_bound` on the canonical Wiener space
`piGluedWienerMeasure (Fin 1)` with Ornstein–Uhlenbeck drift `a x = -x`, unit diffusion `b x = 1`,
constant initial datum `X₀ = 1`, exponent `p = 4`, horizon `T = 1`, and `n = 4` uniform steps. -/
theorem exists_multidimEuler_strong_lp_bound_witness :
    let P := piGluedWienerMeasure (Fin 1)
    let W := piGluedWienerProcess (Fin 1)
    let ℱ := Filtration.natural (fun u ω (i : Fin 1) ↦ W i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let b : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X₀ : (Fin 1 → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ∃ X : ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1),
      IsMultidimItoSDESolution ℱ W P
        (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)).coord_isFilteredPreBrownianReal
        a (fun j x ↦ matrixColVec (b x) j) X X₀ ∧
      ∀ t ≤ (1 : ℝ≥0),
        ∫ ω, ‖X t ω - matrixEulerCont a b (multidimUniformMesh 1 4) 4 W X₀ t ω‖ ^ (4 : ℝ) ∂P ≤
          multidimEulerErrorConst 1 1 4 1 1 0 1 1 (∫ ω, ‖X₀ ω‖ ^ (4 : ℝ) ∂P) *
            ((4 : ℝ) ^ (-((4 : ℝ) / 2))) := by
  intro P W ℱ a b X₀
  have hW := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
  have hW_cont := (isBrownianVector_piGluedWienerProcess (Fin 1)).ae_continuous
  have ha_lip : ∀ x y, ‖a x - a y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    dsimp only [a]; rw [one_mul, show -x - -y = -(x - y) by abel, norm_neg]
  have hb_lip : ∀ x y, ‖b x - b y‖ ≤ 0 * ‖x - y‖ := fun _ _ ↦ by simp [b]
  have ha_growth : ∀ x, ‖a x‖ ≤ 1 * (1 + ‖x‖) := fun x ↦ by
    dsimp only [a]; rw [one_mul, norm_neg]; linarith [norm_nonneg x]
  have hb_growth : ∀ x, ‖b x‖ ≤ 1 * (1 + ‖x‖) := fun x ↦ by
    have hnorm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by rw [Matrix.frobenius_norm_def]; simp
    dsimp only [b]; rw [hnorm, one_mul]; linarith [norm_nonneg x]
  obtain ⟨X, hX, _⟩ := exists_isMultidimItoSDESolution hW.coord_isFilteredPreBrownianReal hW_cont
    ha_lip (σ := fun j x ↦ matrixColVec (b x) j) (L_σ := 0) (fun _ _ ↦ by simp [b])
    (X₀ := X₀) stronglyMeasurable_const (memLp_const _)
  exact ⟨X, hX, fun t ht ↦ by
    simpa [NNReal.coe_one] using
      multidimEuler_strong_lp_bound (n := 4) (T := 1) (p := 4) (by norm_num) zero_le_one le_rfl
        zero_le_one zero_le_one ha_lip hb_lip ha_growth hb_growth hW hW_cont hX (by norm_num)
        (memLp_const _) ht⟩

end Witness

end ProbabilityTheory
