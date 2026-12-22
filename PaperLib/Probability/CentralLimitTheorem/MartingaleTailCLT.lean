module

public import PaperLib.Probability.CentralLimitTheorem.ConditionalConvergence
public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray

import PaperLib.Probability.CentralLimitTheorem.MartingaleTailSeries
import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Conditional Martingale Tail Central Limit Theorem

Almost sure conditional central limit theorem for the tail differences $M_n - M_\infty$ of
$L^2$-bounded martingales $(M_n)_{n \ge 0}$ converging almost surely to $M_\infty$
(Crimaldi 2009, Theorem A.1):

* **Conditional martingale tail central limit theorem**
  (`ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian` and
  variants `_of_dom`, `sqrt_add_one_mul_...`, `_of_qv_succ`, `_of_qv_prev`, `_of_bdd`,
  `_of_bdd_of_qv_prev`): if $(M_n)_{n \ge 0}$ is an $L^2$-bounded $(\mathcal{F}_n)$-martingale
  with $\int^- (\sup_n \sqrt{n+1}|M_{n+1} - M_n|)\,\mathrm{d}P < \infty$ and conditional tail
  quadratic variation $n \sum_{k=0}^\infty (M_{n+k+1} - M_{n+k})^2 \to V$ almost surely, then
  $\sqrt{n}(M_n - M_\infty)$ converges almost surely conditionally to the centered Gaussian
  kernel $\mathcal{N}(0, V_+)$ along $(\mathcal{F}_n)$.

Non-vacuity and sharpness witnesses live in
`PaperLib.Probability.CentralLimitTheorem.MartingaleTailWitnesses`.

## Main declarations

* `ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian`,
  `ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_dom`,
  `ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_add_one_mul_sub_limit_gaussian`,
  `ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_qv_succ`,
  `ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_qv_prev`,
* `ProbabilityTheory.Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_bdd`
  and `almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_bdd_of_qv_prev`.

## References

* Nina Gantert, Fabian Michel, Guilherme Reis, *Interacting Edge-Reinforced Random Walks*,
  arXiv:2311.08796 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma tendsto_succ_div_nat :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine h1.congr fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

/-! ### Almost Sure Conditional Central Limit Theorem for Martingale Tails -/

section MartingaleTailCLT

private noncomputable def truncMcleishProd (ξ : ℕ → ℝ) (K t : ℝ) (m : ℕ) : ℂ :=
  mcleishProd (fun r ↦ if ∑ j ∈ Finset.range r, ξ j ^ 2 ≤ K then ξ r else 0) m t

private lemma truncMcleishProd_norm_le_exp_sum (ξ : ℕ → ℝ) (K t : ℝ) (m : ℕ) :
    ‖truncMcleishProd ξ K t m‖ ≤ Real.exp (t ^ 2 * (∑ j ∈ Finset.range m,
      if ∑ i ∈ Finset.range j, ξ i ^ 2 ≤ K then ξ j ^ 2 else 0) / 2) := by
  induction m with
  | zero => simp [truncMcleishProd]
  | succ m ih =>
    simp only [truncMcleishProd, mcleishProd_succ, Finset.sum_range_succ, norm_mul]
    set x := if ∑ j ∈ Finset.range m, ξ j ^ 2 ≤ K then ξ m else 0
    have hxsq : x ^ 2 = if ∑ j ∈ Finset.range m, ξ j ^ 2 ≤ K then ξ m ^ 2 else 0 := by
      dsimp only [x]; split_ifs <;> simp
    have hfac : ‖1 + Complex.I * (t : ℂ) * (x : ℂ)‖ ≤ Real.exp (t ^ 2 * x ^ 2 / 2) := by
      have h0 := norm_one_add_I_mul_mul_exp_neg_sq_div_two_le (t * x)
      rw [show (1 + Complex.I * ((t * x : ℝ) : ℂ)) = 1 + Complex.I * (t : ℂ) * (x : ℂ) by
          push_cast; ring,
        show Complex.exp (-((t * x : ℝ) : ℂ) ^ 2 / 2) = ((Real.exp (-(t * x) ^ 2 / 2) : ℝ) : ℂ)
          by rw [Complex.ofReal_exp]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← le_div_iff₀ (Real.exp_pos _)] at h0
      exact h0.trans_eq (by rw [one_div, ← Real.exp_neg]; congr 1; ring)
    exact (mul_le_mul ih hfac (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, ← hxsq]; congr 1; ring)

private lemma truncMcleishProd_norm_le_exp_of_sum_le (ξ : ℕ → ℝ) {K : ℝ} (t : ℝ) {m : ℕ}
    (hsum : ∑ j ∈ Finset.range m, ξ j ^ 2 ≤ K) :
    ‖truncMcleishProd ξ K t m‖ ≤ Real.exp (t ^ 2 * K / 2) := by
  refine (truncMcleishProd_norm_le_exp_sum ξ K t m).trans (Real.exp_le_exp.mpr ?_)
  have hle : (∑ j ∈ Finset.range m,
      if ∑ i ∈ Finset.range j, ξ i ^ 2 ≤ K then ξ j ^ 2 else 0) ≤ K :=
    (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]).trans hsum
  nlinarith [sq_nonneg t]

private lemma truncMcleishProd_norm_le (ξ : ℕ → ℝ) {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) (t : ℝ)
    (m : ℕ) (hbd : ∀ j < m, |ξ j| ≤ S) :
    ‖truncMcleishProd ξ K t m‖ ≤ Real.exp (t ^ 2 * K / 2) * (1 + |t| * S) := by
  induction m with
  | zero =>
    simp only [truncMcleishProd, mcleishProd_zero_horizon, norm_one]
    nlinarith [Real.one_le_exp (by positivity : 0 ≤ t ^ 2 * K / 2), mul_nonneg (abs_nonneg t) hS]
  | succ m ih =>
    by_cases hsum : ∑ j ∈ Finset.range m, ξ j ^ 2 ≤ K
    · rw [show truncMcleishProd ξ K t (m + 1) =
          truncMcleishProd ξ K t m * (1 + Complex.I * (t : ℂ) * (ξ m : ℂ)) by
        simp [truncMcleishProd, mcleishProd_succ, hsum], norm_mul]
      refine mul_le_mul (truncMcleishProd_norm_le_exp_of_sum_le ξ t hsum)
        ((norm_add_le _ _).trans ?_) (norm_nonneg _) (Real.exp_nonneg _)
      simp only [norm_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      gcongr; exact hbd m (Nat.lt_succ_self m)
    · rw [show truncMcleishProd ξ K t (m + 1) = truncMcleishProd ξ K t m by
        simp [truncMcleishProd, mcleishProd_succ, hsum]]
      exact ih fun j hj ↦ hbd j (Nat.lt_succ_of_lt hj)

private lemma stronglyMeasurable_sum_range_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ_sm : ∀ r, StronglyMeasurable[ℱ (n + r + 1)] (ξ r)) (m : ℕ) :
    StronglyMeasurable[ℱ (n + m)] (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω ^ 2) :=
  Finset.stronglyMeasurable_fun_sum (Finset.range m) fun j hj ↦
    ((hξ_sm j).pow 2).mono (ℱ.mono (by have := Finset.mem_range.mp hj; omega))

private lemma stronglyMeasurable_truncMcleishProd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ_sm : ∀ r, StronglyMeasurable[ℱ (n + r + 1)] (ξ r)) (K t : ℝ) (m : ℕ) :
    StronglyMeasurable[ℱ (n + m)] (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t m) := by
  classical
  induction m with
  | zero =>
    rw [show (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t 0) = fun _ ↦ (1 : ℂ) by
      ext ω; simp [truncMcleishProd]]; exact stronglyMeasurable_const
  | succ m ih =>
    classical
    have hset : MeasurableSet[ℱ (n + m)] {ω | ∑ j ∈ Finset.range m, ξ j ω ^ 2 ≤ K} :=
      (stronglyMeasurable_sum_range_sq hξ_sm m).measurable measurableSet_Iic
    have hcoef : StronglyMeasurable[ℱ (n + m + 1)]
        (fun ω ↦ if ∑ j ∈ Finset.range m, ξ j ω ^ 2 ≤ K then ξ m ω else 0) :=
      (hξ_sm m).ite (ℱ.mono (Nat.le_succ _) _ hset)
        (stronglyMeasurable_const (b := (0 : ℝ)))
    rw [show (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t (m + 1)) =
        fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t m * ((1 : ℂ) + Complex.I * (t : ℂ) *
          ((if ∑ j ∈ Finset.range m, ξ j ω ^ 2 ≤ K then ξ m ω else 0 : ℝ) : ℂ)) by
      ext ω; simp [truncMcleishProd, mcleishProd_succ]]
    exact (ih.mono (ℱ.mono (Nat.le_succ _))).mul (stronglyMeasurable_const.add
      ((Complex.continuous_ofReal.comp_stronglyMeasurable hcoef).const_mul (Complex.I * (t : ℂ))))

private lemma condExp_truncMcleishProd_ae_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {ξ : ℕ → Ω → ℝ} {S : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hS_int : Integrable S P)
    (hξ_sm : ∀ r, StronglyMeasurable[ℱ (n + r + 1)] (ξ r)) (hξ_int : ∀ r, Integrable (ξ r) P)
    (hξ_cond : ∀ r, P[ξ r | ℱ (n + r)] =ᵐ[P] 0)
    (hξ_bd : ∀ r, ∀ᵐ ω ∂P, |ξ r ω| ≤ S ω) (t : ℝ) (m : ℕ) :
    P[fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t m | ℱ n] =ᵐ[P] 1 := by
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω := (hξ_bd 0).mono fun _ hω ↦ (abs_nonneg _).trans hω
  have hT_int (k : ℕ) : Integrable (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t k) P :=
    Integrable.mono'
      (((integrable_const (1 : ℝ)).add (hS_int.const_mul |t|)).const_mul (Real.exp (t ^ 2 * K / 2)))
      ((stronglyMeasurable_truncMcleishProd hξ_sm K t k).mono (ℱ.le _)).aestronglyMeasurable
      (by filter_upwards [hS_nn, ae_all_iff.mpr hξ_bd] with ω hSω hbdω
          simpa [mul_add] using truncMcleishProd_norm_le _ hK hSω t k fun j _ ↦ hbdω j)
  induction m with
  | zero =>
    rw [show (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t 0) = fun _ ↦ (1 : ℂ) by
      ext ω; simp [truncMcleishProd], condExp_const (ℱ.le n) (1 : ℂ)]; rfl
  | succ m ih =>
    classical
    let F : Ω → ℂ := fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t m * Complex.I * (t : ℂ) *
      if ∑ j ∈ Finset.range m, ξ j ω ^ 2 ≤ K then (1 : ℂ) else 0
    have hF_sm : StronglyMeasurable[ℱ (n + m)] F :=
      (((stronglyMeasurable_truncMcleishProd hξ_sm K t m).mul_const Complex.I).mul_const
        (t : ℂ)).mul (stronglyMeasurable_const.ite
          ((stronglyMeasurable_sum_range_sq hξ_sm m).measurable measurableSet_Iic)
          stronglyMeasurable_const)
    have hF_bd (ω : Ω) : ‖F ω‖ ≤ Real.exp (t ^ 2 * K / 2) * |t| := by
      dsimp only [F]; by_cases hω : ∑ j ∈ Finset.range m, ξ j ω ^ 2 ≤ K
      · simp only [hω, ↓reduceIte, mul_one, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (truncMcleishProd_norm_le_exp_of_sum_le _ t hω)
          (abs_nonneg t)
      · simp only [hω, ↓reduceIte, mul_zero, norm_zero]; positivity
    have hFY_int : Integrable (fun ω ↦ F ω * (ξ m ω : ℂ)) P :=
      (Complex.ofRealCLM.integrable_comp (hξ_int m)).bdd_mul
        ((hF_sm.mono (ℱ.le (n + m))).aestronglyMeasurable) (.of_forall hF_bd)
    have hsplit : (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t (m + 1)) =
        (fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) K t m) + fun ω ↦ F ω * (ξ m ω : ℂ) := by
      ext ω; simp only [truncMcleishProd, mcleishProd_succ, Pi.add_apply, F]
      by_cases hω : ∑ j ∈ Finset.range m, ξ j ω ^ 2 ≤ K <;> [(simp [hω]; ring); simp [hω]]
    have hFY_cond : P[fun ω ↦ F ω * (ξ m ω : ℂ) | ℱ n] =ᵐ[P] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hFY_int
        (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      rw [integral_zero, ← integral_indicator (ℱ.le n A hA),
        show A.indicator (fun ω ↦ F ω * (ξ m ω : ℂ)) = fun ω ↦ A.indicator F ω * (ξ m ω : ℂ) by
          ext ω; by_cases hω : ω ∈ A <;> simp [hω]]
      exact (integral_mul_of_condExp_ae_eq_zero (ℱ.le (n + m))
        (hF_sm.indicator (ℱ.mono (Nat.le_add_right n m) A hA))
        (fun ω ↦ by by_cases hω : ω ∈ A <;> [simpa [hω] using hF_bd ω;
          (simp only [Set.indicator_of_notMem hω, norm_zero]; positivity)])
        (hξ_int m) (hξ_cond m)).symm
    rw [hsplit]
    filter_upwards [condExp_add (hT_int m) hFY_int (ℱ n), ih, hFY_cond] with ω ha h1 h2
    simp [ha, h1, h2]

private lemma ae_tendsto_condExp_of_dominated_on {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {B : Set Ω} (hB : MeasurableSet[⨆ r, ℱ r] B) {G : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) P) (hG_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ G n ω)
    (hG_bd : ∀ n, ∀ᵐ ω ∂P, G n ω ≤ Z ω) (hZ_int : Integrable Z P)
    (hG_lim : ∀ᵐ ω ∂P, ω ∈ B → Tendsto (fun n ↦ G n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ω ∈ B → Tendsto (fun n ↦ P[G n | ℱ n] ω) atTop (𝓝 0) := by
  have hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω := (hG_nn 0).mp ((hG_bd 0).mono fun _ h2 h1 ↦ h1.trans h2)
  have hB_amb : MeasurableSet[mΩ] B := iSup_le ℱ.le B hB
  have hBG_meas (n : ℕ) := (hG_meas n).indicator hB_amb
  have hBG_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖B.indicator (G n) ω‖ ≤ Z ω := by
    filter_upwards [hG_nn n, hG_bd n, hZ_nn] with ω h0 h1 hZ0
    by_cases hω : ω ∈ B <;> simp [hω, Real.norm_of_nonneg h0, h1, hZ0]
  have h1 := ae_tendsto_condExp_of_dominated_filtration P ℱ hBG_meas hBG_bd hZ_int
    (hG_lim.mono fun ω hω ↦ by by_cases hBω : ω ∈ B <;> [simpa [hBω] using hω hBω; simp [hBω]])
  have hBc_int : Integrable (Bᶜ.indicator Z) P := hZ_int.indicator hB_amb.compl
  have hle (n : ℕ) : ∀ᵐ ω ∂P, P[G n | ℱ n] ω ≤
      P[B.indicator (G n) | ℱ n] ω + P[Bᶜ.indicator Z | ℱ n] ω := by
    have hG_int : Integrable (G n) P := Integrable.mono' hZ_int (hG_meas n)
      (by filter_upwards [hG_nn n, hG_bd n] with _ h0 h1; rwa [Real.norm_of_nonneg h0])
    have hBG_int := Integrable.mono' hZ_int (hBG_meas n) (hBG_bd n)
    filter_upwards [condExp_mono (m := ℱ n) hG_int (hBG_int.add hBc_int)
      ((hG_bd n).mono fun ω hbd ↦ by by_cases hω : ω ∈ B <;> simp [hω, hbd]),
      condExp_add hBG_int hBc_int (ℱ n)] with _ hm ha; exact hm.trans_eq ha
  filter_upwards [h1, tendsto_ae_condExp (ℱ := ℱ) (Bᶜ.indicator Z),
    condExp_indicator hZ_int hB.compl, ae_all_iff.mpr hle,
    ae_all_iff.mpr fun n ↦ condExp_nonneg (m := ℱ n)
      (f := G n) (hG_nn n)] with ω h1ω h2ω h3ω hleω hnnω hBω
  have h30 : P[Bᶜ.indicator Z | ⨆ r, ℱ r] ω = 0 := by rw [h3ω]; simp [hBω]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [h30] using h1ω.add h2ω) (.of_forall hnnω) (.of_forall hleω)

private lemma tendsto_mul_sq_zero_of_tendsto_mul_tsum {d : ℕ → ℝ} {v : ℝ}
    (hd : Summable (fun k : ℕ ↦ d k ^ 2))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, d (n + k) ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * d n ^ 2) atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun n ↦ ∑' k : ℕ, d (n + k) ^ 2
  have hR_succ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * R (n + 1)) atTop (𝓝 v) := by
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hdiff := hlim.sub (tendsto_nat_div_succ.mul hR_succ); rw [one_mul, sub_self] at hdiff
  refine hdiff.congr fun n ↦ ?_
  have hd_n : Summable (fun k : ℕ ↦ d (n + k) ^ 2) :=
    ((summable_nat_add_iff n).mpr hd).congr fun _ ↦ by rw [Nat.add_comm]
  have hsplit : R n = d n ^ 2 + R (n + 1) := by
    dsimp only [R]; rw [hd_n.tsum_eq_zero_add, add_zero]
    exact congrArg (d n ^ 2 + ·) (tsum_congr fun _ ↦ by congr 2; omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  change (n : ℝ) * R n - (n : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) * R (n + 1)) = (n : ℝ) * d n ^ 2
  rw [hsplit]; field_simp [hn1]; ring

private lemma tendsto_sup_scale_abs_zero {d a : ℕ → ℝ} {v : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_le : ∀ n, a n ≤ Real.sqrt ((n : ℝ) + 1))
    (hd : Summable (fun k : ℕ ↦ d k ^ 2))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, d (n + k) ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ (⨆ r : ℕ, ENNReal.ofReal (a n * |d (n + r)|)).toReal) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * d m ^ 2) atTop (𝓝 0) := by
    simpa [add_mul] using
      (tendsto_mul_sq_zero_of_tendsto_mul_tsum hd hlim).add hd.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at h1 ⊢; intro ε hε
  obtain ⟨M, hM⟩ := h1 ((ε / 2) ^ 2) (by positivity)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hsup : (⨆ r : ℕ, ENNReal.ofReal (a n * |d (n + r)|)) ≤ ENNReal.ofReal (ε / 2) := by
    refine iSup_le fun r ↦ ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
    have hm := hM (n + r) (hn.trans (Nat.le_add_right n r))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    calc (a n * |d (n + r)|) ^ 2
        ≤ (Real.sqrt ((n : ℝ) + 1) * |d (n + r)|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (ha_nn n) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (ha_le n) (abs_nonneg _)) 2
      _ = ((n : ℝ) + 1) * d (n + r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      _ ≤ (((n + r : ℕ) : ℝ) + 1) * d (n + r) ^ 2 :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) (sq_nonneg _)
      _ ≤ (ε / 2) ^ 2 := hm.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (half_lt_self hε)

private lemma tendsto_mul_tsum_of_succ {f : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, f (n + 1 + k)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, f (n + k)) atTop (𝓝 v) := by
  have hp := tendsto_succ_div_nat.mul h; rw [one_mul] at hp
  refine (tendsto_add_atTop_iff_nat 1).mp (hp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hn0]

private lemma tendsto_mul_tsum_of_pred {f : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, f (n + k - 1)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, f (n + k)) atTop (𝓝 v) := by
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * ∑' k : ℕ, f (m + k)) atTop (𝓝 v) :=
    ((tendsto_add_atTop_iff_nat 1).mpr h).congr fun m ↦ by
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      exact congrArg (((m : ℝ) + 1) * ·)
        (tsum_congr fun k ↦ by rw [show m + 1 + k - 1 = m + k by omega])
  have hp := tendsto_nat_div_succ.mul h1; rw [one_mul] at hp
  exact hp.congr fun m ↦ by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]

private lemma ae_summable_sub_sq_of_eLpNorm_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ (M (k + 1) ω - M k ω) ^ 2) := by
  obtain ⟨C, hC⟩ := hM_L2
  have hM_mem (n : ℕ) : MemLp (M n) 2 P :=
    ((hM.memLp_limitProcess_of_eLpNorm_bdd hC).condExp (m := ℱ n) one_le_two).ae_eq
      (hM.ae_eq_condExp_limitProcess_of_eLpNorm_bdd ENNReal.one_lt_two (by norm_num) hC n).symm
  have hM_sq_le (n : ℕ) : ∫ ω, M n ω ^ 2 ∂P ≤ (C : ℝ) ^ 2 := by
    have heq := (hM_mem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] at heq
    rw [← one_div, ← Real.sqrt_eq_rpow] at heq
    have hsqrt : Real.sqrt (∫ ω, M n ω ^ 2 ∂P) ≤ (C : ℝ) := by
      simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp (heq ▸ hC n)
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2)
  let d : ℕ → Ω → ℝ := fun k ω ↦ M (k + 1) ω - M k ω
  have hd_mem (k : ℕ) : MemLp (d k) 2 P := (hM_mem (k + 1)).sub (hM_mem k)
  have hξ_mda : IsMartingaleDiffArray (fun _ k ω ↦ d k ω) (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun _ k _ ↦ ⟨(hM.stronglyAdapted (k + 1)).sub
      ((hM.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k))), hd_mem k,
      (hd_mem k).integrable one_le_two, (condExp_sub (hM.integrable (k + 1)) (hM.integrable k)
        (ℱ k)).trans <| by
        rw [condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)]
        exact (hM.condExp_ae_eq (Nat.le_succ k)).mono fun _ h1 ↦ by simp [h1]⟩
  refine ae_summable_of_summable_integral (fun k ↦ (hd_mem k).integrable_sq)
    (fun _ ↦ .of_forall fun _ ↦ sq_nonneg _)
    (summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (c := 4 * (C : ℝ) ^ 2) fun N ↦ ?_)
  have hsq_eq : ∫ ω, (∑ k ∈ Finset.range N, d k ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range N, ∫ ω, d k ω ^ 2 ∂P := by
    have hid := hξ_mda.integral_sum_sq_eq N; dsimp only [id_eq] at hid
    rw [hid]; simp_rw [rowPredictableQuadVar_def]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
    exact Finset.sum_congr rfl fun k _ ↦ integral_condExp (ℱ.le k)
  rw [← hsq_eq, show (fun ω ↦ (∑ k ∈ Finset.range N, d k ω) ^ 2) = fun ω ↦ (M N ω - M 0 ω) ^ 2 by
    ext ω; rw [Finset.sum_range_sub (fun k ↦ M k ω) N]]
  have hint_le : ∫ ω, (M N ω - M 0 ω) ^ 2 ∂P ≤ ∫ ω, 2 * M N ω ^ 2 + 2 * M 0 ω ^ 2 ∂P :=
    integral_mono ((hM_mem N).sub (hM_mem 0)).integrable_sq
      (((hM_mem N).integrable_sq.const_mul 2).add ((hM_mem 0).integrable_sq.const_mul 2))
      fun ω ↦ by nlinarith [sq_nonneg (M N ω + M 0 ω)]
  rw [integral_add ((hM_mem N).integrable_sq.const_mul 2) ((hM_mem 0).integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hint_le
  linarith [hM_sq_le N, hM_sq_le 0]

private lemma isTightMeasureSet_of_ae_tendsto_charFun {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hae : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ charFun (μs n : Measure ℝ) t) atTop (𝓝 (charFun (μ : Measure ℝ) t))) :
    IsTightMeasureSet (Set.range (fun n ↦ (μs n : Measure ℝ))) := by
  let f : ℝ → ℂ := charFun (μ : Measure ℝ)
  refine isTightMeasureSet_range_of_tendsto_limsup_measureReal_inner_of_norm_eq_one ℝ
    (fun z hz ↦ ?_) 1 (.of_forall fun _ ↦ by simp)
  have hae_z : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ charFun (μs n : Measure ℝ) (t • z)) atTop (𝓝 (f (t • z))) := by
    rcases abs_eq (zero_le_one' ℝ) |>.mp (by simpa [Real.norm_eq_abs] using hz) with rfl | rfl
    · simpa [f] using hae
    · exact hae.mono fun _ ht ↦ by
        simpa only [Function.comp_def, f, smul_eq_mul, mul_neg, mul_one, charFun_neg] using
          Complex.continuous_conj.continuousAt.tendsto.comp ht
  have h_le_4 (n : ℕ) {r : ℝ} (hr : 0 < r) :
      2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFun (μs n : Measure ℝ) (t • z)‖ ≤ 4 := by
    have hr' : -(2 * r⁻¹) ≤ 2 * r⁻¹ := by rw [neg_le_self_iff]; positivity
    calc 2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFun (μs n : Measure ℝ) (t • z)‖
        ≤ 2⁻¹ * r * ∫ t in -(2 * r⁻¹)..2 * r⁻¹, ‖1 - charFun (μs n : Measure ℝ) (t • z)‖ := by
          grw [neg_mul, intervalIntegral.norm_integral_le_integral_norm hr']
      _ ≤ 2⁻¹ * r * ∫ t in -(2 * r⁻¹)..2 * r⁻¹, (2 : ℝ) := by
          gcongr; rw [intervalIntegral.integral_of_le hr', intervalIntegral.integral_of_le hr']
          exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (by fun_prop)
            (ae_of_all _ fun _ ↦ norm_one_sub_charFun_le_two)
      _ ≤ 4 := by
          simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]; field_simp
          norm_num
  have h_le (n : ℕ) {r : ℝ} (hr : 0 < r) : (μs n : Measure ℝ).real {x | r < |inner ℝ z x|} ≤
      2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFun (μs n : Measure ℝ) (t • z)‖ :=
    measureReal_abs_inner_gt_le_integral_charFun hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun r ↦ 2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - f (t • z)‖) ?_ ?_ ?_
  rotate_left
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact le_limsup_of_le ⟨4, by simp only [eventually_map, eventually_atTop]; exact ⟨0, fun n _ ↦
      (h_le n hr).trans (h_le_4 n hr)⟩⟩ fun _ hu ↦ ENNReal.toReal_nonneg.trans hu.exists.choose_spec
  · refine (eventually_gt_atTop 0).mono fun r hr ↦ (limsup_le_limsup
      (.of_forall fun n ↦ h_le n hr)
      (IsCoboundedUnder.of_frequently_ge <| .of_forall fun _ ↦ ENNReal.toReal_nonneg)
      ⟨4, by simp only [eventually_map, eventually_atTop]; exact ⟨0, fun n _ ↦
        h_le_4 n hr⟩⟩).trans_eq (((Tendsto.norm ?_).const_mul _).limsup_eq)
    have hr' : -(2 * r⁻¹) ≤ 2 * r⁻¹ := by rw [neg_le_self_iff]; positivity
    simp only [neg_mul]; simp_rw [intervalIntegral.integral_of_le hr']
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ 2)
      (fun _ ↦ Measurable.aestronglyMeasurable <| by fun_prop) (by fun_prop)
      (fun _ ↦ ae_of_all _ fun _ ↦ norm_one_sub_charFun_le_two)
      ((ae_restrict_of_ae hae_z).mono fun _ ht ↦ tendsto_const_nhds.sub ht)
  have hf_t := (continuous_charFun (μ := (μ : Measure ℝ))).continuousAt (x := 0).tendsto
  rw [Metric.tendsto_nhds_nhds] at hf_t; rw [Metric.tendsto_atTop]; intro ε hε
  simp only [gt_iff_lt, dist_eq_norm_sub', zero_sub, norm_neg, charFun_zero, probReal_univ,
    Complex.ofReal_one] at hf_t
  simp only [ge_iff_le, neg_mul, dist_zero_right, norm_mul, norm_inv,
    Real.norm_ofNat, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨δ, hδ, hδ_lt⟩ := hf_t (ε / 4) (by positivity)
  refine ⟨4 * δ⁻¹, fun r hrδ ↦ ?_⟩
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrδ
  have hr' : -(2 * r⁻¹) ≤ 2 * r⁻¹ := by rw [neg_le_self_iff]; positivity
  rw [abs_of_nonneg hr.le]
  have hf_cont : Continuous (fun t : ℝ ↦ ‖1 - f (t • z)‖) := by dsimp only [f]; fun_prop
  calc 2⁻¹ * r * ‖∫ t in -(2 * r⁻¹)..2 * r⁻¹, 1 - f (t • z)‖
      ≤ 2⁻¹ * r * ∫ t in -(2 * r⁻¹)..2 * r⁻¹, ‖1 - f (t • z)‖ := by
        grw [intervalIntegral.norm_integral_le_integral_norm hr']
    _ ≤ 2⁻¹ * r * ∫ t in -(2 * r⁻¹)..2 * r⁻¹, ε / 4 := by
        gcongr; rw [intervalIntegral.integral_of_le hr', intervalIntegral.integral_of_le hr']
        refine integral_mono_ae hf_cont.integrableOn_Ioc (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ (hδ_lt ?_).le)
        simp only [norm_smul, Real.norm_eq_abs, mul_one, hz]
        refine (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩).trans_lt ?_
        rw [← lt_div_iff₀' (by positivity), inv_lt_comm₀ hr (by positivity)]
        exact lt_of_lt_of_le (by field_simp; norm_num) hrδ
    _ = ε / 2 := by simp; field_simp; ring
    _ < ε := half_lt_self hε

private lemma measurable_uncurry_charFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Ω → ProbabilityMeasure ℝ} (hν : Measurable[mΩ] ν) :
    Measurable (fun p : ℝ × Ω ↦ charFun (ν p.2 : Measure ℝ) p.1) := by
  let η₀ : Kernel Ω ℝ := ⟨fun ω ↦ (ν ω : Measure ℝ), measurable_subtypeVal.comp hν⟩
  have : IsMarkovKernel η₀ :=
    ⟨fun ω ↦ by change IsProbabilityMeasure (ν ω : Measure ℝ); infer_instance⟩
  let η : Kernel (ℝ × Ω) ℝ := Kernel.comap η₀ Prod.snd measurable_snd
  have hg : StronglyMeasurable (fun q : (ℝ × Ω) × ℝ ↦
      Complex.exp ((q.1.1 : ℂ) * (q.2 : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp_stronglyMeasurable
      (((Complex.continuous_ofReal.comp_stronglyMeasurable
        (measurable_fst.comp measurable_fst).stronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          measurable_snd.stronglyMeasurable)).mul_const Complex.I)
  rw [show (fun p : ℝ × Ω ↦ charFun (ν p.2 : Measure ℝ) p.1) =
      fun p : ℝ × Ω ↦ ∫ y, Complex.exp ((p.1 : ℂ) * (y : ℂ) * Complex.I) ∂(η p) by
    ext ⟨t, ω⟩; simp only [charFun_apply_real, η, Kernel.comap_apply]; rfl]
  exact (hg.integral_kernel_prod_right' (κ := η)).measurable

private lemma almostSureCondConverges_of_forall_tendsto_condExp_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ : ∀ n, ℱ n ≤ mΩ) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable[mΩ] (X n)) {κ : Ω → ProbabilityMeasure ℝ} (hκ : Measurable[mΩ] κ)
    (hpt : ∀ t : ℝ, ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[fun ω' ↦ Complex.exp (Complex.I * (t : ℂ) * (X n ω' : ℂ)) | ℱ n] ω)
      atTop (𝓝 (charFun (κ ω : Measure ℝ) t))) :
    AlmostSureCondConverges P ℱ hℱ X κ := by
  rw [almostSureCondConverges_def]
  let μ : ℕ → Ω → ProbabilityMeasure ℝ := fun n ω ↦ condLawMeasure P (ℱ n) (hℱ n) (X n) ω
  have hchar_pt (t : ℝ) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ charFun (μ n ω : Measure ℝ) t) atTop (𝓝 (charFun (κ ω : Measure ℝ) t)) := by
    let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
    have hg_sm : StronglyMeasurable g := Complex.continuous_exp.comp_stronglyMeasurable
      ((Complex.continuous_ofReal.comp_stronglyMeasurable
        measurable_id.stronglyMeasurable).const_mul (Complex.I * (t : ℂ)))
    have hdis (n : ℕ) :
        P[fun ω' ↦ g (X n ω') | ℱ n] =ᵐ[P] fun ω ↦ charFun (μ n ω : Measure ℝ) t := by
      have hg_int : Integrable (fun ω' ↦ g (X n ω')) P :=
        Integrable.mono' (integrable_const (1 : ℝ))
          (hg_sm.comp_measurable (hX n)).aestronglyMeasurable (.of_forall fun ω' ↦ by
            dsimp only [g]
            rw [show Complex.I * (t : ℂ) * (X n ω' : ℂ) = ((t * X n ω' : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
            exact (Complex.norm_exp_ofReal_mul_I _).le)
      filter_upwards [condExp_ae_eq_integral_condLawMeasure P (hℱ n) (hX n).aemeasurable hg_sm
        hg_int] with ω hω
      rw [hω, charFun_apply_real]; congr 1; ext x; dsimp only [g]; congr 1; ring
    filter_upwards [hpt t, ae_all_iff.mpr hdis] with ω hω hd; exact hω.congr fun n ↦ hd n
  have hmeas_conv : MeasurableSet {p : ℝ × Ω |
      Tendsto (fun n ↦ charFun (μ n p.2 : Measure ℝ) p.1) atTop
        (𝓝 (charFun (κ p.2 : Measure ℝ) p.1))} := by
    rw [show {p : ℝ × Ω | Tendsto (fun n ↦ charFun (μ n p.2 : Measure ℝ) p.1) atTop
        (𝓝 (charFun (κ p.2 : Measure ℝ) p.1))} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {p : ℝ × Ω | dist (charFun (μ n p.2 : Measure ℝ) p.1)
          (charFun (κ p.2 : Measure ℝ) p.1) < ((k : ℝ) + 1)⁻¹} by
      ext p; simp only [Metric.tendsto_atTop, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hk)⟩⟩]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
        ((measurable_uncurry_charFun
          (measurable_condLawMeasure_ambient P (ℱ n) (hℱ n) (X n))).dist
          (measurable_uncurry_charFun hκ)) measurable_const
  filter_upwards [(Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) hmeas_conv).mp
      (.of_forall hchar_pt), ae_all_iff.mpr fun q : ℚ ↦ hchar_pt (q : ℝ)] with ω hvol hq
  exact MeasureTheory.ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense
    (s := Set.range ((↑) : ℚ → ℝ)) (isTightMeasureSet_of_ae_tendsto_charFun hvol)
    Rat.denseRange_cast fun _ ⟨q, hq_eq⟩ ↦ hq_eq ▸ hq q

section MainTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {Mlim V : Ω → ℝ}

private lemma truncMcleishProd_ae_approx {ξ : ℕ → ℝ} {S₀ U Q L : ℝ}
    {m : ℕ} {c t : ℝ} (hc_nn : 0 ≤ c) (hS₀_nn : 0 ≤ S₀)
    (hQ_le : ∑ j ∈ Finset.range m, ξ j ^ 2 ≤ Q) (hL_bd : |L| ≤ 1)
    (hU_bd : ∀ j, |ξ j| ≤ U) (hS_bd : ∀ j, |ξ j| ≤ S₀) :
    ‖Complex.exp (Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ)) -
      (L : ℂ) * truncMcleishProd ξ c t m‖ ≤
      if Q ≤ c then 2 * |t| ^ 3 * c * U +
        Real.exp (t ^ 2 * c / 2) * |Real.exp (-(t ^ 2 / 2 * ∑ j ∈ Finset.range m, ξ j ^ 2)) - L|
      else 1 + Real.exp (t ^ 2 * c / 2) * (1 + |t| * S₀) := by
  dsimp only [truncMcleishProd]; split_ifs with hQc
  · have hmc_le : ∑ j ∈ Finset.range m, ξ j ^ 2 ≤ c := hQ_le.trans hQc
    have hT_eq : mcleishProd (fun r ↦ if ∑ j ∈ Finset.range r, ξ j ^ 2 ≤ c then ξ r else 0) m t =
        mcleishProd ξ m t := by
      rw [mcleishProd_def, mcleishProd_def]
      exact Finset.prod_congr rfl fun r hr ↦ by
        simp [(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_of_lt
          (Finset.mem_range.mp hr))) fun _ _ _ ↦ sq_nonneg _).trans hmc_le]
    let E_q : ℂ := Complex.exp (-((t : ℂ) ^ 2 / 2) * ((∑ j ∈ Finset.range m, ξ j ^ 2 : ℝ) : ℂ))
    let T := mcleishProd (fun r ↦ if ∑ j ∈ Finset.range r, ξ j ^ 2 ≤ c then ξ r else 0) m t
    have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ)) -
        T * E_q‖ ≤ 2 * |t| ^ 3 * c * U := by
      dsimp only [T]; rw [hT_eq]
      refine (norm_exp_sum_sub_mcleishProd_mul_exp_le ξ m (fun j _ ↦ hU_bd j) t).trans ?_
      have hpos : 0 ≤ 2 * |t| ^ 3 * U :=
        mul_nonneg (by positivity) (hU_bd 0 |>.trans' (abs_nonneg _))
      linarith [mul_le_mul_of_nonneg_left hmc_le hpos]
    have h2 : ‖T * (E_q - (L : ℂ))‖ ≤ Real.exp (t ^ 2 * c / 2) *
        |Real.exp (-(t ^ 2 / 2 * ∑ j ∈ Finset.range m, ξ j ^ 2)) - L| := by
      rw [norm_mul, show E_q = ((Real.exp (-(t ^ 2 / 2 * ∑ j ∈ Finset.range m, ξ j ^ 2)) : ℝ) : ℂ)
          by dsimp only [E_q]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (truncMcleishProd_norm_le_exp_of_sum_le ξ t hmc_le) le_rfl (abs_nonneg _)
        (Real.exp_nonneg _)
    calc ‖Complex.exp (Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ)) - (L : ℂ) * T‖
        = ‖(Complex.exp (Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ)) - T * E_q) +
            T * (E_q - (L : ℂ))‖ := congrArg norm (by ring)
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  · refine (norm_sub_le _ _).trans ?_
    have hE_norm : ‖Complex.exp (Complex.I * (t : ℂ) *
        ((∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ) =
        ((t * ∑ j ∈ Finset.range m, ξ j : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hL : ‖(L : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hL_bd
    rw [hE_norm, norm_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (truncMcleishProd_norm_le ξ hc_nn hS₀_nn t m fun j _ ↦ hS_bd j))

private noncomputable def tailErrFun {Ω : Type*} (Q U S₀ L : Ω → ℝ) (c t : ℝ)
    (q : Ω → ℝ) (ω : Ω) : ℝ :=
  if Q ω ≤ c then 2 * |t| ^ 3 * c * U ω +
    Real.exp (t ^ 2 * c / 2) * |Real.exp (-(t ^ 2 / 2 * q ω)) - L ω| else
    1 + Real.exp (t ^ 2 * c / 2) * (1 + |t| * S₀ ω)

private lemma condExp_exp_sub_l_seq_le {n : ℕ}
    {ξ : ℕ → Ω → ℝ} {Mlim' : Ω → ℝ} {S₀ U Q L : Ω → ℝ} {a c t : ℝ}
    (hc_nn : 0 ≤ c) (hS₀_nn : ∀ ω, 0 ≤ S₀ ω) (hS₀_int : Integrable S₀ P)
    (hU_nn : ∀ ω, 0 ≤ U ω) (hξ_def : ∀ r ω, ξ r ω = a * (M (n + r) ω - M (n + r + 1) ω))
    (hξ_sm : ∀ r, StronglyMeasurable[ℱ (n + r + 1)] (ξ r))
    (hξ_int : ∀ r, Integrable (ξ r) P) (hξ_cond : ∀ r, P[ξ r | ℱ (n + r)] =ᵐ[P] 0)
    (hξ_bd : ∀ r, ∀ᵐ ω ∂P, |ξ r ω| ≤ S₀ ω) (hU_bd : ∀ᵐ ω ∂P, U ω ≤ S₀ ω ∧ ∀ r, |ξ r ω| ≤ U ω)
    (hQ_eq : ∀ᵐ ω ∂P, Summable (fun r ↦ ξ r ω ^ 2) ∧ Q ω = ∑' r, ξ r ω ^ 2)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ M k ω) atTop (𝓝 (Mlim' ω)))
    (hL_sm : StronglyMeasurable[ℱ n] L) (hL_bd : ∀ ω, 0 ≤ L ω ∧ L ω ≤ 1)
    {Z : Ω → ℝ} (hZ_int : Integrable Z P)
    (herr_meas : ∀ q : Ω → ℝ, Measurable[mΩ] q → AEStronglyMeasurable (tailErrFun Q U S₀ L c t q) P)
    (herr_bd : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → ∀ᵐ ω ∂P, tailErrFun Q U S₀ L c t q ω ≤ Z ω) :
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ Complex.exp (Complex.I * (t : ℂ) *
        ((a * (M n ω' - Mlim' ω') : ℝ) : ℂ)) | ℱ n] ω - (L ω : ℂ)‖ ≤
      P[tailErrFun Q U S₀ L c t Q | ℱ n] ω := by
  let E_fin (m : ℕ) (ω : Ω) : ℂ :=
    Complex.exp (Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j ω : ℝ) : ℂ))
  let E_lim (ω : Ω) : ℂ :=
    Complex.exp (Complex.I * (t : ℂ) * ((a * (M n ω - Mlim' ω) : ℝ) : ℂ))
  let T (m : ℕ) (ω : Ω) : ℂ := truncMcleishProd (fun j ↦ ξ j ω) c t m
  let G_fin (m : ℕ) : Ω → ℝ := tailErrFun Q U S₀ L c t (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω ^ 2)
  have hE_sm (m : ℕ) : StronglyMeasurable (E_fin m) :=
    Complex.continuous_exp.comp_stronglyMeasurable
      ((Complex.continuous_ofReal.comp_stronglyMeasurable
        (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hξ_sm j).mono (ℱ.le _))).const_mul _)
  have hE_norm (m : ℕ) (ω : Ω) : ‖E_fin m ω‖ = 1 := by
    dsimp only [E_fin]
    rw [show Complex.I * (t : ℂ) * ((∑ j ∈ Finset.range m, ξ j ω : ℝ) : ℂ) =
      ((t * ∑ j ∈ Finset.range m, ξ j ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hGfin_meas (m : ℕ) : AEStronglyMeasurable (G_fin m) P := herr_meas _
    (Finset.measurable_sum _ fun j _ ↦ (((hξ_sm j).mono (ℱ.le _)).measurable.pow_const 2))
  have herr_nn (q : Ω → ℝ) (ω : Ω) : 0 ≤ tailErrFun Q U S₀ L c t q ω := by
    have hU := hU_nn ω; have hS := hS₀_nn ω; dsimp only [tailErrFun]; split_ifs <;> positivity
  have hGfin_norm_bd (m : ℕ) : ∀ᵐ ω ∂P, ‖G_fin m ω‖ ≤ Z ω :=
    (herr_bd _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mono fun ω h2 ↦ by
      change ‖tailErrFun Q U S₀ L c t _ ω‖ ≤ Z ω; rwa [Real.norm_of_nonneg (herr_nn _ ω)]
  have hL_c_sm : StronglyMeasurable[ℱ n] (fun ω ↦ (L ω : ℂ)) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable hL_sm
  have hL_c_norm (ω : Ω) : ‖(L ω : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hL_bd ω).1]; exact (hL_bd ω).2
  have hfin_bound (m : ℕ) :
      ∀ᵐ ω ∂P, ‖P[E_fin m | ℱ n] ω - (L ω : ℂ)‖ ≤ P[G_fin m | ℱ n] ω := by
    have hT_int : Integrable (T m) P := Integrable.mono'
      (((integrable_const (1 : ℝ)).add (hS₀_int.const_mul |t|)).const_mul
        (Real.exp (t ^ 2 * c / 2)))
      ((stronglyMeasurable_truncMcleishProd hξ_sm c t m).mono (ℱ.le _)).aestronglyMeasurable
      ((ae_all_iff.mpr hξ_bd).mono fun ω hbd ↦ by
        simpa [T, mul_add] using truncMcleishProd_norm_le _ hc_nn (hS₀_nn ω) t m fun j _ ↦ hbd j)
    have hE_int : Integrable (E_fin m) P := Integrable.mono' (integrable_const (1 : ℝ))
      (hE_sm m).aestronglyMeasurable (.of_forall fun ω ↦ (hE_norm m ω).le)
    have hLT_int : Integrable (fun ω ↦ (L ω : ℂ) * T m ω) P :=
      hT_int.bdd_mul (hL_c_sm.mono (ℱ.le n)).aestronglyMeasurable (.of_forall hL_c_norm)
    have hLT_cond : P[fun ω ↦ (L ω : ℂ) * T m ω | ℱ n] =ᵐ[P] fun ω ↦ (L ω : ℂ) := by
      filter_upwards [condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        hL_c_sm.aestronglyMeasurable hLT_int hT_int,
        condExp_truncMcleishProd_ae_eq_one hc_nn hS₀_int hξ_sm hξ_int hξ_cond hξ_bd t m] with
        ω hm h1
      change P[fun ω' ↦ (L ω' : ℂ) * T m ω' | ℱ n] ω = (L ω : ℂ) * P[T m | ℱ n] ω at hm
      change P[fun ω' ↦ (L ω' : ℂ) * T m ω' | ℱ n] ω = (L ω : ℂ)
      rw [hm]; change (L ω : ℂ) * P[fun ω ↦ truncMcleishProd (fun j ↦ ξ j ω) c t m | ℱ n] ω =
        (L ω : ℂ)
      rw [h1, Pi.one_apply, mul_one]
    have hpt_bd : ∀ᵐ ω ∂P, ‖E_fin m ω - (L ω : ℂ) * T m ω‖ ≤ G_fin m ω := by
      filter_upwards [hQ_eq, hU_bd, ae_all_iff.mpr hξ_bd] with ω hQω ⟨_, hξU⟩ hξS
      exact truncMcleishProd_ae_approx (ξ := fun j ↦ ξ j ω) hc_nn (hS₀_nn ω)
        (hQω.2 ▸ hQω.1.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _)
        (abs_le.mpr ⟨by linarith [(hL_bd ω).1], (hL_bd ω).2⟩) hξU hξS
    let D_fin : Ω → ℂ := E_fin m - fun ω' ↦ (L ω' : ℂ) * T m ω'
    filter_upwards [condExp_sub hE_int hLT_int (ℱ n), hLT_cond,
      norm_condExp_le (μ := P) (m := ℱ n) D_fin,
      condExp_mono (m := ℱ n) (hE_int.sub hLT_int).norm
        (Integrable.mono' hZ_int (hGfin_meas m) (hGfin_norm_bd m)) hpt_bd] with ω hsub hlt hn hm
    exact (show ‖P[E_fin m | ℱ n] ω - (L ω : ℂ)‖ = ‖P[D_fin | ℱ n] ω‖ by
      dsimp only [D_fin]; rw [hsub, Pi.sub_apply, hlt]).trans_le (hn.trans hm)
  have hE_conv : ∀ᵐ ω ∂P, Tendsto (fun m ↦ P[E_fin m | ℱ n] ω) atTop (𝓝 (P[E_lim | ℱ n] ω)) := by
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun m ↦ E_fin m ω) atTop (𝓝 (E_lim ω)) := by
      filter_upwards [hM_lim] with ω hω
      have htel (m : ℕ) : ∑ j ∈ Finset.range m, ξ j ω = a * (M n ω - M (n + m) ω) := by
        simp_rw [hξ_def]; rw [← Finset.mul_sum]
        simpa [Nat.add_assoc] using congrArg (a * ·) (Finset.sum_range_sub' (fun j ↦ M (n + j) ω) m)
      simp_rw [E_fin, htel]
      exact (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub
          (by simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr hω)).const_mul a)))
    filter_upwards [ae_tendsto_condExp_sub_of_dominated P (𝒢 := fun _ ↦ ℱ n) monotone_const
      (fun _ ↦ ℱ.le n) (fun m ↦ (hE_sm m).aestronglyMeasurable)
      (fun m ↦ .of_forall fun ω ↦ (hE_norm m ω).le) (integrable_const (1 : ℝ)) hpt] with ω hω
    simpa using hω.add (tendsto_const_nhds (x := P[E_lim | ℱ n] ω))
  have hG_conv : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ P[G_fin m | ℱ n] ω) atTop (𝓝 (P[tailErrFun Q U S₀ L c t Q | ℱ n] ω)) := by
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun m ↦ G_fin m ω) atTop (𝓝 (tailErrFun Q U S₀ L c t Q ω)) := by
      filter_upwards [hQ_eq] with ω hQω
      dsimp only [G_fin, tailErrFun]; split_ifs
      · exact tendsto_const_nhds.add ((((((Real.continuous_exp.tendsto _).comp
          (((hQω.2 ▸ hQω.1.hasSum.tendsto_sum_nat).const_mul _).neg)).sub
            tendsto_const_nhds).abs).const_mul _))
      · exact tendsto_const_nhds
    filter_upwards [ae_tendsto_condExp_sub_of_dominated P (𝒢 := fun _ ↦ ℱ n) monotone_const
      (fun _ ↦ ℱ.le n) hGfin_meas hGfin_norm_bd hZ_int hpt] with ω hω
    simpa using hω.add (tendsto_const_nhds (x := P[tailErrFun Q U S₀ L c t Q | ℱ n] ω))
  filter_upwards [ae_all_iff.mpr hfin_bound, hE_conv, hG_conv] with ω hbd hEω hGω
  exact le_of_tendsto_of_tendsto' (hEω.sub tendsto_const_nhds).norm hGω hbd

private lemma almostSureCondConverges_scale_mul_sub_limit_gaussian {S : Ω → ℝ} {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_le : ∀ n, a n ≤ Real.sqrt ((n : ℝ) + 1))
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω))) (hS_int : Integrable S P)
    (hS_dom : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω| ≤ S ω)
    (hqv_n : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω)))
    (hqv_a : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      a n ^ 2 * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ a n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) := by
  obtain ⟨C_L2, hC_L2⟩ := hM_L2
  let Mlim' : Ω → ℝ := ℱ.limitProcess M P
  have hMlim'_lim := hM.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hC_L2
  have hMlim'_ae : Mlim' =ᵐ[P] Mlim := by
    filter_upwards [hMlim'_lim, hM_lim] with ω h1 h2; exact tendsto_nhds_unique h1 h2
  have hMlim'_meas : Measurable[mΩ] Mlim' :=
    ((Filtration.stronglyMeasurable_limitProcess (𝓕 := ℱ) (X := M) (P := P)).mono
      (iSup_le ℱ.le)).measurable
  let ξ : ℕ → ℕ → Ω → ℝ := fun n r ω ↦ a n * (M (n + r) ω - M (n + r + 1) ω)
  have hξ_sm (n r : ℕ) : StronglyMeasurable[ℱ (n + r + 1)] (ξ n r) :=
    (((hM.stronglyAdapted (n + r)).mono (ℱ.mono (Nat.le_succ _))).sub
      (hM.stronglyAdapted (n + r + 1))).const_mul (a n)
  let Q : ℕ → Ω → ℝ := fun n ω ↦ (∑' r : ℕ, ENNReal.ofReal (ξ n r ω ^ 2)).toReal
  have hQ_meas_sup (n : ℕ) : Measurable[⨆ k, ℱ k] (Q n) := by
    refine Measurable.ennreal_toReal ?_; simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun _ ↦ Finset.measurable_sum _ fun r _ ↦ ENNReal.measurable_ofReal.comp
      ((((hξ_sm n r).mono (le_iSup (fun k ↦ ℱ k) (n + r + 1))).measurable).pow_const 2)
  have hQ_meas (n : ℕ) : Measurable[mΩ] (Q n) := (hQ_meas_sup n).mono (iSup_le ℱ.le) le_rfl
  let V' : Ω → ℝ := fun ω ↦ (limsup (fun n ↦ ENNReal.ofReal (Q n ω)) atTop).toReal
  have hV'_meas_sup : Measurable[⨆ k, ℱ k] V' :=
    (Measurable.limsup fun n ↦ ENNReal.measurable_ofReal.comp (hQ_meas_sup n)).ennreal_toReal
  have hV'_nn (ω : Ω) : 0 ≤ V' ω := ENNReal.toReal_nonneg
  have hsq_sum := ae_summable_sub_sq_of_eLpNorm_bdd hM ⟨C_L2, hC_L2⟩
  have hQ_eq : ∀ᵐ ω ∂P, ∀ n,
      Summable (fun r : ℕ ↦ ξ n r ω ^ 2) ∧ Q n ω = ∑' r : ℕ, ξ n r ω ^ 2 := by
    filter_upwards [hsq_sum] with ω hsum n
    have hs : Summable (fun r : ℕ ↦ ξ n r ω ^ 2) :=
      (((summable_nat_add_iff n).mpr hsum).mul_left (a n ^ 2)).congr fun r ↦ by
        dsimp only [ξ]; rw [show r + n + 1 = n + r + 1 by omega, show r + n = n + r by omega]; ring
    exact ⟨hs, by dsimp only [Q]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]⟩
  have hQV_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Q n ω) atTop (𝓝 (V' ω)) ∧ V' ω = V ω := by
    filter_upwards [hQ_eq, hqv_a] with ω hQω hVω
    have hQ_tend : Tendsto (fun n ↦ Q n ω) atTop (𝓝 (V ω)) := hVω.congr fun n ↦ by
      rw [(hQω n).2, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by dsimp only [ξ]; ring
    have hV'_eq : V' ω = V ω := by
      dsimp only [V']
      rw [show (fun n ↦ ENNReal.ofReal (Q n ω)) = ENNReal.ofReal ∘ fun n ↦ Q n ω from rfl,
        ((ENNReal.continuous_ofReal.tendsto _).comp hQ_tend).limsup_eq,
        ENNReal.toReal_ofReal (ge_of_tendsto' hQ_tend fun _ ↦ ENNReal.toReal_nonneg)]
    exact ⟨hV'_eq ▸ hQ_tend, hV'_eq⟩
  refine (almostSureCondConverges_of_forall_tendsto_condExp_exp ℱ.le
    (fun n ↦ ((((hM.stronglyAdapted n).mono (ℱ.le n)).measurable.sub hMlim'_meas).const_mul (a n)))
    (measurable_gaussianKernel.comp (hV'_meas_sup.mono (iSup_le ℱ.le) le_rfl))
    (fun t ↦ ?_)).ae_congr
    (fun n ↦ hMlim'_ae.mono fun ω (hω : Mlim' ω = Mlim ω) ↦ by
      change a n * (M n ω - Mlim' ω) = a n * (M n ω - Mlim ω); rw [hω])
    (hQV_lim.mono fun ω hω ↦ by simp [hω.2])
  let S₀ : Ω → ℝ := fun ω ↦ max ‖hS_int.1.mk S ω‖ 0
  have hS₀_meas : Measurable[mΩ] S₀ :=
    (hS_int.1.stronglyMeasurable_mk.norm.measurable).max measurable_const
  have hS₀_nn (ω : Ω) : 0 ≤ S₀ ω := le_max_right _ _
  have hS₀_int : Integrable S₀ P := ((hS_int.congr hS_int.1.ae_eq_mk).norm).sup (integrable_const 0)
  have hξ_bd (n r : ℕ) : ∀ᵐ ω ∂P, |ξ n r ω| ≤ S₀ ω := by
    filter_upwards [hS_dom (n + r), hS_int.1.ae_eq_mk] with ω hdom hmk
    calc |ξ n r ω| = a n * |M (n + r + 1) ω - M (n + r) ω| := by
          dsimp only [ξ]; rw [abs_mul, abs_of_nonneg (ha_nn n), abs_sub_comm]
      _ ≤ Real.sqrt (((n + r : ℕ) : ℝ) + 1) * |M (n + r + 1) ω - M (n + r) ω| :=
          mul_le_mul_of_nonneg_right ((ha_le n).trans (Real.sqrt_le_sqrt (by push_cast; linarith)))
            (abs_nonneg _)
      _ ≤ S₀ ω := hdom.trans (by rw [hmk]; exact (le_abs_self _).trans (by simp [S₀]))
  let U : ℕ → Ω → ℝ := fun n ω ↦ (⨆ r : ℕ, ENNReal.ofReal |ξ n r ω|).toReal
  have hU_meas (n : ℕ) : Measurable[mΩ] (U n) :=
    (Measurable.iSup fun r ↦ ENNReal.measurable_ofReal.comp ((continuous_abs.comp_stronglyMeasurable
      ((hξ_sm n r).mono (ℱ.le _))).measurable)).ennreal_toReal
  have hU_bd (n : ℕ) : ∀ᵐ ω ∂P, U n ω ≤ S₀ ω ∧ ∀ r, |ξ n r ω| ≤ U n ω := by
    filter_upwards [ae_all_iff.mpr (hξ_bd n)] with ω hbd
    have hsup_le : (⨆ r : ℕ, ENNReal.ofReal |ξ n r ω|) ≤ ENNReal.ofReal (S₀ ω) :=
      iSup_le fun r ↦ ENNReal.ofReal_le_ofReal (hbd r)
    exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq
      (ENNReal.toReal_ofReal (hS₀_nn ω)), fun r ↦
      (ENNReal.toReal_ofReal (abs_nonneg _)).symm.trans_le
        (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup_le)
          (le_iSup (fun j ↦ ENNReal.ofReal |ξ n j ω|) r))⟩
  have hU_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n ω) atTop (𝓝 0) := by
    filter_upwards [hsq_sum, hqv_n] with ω hsum hqvω
    refine (tendsto_sup_scale_abs_zero (d := fun k ↦ M (k + 1) ω - M k ω)
      ha_nn ha_le hsum hqvω).congr fun n ↦ ?_
    dsimp only [U, ξ]; congr 2; ext r; rw [abs_mul, abs_of_nonneg (ha_nn n), abs_sub_comm]
  let l : Ω → ℝ := fun ω ↦ Real.exp (-(V' ω * t ^ 2 / 2))
  have hl_sm_sup : StronglyMeasurable[⨆ k, ℱ k] l :=
    (Real.continuous_exp.comp (continuous_neg.comp
      ((continuous_id.mul continuous_const).div_const 2))).comp_stronglyMeasurable
      hV'_meas_sup.stronglyMeasurable
  have hl_int : Integrable l P := Integrable.mono' (integrable_const (1 : ℝ))
    (hl_sm_sup.mono (iSup_le ℱ.le)).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hV'_nn ω, sq_nonneg t]))
  let l_seq : ℕ → Ω → ℝ := fun n ω ↦ min 1 (max 0 (P[l | ℱ n] ω))
  have hl_seq_sm (n : ℕ) : StronglyMeasurable[ℱ n] (l_seq n) :=
    (continuous_const.min (continuous_const.max continuous_id)).comp_stronglyMeasurable
      stronglyMeasurable_condExp
  have hl_seq_range (n : ℕ) (ω : Ω) : 0 ≤ l_seq n ω ∧ l_seq n ω ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hl_seq_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ l_seq n ω) atTop (𝓝 (l ω)) := by
    have hl_seq_ae (n : ℕ) : l_seq n =ᵐ[P] P[l | ℱ n] := by
      filter_upwards [condExp_nonneg (m := ℱ n) (.of_forall fun ω ↦ (Real.exp_pos _).le),
        (condExp_mono (m := ℱ n) hl_int (integrable_const (1 : ℝ)) (.of_forall fun ω ↦
          Real.exp_le_one_iff.mpr (by nlinarith [hV'_nn ω, sq_nonneg t]))).trans_eq
          (EventuallyEq.of_eq (condExp_const (ℱ.le n) (1 : ℝ)))] with ω h0ω h1ω
      change 0 ≤ P[l | ℱ n] ω at h0ω; change P[l | ℱ n] ω ≤ 1 at h1ω
      dsimp only [l_seq]; rw [max_eq_right h0ω, min_eq_right h1ω]
    filter_upwards [tendsto_ae_condExp (ℱ := ℱ) l,
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (iSup_le ℱ.le) hl_sm_sup hl_int),
      ae_all_iff.mpr hl_seq_ae] with ω hm hce hseq
    exact (hce ▸ hm).congr fun n ↦ (hseq n).symm
  let E_lim : ℕ → Ω → ℂ := fun n ω ↦
    Complex.exp (Complex.I * (t : ℂ) * ((a n * (M n ω - Mlim' ω) : ℝ) : ℂ))
  have hK_all (K : ℕ) : ∀ᵐ ω ∂P, V' ω < (K : ℝ) + 1 / 2 →
      Tendsto (fun n ↦ P[E_lim n | ℱ n] ω) atTop
        (𝓝 (charFun (gaussianKernel (V' ω) : Measure ℝ) t)) := by
    let c : ℝ := (K : ℝ) + 1
    have hc_nn : 0 ≤ c := by positivity
    let Z₀ : Ω → ℝ := fun ω ↦ 1 + Real.exp (t ^ 2 * c / 2) * (1 + |t| * S₀ ω)
    let Z : Ω → ℝ := fun ω ↦ 2 * |t| ^ 3 * c * S₀ ω + Real.exp (t ^ 2 * c / 2) + Z₀ ω
    have hZ_int : Integrable Z P :=
      ((hS₀_int.const_mul (2 * |t| ^ 3 * c)).add (integrable_const _)).add
        ((integrable_const (1 : ℝ)).add
          (((integrable_const (1 : ℝ)).add (hS₀_int.const_mul |t|)).const_mul _))
    let errFun (n : ℕ) (q : Ω → ℝ) : Ω → ℝ := tailErrFun (Q n) (U n) S₀ (l_seq n) c t q
    have herr_meas (n : ℕ) {q : Ω → ℝ} (hq : Measurable[mΩ] q) :
        AEStronglyMeasurable (errFun n q) P :=
      Measurable.aestronglyMeasurable <| Measurable.ite (hQ_meas n measurableSet_Iic)
        (((hU_meas n).const_mul _).add ((continuous_abs.measurable.comp
          (((hq.const_mul _).neg.exp).sub ((hl_seq_sm n).mono (ℱ.le n)).measurable)).const_mul _))
        (measurable_const.add ((measurable_const.add (hS₀_meas.const_mul _)).const_mul _))
    have herr_nn (n : ℕ) (q : Ω → ℝ) (ω : Ω) : 0 ≤ errFun n q ω := by
      have hU_nn : 0 ≤ U n ω := ENNReal.toReal_nonneg
      dsimp only [errFun, tailErrFun]; split_ifs <;> positivity [hU_nn, hS₀_nn ω]
    have herr_bd (n : ℕ) {q : Ω → ℝ} (hq_nn : ∀ ω, 0 ≤ q ω) : ∀ᵐ ω ∂P, errFun n q ω ≤ Z ω := by
      filter_upwards [hU_bd n] with ω ⟨hUS, _⟩
      dsimp only [errFun, tailErrFun, Z, Z₀]; split_ifs
      · have hexp_le : |Real.exp (-(t ^ 2 / 2 * q ω)) - l_seq n ω| ≤ 1 := by
          have he1 := Real.exp_le_one_iff.mpr
            (by nlinarith [sq_nonneg t, hq_nn ω] : -(t ^ 2 / 2 * q ω) ≤ 0)
          rw [abs_le]
          constructor <;> linarith [(Real.exp_pos (-(t ^ 2 / 2 * q ω))).le, hl_seq_range n ω]
        have hZ0 : 0 ≤ 1 + Real.exp (t ^ 2 * c / 2) * (1 + |t| * S₀ ω) := by positivity [hS₀_nn ω]
        linarith [mul_le_mul_of_nonneg_left hUS (by positivity : 0 ≤ 2 * |t| ^ 3 * c),
          mul_le_of_le_one_right (Real.exp_pos (t ^ 2 * c / 2)).le hexp_le]
      · have h1 : 0 ≤ 2 * |t| ^ 3 * c * S₀ ω + Real.exp (t ^ 2 * c / 2) := by positivity [hS₀_nn ω]
        linarith
    have hstep_n (n : ℕ) :
        ∀ᵐ ω ∂P, ‖P[E_lim n | ℱ n] ω - (l_seq n ω : ℂ)‖ ≤ P[errFun n (Q n) | ℱ n] ω :=
      condExp_exp_sub_l_seq_le hc_nn hS₀_nn hS₀_int (fun _ ↦ ENNReal.toReal_nonneg)
        (fun _ _ ↦ rfl) (hξ_sm n)
        (fun r ↦ ((hM.integrable (n + r)).sub (hM.integrable (n + r + 1))).const_mul (a n))
        (fun r ↦ by
          rw [show (fun ω ↦ a n * (M (n + r) ω - M (n + r + 1) ω)) =
              fun ω ↦ a n • (M (n + r) ω - M (n + r + 1) ω) from rfl]
          refine (condExp_smul (a n) _ (ℱ (n + r))).trans <| (Filter.EventuallyEq.fun_comp
            (condExp_sub (hM.integrable (n + r)) (hM.integrable (n + r + 1)) (ℱ (n + r)))
            (a n • ·)).trans ?_
          rw [condExp_of_stronglyMeasurable (ℱ.le _) (hM.stronglyAdapted _) (hM.integrable _)]
          filter_upwards [hM.condExp_ae_eq (Nat.le_succ (n + r))] with ω hω; simp [hω])
        (hξ_bd n) (hU_bd n) (hQ_eq.mono fun _ h ↦ h n) hMlim'_lim (hl_seq_sm n) (hl_seq_range n)
        hZ_int (fun q hqm ↦ herr_meas n hqm) (fun q hq0 ↦ herr_bd n hq0)
    have hG_lim_BK : ∀ᵐ ω ∂P, ω ∈ {ω | V' ω < (K : ℝ) + 1 / 2} →
        Tendsto (fun n ↦ errFun n (Q n) ω) atTop (𝓝 0) := by
      filter_upwards [hQV_lim, hU_lim, hl_seq_lim] with ω ⟨hQ_tend, _⟩ hU_tend hl_tend hBK
      have hlt_c : V' ω < c := by dsimp only [Set.mem_ofPred_eq, c] at hBK ⊢; linarith
      have hexp_lim : Tendsto (fun n ↦ Real.exp (-(t ^ 2 / 2 * Q n ω))) atTop (𝓝 (l ω)) := by
        rw [show l ω = Real.exp (-(t ^ 2 / 2 * V' ω)) by dsimp only [l]; congr 1; ring]
        exact (Real.continuous_exp.tendsto _).comp ((hQ_tend.const_mul (t ^ 2 / 2)).neg)
      have hsum0 := ((hU_tend.const_mul (2 * |t| ^ 3 * c)).add
        (((hexp_lim.sub hl_tend).abs).const_mul (Real.exp (t ^ 2 * c / 2))))
      rw [mul_zero, sub_self, abs_zero, mul_zero, add_zero] at hsum0
      exact hsum0.congr' ((hQ_tend.eventually (gt_mem_nhds hlt_c)).mono fun _ hn ↦ by
        simp [errFun, tailErrFun, hn.le])
    have hce_G := ae_tendsto_condExp_of_dominated_on (hV'_meas_sup measurableSet_Iio)
      (fun n ↦ herr_meas n (hQ_meas n)) (fun n ↦ .of_forall (herr_nn n (Q n)))
      (fun n ↦ herr_bd n fun _ ↦ ENNReal.toReal_nonneg) hZ_int hG_lim_BK
    filter_upwards [ae_all_iff.mpr hstep_n, hce_G, hl_seq_lim] with ω hbd hG0 hlω hBK
    rw [show charFun (gaussianKernel (V' ω) : Measure ℝ) t = (l ω : ℂ) by
      rw [charFun_gaussianKernel, Real.coe_toNNReal _ (hV'_nn ω), Complex.ofReal_exp]
      congr 1; push_cast; ring]
    simpa only [zero_add] using ((squeeze_zero_norm hbd (hG0 hBK)).add
      ((Complex.continuous_ofReal.tendsto _).comp hlω)).congr fun n ↦
        sub_add_cancel (P[E_lim n | ℱ n] ω) (l_seq n ω : ℂ)
  filter_upwards [ae_all_iff.mpr hK_all] with ω hω
  obtain ⟨K, hK⟩ := exists_nat_gt (V' ω); exact hω K (by linarith)

/-- **Conditional martingale tail central limit theorem** (dominated-increment form): if $(M_n)$ is
an $L^2$-bounded $(\mathcal{F}_n)$-martingale converging almost surely to $M_\infty$, an integrable
envelope $S \in L^1(P)$ dominates $\sqrt{n + 1}\,|M_{n+1} - M_n|$ almost surely for every $n$, and
$n \sum_{k=0}^\infty (M_{n+k+1} - M_{n+k})^2 \to V$ almost surely, then $\sqrt{n}(M_n - M_\infty)$
converges almost surely conditionally along $(\mathcal{F}_n)$ to $\mathcal{N}(0, V_+)$. -/
theorem Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_dom {S : Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω))) (hS_int : Integrable S P)
    (hS_dom : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω| ≤ S ω)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) :=
  almostSureCondConverges_scale_mul_sub_limit_gaussian (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_le_sqrt (by linarith)) hM hM_L2 hM_lim hS_int hS_dom hqv
    (hqv.mono fun _ hω ↦ hω.congr fun n ↦ by rw [Real.sq_sqrt (Nat.cast_nonneg n)])

omit [IsProbabilityMeasure P] in
private lemma exists_integrable_dom_of_lintegral_iSup_lt_top (hM : Martingale M ℱ P)
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤) :
    ∃ S : Ω → ℝ, Integrable S P ∧
      ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω| ≤ S ω := by
  let G : Ω → ℝ≥0∞ := fun ω ↦
    ⨆ n : ℕ, ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)
  have hG_meas : Measurable[mΩ] G := Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
    (((continuous_abs.comp_stronglyMeasurable (((hM.stronglyAdapted (n + 1)).sub
      ((hM.stronglyAdapted n).mono (ℱ.mono (Nat.le_succ n)))).mono
        (ℱ.le (n + 1)))).const_mul _).measurable)
  exact ⟨fun ω ↦ (G ω).toReal, integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hdom.ne,
    fun n ↦ (ae_lt_top hG_meas hdom.ne).mono fun ω hω ↦
      (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hω.ne
        (le_iSup (fun k : ℕ ↦
          ENNReal.ofReal (Real.sqrt ((k : ℝ) + 1) * |M (k + 1) ω - M k ω|)) n))⟩

/-- **Conditional martingale tail central limit theorem**: if $(M_n)$ is an $L^2$-bounded
$(\mathcal{F}_n)$-martingale converging almost surely to $M_\infty$ with
$\int^- (\sup_n \sqrt{n + 1}\,|M_{n+1} - M_n|)\,\mathrm{d}P < \infty$ and
$n \sum_{k=0}^\infty (M_{n+k+1} - M_{n+k})^2 \to V$ almost surely, then $\sqrt{n}(M_n - M_\infty)$
converges almost surely conditionally along $(\mathcal{F}_n)$ to $\mathcal{N}(0, V_+)$. -/
theorem Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω)))
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) :=
  let ⟨_, hS_int, hS_dom⟩ := exists_integrable_dom_of_lintegral_iSup_lt_top hM hdom
  Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_dom
    hM hM_L2 hM_lim hS_int hS_dom hqv

/-- Variant of `Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian` with scaling
$\sqrt{n + 1}\,(M_n - M_\infty)$. -/
theorem Martingale.almostSureCondConverges_sqrt_add_one_mul_sub_limit_gaussian
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω)))
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt ((n : ℝ) + 1) * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) := by
  obtain ⟨_, hS_int, hS_dom⟩ := exists_integrable_dom_of_lintegral_iSup_lt_top hM hdom
  refine almostSureCondConverges_scale_mul_sub_limit_gaussian
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ le_rfl) hM hM_L2 hM_lim hS_int hS_dom hqv ?_
  filter_upwards [hqv] with ω hω
  have hp := tendsto_succ_div_nat.mul hω; rw [one_mul] at hp
  refine hp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; rw [Real.sq_sqrt (by positivity)]; field_simp [hn0]

/-- Forward-shifted tail quadratic variation form of
`Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian` with
$n \sum_{k=0}^\infty (M_{n+k+2} - M_{n+k+1})^2 \to V$ almost surely. -/
theorem Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_qv_succ
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω)))
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k + 2) ω - M (n + k + 1) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) :=
  Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian hM hM_L2 hM_lim hdom <|
    hqv.mono fun ω hω ↦ tendsto_mul_tsum_of_succ (f := fun j ↦ (M (j + 1) ω - M j ω) ^ 2) <|
      hω.congr fun n ↦ congrArg ((n : ℝ) * ·) <| tsum_congr fun k ↦ by
        rw [show n + k + 2 = n + 1 + k + 1 by omega, show n + k + 1 = n + 1 + k by omega]

/-- Backward-indexed tail quadratic variation form of
`Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian` with
$n \sum_{k=0}^\infty (M_{n+k-1} - M_{n+k})^2 \to V$ almost surely. -/
theorem Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_qv_prev
    (hM : Martingale M ℱ P) (hM_L2 : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω)))
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M (n + 1) ω - M n ω|)) ∂P < ⊤)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k - 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) :=
  Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian hM hM_L2 hM_lim hdom <|
    hqv.mono fun ω hω ↦ tendsto_mul_tsum_of_pred (f := fun j ↦ (M (j + 1) ω - M j ω) ^ 2) <|
      hω.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ congrArg ((n : ℝ) * ·) <|
        tsum_congr fun k ↦ by rw [show n + k - 1 + 1 = n + k by omega]; ring)

private lemma exists_eLpNorm_two_bdd_of_ae_abs_bdd (hM : Martingale M ℱ P)
    (hbdd : ∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, |M n ω| ≤ C) :
    ∃ K : ℝ≥0, ∀ n, eLpNorm (M n) 2 P ≤ K :=
  let ⟨C, hC⟩ := hbdd
  ⟨Real.toNNReal (max C 0), fun n ↦ by
    simpa [measure_univ] using eLpNorm_le_of_ae_nnNorm_bound (p := 2)
      ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable
      ((hC n).mono fun _ hω ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          Real.coe_toNNReal _ (le_max_right C 0)]
        exact hω.trans (le_max_left C 0))⟩

/-- Conditional martingale tail central limit theorem for uniformly almost surely bounded
martingales with $n \sum_{k=0}^\infty (M_{n+k} - M_{n+k+1})^2 \to V$ almost surely. -/
theorem Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_bdd
    (hM : Martingale M ℱ P) (hbdd : ∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, |M n ω| ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω)))
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M n ω - M (n + 1) ω|)) ∂P < ⊤)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k) ω - M (n + k + 1) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) :=
  Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian
    hM (exists_eLpNorm_two_bdd_of_ae_abs_bdd hM hbdd) hM_lim
    (by simpa only [abs_sub_comm (M _ _) (M (_ + 1) _)] using hdom)
    (hqv.mono fun _ hω ↦ hω.congr fun _ ↦ congrArg _ <| tsum_congr fun _ ↦ by ring)

/-- Conditional martingale tail central limit theorem for uniformly almost surely bounded
martingales with 1-based backward tail quadratic variation
$n \sum_{k=0}^\infty (M_{n+k-1} - M_{n+k})^2 \to V$ almost surely. -/
theorem Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_bdd_of_qv_prev
    (hM : Martingale M ℱ P) (hbdd : ∃ C : ℝ, ∀ n, ∀ᵐ ω ∂P, |M n ω| ≤ C)
    (hM_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (Mlim ω)))
    (hdom : ∫⁻ ω, (⨆ n : ℕ,
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * |M n ω - M (n + 1) ω|)) ∂P < ⊤)
    (hqv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (M (n + k - 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (V ω))) :
    AlmostSureCondConverges P (fun n ↦ ℱ n) ℱ.le
      (fun n ω ↦ Real.sqrt n * (M n ω - Mlim ω)) (fun ω ↦ gaussianKernel (V ω)) :=
  Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_qv_prev
    hM (exists_eLpNorm_two_bdd_of_ae_abs_bdd hM hbdd) hM_lim
    (by simpa only [abs_sub_comm (M _ _) (M (_ + 1) _)] using hdom) hqv

end MainTheorem

end MartingaleTailCLT

end ProbabilityTheory
