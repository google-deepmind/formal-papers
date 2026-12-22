module

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick

import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Gaussian
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Hypothesis-Testing Trade-Off Functions, $f$-Differential Privacy, and Hockey-Stick Divergence

This module formalizes hypothesis-testing trade-off functions $T(P, Q)$ for $f$-differential
privacy (Dong, Roth, and Su, 2022), valid trade-off characterizations and parallel-composition
lower convex envelopes, Neyman–Pearson optimality attainment on $T(P, Q)$, and the hockey-stick
divergence bridge to $(\varepsilon, \delta)$-indistinguishability and likelihood-ratio tail
profiles (Wang, Gao, and Su, 2022):

1. **Trade-off functions $T(P, Q)$**: definition via infimal Type II error probability
   $1 - \beta_\varphi(Q)$ over randomized tests $\varphi$ with $\beta_\varphi(P) \le \alpha$,
   unit-interval bounds, boundary evaluation $T(P, Q)(1) = 0$, self-trade-off identity
   $T(P, P)(\alpha) = 1 - \alpha$, antitonicity, convexity, right-continuity at $0$ via
   dominated convergence on $(P + Q)$ Radon–Nikodym densities, continuity on $[0, 1]$, and
   post-processing data-processing inequality.
2. **Neyman–Pearson attainment on $T(P, Q)$**: exact attainment of $T(P, Q)(\alpha)$ by any most
   powerful test at level $\alpha$, singular-support attainment at $\alpha = 0$, threshold rule
   attainment at `npTest P Q k γ`, and lower-quantile attainment at interior levels
   $\alpha \in (0, 1)$.
3. **Valid trade-off functions and parallel-composition envelopes**: `IsTradeOffFunction`
   characterizing convex, continuous, antitone functions on $[0, 1]$ bounded between $0$ and
   $1 - \alpha$, closure of `tradeOff P Q` for probability measures, and closure of the lower
   convex envelope `Convex.convexEnvelopeOf (Set.Icc 0 1) (fun α ↦ ⨅ i, f i α)` over a finite
   nonempty family of trade-off functions.
4. **$f$-differential privacy (`IsAdjFDP`) and $(\varepsilon, \delta)$-indistinguishability**:
   adjacency-indexed $f$-DP, monotonicity in the trade-off curve, measurable post-processing
   invariance, the piecewise-linear trade-off curve `epsDeltaTradeOff`, exact equivalence between
   `IsApproxIndistinguishable ε δ P Q` and $T(P, Q) \ge f_{\varepsilon, \delta}$ on $[0, 1]$,
   and the bridge to `IsDifferentiallyPrivate`.
5. **Hockey-stick divergence and likelihood-ratio tail profiles**: `expHockeyStickDiv`,
   nonnegativity, randomized-test supremum representation, equivalence with
   `IsApproxIndistinguishable` and signed-measure total variation at $\varepsilon = 0$, dual
   variational representation via $T(P, Q)$, and exact Radon–Nikodym and log-likelihood-ratio
   tail identities.
6. **Non-vacuity and sharpness witnesses on `Bool`**: explicit non-degenerate trade-off
   curve strictly below $1 - \alpha$ on binary mixtures, hockey-stick separation on `Bool`, and a
   negative witness violating `IsTradeOffFunction`.

## Main declarations

- `InformationTheory.tradeOff`, `InformationTheory.tradeOff_antitoneOn`,
  `InformationTheory.convexOn_tradeOff`, `InformationTheory.continuousWithinAt_tradeOff_zero`,
  `InformationTheory.continuousOn_tradeOff`, `InformationTheory.tradeOff_le_tradeOff_map`.
- `InformationTheory.tradeOff_eq_of_isMostPowerfulTest`, `InformationTheory.tradeOff_npTest_eq`,
  `InformationTheory.tradeOff_npQuantile_eq`.
- `InformationTheory.IsTradeOffFunction`, `InformationTheory.isTradeOffFunction_tradeOff`,
  `InformationTheory.isTradeOffFunction_convexEnvelopeOf_iInf`.
- `InformationTheory.IsAdjFDP`, `InformationTheory.IsAdjFDP.mono`,
  `InformationTheory.IsAdjFDP.map`, `InformationTheory.epsDeltaTradeOff`,
  `InformationTheory.isApproxIndistinguishable_iff_tradeOff`,
  `InformationTheory.isDifferentiallyPrivate_iff_isAdjFDP`.
- `InformationTheory.expHockeyStickDiv`,
  `InformationTheory.expHockeyStickDiv_eq_hockeyStickDivReal_add_max`,
  `InformationTheory.expHockeyStickDiv_eq_hockeyStickDivReal`,
  `InformationTheory.isApproxIndistinguishable_iff_expHockeyStickDiv`,
  `InformationTheory.expHockeyStickDiv_eq_rnDeriv_tail`,
  `InformationTheory.expHockeyStickDiv_eq_llr_tail`.
- `InformationTheory.exists_isTradeOffFunction_bool`,
  `InformationTheory.not_isTradeOffFunction_const_two`.

## References

* Buxin Su, Weijie Su, Chendi Wang, *A Sieve-Accelerated Quadrature Method for Exact Privacy
  Accounting in the 2020 U.S. Decennial Census*, arXiv:2606.29835 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InformationTheory

/-! ### Helper bridges to Radon–Nikodym densities on `P + Q` -/

section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma ac_add_left (P Q : Measure X) : P ≪ P + Q :=
  Measure.AbsolutelyContinuous.rfl.add_right Q

private lemma ac_add_right (P Q : Measure X) : Q ≪ P + Q := by
  rw [add_comm]
  exact Measure.AbsolutelyContinuous.rfl.add_right P

private lemma integrable_mul_rnDeriv_left (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun x ↦ φ x * (P.rnDeriv (P + Q) x).toReal) (P + Q) :=
  ((integrable_toReal_rnDeriv_mul_iff (ac_add_left P Q)).2 (hφ.integrable P)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integrable_mul_rnDeriv_right (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun x ↦ φ x * (Q.rnDeriv (P + Q) x).toReal) (P + Q) :=
  ((integrable_toReal_rnDeriv_mul_iff (ac_add_right P Q)).2 (hφ.integrable Q)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma testPower_eq_integral_rnDeriv_left (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (φ : X → ℝ) :
    testPower φ P = ∫ x, φ x * (P.rnDeriv (P + Q) x).toReal ∂(P + Q) := by
  rw [testPower_def, ← integral_toReal_rnDeriv_mul (ac_add_left P Q)]
  congr 1 with x
  ring

private lemma testPower_eq_integral_rnDeriv_right (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (φ : X → ℝ) :
    testPower φ Q = ∫ x, φ x * (Q.rnDeriv (P + Q) x).toReal ∂(P + Q) := by
  rw [testPower_def, ← integral_toReal_rnDeriv_mul (ac_add_right P Q)]
  congr 1 with x
  ring

private lemma measurableSet_rnDeriv_add_lt (P Q : Measure X) (ε : ℝ) :
    MeasurableSet
      {x | Real.exp ε * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal} :=
  measurableSet_lt (measurable_const.mul (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal)
    (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal

private lemma testPower_sub_exp_mul_le_event (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ) {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    let E₀ : Set X :=
      {x | Real.exp ε * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal}
    testPower φ P - Real.exp ε * testPower φ Q ≤ P.real E₀ - Real.exp ε * Q.real E₀ := by
  intro E₀
  let p : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal
  have hE₀ : MeasurableSet E₀ := measurableSet_rnDeriv_add_lt P Q ε
  have hind := isRandomizedTest_indicator_one hE₀
  have hint_φ : Integrable (fun x ↦ φ x * (p x - Real.exp ε * q x)) (P + Q) := by
    refine ((integrable_mul_rnDeriv_left P Q hφ).sub
      ((integrable_mul_rnDeriv_right P Q hφ).const_mul (Real.exp ε))).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hint_E₀ : Integrable (fun x ↦ E₀.indicator 1 x * (p x - Real.exp ε * q x)) (P + Q) := by
    refine ((integrable_mul_rnDeriv_left P Q hind).sub
      ((integrable_mul_rnDeriv_right P Q hind).const_mul (Real.exp ε))).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hmono : ∫ x, φ x * (p x - Real.exp ε * q x) ∂(P + Q) ≤
      ∫ x, E₀.indicator 1 x * (p x - Real.exp ε * q x) ∂(P + Q) := by
    refine integral_mono hint_φ hint_E₀ fun x ↦ ?_
    by_cases hx : x ∈ E₀
    · rw [indicator_of_mem hx, Pi.one_apply, one_mul]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (le_of_lt hx)) (hφ.le_one x)
    · rw [indicator_of_notMem hx, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg x) (sub_nonpos.mpr (not_lt.mp hx))
  have hlhs : ∫ x, φ x * (p x - Real.exp ε * q x) ∂(P + Q) =
      testPower φ P - Real.exp ε * testPower φ Q := by
    rw [testPower_eq_integral_rnDeriv_left P Q φ, testPower_eq_integral_rnDeriv_right P Q φ,
      ← integral_const_mul, ← integral_sub (integrable_mul_rnDeriv_left P Q hφ)
        ((integrable_mul_rnDeriv_right P Q hφ).const_mul (Real.exp ε))]
    congr 1 with x
    ring
  have hrhs : ∫ x, E₀.indicator 1 x * (p x - Real.exp ε * q x) ∂(P + Q) =
      P.real E₀ - Real.exp ε * Q.real E₀ := by
    rw [← testPower_indicator_one hE₀ P, ← testPower_indicator_one hE₀ Q,
      testPower_eq_integral_rnDeriv_left P Q, testPower_eq_integral_rnDeriv_right P Q,
      ← integral_const_mul, ← integral_sub (integrable_mul_rnDeriv_left P Q hind)
        ((integrable_mul_rnDeriv_right P Q hind).const_mul (Real.exp ε))]
    congr 1 with x
    ring
  rwa [hlhs, hrhs] at hmono

private lemma isRandomizedTest_one_sub {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    IsRandomizedTest (fun x ↦ 1 - φ x) :=
  isRandomizedTest_iff.2 ⟨measurable_const.sub hφ.measurable,
    fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), by linarith [hφ.nonneg x]⟩⟩

private lemma testPower_one_sub (P : Measure X) [IsProbabilityMeasure P]
    {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    testPower (fun x ↦ 1 - φ x) P = 1 - testPower φ P := by
  rw [testPower_def, integral_sub (integrable_const 1) (hφ.integrable P), integral_const,
    smul_eq_mul, mul_one, probReal_univ, testPower_def]

private lemma antitoneOn_Icc_of_convexOn_of_at_one_le {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f 1 ≤ f x) :
    AntitoneOn f (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hx1 : 0 < 1 - x := sub_pos.mpr (hlt.trans_le hy.2)
    let t : ℝ := (1 - y) / (1 - x)
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) hx1.le
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hx1).mpr (by linarith))
    have hcomb : t * x + (1 - t) * 1 = y := by
      dsimp only [t]
      field_simp [hx1.ne']
      ring
    have hcvx := hconv.2 hx (right_mem_Icc.mpr zero_le_one) ht_nn h1t_nn (add_sub_cancel t 1)
    simp only [smul_eq_mul, hcomb] at hcvx
    have hbound : t * f x + (1 - t) * f 1 ≤ t * f x + (1 - t) * f x :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hle1 x hx) h1t_nn) _
    linarith

end Helpers

/-! ### Hypothesis-testing trade-off functions $T(P, Q)$ -/

section TradeOff

variable {X : Type*} [MeasurableSpace X]

/-- The hypothesis-testing trade-off function $T(P, Q)(\alpha)$ is the infimal Type II error
probability $1 - \beta_\varphi(Q)$ over all randomized tests $\varphi : X \to [0, 1]$ achieving
Type I error probability $\beta_\varphi(P) \le \alpha$. -/
@[expose] noncomputable def tradeOff (P Q : Measure X) (α : ℝ) : ℝ :=
  PaperLib.InformationTheory.tradeoff P Q α

/-- Definitional unfolding of `InformationTheory.tradeOff`. -/
lemma tradeOff_def (P Q : Measure X) (α : ℝ) :
    tradeOff P Q α =
      sInf {1 - testPower φ Q | (φ : X → ℝ) (_ : IsRandomizedTest φ) (_ : testPower φ P ≤ α)} := by
  rw [tradeOff, PaperLib.InformationTheory.tradeoff_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨φ, ⟨hφ, hφP⟩, hy⟩ ↦ ⟨φ, hφ, hφP, hy⟩,
    fun ⟨φ, hφ, hφP, hy⟩ ↦ ⟨φ, ⟨hφ, hφP⟩, hy⟩⟩

private lemma bddBelow_tradeOff_set (P Q : Measure X) [IsFiniteMeasure Q] (α : ℝ) :
    BddBelow
      {1 - testPower φ Q | (φ : X → ℝ) (_ : IsRandomizedTest φ) (_ : testPower φ P ≤ α)} := by
  refine ⟨1 - Q.real univ, ?_⟩
  rintro _ ⟨φ, hφ, -, rfl⟩
  have hQ : testPower φ Q ≤ Q.real univ := by
    rw [testPower_def]
    calc
      ∫ x, φ x ∂Q ≤ ∫ _ : X, (1 : ℝ) ∂Q :=
        integral_mono (hφ.integrable Q) (integrable_const 1) hφ.le_one
      _ = Q.real univ := by simp
  linarith

private lemma nonempty_tradeOff_set (P Q : Measure X) {α : ℝ} (hα : 0 ≤ α) :
    {1 - testPower φ Q | (φ : X → ℝ) (_ : IsRandomizedTest φ) (_ : testPower φ P ≤ α)}.Nonempty :=
  ⟨1 - testPower (0 : X → ℝ) Q, 0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
    by simpa using hα, rfl⟩

/-- Under a probability measure $Q$, $T(P, Q)(\alpha) \ge 0$ for every $\alpha \in \mathbb{R}$. -/
lemma tradeOff_nonneg (P Q : Measure X) [IsProbabilityMeasure Q] (α : ℝ) :
    0 ≤ tradeOff P Q α :=
  PaperLib.InformationTheory.tradeoff_nonneg P Q α

/-- Under a probability measure $Q$ and $\alpha \ge 0$, $T(P, Q)(\alpha) \le 1$. -/
lemma tradeOff_le_one (P Q : Measure X) [IsProbabilityMeasure Q] {α : ℝ} (_hα : 0 ≤ α) :
    tradeOff P Q α ≤ 1 :=
  PaperLib.InformationTheory.tradeoff_le_one P Q α

/-- Under a probability measure $Q$ and $\alpha \ge 0$, $T(P, Q)(\alpha) \in [0, 1]$. -/
lemma tradeOff_mem_Icc (P Q : Measure X) [IsProbabilityMeasure Q] {α : ℝ} (_hα : 0 ≤ α) :
    tradeOff P Q α ∈ Icc (0 : ℝ) 1 :=
  PaperLib.InformationTheory.tradeoff_mem_Icc P Q α

/-- For probability measures $P, Q$ and $\alpha \in [0, 1]$, $T(P, Q)(\alpha) \le 1 - \alpha$. -/
theorem tradeOff_le_one_sub (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff P Q α ≤ 1 - α :=
  PaperLib.InformationTheory.tradeoff_le_one_sub P Q hα

/-- For probability measures $P, Q$, $T(P, Q)(1) = 0$. -/
@[simp] theorem tradeOff_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tradeOff P Q 1 = 0 :=
  PaperLib.InformationTheory.tradeoff_one P Q

/-- For any probability measure $P$ and $\alpha \in [0, 1]$, $T(P, P)(\alpha) = 1 - \alpha$. -/
theorem tradeOff_self (P : Measure X) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff P P α = 1 - α :=
  PaperLib.InformationTheory.tradeoff_self P hα

/-- For a finite measure $Q$, $T(P, Q)$ is antitone on $[0, \infty)$. -/
theorem tradeOff_antitoneOn_Ici (P Q : Measure X) [IsFiniteMeasure Q] :
    AntitoneOn (tradeOff P Q) (Ici (0 : ℝ)) :=
  PaperLib.InformationTheory.tradeoff_antitoneOn_Ici P Q

/-- For a finite measure $Q$, $T(P, Q)$ is antitone on $[0, 1]$. -/
theorem tradeOff_antitoneOn (P Q : Measure X) [IsFiniteMeasure Q] :
    AntitoneOn (tradeOff P Q) (Icc (0 : ℝ) 1) :=
  PaperLib.InformationTheory.tradeoff_antitoneOn P Q

/-- For finite measures $P, Q$, $T(P, Q)$ is convex on $[0, \infty)$. -/
theorem convexOn_tradeOff_Ici (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ConvexOn ℝ (Ici (0 : ℝ)) (tradeOff P Q) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hle_sum : ∀ r₁ ∈
        {1 - testPower φ Q | (φ : X → ℝ) (_ : IsRandomizedTest φ) (_ : testPower φ P ≤ x)},
      ∀ r₂ ∈
        {1 - testPower φ Q | (φ : X → ℝ) (_ : IsRandomizedTest φ) (_ : testPower φ P ≤ y)},
      tradeOff P Q (a * x + b * y) ≤ a * r₁ + b * r₂ := by
    rintro _ ⟨φ₁, hφ₁, hφ₁P, rfl⟩ _ ⟨φ₂, hφ₂, hφ₂P, rfl⟩
    let φ : X → ℝ := fun z ↦ a * φ₁ z + b * φ₂ z
    have hφ_mem : ∀ z, φ z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
      refine ⟨add_nonneg (mul_nonneg ha (hφ₁.nonneg z)) (mul_nonneg hb (hφ₂.nonneg z)), ?_⟩
      calc
        a * φ₁ z + b * φ₂ z ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hφ₁.le_one z) ha)
            (mul_le_mul_of_nonneg_left (hφ₂.le_one z) hb)
        _ = 1 := by linarith
    have hφ_rand : IsRandomizedTest φ :=
      isRandomizedTest_iff.2
        ⟨(hφ₁.measurable.const_mul a).add (hφ₂.measurable.const_mul b), hφ_mem⟩
    have hpowP : testPower φ P = a * testPower φ₁ P + b * testPower φ₂ P := by
      simp only [testPower_def, φ]
      rw [integral_add ((hφ₁.integrable P).const_mul a) ((hφ₂.integrable P).const_mul b),
        integral_const_mul, integral_const_mul]
    have hpowQ : testPower φ Q = a * testPower φ₁ Q + b * testPower φ₂ Q := by
      simp only [testPower_def, φ]
      rw [integral_add ((hφ₁.integrable Q).const_mul a) ((hφ₂.integrable Q).const_mul b),
        integral_const_mul, integral_const_mul]
    have hφP_le : testPower φ P ≤ a * x + b * y :=
      hpowP ▸ add_le_add (mul_le_mul_of_nonneg_left hφ₁P ha) (mul_le_mul_of_nonneg_left hφ₂P hb)
    have hval : 1 - testPower φ Q = a * (1 - testPower φ₁ Q) + b * (1 - testPower φ₂ Q) := by
      rw [hpowQ]
      linear_combination -hab
    rw [← hval, tradeOff_def]
    exact csInf_le (bddBelow_tradeOff_set P Q (a * x + b * y)) ⟨φ, hφ_rand, hφP_le, rfl⟩
  have hstep1 : ∀ r₂ ∈
        {1 - testPower φ Q | (φ : X → ℝ) (_ : IsRandomizedTest φ) (_ : testPower φ P ≤ y)},
      tradeOff P Q (a * x + b * y) ≤ a * tradeOff P Q x + b * r₂ := by
    intro r₂ hr₂
    have hdiv : (tradeOff P Q (a * x + b * y) - b * r₂) / a ≤ tradeOff P Q x := by
      conv_rhs => rw [tradeOff_def]
      refine le_csInf (nonempty_tradeOff_set P Q hx) fun r₁ hr₁ ↦ ?_
      rw [div_le_iff₀ ha_pos]
      linarith [hle_sum r₁ hr₁ r₂ hr₂]
    rw [div_le_iff₀ ha_pos] at hdiv
    linarith
  have hdiv2 : (tradeOff P Q (a * x + b * y) - a * tradeOff P Q x) / b ≤ tradeOff P Q y := by
    conv_rhs => rw [tradeOff_def]
    refine le_csInf (nonempty_tradeOff_set P Q hy) fun r₂ hr₂ ↦ ?_
    rw [div_le_iff₀ hb_pos]
    linarith [hstep1 r₂ hr₂]
  rw [div_le_iff₀ hb_pos] at hdiv2
  simpa only [smul_eq_mul] using show tradeOff P Q (a * x + b * y) ≤
    a * tradeOff P Q x + b * tradeOff P Q y by linarith

/-- For finite measures $P, Q$, $T(P, Q)$ is convex on $[0, 1]$. -/
theorem convexOn_tradeOff (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (tradeOff P Q) :=
  (convexOn_tradeOff_Ici P Q).subset Icc_subset_Ici_self (convex_Icc 0 1)

private lemma continuousWithinAt_tradeOff_zero_Ici (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ContinuousWithinAt (tradeOff P Q) (Ici (0 : ℝ)) 0 := by
  let p₀ : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  let p₁ : X → ℝ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal
  let φ₀ := npSingularTest P Q
  have hφ₀ : IsRandomizedTest φ₀ := isRandomizedTest_npSingularTest P Q
  have hmp₀ := isMostPowerfulTest_iff.1 (isMostPowerfulTest_npSingularTest P Q)
  have hT₀ : tradeOff P Q 0 = 1 - testPower φ₀ Q := by
    rw [tradeOff_def]
    refine IsLeast.csInf_eq ⟨⟨φ₀, hφ₀, hmp₀.2.1, rfl⟩, ?_⟩
    rintro _ ⟨φ, hφ, hφP, rfl⟩
    exact sub_le_sub_left (hmp₀.2.2 φ hφ hφP) 1
  let tail : ℕ → X → ℝ := fun n x ↦
    if 0 < p₀ x ∧ (n : ℝ) * p₀ x < p₁ x then p₁ x else 0
  have hm₀ : Measurable p₀ := (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
  have hm₁ : Measurable p₁ := (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal
  have htail_meas : ∀ n, Measurable (tail n) := fun n ↦
    Measurable.ite ((measurableSet_lt measurable_const hm₀).inter
      (measurableSet_lt (measurable_const.mul hm₀) hm₁)) hm₁ measurable_const
  have hp₁_int : Integrable p₁ (P + Q) := Measure.integrable_toReal_rnDeriv
  have htail_int : ∀ n, Integrable (tail n) (P + Q) := fun n ↦
    hp₁_int.mono' (htail_meas n).aestronglyMeasurable <| ae_of_all _ fun x ↦ by
      dsimp only [tail]
      split_ifs
      · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      · simp only [norm_zero]
        exact ENNReal.toReal_nonneg
  have htail_lim : Tendsto (fun n : ℕ ↦ ∫ x, tail n x ∂(P + Q)) atTop (𝓝 0) := by
    have h0_int : (∫ _ : X, (0 : ℝ) ∂(P + Q)) = 0 := by simp
    rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence p₁
      (fun n ↦ (htail_meas n).aestronglyMeasurable) hp₁_int (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · dsimp only [tail]
      split_ifs
      · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      · simp only [norm_zero]
        exact ENNReal.toReal_nonneg
    · by_cases hx0 : p₀ x = 0
      · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [tail, hx0])
      · have hx_pos : 0 < p₀ x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
        obtain ⟨N, hN⟩ := exists_nat_gt (p₁ x / p₀ x)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
        have hn_lt : p₁ x / p₀ x < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
        have hnot : ¬ (n : ℝ) * p₀ x < p₁ x := not_lt.mpr ((div_lt_iff₀ hx_pos).mp hn_lt).le
        simp [tail, hnot]
  have hlower : ∀ (n : ℕ) {α : ℝ}, 0 ≤ α →
      tradeOff P Q 0 - (n : ℝ) * α - ∫ x, tail n x ∂(P + Q) ≤ tradeOff P Q α := by
    intro n α hα
    rw [hT₀, tradeOff_def]
    refine le_csInf (nonempty_tradeOff_set P Q hα) ?_
    rintro _ ⟨φ, hφ, hφP, rfl⟩
    have hpt : ∀ x : X,
        φ x * p₁ x ≤ φ₀ x * p₁ x + (n : ℝ) * (φ x * p₀ x) + tail n x := by
      intro x
      have hp0_nn : 0 ≤ p₀ x := ENNReal.toReal_nonneg
      have hp1_nn : 0 ≤ p₁ x := ENNReal.toReal_nonneg
      have hφ_nn : 0 ≤ φ x := hφ.nonneg x
      have hφ_le : φ x ≤ 1 := hφ.le_one x
      have hφ₀_nn : 0 ≤ φ₀ x * p₁ x := mul_nonneg (hφ₀.nonneg x) hp1_nn
      have hn_nn : 0 ≤ (n : ℝ) * (φ x * p₀ x) :=
        mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hφ_nn hp0_nn)
      have htail_nn : 0 ≤ tail n x := by
        dsimp only [tail]
        split_ifs <;> [exact hp1_nn; exact le_rfl]
      rcases eq_or_lt_of_le hp0_nn with hx0 | hx0
      · have hsing : φ₀ x * p₁ x = p₁ x := by
          rcases eq_or_lt_of_le hp1_nn with hx1 | hx1
          · simp [← hx1]
          · simp [φ₀, npSingularTest_apply, p₀, p₁, ← hx0, hx1]
        have h1 : φ x * p₁ x ≤ p₁ x := mul_le_of_le_one_left hp1_nn hφ_le
        linarith
      · by_cases hcut : (n : ℝ) * p₀ x < p₁ x
        · have htail_eq : tail n x = p₁ x := by simp [tail, hx0, hcut]
          have h1 : φ x * p₁ x ≤ p₁ x := mul_le_of_le_one_left hp1_nn hφ_le
          linarith
        · have hle_n : p₁ x ≤ (n : ℝ) * p₀ x := not_lt.mp hcut
          have h1 : φ x * p₁ x ≤ (n : ℝ) * (φ x * p₀ x) := by
            calc
              φ x * p₁ x ≤ φ x * ((n : ℝ) * p₀ x) := mul_le_mul_of_nonneg_left hle_n hφ_nn
              _ = (n : ℝ) * (φ x * p₀ x) := by ring
          linarith
    have hi0 : Integrable (fun x ↦ φ₀ x * p₁ x) (P + Q) := integrable_mul_rnDeriv_right P Q hφ₀
    have hi1 : Integrable (fun x ↦ (n : ℝ) * (φ x * p₀ x)) (P + Q) :=
      (integrable_mul_rnDeriv_left P Q hφ).const_mul (n : ℝ)
    have hi01 : Integrable (fun x ↦ φ₀ x * p₁ x + (n : ℝ) * (φ x * p₀ x)) (P + Q) := hi0.add hi1
    have hint_lhs : Integrable (fun x ↦ φ x * p₁ x) (P + Q) :=
      integrable_mul_rnDeriv_right P Q hφ
    have hint_rhs : Integrable (fun x ↦ φ₀ x * p₁ x + (n : ℝ) * (φ x * p₀ x) + tail n x)
        (P + Q) :=
      hi01.add (htail_int n)
    have hint_mono := integral_mono hint_lhs hint_rhs hpt
    have hrhs_eq :
        ∫ x, (φ₀ x * p₁ x + (n : ℝ) * (φ x * p₀ x)) + tail n x ∂(P + Q) =
          testPower φ₀ Q + (n : ℝ) * testPower φ P + ∫ x, tail n x ∂(P + Q) := by
      rw [integral_add hi01 (htail_int n), integral_add hi0 hi1,
        integral_const_mul, ← testPower_eq_integral_rnDeriv_right P Q φ₀,
        ← testPower_eq_integral_rnDeriv_left P Q φ]
    have hlhs_eq : ∫ x, φ x * p₁ x ∂(P + Q) = testPower φ Q :=
      (testPower_eq_integral_rnDeriv_right P Q φ).symm
    rw [hlhs_eq, hrhs_eq] at hint_mono
    have hmulP : (n : ℝ) * testPower φ P ≤ (n : ℝ) * α :=
      mul_le_mul_of_nonneg_left hφP (Nat.cast_nonneg n)
    linarith
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  have htail_N : ∫ x, tail N x ∂(P + Q) < ε / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨ε / (2 * ((N : ℝ) + 1)), div_pos hε (by positivity), fun {α} hα_mem hdist ↦ ?_⟩
  have hα_nn : 0 ≤ α := hα_mem
  have hα_lt : α < ε / (2 * ((N : ℝ) + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg hα_nn] using hdist
  have hNα : (N : ℝ) * α < ε / 2 := by
    calc
      (N : ℝ) * α ≤ ((N : ℝ) + 1) * α := mul_le_mul_of_nonneg_right (by linarith) hα_nn
      _ < ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) := mul_lt_mul_of_pos_left hα_lt hN_pos
      _ = ε / 2 := by field_simp [hN_pos.ne']
  have hupper : tradeOff P Q α ≤ tradeOff P Q 0 :=
    tradeOff_antitoneOn_Ici P Q self_mem_Ici hα_mem hα_nn
  have hlow : tradeOff P Q 0 - ε < tradeOff P Q α := by
    have := hlower N hα_nn
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For finite measures $P, Q$, $T(P, Q)$ is continuous on $[0, 1]$ from the right at $0$. -/
theorem continuousWithinAt_tradeOff_zero (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ContinuousWithinAt (tradeOff P Q) (Icc (0 : ℝ) 1) 0 :=
  (continuousWithinAt_tradeOff_zero_Ici P Q).mono Icc_subset_Ici_self

/-- For finite measures $P, Q$, $T(P, Q)$ is continuous on $[0, \infty)$. -/
theorem continuousOn_tradeOff_Ici (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ContinuousOn (tradeOff P Q) (Ici (0 : ℝ)) :=
  (convexOn_tradeOff_Ici P Q).continuousOn_Ici (continuousWithinAt_tradeOff_zero_Ici P Q)

/-- For finite measures $P, Q$, $T(P, Q)$ is continuous on $[0, 1]$. -/
theorem continuousOn_tradeOff (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ContinuousOn (tradeOff P Q) (Icc (0 : ℝ) 1) :=
  (continuousOn_tradeOff_Ici P Q).mono Icc_subset_Ici_self

/-- **Post-processing (data-processing) inequality for trade-off functions**: for any measurable
map $g : X \to Y$, finite measure $Q$ on $X$, and $\alpha \ge 0$,
$T(P, Q)(\alpha) \le T(g_* P, g_* Q)(\alpha)$. -/
theorem tradeOff_le_tradeOff_map {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure Q] {g : X → Y} (hg : Measurable g)
    {α : ℝ} (_hα : 0 ≤ α) :
    tradeOff P Q α ≤ tradeOff (P.map g) (Q.map g) α :=
  PaperLib.InformationTheory.tradeoff_le_tradeoff_map P Q hg α

end TradeOff

/-! ### Neyman–Pearson optimality attainment on $T(P, Q)$ -/

section NeymanPearsonBridge

variable {X : Type*} [MeasurableSpace X]

/-- Any most powerful test $\varphi^*$ at level $\alpha$ attains $T(P, Q)(\alpha)$:
$T(P, Q)(\alpha) = 1 - \beta_{\varphi^*}(Q)$. -/
theorem tradeOff_eq_of_isMostPowerfulTest (P Q : Measure X) {α : ℝ} {φStar : X → ℝ}
    (hmp : IsMostPowerfulTest P Q α φStar) :
    tradeOff P Q α = 1 - testPower φStar Q :=
  PaperLib.InformationTheory.tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest hmp

/-- At level $\alpha = 0$, the singular-support test attains $T(P, Q)(0)$ for finite measures
$P, Q$. -/
theorem tradeOff_zero_eq (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tradeOff P Q 0 = 1 - testPower (npSingularTest P Q) Q :=
  PaperLib.InformationTheory.tradeoff_zero_eq_one_sub_testPower_npSingularTest P Q

/-- For finite measures $P, Q$, $k \ge 0$, and $\gamma \in [0, 1]$, the Neyman–Pearson threshold
test `npTest P Q k γ` attains $T(P, Q)$ at its own Type I level $\beta_{\varphi^*}(P)$. -/
theorem tradeOff_npTest_eq (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {k γ : ℝ} (hk : 0 ≤ k) (hγ : γ ∈ Icc (0 : ℝ) 1) :
    tradeOff P Q (testPower (npTest P Q k γ) P) = 1 - testPower (npTest P Q k γ) Q :=
  PaperLib.InformationTheory.tradeoff_npTest_eq P Q hk hγ

/-- For probability measures $P, Q$ and every interior level $\alpha \in (0, 1)$, the
quantile-calibrated Neyman–Pearson test attains $T(P, Q)(\alpha)$. -/
theorem tradeOff_npQuantile_eq (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeOff P Q α =
      1 - testPower (npTest P Q (npQuantileThreshold P Q α) (npQuantileWeight P Q α)) Q :=
  PaperLib.InformationTheory.tradeoff_npTest_npQuantile_eq P Q hα

/-- For probability measures $P, Q$ and every $\alpha \in [0, 1]$, there exists a most powerful
test $\varphi^*$ at level $\alpha$ with exact Type I size $\alpha$ attaining $T(P, Q)(\alpha)$. -/
theorem exists_isMostPowerfulTest_and_tradeOff_eq (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : X → ℝ, IsMostPowerfulTest P Q α φStar ∧ testPower φStar P = α ∧
      tradeOff P Q α = 1 - testPower φStar Q :=
  PaperLib.InformationTheory.exists_isMostPowerfulTest_and_tradeoff_eq P Q hα

end NeymanPearsonBridge

/-! ### Valid trade-off functions and parallel-composition lower convex envelopes -/

section TradeOffFunction

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a valid trade-off function if on $[0, 1]$ it is
convex, continuous, antitone, and satisfies $0 \le f(\alpha) \le 1 - \alpha$. -/
@[expose] def IsTradeOffFunction (f : ℝ → ℝ) : Prop :=
  PaperLib.InformationTheory.IsTradeoffFunction f

/-- Characterization of `InformationTheory.IsTradeOffFunction`. -/
@[grind =] lemma isTradeOffFunction_iff {f : ℝ → ℝ} :
    IsTradeOffFunction f ↔ ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ ContinuousOn f (Icc (0 : ℝ) 1) ∧
      AntitoneOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α := by
  rw [IsTradeOffFunction, PaperLib.InformationTheory.isTradeoffFunction_iff]
  tauto

/-- Definitional unfolding of `InformationTheory.IsTradeOffFunction`. -/
lemma isTradeOffFunction_def (f : ℝ → ℝ) :
    IsTradeOffFunction f = (ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ ContinuousOn f (Icc (0 : ℝ) 1) ∧
      AntitoneOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α) :=
  propext isTradeOffFunction_iff

/-- Convexity projection from `InformationTheory.IsTradeOffFunction`. -/
lemma IsTradeOffFunction.convexOn {f : ℝ → ℝ} (hf : IsTradeOffFunction f) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) f :=
  PaperLib.InformationTheory.IsTradeoffFunction.convexOn hf

/-- Continuity projection from `InformationTheory.IsTradeOffFunction`. -/
lemma IsTradeOffFunction.continuousOn {f : ℝ → ℝ} (hf : IsTradeOffFunction f) :
    ContinuousOn f (Icc (0 : ℝ) 1) :=
  PaperLib.InformationTheory.IsTradeoffFunction.continuousOn hf

/-- Antitonicity projection from `InformationTheory.IsTradeOffFunction`. -/
lemma IsTradeOffFunction.antitoneOn {f : ℝ → ℝ} (hf : IsTradeOffFunction f) :
    AntitoneOn f (Icc (0 : ℝ) 1) :=
  PaperLib.InformationTheory.IsTradeoffFunction.antitoneOn hf

/-- Nonnegativity on $[0, 1]$ from `InformationTheory.IsTradeOffFunction`. -/
lemma IsTradeOffFunction.nonneg {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : 0 ≤ f α :=
  PaperLib.InformationTheory.IsTradeoffFunction.nonneg hf hα

/-- Random-guessing upper bound $f(\alpha) \le 1 - \alpha$ on $[0, 1]$. -/
lemma IsTradeOffFunction.le_one_sub {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : f α ≤ 1 - α :=
  PaperLib.InformationTheory.IsTradeoffFunction.le_one_sub hf hα

/-- Boundary normalization $f(1) = 0$ for any trade-off function. -/
lemma IsTradeOffFunction.at_one {f : ℝ → ℝ} (hf : IsTradeOffFunction f) : f 1 = 0 :=
  PaperLib.InformationTheory.IsTradeoffFunction.apply_one hf

/-- Upper bound $f(\alpha) \le 1$ on $[0, 1]$ for any trade-off function. -/
lemma IsTradeOffFunction.le_one {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : f α ≤ 1 :=
  PaperLib.InformationTheory.IsTradeoffFunction.le_one hf hα

/-- The random-guessing baseline $\alpha \mapsto 1 - \alpha$ is a valid trade-off function. -/
theorem isTradeOffFunction_one_sub : IsTradeOffFunction (fun α : ℝ ↦ 1 - α) :=
  PaperLib.InformationTheory.isTradeoffFunction_one_sub

/-- The hypothesis-testing trade-off function $T(P, Q)$ of any two probability measures $P, Q$ is
a valid trade-off function. -/
theorem isTradeOffFunction_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsTradeOffFunction (tradeOff P Q) :=
  PaperLib.InformationTheory.isTradeoffFunction_tradeoff P Q

/-- **Lower convex envelope closure**: for any finite nonempty family of valid trade-off functions
$(f_i)_{i \in \iota}$, the lower convex envelope on $[0, 1]$ of their pointwise infimum
$\alpha \mapsto \inf_i f_i(\alpha)$ is again a valid trade-off function. -/
theorem isTradeOffFunction_convexEnvelopeOf_iInf {ι : Type*} [Finite ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i : ι, IsTradeOffFunction (f i)) :
    IsTradeOffFunction (Convex.convexEnvelopeOf (Icc (0 : ℝ) 1) (fun α ↦ ⨅ i : ι, f i α)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let S : Set ℝ := Icc (0 : ℝ) 1
  let h : ℝ → ℝ := fun α ↦ ⨅ i : ι, f i α
  let g : ℝ → ℝ := Convex.convexEnvelopeOf S h
  have hS_hull : convexHull ℝ S = S := (convex_Icc (0 : ℝ) 1).convexHull_eq
  have hh_nonneg : ∀ α ∈ S, 0 ≤ h α := fun α hα ↦ le_ciInf fun i ↦ (hf i).nonneg hα
  have hh_le_one_sub : ∀ α ∈ S, h α ≤ 1 - α := fun α hα ↦
    let i₀ : ι := Classical.arbitrary ι
    (ciInf_le (Set.finite_range _).bddBelow i₀).trans ((hf i₀).le_one_sub hα)
  have hh_bdd : BddBelow (h '' S) := ⟨0, by rintro _ ⟨α, hα, rfl⟩; exact hh_nonneg α hα⟩
  have hg_conv : ConvexOn ℝ S g := hS_hull ▸ Convex.convexOn_convexEnvelopeOf hh_bdd
  have hg_nonneg : ∀ α ∈ S, 0 ≤ g α := fun α hα ↦
    Convex.le_convexEnvelopeOf_of_mem (Convex.IsConvexMinorantOf.const fun y hy ↦ hh_nonneg y hy)
      (hS_hull.symm ▸ hα)
  have hg_le_one_sub : ∀ α ∈ S, g α ≤ 1 - α := fun α hα ↦
    (Convex.convexEnvelopeOf_le_of_mem hh_bdd hα).trans (hh_le_one_sub α hα)
  have hg_one : g 1 = 0 :=
    le_antisymm (by simpa using hg_le_one_sub 1 (right_mem_Icc.mpr zero_le_one))
      (hg_nonneg 1 (right_mem_Icc.mpr zero_le_one))
  have hg_anti : AntitoneOn g S :=
    antitoneOn_Icc_of_convexOn_of_at_one_le hg_conv fun x hx ↦ hg_one ▸ hg_nonneg x hx
  have hg_cont0 : ContinuousWithinAt g (Ici (0 : ℝ)) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hg0 : g 0 ≤ ε / 2
    · refine ⟨1, zero_lt_one, fun {α} hα_mem hdist ↦ ?_⟩
      have hα_nn : 0 ≤ α := hα_mem
      have hα_S : α ∈ S := ⟨hα_nn, (by simpa [Real.dist_eq, abs_of_nonneg hα_nn] using hdist :
        α < 1).le⟩
      have h1 : g α ≤ g 0 := hg_anti (left_mem_Icc.mpr zero_le_one) hα_S hα_nn
      have h2 : 0 ≤ g α := hg_nonneg α hα_S
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · push Not at hg0
      have hg0_pos : 0 < g 0 - ε / 2 := sub_pos.mpr hg0
      have h_each : ∀ i : ι, ∃ δi : ℝ, 0 < δi ∧
          ∀ α ∈ S, α < δi → f i 0 - ε / 2 < f i α := by
        intro i
        have hcont := Metric.continuousWithinAt_iff.mp
          ((hf i).continuousOn 0 (left_mem_Icc.mpr zero_le_one)) (ε / 2) (half_pos hε)
        rcases hcont with ⟨δi, hδi_pos, hδi⟩
        refine ⟨δi, hδi_pos, fun α hα hα_lt ↦ ?_⟩
        have hdist : dist α 0 < δi := by
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hα.1]
        have hfd := hδi hα hdist
        rw [Real.dist_eq, abs_lt] at hfd
        linarith
      choose δi hδi_pos hδi_lt using h_each
      let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δi
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδi_pos i
      let δ : ℝ := min 1 (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hδ₀_pos)
      have hfi_le : ∀ i : ι, ∀ α ∈ S, α ≤ δ → f i 0 - ε / 2 ≤ f i α := fun i α hα hαδ ↦ by
        have hα_lt : α < δi i := hαδ.trans_lt
          ((min_le_right 1 (δ₀ / 2)).trans_lt
            ((half_lt_self hδ₀_pos).trans_le (Finset.inf'_le δi (Finset.mem_univ i))))
        exact (hδi_lt i α hα hα_lt).le
      let ℓ : ℝ → ℝ := fun α ↦ (g 0 - ε / 2) - ((g 0 - ε / 2) / δ) * α
      have hℓ_conv : ConvexOn ℝ (convexHull ℝ S) ℓ := by
        refine ⟨convex_convexHull ℝ S, fun x _ y _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have heq : ℓ (a * x + b * y) = a * ℓ x + b * ℓ y := by
          dsimp only [ℓ]
          linear_combination -(g 0 - ε / 2) * hab
        exact heq.le
      have hℓ_le : ∀ α ∈ S, ℓ α ≤ h α := by
        intro α hα
        by_cases hαδ : α ≤ δ
        · have hg0_le_h0 : g 0 ≤ h 0 :=
            Convex.convexEnvelopeOf_le_of_mem hh_bdd (left_mem_Icc.mpr zero_le_one)
          have h_min : g 0 - ε / 2 ≤ h α := by
            refine le_ciInf fun i ↦ ?_
            have h0_le : h 0 ≤ f i 0 := ciInf_le (Set.finite_range _).bddBelow i
            linarith [hfi_le i α hα hαδ]
          have hmul_nn : 0 ≤ ((g 0 - ε / 2) / δ) * α :=
            mul_nonneg (div_nonneg hg0_pos.le hδ_pos.le) hα.1
          dsimp only [ℓ]
          linarith
        · push Not at hαδ
          have hℓ_nonpos : ℓ α ≤ 0 := by
            dsimp only [ℓ]
            have hmul : g 0 - ε / 2 ≤ ((g 0 - ε / 2) / δ) * α := by
              calc
                g 0 - ε / 2 = ((g 0 - ε / 2) / δ) * δ := by field_simp [hδ_pos.ne']
                _ ≤ ((g 0 - ε / 2) / δ) * α :=
                  mul_le_mul_of_nonneg_left hαδ.le (div_nonneg hg0_pos.le hδ_pos.le)
            linarith
          exact hℓ_nonpos.trans (hh_nonneg α hα)
      have hℓ_minor : Convex.IsConvexMinorantOf S h ℓ :=
        (Convex.isConvexMinorantOf_def S h ℓ).2 ⟨hℓ_conv, hℓ_le⟩
      have hℓ_le_g : ∀ α ∈ S, ℓ α ≤ g α := fun α hα ↦
        Convex.le_convexEnvelopeOf_of_mem hℓ_minor (hS_hull.symm ▸ hα)
      let δ' : ℝ := min 1 (δ * (ε / 2) / (g 0 - ε / 2))
      have hδ'_pos : 0 < δ' := lt_min zero_lt_one (div_pos (mul_pos hδ_pos (half_pos hε)) hg0_pos)
      refine ⟨δ', hδ'_pos, fun {α} hα_mem hdist ↦ ?_⟩
      have hα_nn : 0 ≤ α := hα_mem
      have hα_lt_δ' : α < δ' := by simpa [Real.dist_eq, abs_of_nonneg hα_nn] using hdist
      have hα_S : α ∈ S := ⟨hα_nn, (hα_lt_δ'.trans_le (min_le_left _ _)).le⟩
      have hα_lt_slope : α < δ * (ε / 2) / (g 0 - ε / 2) :=
        hα_lt_δ'.trans_le (min_le_right _ _)
      have hslope_lt : ((g 0 - ε / 2) / δ) * α < ε / 2 := by
        calc
          ((g 0 - ε / 2) / δ) * α < ((g 0 - ε / 2) / δ) * (δ * (ε / 2) / (g 0 - ε / 2)) :=
            mul_lt_mul_of_pos_left hα_lt_slope (div_pos hg0_pos hδ_pos)
          _ = ε / 2 := by
            field_simp [hδ_pos.ne']
            rw [div_self (by linarith)]
      have hupper : g α ≤ g 0 := hg_anti (left_mem_Icc.mpr zero_le_one) hα_S hα_nn
      have hlower : g 0 - ε < g α := by
        have := hℓ_le_g α hα_S
        dsimp only [ℓ] at this
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  have hg_cont1 : ContinuousWithinAt g (Iic (1 : ℝ)) 1 := by
    have hev_S : ∀ᶠ α in 𝓝[Iic (1 : ℝ)] 1, α ∈ S := by
      have h0 : Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds zero_lt_one
      filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with α hα0 hα1
      exact ⟨hα0.le, hα1⟩
    have h_lim : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[Iic (1 : ℝ)] 1) (𝓝 0) := by
      have h1 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[Iic (1 : ℝ)] 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub continuousWithinAt_id
      simpa using h1
    rw [ContinuousWithinAt, hg_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim ?_ ?_
    · filter_upwards [hev_S] with α hα using hg_nonneg α hα
    · filter_upwards [hev_S] with α hα using hg_le_one_sub α hα
  exact isTradeOffFunction_iff.2 ⟨hg_conv, hg_conv.continuousOn_Icc hg_cont0 hg_cont1, hg_anti,
    fun α hα ↦ ⟨hg_nonneg α hα, hg_le_one_sub α hα⟩⟩

end TradeOffFunction

/-! ### $f$-differential privacy (`IsAdjFDP`) and $(\varepsilon, \delta)$-indistinguishability -/

section FDP

/-- A mechanism $M : D \to \mathrm{Measure}\,X$ satisfies $f$-differential privacy with respect
to adjacency `Adj` if $f(\alpha) \le T(M(d), M(d'))(\alpha)$ for all adjacent $d, d'$ and all
$\alpha \in [0, 1]$. -/
@[expose] def IsAdjFDP {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) (f : ℝ → ℝ) : Prop :=
  PaperLib.InformationTheory.IsRelationFDP Adj f M

/-- Characterization of `InformationTheory.IsAdjFDP`. -/
@[grind =] lemma isAdjFDP_iff {D X : Type*} [MeasurableSpace X]
    {Adj : D → D → Prop} {M : D → Measure X} {f : ℝ → ℝ} :
    IsAdjFDP Adj M f ↔
      ∀ d d' : D, Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff (M d) (M d') α := by
  rw [IsAdjFDP, PaperLib.InformationTheory.isRelationFDP_iff]
  exact ⟨fun h d d' hAdj α hα ↦ h hAdj α hα, fun h _ _ hAdj α hα ↦ h _ _ hAdj α hα⟩

/-- Definitional unfolding of `InformationTheory.IsAdjFDP`. -/
lemma isAdjFDP_def {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) (f : ℝ → ℝ) :
    IsAdjFDP Adj M f =
      (∀ d d' : D, Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff (M d) (M d') α) :=
  propext isAdjFDP_iff

/-- Monotonicity of $f$-differential privacy in the lower-bounding trade-off curve: if $M$ is
$f_2$-DP and $f_1 \le f_2$ on $[0, 1]$, then $M$ is $f_1$-DP. -/
lemma IsAdjFDP.mono {D X : Type*} [MeasurableSpace X] {Adj : D → D → Prop} {M : D → Measure X}
    {f₁ f₂ : ℝ → ℝ} (h : IsAdjFDP Adj M f₂) (hle : ∀ α ∈ Icc (0 : ℝ) 1, f₁ α ≤ f₂ α) :
    IsAdjFDP Adj M f₁ :=
  PaperLib.InformationTheory.IsRelationFDP.mono h hle

/-- Measurable post-processing invariance of $f$-differential privacy. -/
theorem IsAdjFDP.map {D X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure X} {f : ℝ → ℝ}
    (h : IsAdjFDP Adj M f) (hfin : ∀ d : D, IsFiniteMeasure (M d))
    {g : X → Y} (hg : Measurable g) :
    IsAdjFDP Adj (fun d ↦ (M d).map g) f :=
  @PaperLib.InformationTheory.IsRelationFDP.map D X Y _ _ Adj f M hfin h g hg

/-- The canonical $(\varepsilon, \delta)$-differential privacy trade-off curve
$f_{\varepsilon, \delta}(\alpha) = \max\bigl(0,\, 1 - \delta - e^\varepsilon \alpha,\,
e^{-\varepsilon}(1 - \delta - \alpha)\bigr)$. -/
@[expose] noncomputable def epsDeltaTradeOff (ε δ α : ℝ) : ℝ :=
  PaperLib.InformationTheory.approxDPTradeoff ε δ α

/-- Definitional unfolding of `InformationTheory.epsDeltaTradeOff`. -/
lemma epsDeltaTradeOff_def (ε δ : ℝ) :
    epsDeltaTradeOff ε δ =
      fun α ↦ max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) :=
  PaperLib.InformationTheory.approxDPTradeoff_def ε δ

/-- Pointwise evaluation formula for `InformationTheory.epsDeltaTradeOff`. -/
@[simp, grind =] lemma epsDeltaTradeOff_apply (ε δ α : ℝ) :
    epsDeltaTradeOff ε δ α =
      max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) :=
  PaperLib.InformationTheory.approxDPTradeoff_apply ε δ α

/-- **Trade-off characterization of $(\varepsilon, \delta)$-indistinguishability** (Dong–Roth–Su):
two probability measures $P, Q$ are $(\varepsilon, \delta)$-indistinguishable if and only if
$f_{\varepsilon, \delta}(\alpha) \le T(P, Q)(\alpha)$ for all $\alpha \in [0, 1]$. -/
theorem isApproxIndistinguishable_iff_tradeOff {X : Type*} [MeasurableSpace X]
    (ε δ : ℝ) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsApproxIndistinguishable ε δ P Q ↔
      ∀ α ∈ Icc (0 : ℝ) 1, epsDeltaTradeOff ε δ α ≤ tradeOff P Q α :=
  PaperLib.InformationTheory.isApproxIndistinguishable_iff_approxDPTradeoff_le P Q ε δ

/-- For probability-measure mechanisms on `Fin n → Z`, $(\varepsilon, \delta)$-differential
privacy coincides with `epsDeltaTradeOff ε δ`-differential privacy. -/
theorem isDifferentiallyPrivate_iff_isAdjFDP {Z X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : (Fin n → Z) → Measure X) [∀ S, IsProbabilityMeasure (M S)] (ε δ : ℝ) :
    IsDifferentiallyPrivate M ε δ ↔ IsAdjFDP AdjacentDatasets M (epsDeltaTradeOff ε δ) := by
  simp only [isDifferentiallyPrivate_iff, isAdjFDP_iff, isApproxIndistinguishable_iff_tradeOff]

end FDP

/-! ### Hockey-stick divergence and likelihood-ratio tail profiles -/

section HockeyStick

variable {X : Type*} [MeasurableSpace X]

/-- The hockey-stick divergence of order $e^\varepsilon$ between $P$ and $Q$,
$H_{e^\varepsilon}(P \Vert Q) = \sup_{E \in \Sigma_X} \bigl(P(E) - e^\varepsilon Q(E)\bigr)$. -/
@[expose] noncomputable def expHockeyStickDiv (P Q : Measure X) (ε : ℝ) : ℝ :=
  sSup {P.real E - Real.exp ε * Q.real E | (E : Set X) (_ : MeasurableSet E)}

/-- Definitional unfolding of `InformationTheory.expHockeyStickDiv`. -/
lemma expHockeyStickDiv_def (P Q : Measure X) (ε : ℝ) :
    expHockeyStickDiv P Q ε =
      sSup {P.real E - Real.exp ε * Q.real E | (E : Set X) (_ : MeasurableSet E)} :=
  rfl

private lemma nonempty_expHockeyStickDiv_set (P Q : Measure X) (ε : ℝ) :
    {P.real E - Real.exp ε * Q.real E | (E : Set X) (_ : MeasurableSet E)}.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

private lemma bddAbove_expHockeyStickDiv_set (P Q : Measure X) [IsFiniteMeasure P] (ε : ℝ) :
    BddAbove {P.real E - Real.exp ε * Q.real E | (E : Set X) (_ : MeasurableSet E)} := by
  refine ⟨P.real univ, ?_⟩
  rintro _ ⟨E, -, rfl⟩
  have h1 : P.real E ≤ P.real univ := measureReal_mono (subset_univ E)
  have h2 : 0 ≤ Real.exp ε * Q.real E := mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg
  linarith

/-- Nonnegativity of `InformationTheory.expHockeyStickDiv` (since $\emptyset$ contributes $0$). -/
lemma expHockeyStickDiv_nonneg (P Q : Measure X) (ε : ℝ) : 0 ≤ expHockeyStickDiv P Q ε := by
  rw [expHockeyStickDiv_def]
  by_cases hbdd :
      BddAbove {P.real E - Real.exp ε * Q.real E | (E : Set X) (_ : MeasurableSet E)}
  · exact le_csSup hbdd ⟨∅, MeasurableSet.empty, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- For a finite measure $P$, $H_{e^\varepsilon}(P \Vert Q) \le \delta$ if and only if
$P(E) - e^\varepsilon Q(E) \le \delta$ for every measurable set $E$. -/
theorem expHockeyStickDiv_le_iff (P Q : Measure X) [IsFiniteMeasure P] (ε δ : ℝ) :
    expHockeyStickDiv P Q ε ≤ δ ↔
      ∀ E : Set X, MeasurableSet E → P.real E - Real.exp ε * Q.real E ≤ δ := by
  rw [expHockeyStickDiv_def]
  refine ⟨fun h E hE ↦ ?_, fun h ↦ csSup_le (nonempty_expHockeyStickDiv_set P Q ε) ?_⟩
  · exact (le_csSup (bddAbove_expHockeyStickDiv_set P Q ε) ⟨E, hE, rfl⟩).trans h
  · rintro _ ⟨E, hE, rfl⟩
    exact h E hE

/-- For finite measures $P, Q$, $(\varepsilon, \delta)$-indistinguishability holds if and only if
both hockey-stick divergences $H_{e^\varepsilon}(P \Vert Q)$ and $H_{e^\varepsilon}(Q \Vert P)$
are at most $\delta$. -/
theorem isApproxIndistinguishable_iff_expHockeyStickDiv (ε δ : ℝ) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsApproxIndistinguishable ε δ P Q ↔
      expHockeyStickDiv P Q ε ≤ δ ∧ expHockeyStickDiv Q P ε ≤ δ := by
  rw [isApproxIndistinguishable_iff_forall, expHockeyStickDiv_le_iff, expHockeyStickDiv_le_iff]
  simp only [approxIndistinguishableReal_iff, forall_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun E hE ↦ by linarith [h1 E hE],
    fun E hE ↦ by linarith [h2 E hE]⟩

/-- General version of `isApproxIndistinguishable_iff_expHockeyStickDiv` without finiteness
typeclasses, recording `P univ ≠ ⊤ ∧ Q univ ≠ ⊤` explicitly. -/
theorem isApproxIndistinguishable_iff_expHockeyStickDiv_of_ne_top (ε δ : ℝ) (P Q : Measure X) :
    IsApproxIndistinguishable ε δ P Q ↔
      P univ ≠ ⊤ ∧ Q univ ≠ ⊤ ∧
        expHockeyStickDiv P Q ε ≤ δ ∧ expHockeyStickDiv Q P ε ≤ δ := by
  constructor
  · intro h
    have : IsFiniteMeasure P := h.isFiniteMeasure_left
    have : IsFiniteMeasure Q := h.isFiniteMeasure_right
    exact ⟨h.measure_univ_ne_top_left, h.measure_univ_ne_top_right,
      (isApproxIndistinguishable_iff_expHockeyStickDiv ε δ P Q).mp h⟩
  · rintro ⟨hP, hQ, h1, h2⟩
    have : IsFiniteMeasure P := ⟨hP.lt_top⟩
    have : IsFiniteMeasure Q := ⟨hQ.lt_top⟩
    exact (isApproxIndistinguishable_iff_expHockeyStickDiv ε δ P Q).mpr ⟨h1, h2⟩

private lemma testPower_sub_exp_mul_le_expHockeyStickDiv (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ) {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ P - Real.exp ε * testPower φ Q ≤ expHockeyStickDiv P Q ε := by
  have hE₀ : MeasurableSet
      {x | Real.exp ε * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal} :=
    measurableSet_rnDeriv_add_lt P Q ε
  exact (testPower_sub_exp_mul_le_event P Q ε hφ).trans
    (le_csSup (bddAbove_expHockeyStickDiv_set P Q ε) ⟨_, hE₀, rfl⟩)

/-- For finite measures $P, Q$, $H_{e^\varepsilon}(P \Vert Q)$ equals the supremum of
$\beta_\varphi(P) - e^\varepsilon \beta_\varphi(Q)$ over all randomized tests
$\varphi : X \to [0, 1]$. -/
theorem expHockeyStickDiv_eq_sSup_testPower (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ) :
    expHockeyStickDiv P Q ε =
      sSup {testPower φ P - Real.exp ε * testPower φ Q |
        (φ : X → ℝ) (_ : IsRandomizedTest φ)} := by
  let E₀ : Set X :=
    {x | Real.exp ε * (Q.rnDeriv (P + Q) x).toReal < (P.rnDeriv (P + Q) x).toReal}
  have hE₀ : MeasurableSet E₀ := measurableSet_rnDeriv_add_lt P Q ε
  have hHS_eq : expHockeyStickDiv P Q ε = P.real E₀ - Real.exp ε * Q.real E₀ := by
    rw [expHockeyStickDiv_def]
    refine IsGreatest.csSup_eq ⟨⟨E₀, hE₀, rfl⟩, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    simpa [testPower_indicator_one hE] using
      testPower_sub_exp_mul_le_event P Q ε (isRandomizedTest_indicator_one hE)
  rw [hHS_eq]
  symm
  refine IsGreatest.csSup_eq ⟨⟨E₀.indicator 1, isRandomizedTest_indicator_one hE₀,
    by simp [testPower_indicator_one hE₀]⟩, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact testPower_sub_exp_mul_le_event P Q ε hφ

/-- Exact bridge between `InformationTheory.expHockeyStickDiv` and the canonical centered
hockey-stick divergence `PaperLib.InformationTheory.hockeyStickDivReal` for probability measures
$P, Q$ and all $\varepsilon \in \mathbb{R}$. -/
theorem expHockeyStickDiv_eq_hockeyStickDivReal_add_max (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) :
    expHockeyStickDiv P Q ε =
      PaperLib.InformationTheory.hockeyStickDivReal (Real.exp ε) P Q +
        max (1 - Real.exp ε) 0 := by
  let ν : Measure X := ENNReal.ofReal (Real.exp ε) • Q
  have hν_fin : IsFiniteMeasure ν := Q.smul_finite ENNReal.ofReal_ne_top
  have hν_real : ∀ s : Set X, ν.real s = Real.exp ε * Q.real s := fun s ↦ by
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg ε)]
    rfl
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P ν
  have hP_comp : P.real s + P.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hs.measurableSet, probReal_univ]
  have hν_comp : ν.real s + ν.real sᶜ = Real.exp ε := by
    rw [measureReal_add_measureReal_compl hs.measurableSet, hν_real, probReal_univ, mul_one]
  have hHS_eq : expHockeyStickDiv P Q ε = P.real sᶜ - Real.exp ε * Q.real sᶜ := by
    refine le_antisymm ?_
      (le_csSup (bddAbove_expHockeyStickDiv_set P Q ε) ⟨sᶜ, hs.measurableSet.compl, rfl⟩)
    rw [expHockeyStickDiv_le_iff]
    intro E hE
    have hP_split : P.real E = P.real (E ∩ s) + P.real (E ∩ sᶜ) := by
      simpa [Set.sdiff_eq_compl_inter, Set.inter_comm] using
        (measureReal_inter_add_sdiff (s := E) (μ := P) hs.measurableSet).symm
    have hQ_split : Q.real E = Q.real (E ∩ s) + Q.real (E ∩ sᶜ) := by
      simpa [Set.sdiff_eq_compl_inter, Set.inter_comm] using
        (measureReal_inter_add_sdiff (s := E) (μ := Q) hs.measurableSet).symm
    have hle_s : P.real (E ∩ s) ≤ ν.real (E ∩ s) := by
      have h : P (E ∩ s) ≤ ν (E ∩ s) := by
        simpa only [Measure.restrict_apply hE] using hs.le_on E
      exact ENNReal.toReal_mono (measure_ne_top ν _) h
    have hcompl_s : ν.real (sᶜ \ (E ∩ sᶜ)) ≤ P.real (sᶜ \ (E ∩ sᶜ)) := by
      have hm : MeasurableSet (sᶜ \ (E ∩ sᶜ)) :=
        hs.measurableSet.compl.diff (hE.inter hs.measurableSet.compl)
      have h : ν (sᶜ \ (E ∩ sᶜ)) ≤ P (sᶜ \ (E ∩ sᶜ)) := by
        simpa only [Measure.restrict_apply hm, Set.inter_eq_left.mpr Set.sdiff_subset] using
          hs.ge_on_compl (sᶜ \ (E ∩ sᶜ))
      exact ENNReal.toReal_mono (measure_ne_top P _) h
    have hP_sc : P.real sᶜ = P.real (E ∩ sᶜ) + P.real (sᶜ \ (E ∩ sᶜ)) := by
      simpa [Set.inter_eq_right.mpr Set.inter_subset_right] using
        (measureReal_inter_add_sdiff (s := sᶜ) (μ := P) (hE.inter hs.measurableSet.compl)).symm
    have hν_sc : ν.real sᶜ = ν.real (E ∩ sᶜ) + ν.real (sᶜ \ (E ∩ sᶜ)) := by
      simpa [Set.inter_eq_right.mpr Set.inter_subset_right] using
        (measureReal_inter_add_sdiff (s := sᶜ) (μ := ν) (hE.inter hs.measurableSet.compl)).symm
    simp only [hν_real] at hle_s hcompl_s hν_sc
    linarith [congrArg (Real.exp ε * ·) hQ_split]
  have htv := hs.tvDist_eq
  rw [PaperLib.InformationTheory.hockeyStickDivReal_of_nonneg (Real.exp_nonneg ε)]
  simp only [hν_real] at htv hν_comp
  rcases le_total (Real.exp ε) 1 with hle1 | hge1
  · rw [abs_of_nonneg (sub_nonneg.mpr hle1), max_eq_left (sub_nonneg.mpr hle1)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hge1), max_eq_right (sub_nonpos.mpr hge1)]
    linarith

/-- For probability measures $P, Q$ and nonnegative $\varepsilon \ge 0$,
`InformationTheory.expHockeyStickDiv P Q ε` coincides with
`PaperLib.InformationTheory.hockeyStickDivReal (Real.exp ε) P Q`. -/
theorem expHockeyStickDiv_eq_hockeyStickDivReal (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    expHockeyStickDiv P Q ε =
      PaperLib.InformationTheory.hockeyStickDivReal (Real.exp ε) P Q := by
  rw [expHockeyStickDiv_eq_hockeyStickDivReal_add_max,
    max_eq_right (sub_nonpos.mpr (Real.one_le_exp hε)), add_zero]

/-- At $\varepsilon = 0$, the hockey-stick divergence between probability measures $P, Q$ equals
half of the signed-measure total variation distance $\frac{1}{2}\,\mathrm{tvDist}(P, Q)$. -/
theorem expHockeyStickDiv_zero_eq_half_tvDist (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    expHockeyStickDiv P Q 0 = (1 / 2 : ℝ) * tvDist P Q := by
  rw [expHockeyStickDiv_eq_hockeyStickDivReal P Q le_rfl, Real.exp_zero,
    PaperLib.InformationTheory.hockeyStickDivReal_one_eq_tvDist_div_two, div_eq_mul_inv,
    one_div, mul_comm]

/-- Dual trade-off representation of $H_{e^\varepsilon}(P \Vert Q)$ for probability measures
$P, Q$: $H_{e^\varepsilon}(P \Vert Q) = \sup_{\alpha \in [0, 1]}
\bigl(1 - \alpha - e^\varepsilon\,T(P, Q)(\alpha)\bigr)$. -/
theorem expHockeyStickDiv_eq_sSup_tradeOff (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) :
    expHockeyStickDiv P Q ε =
      sSup {1 - α - Real.exp ε * tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)} := by
  have hupper : ∀ r ∈
      {1 - α - Real.exp ε * tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)},
      r ≤ expHockeyStickDiv P Q ε := by
    rintro _ ⟨α, hα, rfl⟩
    have hdiv : (1 - α - expHockeyStickDiv P Q ε) / Real.exp ε ≤ tradeOff P Q α := by
      rw [tradeOff_def]
      refine le_csInf (nonempty_tradeOff_set P Q hα.1) ?_
      rintro _ ⟨φ, hφ, hφP, rfl⟩
      rw [div_le_iff₀ (Real.exp_pos ε)]
      have hHS := testPower_sub_exp_mul_le_expHockeyStickDiv P Q ε (isRandomizedTest_one_sub hφ)
      rw [testPower_one_sub P hφ, testPower_one_sub Q hφ] at hHS
      linarith
    rw [div_le_iff₀ (Real.exp_pos ε)] at hdiv
    linarith
  have hbdd : BddAbove
      {1 - α - Real.exp ε * tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)} :=
    ⟨expHockeyStickDiv P Q ε, hupper⟩
  have hne : {1 - α - Real.exp ε * tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)}.Nonempty :=
    ⟨1 - 0 - Real.exp ε * tradeOff P Q 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  refine le_antisymm ?_ (csSup_le hne hupper)
  rw [expHockeyStickDiv_def]
  refine csSup_le (nonempty_expHockeyStickDiv_set P Q ε) ?_
  rintro _ ⟨E, hE, rfl⟩
  let α : ℝ := P.real Eᶜ
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ Eᶜ)).trans_eq probReal_univ⟩
  have hT_le : tradeOff P Q α ≤ Q.real E := by
    rw [tradeOff_def]
    refine le_trans (csInf_le (bddBelow_tradeOff_set P Q α)
      ⟨Eᶜ.indicator 1, isRandomizedTest_indicator_one hE.compl,
        by rw [testPower_indicator_one hE.compl], rfl⟩) ?_
    rw [testPower_indicator_one hE.compl, probReal_compl_eq_one_sub hE]
    linarith
  have hE_eq : P.real E = 1 - α := by
    dsimp only [α]
    rw [probReal_compl_eq_one_sub hE]
    ring
  have hstep : P.real E - Real.exp ε * Q.real E ≤ 1 - α - Real.exp ε * tradeOff P Q α := by
    rw [hE_eq]
    linarith [mul_le_mul_of_nonneg_left hT_le (Real.exp_nonneg ε)]
  exact hstep.trans (le_csSup hbdd ⟨α, hα, rfl⟩)

/-- Symmetric dual trade-off representation of $H_{e^\varepsilon}(Q \Vert P)$ for probability
measures $P, Q$: $H_{e^\varepsilon}(Q \Vert P) = \sup_{\alpha \in [0, 1]}
\bigl(1 - e^\varepsilon \alpha - T(P, Q)(\alpha)\bigr)$. -/
theorem expHockeyStickDiv_symm_eq_sSup_tradeOff (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) :
    expHockeyStickDiv Q P ε =
      sSup {1 - Real.exp ε * α - tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)} := by
  have hupper : ∀ r ∈
      {1 - Real.exp ε * α - tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)},
      r ≤ expHockeyStickDiv Q P ε := by
    rintro _ ⟨α, hα, rfl⟩
    have hT : 1 - Real.exp ε * α - expHockeyStickDiv Q P ε ≤ tradeOff P Q α := by
      rw [tradeOff_def]
      refine le_csInf (nonempty_tradeOff_set P Q hα.1) ?_
      rintro _ ⟨φ, hφ, hφP, rfl⟩
      have hHS := testPower_sub_exp_mul_le_expHockeyStickDiv Q P ε hφ
      have hexp : Real.exp ε * testPower φ P ≤ Real.exp ε * α :=
        mul_le_mul_of_nonneg_left hφP (Real.exp_nonneg ε)
      linarith
    linarith
  have hbdd : BddAbove
      {1 - Real.exp ε * α - tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)} :=
    ⟨expHockeyStickDiv Q P ε, hupper⟩
  have hne : {1 - Real.exp ε * α - tradeOff P Q α | (α : ℝ) (_ : α ∈ Icc (0 : ℝ) 1)}.Nonempty :=
    ⟨1 - Real.exp ε * 0 - tradeOff P Q 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  refine le_antisymm ?_ (csSup_le hne hupper)
  rw [expHockeyStickDiv_def]
  refine csSup_le (nonempty_expHockeyStickDiv_set Q P ε) ?_
  rintro _ ⟨E, hE, rfl⟩
  let α : ℝ := P.real E
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ E)).trans_eq probReal_univ⟩
  have hT_le : tradeOff P Q α ≤ 1 - Q.real E := by
    rw [tradeOff_def]
    refine csInf_le (bddBelow_tradeOff_set P Q α)
      ⟨E.indicator 1, isRandomizedTest_indicator_one hE, ?_, ?_⟩
    · rw [testPower_indicator_one hE]
    · rw [testPower_indicator_one hE]
  have hstep : Q.real E - Real.exp ε * P.real E ≤ 1 - Real.exp ε * α - tradeOff P Q α := by
    dsimp only [α]
    linarith
  exact hstep.trans (le_csSup hbdd ⟨α, hα, rfl⟩)

/-- **Radon–Nikodym tail identity for hockey-stick divergence** (Wang–Gao–Su Prop. 3.2):
for finite measures $P, Q$ with $P \ll Q$ and any $\varepsilon \in \mathbb{R}$,
$H_{e^\varepsilon}(P \Vert Q) = P(E_\varepsilon) - e^\varepsilon Q(E_\varepsilon)$ where
$E_\varepsilon = \{x \mid \frac{dP}{dQ}(x) > e^\varepsilon\}$. -/
theorem expHockeyStickDiv_eq_rnDeriv_tail (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (ε : ℝ) :
    expHockeyStickDiv P Q ε =
      P.real {x | Real.exp ε < (P.rnDeriv Q x).toReal} -
        Real.exp ε * Q.real {x | Real.exp ε < (P.rnDeriv Q x).toReal} := by
  let f : X → ℝ := fun x ↦ (P.rnDeriv Q x).toReal - Real.exp ε
  let E₀ : Set X := {x | Real.exp ε < (P.rnDeriv Q x).toReal}
  have hE₀ : MeasurableSet E₀ :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hf_int : Integrable f Q := Measure.integrable_toReal_rnDeriv.sub (integrable_const _)
  have h_eval : ∀ {E : Set X}, MeasurableSet E →
      P.real E - Real.exp ε * Q.real E = ∫ x, E.indicator f x ∂Q := fun {E} hE ↦ by
    have hPE : P.real E = ∫ x in E, (P.rnDeriv Q x).toReal ∂Q :=
      (Measure.setIntegral_toReal_rnDeriv hPQ E).symm
    have hQE : Real.exp ε * Q.real E = ∫ _ in E, Real.exp ε ∂Q := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    rw [hPE, hQE, ← integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      (integrable_const (Real.exp ε)).integrableOn, integral_indicator hE]
  rw [expHockeyStickDiv_def]
  refine IsGreatest.csSup_eq ⟨⟨E₀, hE₀, rfl⟩, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  rw [h_eval hE, h_eval hE₀]
  refine integral_mono (hf_int.indicator hE) (hf_int.indicator hE₀) fun x ↦ ?_
  by_cases hxE : x ∈ E <;> by_cases hx0 : x ∈ E₀
  · simp [hxE, hx0]
  · have hle : f x ≤ 0 := sub_nonpos.mpr (not_lt.mp hx0)
    simpa [hxE, hx0] using hle
  · have hge : 0 ≤ f x := sub_nonneg.mpr (le_of_lt hx0)
    simpa [hxE, hx0] using hge
  · simp [hxE, hx0]

/-- **Log-likelihood-ratio tail profile identity** (Wang–Gao–Su Prop. 3.2): for mutually
absolutely continuous finite measures $P \ll Q$ and $Q \ll P$ and any $\varepsilon \in \mathbb{R}$,
$H_{e^\varepsilon}(P \Vert Q) = P(\{\ell_{P,Q} > \varepsilon\}) -
e^\varepsilon Q(\{\ell_{P,Q} > \varepsilon\})$. -/
theorem expHockeyStickDiv_eq_llr_tail (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (ε : ℝ) :
    expHockeyStickDiv P Q ε =
      P.real {x | ε < llr P Q x} - Real.exp ε * Q.real {x | ε < llr P Q x} := by
  rw [expHockeyStickDiv_eq_rnDeriv_tail P Q hPQ ε]
  let E_rn : Set X := {x | Real.exp ε < (P.rnDeriv Q x).toReal}
  let E_llr : Set X := {x | ε < llr P Q x}
  have hP_ae : (E_rn : Set X) =ᵐ[P] E_llr := by
    filter_upwards [exp_llr_of_ac P Q hPQ] with x hx
    change Real.exp ε < (P.rnDeriv Q x).toReal ↔ ε < llr P Q x
    rw [← hx, Real.exp_lt_exp]
  have hQ_ae : (E_rn : Set X) =ᵐ[Q] E_llr := by
    filter_upwards [exp_llr_of_ac' P Q hQP] with x hx
    change Real.exp ε < (P.rnDeriv Q x).toReal ↔ ε < llr P Q x
    rw [← hx, Real.exp_lt_exp]
  rw [measureReal_congr hP_ae, measureReal_congr hQ_ae]

end HockeyStick

/-! ### Positive and negative witnesses on `Bool` -/

section Witnesses

/-- **Positive witness on `Bool`**: the asymmetric binary distributions
$P = \frac{2}{3}\delta_{\mathrm{false}} + \frac{1}{3}\delta_{\mathrm{true}}$ and
$Q = \frac{1}{3}\delta_{\mathrm{false}} + \frac{2}{3}\delta_{\mathrm{true}}$ satisfy
$P \ne Q$, `IsTradeOffFunction (tradeOff P Q)`, $T(P, Q)(1/3) = 1/3 < 2/3$ (strictly below the
random-guessing line $1 - \alpha$), and $H_1(P \Vert Q) = 1/3$ while
$H_2(P \Vert Q) = 0$. -/
theorem exists_isTradeOffFunction_bool :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      IsTradeOffFunction (tradeOff P Q) ∧ tradeOff P Q (1 / 3) = 1 / 3 ∧
      expHockeyStickDiv P Q 0 = 1 / 3 ∧ expHockeyStickDiv P Q (Real.log 2) = 0 := by
  classical
  let mix : ℝ → ℝ → Measure Bool := fun a b ↦
    ENNReal.ofReal a • Measure.dirac false + ENNReal.ofReal b • Measure.dirac true
  have hprob : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → IsProbabilityMeasure (mix a b) := by
    intro a b ha hb hab
    refine ⟨?_⟩
    simp only [mix, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hreal : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ E : Set Bool,
      (mix a b).real E = (if false ∈ E then a else 0) + (if true ∈ E then b else 0) := by
    intro a b ha hb E
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' false (MeasurableSet.of_discrete),
      Measure.dirac_apply' true (MeasurableSet.of_discrete), smul_eq_mul, smul_eq_mul]
    by_cases h0 : false ∈ E <;> by_cases h1 : true ∈ E <;>
      simp [h0, h1, ENNReal.toReal_add, ha, hb]
  let P := mix (2 / 3) (1 / 3)
  let Q := mix (1 / 3) (2 / 3)
  have hP : IsProbabilityMeasure P := hprob (by norm_num) (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure Q := hprob (by norm_num) (by norm_num) (by norm_num)
  have hPQ_ne : P ≠ Q := by
    intro hEq
    have hval := congrArg (fun μ : Measure Bool ↦ μ.real {false}) hEq
    rw [hreal (by norm_num) (by norm_num), hreal (by norm_num) (by norm_num)] at hval
    norm_num at hval
  have hpow : ∀ (φ : Bool → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b),
      testPower φ (mix a b) = a * φ false + b * φ true := by
    intro φ a b ha hb
    rw [testPower_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  have hT_val : tradeOff P Q (1 / 3) = 1 / 3 := by
    rw [tradeOff_def]
    refine IsLeast.csInf_eq ⟨⟨fun b ↦ if b then 1 else 0,
      isRandomizedTest_iff.2 ⟨.of_discrete, fun b ↦ by cases b <;> simp⟩, ?_, ?_⟩, ?_⟩
    · rw [hpow _ (by norm_num) (by norm_num)]
      norm_num
    · rw [hpow _ (by norm_num) (by norm_num)]
      norm_num
    · rintro _ ⟨φ, hφ, hφP, rfl⟩
      rw [hpow φ (by norm_num) (by norm_num)] at hφP
      rw [hpow φ (by norm_num) (by norm_num)]
      linarith [hφ.nonneg false]
  have hHS_zero : expHockeyStickDiv P Q 0 = 1 / 3 := by
    rw [expHockeyStickDiv_def]
    refine IsGreatest.csSup_eq ⟨⟨{false}, MeasurableSet.of_discrete, ?_⟩, ?_⟩
    · rw [Real.exp_zero, one_mul, hreal (by norm_num) (by norm_num),
        hreal (by norm_num) (by norm_num)]
      norm_num
    · rintro _ ⟨E, -, rfl⟩
      rw [Real.exp_zero, one_mul, hreal (by norm_num) (by norm_num),
        hreal (by norm_num) (by norm_num)]
      by_cases h0 : false ∈ E <;> by_cases h1 : true ∈ E <;> simp [h0, h1] <;> norm_num
  have hInd : IsApproxIndistinguishable (Real.log 2) 0 P Q := by
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, Real.exp_log (by norm_num),
      hreal (by norm_num) (by norm_num), hreal (by norm_num) (by norm_num)]
    by_cases h0 : false ∈ E <;> by_cases h1 : true ∈ E <;> simp [h0, h1] <;> norm_num
  have hHS_log2 : expHockeyStickDiv P Q (Real.log 2) = 0 :=
    le_antisymm ((isApproxIndistinguishable_iff_expHockeyStickDiv (Real.log 2) 0 P Q).mp hInd).1
      (expHockeyStickDiv_nonneg P Q (Real.log 2))
  exact ⟨P, Q, hP, hQ, hPQ_ne, isTradeOffFunction_tradeOff P Q, hT_val, hHS_zero, hHS_log2⟩

/-- **Negative witness**: the constant function $\alpha \mapsto 2$ is not a valid trade-off
function. -/
theorem not_isTradeOffFunction_const_two : ¬ IsTradeOffFunction (fun _ : ℝ ↦ 2) := by
  intro h
  have hle := h.le_one_sub (left_mem_Icc.mpr zero_le_one)
  norm_num at hle

end Witnesses

end InformationTheory
