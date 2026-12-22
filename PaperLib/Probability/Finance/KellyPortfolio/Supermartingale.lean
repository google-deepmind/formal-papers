module

public import PaperLib.Probability.Finance.KellyPortfolio.Optimality
public import Mathlib.Probability.Martingale.Basic

/-!
# Compounded Kelly Portfolio Wealth and Numéraire Supermartingale Property

This module develops multi-period self-financing compounded portfolio wealth and the numéraire
supermartingale theorem for log-optimal (Kelly) portfolios:

1. **Compounded portfolio wealth**:
   - `ProbabilityTheory.compoundedPortfolioWealth`: multi-period self-financing compounded wealth
     $W_n(w, R)(\omega) = \prod_{k < n} \sum_i w_k(\omega)_i R_{k + 1, i}(\omega)$ starting from
     unit initial wealth $W_0 = 1$, with explicit product expansion, nonnegativity, strict
     positivity, and adaptedness (`ProbabilityTheory.stronglyAdapted_compoundedPortfolioWealth`).

2. **Numéraire supermartingale and universal Markov tail bound**:
   - `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div` and
     `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div_of_finite`: under the
     conditional Kuhn–Tucker bound $\mathbb{E}[R_{n + 1, i} / G(w^*_n) \mid \mathcal{F}_n] \le 1$,
     the wealth ratio $W_n(w, R) / W_n(w^*, R)$ is a nonnegative supermartingale with expectation at
     most $1$ (`ProbabilityTheory.integral_compoundedPortfolioWealth_div_le_one`) and universal
     Markov tail bound $P(W_n(w, R) / W_n(w^*, R) \ge c) \le 1 / c$
     (`ProbabilityTheory.measureReal_compoundedPortfolioWealth_div_ge_le`).

## Main declarations

* `ProbabilityTheory.compoundedPortfolioWealth`,
  `ProbabilityTheory.compoundedPortfolioWealth_eq_prod`,
  `ProbabilityTheory.compoundedPortfolioWealth_pos`,
  `ProbabilityTheory.stronglyAdapted_compoundedPortfolioWealth`
* `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div`,
  `ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div_of_finite`,
  `ProbabilityTheory.integral_compoundedPortfolioWealth_div_le_one`,
  `ProbabilityTheory.measureReal_compoundedPortfolioWealth_div_ge_le`

## References

* Pei-Ting Wang, Chung-Han Hsieh, *On Data-Driven Log-Optimal Portfolio: A Sliding Window
  Approach*, arXiv:2206.12148 (2022) (source licensed under CC BY 4.0).
-/

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Multi-period compounded portfolio wealth -/

section CompoundedWealth
variable {ι Ω : Type*}

/-- Multi-period self-financing compounded wealth process starting from unit initial capital
$W_0 = 1$, evolving via $W_{n + 1}(\omega) = W_n(\omega) \sum_i w_n(\omega)_i R_{n + 1, i}(\omega)$
for predictable/adapted portfolio weights $w_n(\omega)$ and period-$(n + 1)$ gross returns
$R_{n + 1}$. -/
@[expose] public def compoundedPortfolioWealth [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ compoundedPortfolioWealth w R n ω * portfolioGrossReturn (w n ω) (R (n + 1)) ω

/-- Recursive unfolding formula for `ProbabilityTheory.compoundedPortfolioWealth`. -/
public lemma compoundedPortfolioWealth_def [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (n : ℕ) :
    compoundedPortfolioWealth w R n =
      match n with
      | 0 => fun _ ↦ 1
      | m + 1 => fun ω ↦
          compoundedPortfolioWealth w R m ω * portfolioGrossReturn (w m ω) (R (m + 1)) ω := by
  cases n <;> rfl

/-- At date `0`, `compoundedPortfolioWealth` starts at unit initial wealth `1`. -/
@[simp, grind =]
public lemma compoundedPortfolioWealth_zero [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (ω : Ω) :
    compoundedPortfolioWealth w R 0 ω = 1 := rfl

/-- One-step compounding recurrence for `compoundedPortfolioWealth`. -/
@[simp, grind =]
public lemma compoundedPortfolioWealth_succ [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (n : ℕ) (ω : Ω) :
    compoundedPortfolioWealth w R (n + 1) ω =
      compoundedPortfolioWealth w R n ω * portfolioGrossReturn (w n ω) (R (n + 1)) ω := rfl

/-- Explicit product representation
$W_n(w, R)(\omega) = \prod_{k \in \mathrm{range}(n)} \sum_i w_k(\omega)_i R_{k + 1, i}(\omega)$ of
compounded portfolio wealth. -/
public theorem compoundedPortfolioWealth_eq_prod [Fintype ι]
    (w : ℕ → Ω → ι → ℝ) (R : ℕ → ι → Ω → ℝ) (n : ℕ) (ω : Ω) :
    compoundedPortfolioWealth w R n ω =
      ∏ k ∈ Finset.range n, portfolioGrossReturn (w k ω) (R (k + 1)) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [compoundedPortfolioWealth_succ, ih, Finset.prod_range_succ]

/-- Compounded portfolio wealth is nonnegative at horizon $n$ whenever each rebalancing weight
$w_k(\omega)$ ($k < n$) is a probability distribution and each gross return $R_{k + 1, i}(\omega)$
is nonnegative. -/
public lemma compoundedPortfolioWealth_nonneg [Fintype ι]
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hw : ∀ k < n, IsProbDist (w k ω))
    (hR : ∀ k < n, ∀ i, 0 ≤ R (k + 1) i ω) :
    0 ≤ compoundedPortfolioWealth w R n ω := by
  rw [compoundedPortfolioWealth_eq_prod]
  exact Finset.prod_nonneg fun k hk ↦
    portfolioGrossReturn_nonneg (hw k (Finset.mem_range.mp hk)) (hR k (Finset.mem_range.mp hk))

/-- Compounded portfolio wealth is strictly positive at horizon $n$ whenever each rebalancing weight
$w_k(\omega)$ ($k < n$) is a probability distribution and each gross return $R_{k + 1, i}(\omega)$
is strictly positive. -/
public theorem compoundedPortfolioWealth_pos [Fintype ι]
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hw : ∀ k < n, IsProbDist (w k ω))
    (hR : ∀ k < n, ∀ i, 0 < R (k + 1) i ω) :
    0 < compoundedPortfolioWealth w R n ω := by
  rw [compoundedPortfolioWealth_eq_prod]
  exact Finset.prod_pos fun k hk ↦
    portfolioGrossReturn_pos (hw k (Finset.mem_range.mp hk)) (hR k (Finset.mem_range.mp hk))

end CompoundedWealth

/-! ### Numéraire supermartingale property and universal Markov tail bound -/

section NumeraireSupermartingale
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_portfolioGrossReturn {m : MeasurableSpace Ω}
    {w : Ω → ι → ℝ} {R : ι → Ω → ℝ}
    (hw : ∀ i, StronglyMeasurable[m] (fun ω ↦ w ω i))
    (hR : ∀ i, StronglyMeasurable[m] (R i)) :
    StronglyMeasurable[m] (fun ω ↦ portfolioGrossReturn (w ω) R ω) := by
  have h_eq : (fun ω ↦ portfolioGrossReturn (w ω) R ω) = ∑ i, (fun ω ↦ w ω i) * R i := by
    ext ω
    simp [portfolioGrossReturn_apply]
  rw [h_eq]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ (hw i).mul (hR i)

/-- If portfolio weights $w_n$ are $\mathcal{F}_n$-strongly measurable and step returns $R_{n + 1}$
are $\mathcal{F}_{n + 1}$-strongly measurable, then `compoundedPortfolioWealth w R` is strongly
adapted to $\mathcal{F}$. -/
public lemma stronglyAdapted_compoundedPortfolioWealth {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ w n ω i))
    (hR : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (R (n + 1) i)) :
    StronglyAdapted ℱ (compoundedPortfolioWealth w R) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    rw [compoundedPortfolioWealth_def]
    refine (ih.mono (ℱ.mono (Nat.le_succ n))).mul ?_
    exact stronglyMeasurable_portfolioGrossReturn
      (fun i ↦ (hw n i).mono (ℱ.mono (Nat.le_succ n))) (fun i ↦ hR n i)

private lemma ae_compoundedPortfolioWealth_nonneg {P : Measure Ω}
    {w : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw_prob : ∀ n, ∀ᵐ ω ∂P, IsProbDist (w n ω))
    (hR_nonneg : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (n + 1) i ω) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ compoundedPortfolioWealth w R n ω := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ zero_le_one
  | succ n ih =>
    filter_upwards [ih, hw_prob n, hR_nonneg n] with ω hWn hw hRn
    exact mul_nonneg hWn (portfolioGrossReturn_nonneg hw hRn)

private lemma ae_compoundedPortfolioWealth_pos {P : Measure Ω}
    {wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hR_wStar_pos : ∀ n, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar n ω) (R (n + 1)) ω) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 < compoundedPortfolioWealth wStar R n ω := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ zero_lt_one
  | succ n ih =>
    filter_upwards [ih, hR_wStar_pos n] with ω hWn hRn
    exact mul_pos hWn hRn

/-- **Numéraire Supermartingale Property**: for an adapted simplex-valued strategy $w$, an adapted
numéraire strategy $w^*$ with almost everywhere strictly positive single-period gross return
$G(w^*_n, R_{n + 1}) > 0$, and adapted nonnegative step returns $R_{n + 1} \ge 0$ satisfying the
conditional Kuhn–Tucker bound
$\mathbb{E}[R_{n + 1, i} / G(w^*_n, R_{n + 1}) \mid \mathcal{F}_n] \le 1$, the wealth ratio
$W_n(w, R) / W_n(w^*, R)$ is a $P$-supermartingale with respect to $\mathcal{F}$. -/
public theorem supermartingale_compoundedPortfolioWealth_div
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ w n ω i))
    (hwStar_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ wStar n ω i))
    (hR_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (R (n + 1) i))
    (hw_prob : ∀ n, ∀ᵐ ω ∂P, IsProbDist (w n ω))
    (hR_nonneg : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (n + 1) i ω)
    (hR_wStar_pos : ∀ n, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)
    (h_int_step : ∀ n i, Integrable
      (fun ω ↦ R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω) P)
    (h_int_wealth : ∀ n, Integrable
      (fun ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) P)
    (h_int_term : ∀ n i, Integrable
      (fun ω ↦ (compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω *
        w n ω i) * (R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)) P)
    (h_kt : ∀ n i, P[fun ω ↦ R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω | ℱ n]
      ≤ᵐ[P] 1) :
    Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω)
      ℱ P := by
  let M : ℕ → Ω → ℝ :=
    fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω
  have hW_adp := stronglyAdapted_compoundedPortfolioWealth hw_meas hR_meas
  have hWs_adp := stronglyAdapted_compoundedPortfolioWealth hwStar_meas hR_meas
  have hM_adp : StronglyAdapted ℱ M := fun n ↦ (hW_adp n).div (hWs_adp n)
  have hWs_pos := ae_compoundedPortfolioWealth_pos hR_wStar_pos
  have hW_nonneg := ae_compoundedPortfolioWealth_nonneg hw_prob hR_nonneg
  refine supermartingale_nat hM_adp h_int_wealth fun n ↦ ?_
  let term : ι → Ω → ℝ := fun i ω ↦
    (M n ω * w n ω i) * (R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)
  have h_decomp : M (n + 1) =ᵐ[P] ∑ i, term i := by
    refine ae_of_all _ fun ω ↦ ?_
    rw [Finset.sum_apply]
    dsimp only [M, term]
    rw [compoundedPortfolioWealth_succ, compoundedPortfolioWealth_succ,
      portfolioGrossReturn_apply (w n ω), ← div_mul_div_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h_pull : ∀ i,
      P[term i | ℱ n] =ᵐ[P]
      fun ω ↦ (M n ω * w n ω i) *
        (P[fun ω' ↦ R (n + 1) i ω' / portfolioGrossReturn (wStar n ω') (R (n + 1)) ω' | ℱ n] ω) :=
    fun i ↦ condExp_mul_of_stronglyMeasurable_left ((hM_adp n).mul (hw_meas n i))
      (h_int_term n i) (h_int_step n i)
  have h_sum_ce := condExp_finsetSum (s := Finset.univ) (f := term)
    (fun i _ ↦ h_int_term n i) (ℱ n)
  refine (condExp_congr_ae h_decomp).le.trans ?_
  filter_upwards [h_sum_ce, Filter.eventually_all.mpr h_pull,
    Filter.eventually_all.mpr (h_kt n), hW_nonneg n, hWs_pos n, hw_prob n]
    with ω hsum hp hkt hWn hWsn hwn
  rw [hsum, Finset.sum_apply]
  have hMn_nonneg : 0 ≤ M n ω := div_nonneg hWn hWsn.le
  calc
    ∑ i, (P[term i | ℱ n]) ω
      = ∑ i, (M n ω * w n ω i) *
          (P[fun ω' ↦ R (n + 1) i ω' / portfolioGrossReturn (wStar n ω') (R (n + 1)) ω' | ℱ n]) ω :=
        Finset.sum_congr rfl fun i _ ↦ hp i
    _ ≤ ∑ i, (M n ω * w n ω i) * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hkt i) (mul_nonneg hMn_nonneg (hwn.nonneg i))
    _ = M n ω := by simp_rw [mul_one, ← Finset.mul_sum, hwn.sum_eq_one, mul_one]

/-- Finite-state-space specialization of
`ProbabilityTheory.supermartingale_compoundedPortfolioWealth_div`: on `[Finite Ω]` with
`[MeasurableSingletonClass Ω]`, all integrability side conditions are discharged automatically. -/
public theorem supermartingale_compoundedPortfolioWealth_div_of_finite
    [Finite Ω] [MeasurableSingletonClass Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hw_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ w n ω i))
    (hwStar_meas : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ wStar n ω i))
    (hR_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (R (n + 1) i))
    (hw_prob : ∀ n, ∀ᵐ ω ∂P, IsProbDist (w n ω))
    (hR_nonneg : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (n + 1) i ω)
    (hR_wStar_pos : ∀ n, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar n ω) (R (n + 1)) ω)
    (h_kt : ∀ n i, P[fun ω ↦ R (n + 1) i ω / portfolioGrossReturn (wStar n ω) (R (n + 1)) ω | ℱ n]
      ≤ᵐ[P] 1) :
    Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) ℱ P :=
  supermartingale_compoundedPortfolioWealth_div hw_meas hwStar_meas hR_meas hw_prob hR_nonneg
    hR_wStar_pos (fun _ _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) h_kt

/-- Under a probability measure $P$, if the wealth ratio $W_n(w, R) / W_n(w^*, R)$ is a
supermartingale, its expectation at any horizon $n \in \mathbb{N}$ is at most $1$. -/
public theorem integral_compoundedPortfolioWealth_div_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hsm : Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) ℱ P)
    (n : ℕ) :
    ∫ ω, compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω ∂P ≤ 1 := by
  have hle :
      ∫ ω, compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω ∂P ≤
        ∫ ω, compoundedPortfolioWealth w R 0 ω / compoundedPortfolioWealth wStar R 0 ω ∂P := by
    simpa only [setIntegral_univ] using hsm.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simpa using hle

/-- **Universal Kelly Numéraire Tail Bound**: for any simplex-valued strategy $w$, nonnegative step
returns $R_{n + 1} \ge 0$, and numéraire strategy $w^*$ with strictly positive step gross returns
whose wealth ratio $W_n(w, R) / W_n(w^*, R)$ is a supermartingale under a probability measure $P$,
for any threshold $c > 0$,
$P.\mathrm{real}\{\omega \mid c \le W_n(w, R)(\omega) / W_n(w^*, R)(\omega)\} \le 1 / c$. -/
public theorem measureReal_compoundedPortfolioWealth_div_ge_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {w wStar : ℕ → Ω → ι → ℝ} {R : ℕ → ι → Ω → ℝ}
    (hsm : Supermartingale
      (fun n ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω) ℱ P)
    (hw_prob : ∀ k, ∀ᵐ ω ∂P, IsProbDist (w k ω))
    (hR_nonneg : ∀ k, ∀ᵐ ω ∂P, ∀ i, 0 ≤ R (k + 1) i ω)
    (hR_wStar_pos : ∀ k, ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wStar k ω) (R (k + 1)) ω)
    (n : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω} ≤
      1 / c := by
  have h_nonneg :
      0 ≤ᵐ[P]
        fun ω ↦ compoundedPortfolioWealth w R n ω / compoundedPortfolioWealth wStar R n ω := by
    filter_upwards [ae_compoundedPortfolioWealth_nonneg hw_prob hR_nonneg n,
      ae_compoundedPortfolioWealth_pos hR_wStar_pos n] with ω hWn hWsn
    exact div_nonneg hWn hWsn.le
  have h_markov := mul_meas_ge_le_integral_of_nonneg h_nonneg (hsm.integrable n) c
  have h_exp := integral_compoundedPortfolioWealth_div_le_one hsm n
  rw [le_div_iff₀' hc]
  exact h_markov.trans h_exp

end NumeraireSupermartingale
end ProbabilityTheory
