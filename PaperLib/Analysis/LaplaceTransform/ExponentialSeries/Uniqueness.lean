module

public import PaperLib.Analysis.LaplaceTransform.ExponentialSeries.Defs
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Asymptotic Coefficient and Spectral Fiber Uniqueness for Exponential-Linear Dirichlet Series

This module establishes inductive $\tau \to +\infty$ asymptotic coefficient extraction,
strictly-increasing-exponent mode-by-mode uniqueness, finite-multiplicity spectral fiber sum
vanishing when $\lambda_j \to +\infty$, and pure-exponential ($d = 0$) corollaries for
Banach-space-valued exponential-linear Dirichlet series vanishing pointwise or
Lebesgue-almost-everywhere on an open interval $(a, b) \subseteq (0, \infty)$.

## Main declarations

- `IsHalfPlaneSummable.tendsto_rescaled_tail_atTop_zero`,
  `right_eq_zero_of_add_mul_add_tendsto_atTop_zero`,
  `left_eq_zero_of_add_mul_add_tendsto_atTop_zero`: asymptotic rescaled tail vanishing and secular
  pair $(C, D)$ extraction.
- `IsHalfPlaneSummable.left_eq_zero_of_strictMono_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.right_eq_zero_of_strictMono_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.left_eq_zero_of_strictMono_of_ae_eq_zero_Ioo`,
  `IsHalfPlaneSummable.right_eq_zero_of_strictMono_of_ae_eq_zero_Ioo`: mode-by-mode uniqueness
  ($c_k = 0$ and $d_k = 0$) for strictly increasing exponents.
- `finite_fiber_of_tendsto_atTop`,
  `IsHalfPlaneSummable.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.right_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.left_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo`,
  `IsHalfPlaneSummable.right_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo`,
  `IsHalfPlaneSummable.left_finsum_fiber_eq_zero_of_tendsto_atTop_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.right_finsum_fiber_eq_zero_of_tendsto_atTop_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.left_finsum_fiber_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo`,
  `IsHalfPlaneSummable.right_finsum_fiber_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo`:
  finite-multiplicity spectral fiber sums $\sum_{j \in s} c_j = 0$ and $\sum_{j \in s} d_j = 0$
  when $\lambda_j \to +\infty$.
- `eq_zero_of_tsum_exp_smul_eqOn_Ioo`, `eq_zero_of_tsum_exp_smul_ae_eq_zero_Ioo`,
  `fiber_sum_eq_zero_of_tsum_exp_smul_eqOn_Ioo`,
  `fiber_sum_eq_zero_of_tsum_exp_smul_ae_eq_zero_Ioo`,
  `finsum_fiber_eq_zero_of_tsum_exp_smul_eqOn_Ioo`,
  `finsum_fiber_eq_zero_of_tsum_exp_smul_ae_eq_zero_Ioo`: pure-exponential ($d = 0$) corollaries.
-/

@[expose] public section

section AsymptoticCoefficientExtraction

open Filter Topology Set MeasureTheory

/-- Rescaled tail vanishing at $+\infty$: if `IsHalfPlaneSummable μ c d` holds on `ℝ` and $S$ is
any set of indices whose exponents satisfy $\mu_k \ge \mu_0 + \gamma$ for some $\gamma > 0$, then
the rescaled tail $\sum'_{k \in S} e^{(\mu_0 - \mu_k)\tau} (c_k + \tau d_k)$ tends to $0$ as
$\tau \to +\infty$. -/
lemma IsHalfPlaneSummable.tendsto_rescaled_tail_atTop_zero
    {μ c d : ℕ → ℝ} (h : IsHalfPlaneSummable μ c d) (S : Set ℕ)
    {μ₀ γ : ℝ} (hγ : 0 < γ) (hgap : ∀ k ∈ S, μ₀ + γ ≤ μ k) :
    Tendsto (fun τ : ℝ ↦
        ∑' k : S, Real.exp ((μ₀ - μ k.val) * τ) * (c k.val + τ * d k.val))
      atTop (𝓝 0) := by
  have hS : Summable (fun k : S ↦ (‖c k.val‖ + ‖d k.val‖) * Real.exp (-1 * μ k.val)) :=
    (isHalfPlaneSummable_iff.mp h 1 one_pos).comp_injective Subtype.val_injective
  let M : ℝ := ∑' k : S, (‖c k.val‖ + ‖d k.val‖) * Real.exp (-1 * μ k.val)
  have hlim1 : Tendsto (fun τ : ℝ ↦ τ * Real.exp (-γ * τ)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun τ : ℝ ↦ (γ * τ) ^ 1 * Real.exp (-(γ * τ))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hγ)
    have hmul := hcomp.const_mul γ⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun τ ↦ ?_
    rw [pow_one, ← mul_assoc, inv_mul_cancel_left₀ hγ.ne']
    congr 1
    exact congrArg Real.exp (by ring)
  have hlim : Tendsto (fun τ : ℝ ↦
      Real.exp (μ₀ + γ) * M * (τ * Real.exp (-γ * τ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim1.const_mul (Real.exp (μ₀ + γ) * M)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
  rw [Real.norm_eq_abs, abs_le]
  let A : ℝ := Real.exp (μ₀ + γ) * (τ * Real.exp (-γ * τ))
  have hdom : Summable (fun k : S ↦ A * ((‖c k.val‖ + ‖d k.val‖) * Real.exp (-1 * μ k.val))) :=
    hS.mul_left A
  have habs : ∀ k : S,
      |Real.exp ((μ₀ - μ k.val) * τ) * (c k.val + τ * d k.val)| ≤
        A * ((‖c k.val‖ + ‖d k.val‖) * Real.exp (-1 * μ k.val)) := by
    intro k
    have hk := hgap k.val k.property
    have hexp_le : (μ₀ - μ k.val) * τ ≤ -1 * μ k.val + (μ₀ + γ) + (-γ * τ) := by nlinarith
    have hlin_le : |c k.val + τ * d k.val| ≤ τ * (‖c k.val‖ + ‖d k.val‖) := by
      have htri : |c k.val + τ * d k.val| ≤ ‖c k.val‖ + τ * ‖d k.val‖ := by
        calc
          |c k.val + τ * d k.val| ≤ |c k.val| + |τ * d k.val| := abs_add_le _ _
          _ = ‖c k.val‖ + |τ| * ‖d k.val‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = ‖c k.val‖ + τ * ‖d k.val‖ := by rw [abs_of_pos (by linarith)]
      nlinarith [norm_nonneg (c k.val)]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp ((μ₀ - μ k.val) * τ) * |c k.val + τ * d k.val| ≤
          Real.exp (-1 * μ k.val + (μ₀ + γ) + (-γ * τ)) * (τ * (‖c k.val‖ + ‖d k.val‖)) :=
        mul_le_mul (Real.exp_le_exp.mpr hexp_le) hlin_le (abs_nonneg _) (Real.exp_pos _).le
      _ = A * ((‖c k.val‖ + ‖d k.val‖) * Real.exp (-1 * μ k.val)) := by
        dsimp [A]
        rw [Real.exp_add, Real.exp_add]
        ring
  have hsum_f : Summable (fun k : S ↦ Real.exp ((μ₀ - μ k.val) * τ) * (c k.val + τ * d k.val)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs hdom).of_abs
  have htsum_A : ∑' k : S, A * ((‖c k.val‖ + ‖d k.val‖) * Real.exp (-1 * μ k.val)) =
      Real.exp (μ₀ + γ) * M * (τ * Real.exp (-γ * τ)) := by
    rw [tsum_mul_left]
    dsimp [A, M]
    ring
  constructor
  · rw [← htsum_A, ← tsum_neg]
    exact hdom.neg.tsum_le_tsum (fun k ↦ (abs_le.mp (habs k)).1) hsum_f
  · rw [← htsum_A]
    exact hsum_f.tsum_le_tsum (fun k ↦ (abs_le.mp (habs k)).2) hdom

/-- Extracting the linear-secular coefficient $D = 0$ once $C + \tau D + R(\tau) = 0$ for all
$\tau > 0$ and $R(\tau) \to 0$ as $\tau \to +\infty$. -/
lemma right_eq_zero_of_add_mul_add_tendsto_atTop_zero {C D : ℝ} {R : ℝ → ℝ}
    (hident : ∀ τ : ℝ, 0 < τ → C + τ * D + R τ = 0)
    (hR : Tendsto R atTop (𝓝 0)) :
    D = 0 := by
  have hlim_zero : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (C + τ * D + R τ)) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [hident τ hτ, mul_zero]
  have hlim_D : Tendsto (fun τ : ℝ ↦ τ⁻¹ * C + D + τ⁻¹ * R τ) atTop (𝓝 D) := by
    have h1 : Tendsto (fun τ : ℝ ↦ τ⁻¹ * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const C
    have h2 : Tendsto (fun τ : ℝ ↦ τ⁻¹ * R τ) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul hR
    simpa only [zero_add, add_zero] using (h1.add tendsto_const_nhds).add h2
  have hlim_D' : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (C + τ * D + R τ)) atTop (𝓝 D) := by
    refine hlim_D.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hne : τ ≠ 0 := hτ.ne'
    calc
      τ⁻¹ * C + D + τ⁻¹ * R τ = τ⁻¹ * C + τ⁻¹ * (τ * D) + τ⁻¹ * R τ := by
        rw [inv_mul_cancel_left₀ hne]
      _ = τ⁻¹ * (C + τ * D + R τ) := by ring
  exact tendsto_nhds_unique hlim_D' hlim_zero

/-- Extracting the constant-mode coefficient $C = 0$ once $C + \tau D + R(\tau) = 0$ for all
$\tau > 0$ and $R(\tau) \to 0$ as $\tau \to +\infty$. -/
lemma left_eq_zero_of_add_mul_add_tendsto_atTop_zero {C D : ℝ} {R : ℝ → ℝ}
    (hident : ∀ τ : ℝ, 0 < τ → C + τ * D + R τ = 0)
    (hR : Tendsto R atTop (𝓝 0)) :
    C = 0 := by
  have hD : D = 0 := right_eq_zero_of_add_mul_add_tendsto_atTop_zero hident hR
  have hlim_zero : Tendsto (fun τ : ℝ ↦ C + τ * D + R τ) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact (hident τ hτ).symm
  have hlim_C : Tendsto (fun τ : ℝ ↦ C + τ * D + R τ) atTop (𝓝 C) := by
    have h1 : Tendsto (fun τ : ℝ ↦ C + R τ) atTop (𝓝 C) := by
      simpa only [add_zero] using tendsto_const_nhds.add hR
    refine h1.congr fun τ ↦ ?_
    rw [hD, mul_zero, add_zero]
  exact tendsto_nhds_unique hlim_C hlim_zero

private lemma IsHalfPlaneSummable.rescaled_compl_eq_zero {lam c d : ℕ → ℝ}
    (h : IsHalfPlaneSummable lam c d) {U : Finset ℕ} {ν₀ C D τ : ℝ} (hτ : 0 < τ)
    (hzero : realExpLinearSeries lam c d τ = 0)
    (hfin : ∑ j ∈ U, realExpLinearSeriesTerm lam c d j τ =
      Real.exp (-ν₀ * τ) * (C + τ * D)) :
    C + τ * D +
      (∑' j : ((U : Set ℕ)ᶜ : Set ℕ),
        Real.exp ((ν₀ - lam j.val) * τ) * (c j.val + τ * d j.val)) = 0 := by
  have hsplit := (h.summable_realExpLinearSeriesTerm hτ).sum_add_tsum_compl (s := U)
  rw [← realExpLinearSeries_apply, hzero] at hsplit
  have hmul_zero : Real.exp (ν₀ * τ) *
      (∑ j ∈ U, realExpLinearSeriesTerm lam c d j τ +
        ∑' j : ((U : Set ℕ)ᶜ : Set ℕ), realExpLinearSeriesTerm lam c d j.val τ) = 0 := by
    rw [hsplit, mul_zero]
  have hcancel : ν₀ * τ + -ν₀ * τ = 0 := by ring
  rw [mul_add, hfin, ← mul_assoc, ← Real.exp_add, hcancel, Real.exp_zero, one_mul,
    ← tsum_mul_left] at hmul_zero
  refine Eq.trans ?_ hmul_zero
  congr 1
  congr 1
  ext j
  rw [realExpLinearSeriesTerm_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma IsHalfPlaneSummable.realExpLinearSeriesTerm_eq_zero_of_strictMono_real
    {μ c d : ℕ → ℝ} (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    (hzero : ∀ τ : ℝ, 0 < τ → realExpLinearSeries μ c d τ = 0) (k : ℕ) (τ : ℝ) :
    realExpLinearSeriesTerm μ c d k τ = 0 := by
  revert τ
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    let s : Finset ℕ := Finset.range (n + 1)
    let T : Set ℕ := (s : Set ℕ)ᶜ
    have hgap : ∀ j ∈ T, μ n + (μ (n + 1) - μ n) ≤ μ j := by
      intro j hj
      have hjn : n + 1 ≤ j := by
        simpa only [T, s, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] using hj
      linarith [hμ.monotone hjn]
    have hR : Tendsto (fun τ : ℝ ↦
        ∑' j : T, Real.exp ((μ n - μ j.val) * τ) * (c j.val + τ * d j.val))
        atTop (𝓝 0) :=
      h.tendsto_rescaled_tail_atTop_zero T (sub_pos.mpr (hμ (Nat.lt_succ_self n))) hgap
    have hident : ∀ τ : ℝ, 0 < τ → c n + τ * d n +
        (∑' j : T, Real.exp ((μ n - μ j.val) * τ) * (c j.val + τ * d j.val)) = 0 := by
      intro τ hτ
      refine h.rescaled_compl_eq_zero hτ (hzero τ hτ) ?_
      rw [Finset.sum_range_succ,
        Finset.sum_eq_zero (fun j hj ↦ ih j (Finset.mem_range.mp hj) τ),
        zero_add, realExpLinearSeriesTerm_apply, smul_eq_mul, smul_eq_mul]
    have hcn : c n = 0 := left_eq_zero_of_add_mul_add_tendsto_atTop_zero hident hR
    have hdn : d n = 0 := right_eq_zero_of_add_mul_add_tendsto_atTop_zero hident hR
    intro τ
    simp [realExpLinearSeriesTerm_apply, hcn, hdn]

/-- Scalar constant-mode asymptotic uniqueness for strictly increasing exponents
$\mu_0 < \mu_1 < \cdots$: if `realExpLinearSeries μ c d τ = 0` for all $\tau > 0$, then
$c_k = 0$ for all $k \in \mathbb{N}$. -/
lemma IsHalfPlaneSummable.left_eq_zero_of_strictMono_real {μ c d : ℕ → ℝ}
    (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    (hzero : ∀ τ : ℝ, 0 < τ → realExpLinearSeries μ c d τ = 0) (k : ℕ) :
    c k = 0 := by
  simpa [realExpLinearSeriesTerm_apply] using
    h.realExpLinearSeriesTerm_eq_zero_of_strictMono_real hμ hzero k 0

/-- Scalar linear-secular asymptotic uniqueness for strictly increasing exponents
$\mu_0 < \mu_1 < \cdots$: if `realExpLinearSeries μ c d τ = 0` for all $\tau > 0$, then
$d_k = 0$ for all $k \in \mathbb{N}$. -/
lemma IsHalfPlaneSummable.right_eq_zero_of_strictMono_real {μ c d : ℕ → ℝ}
    (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    (hzero : ∀ τ : ℝ, 0 < τ → realExpLinearSeries μ c d τ = 0) (k : ℕ) :
    d k = 0 := by
  have h1 := h.realExpLinearSeriesTerm_eq_zero_of_strictMono_real hμ hzero k 1
  rw [realExpLinearSeriesTerm_apply, h.left_eq_zero_of_strictMono_real hμ hzero k,
    zero_add, one_smul, smul_eq_mul, mul_eq_zero] at h1
  exact h1.resolve_left (Real.exp_ne_zero _)

/-- Constant-mode uniqueness $c_k = 0$ for exponential-linear Dirichlet series with strictly
increasing exponents in any complete real Banach space under pointwise vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.left_eq_zero_of_strictMono_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ s ∈ Ioo a b, realExpLinearSeries μ c d s = 0) (k : ℕ) :
    c k = 0 :=
  SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦
    (h.map_continuousLinearMap ℓ).left_eq_zero_of_strictMono_real hμ
      (fun _ hτ ↦ h.map_realExpLinearSeries_eq_zero_of_eqOn_Ioo ℓ ha hab hzero hτ) k

/-- Linear-secular uniqueness $d_k = 0$ for exponential-linear Dirichlet series with strictly
increasing exponents in any complete real Banach space under pointwise vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.right_eq_zero_of_strictMono_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ s ∈ Ioo a b, realExpLinearSeries μ c d s = 0) (k : ℕ) :
    d k = 0 :=
  SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦
    (h.map_continuousLinearMap ℓ).right_eq_zero_of_strictMono_real hμ
      (fun _ hτ ↦ h.map_realExpLinearSeries_eq_zero_of_eqOn_Ioo ℓ ha hab hzero hτ) k

/-- Constant-mode uniqueness $c_k = 0$ for exponential-linear Dirichlet series with strictly
increasing exponents in any complete real Banach space under almost-everywhere vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.left_eq_zero_of_strictMono_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo a b)), realExpLinearSeries μ c d s = 0) (k : ℕ) :
    c k = 0 :=
  h.left_eq_zero_of_strictMono_of_eqOn_Ioo hμ ha hab
    (h.eq_zero_of_mem_Ioo_of_ae_eq_zero_Ioo ha hae) k

/-- Linear-secular uniqueness $d_k = 0$ for exponential-linear Dirichlet series with strictly
increasing exponents in any complete real Banach space under almost-everywhere vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.right_eq_zero_of_strictMono_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (hμ : StrictMono μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo a b)), realExpLinearSeries μ c d s = 0) (k : ℕ) :
    d k = 0 :=
  h.right_eq_zero_of_strictMono_of_eqOn_Ioo hμ ha hab
    (h.eq_zero_of_mem_Ioo_of_ae_eq_zero_Ioo ha hae) k

end AsymptoticCoefficientExtraction

section FiniteMultiplicitySpectralUniqueness

open Filter Topology Set MeasureTheory

/-- If $\lambda_j \to +\infty$ as $j \to \infty$, then for every bound $B \in \mathbb{R}$ the
sublevel set $\{j \in \mathbb{N} \mid \lambda_j \le B\}$ is finite. -/
lemma finite_le_of_tendsto_atTop {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) (B : ℝ) :
    {j : ℕ | lam j ≤ B}.Finite := by
  have hev : ∀ᶠ j : ℕ in atTop, B < lam j := hlam.eventually_gt_atTop B
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (Set.finite_lt_nat N).subset fun j hj ↦ ?_
  by_contra hge
  exact not_lt_of_ge hj (hN j (le_of_not_gt hge))

/-- If $\lambda_j \to +\infty$ as $j \to \infty$, then every spectral fiber
$\{j \in \mathbb{N} \mid \lambda_j = \mu_0\}$ has finite multiplicity. -/
theorem finite_fiber_of_tendsto_atTop {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) (μ₀ : ℝ) :
    {j : ℕ | lam j = μ₀}.Finite :=
  (finite_le_of_tendsto_atTop hlam μ₀).subset fun _ hj ↦ hj.le

/-- If $\lambda_j \to +\infty$ as $j \to \infty$, then for every $\mu_0 \in \mathbb{R}$ there
exists a uniform positive spectral gap $\gamma > 0$ such that every index with $\lambda_j > \mu_0$
satisfies $\lambda_j \ge \mu_0 + \gamma$. -/
lemma exists_spectral_gap_of_tendsto_atTop {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (μ₀ : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ j : ℕ, μ₀ < lam j → μ₀ + γ ≤ lam j := by
  classical
  have hfin : {j : ℕ | μ₀ < lam j ∧ lam j ≤ μ₀ + 1}.Finite :=
    (finite_le_of_tendsto_atTop hlam (μ₀ + 1)).subset fun _ hj ↦ hj.2
  let F : Finset ℕ := hfin.toFinset
  by_cases hF : F.Nonempty
  · obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := F.exists_min_image lam hF
    have hj₀ : μ₀ < lam j₀ ∧ lam j₀ ≤ μ₀ + 1 := hfin.mem_toFinset.mp hj₀_mem
    refine ⟨lam j₀ - μ₀, sub_pos.mpr hj₀.1, fun j hj ↦ ?_⟩
    by_cases hj1 : lam j ≤ μ₀ + 1
    · have hjF : j ∈ F := hfin.mem_toFinset.mpr ⟨hj, hj1⟩
      linarith [hj₀_min j hjF]
    · linarith
  · refine ⟨1, one_pos, fun j hj ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hF ⟨j, hfin.mem_toFinset.mpr ⟨hj, hlt.le⟩⟩

/-- Grouping identical-exponent modes over a finite set $s$: if $\lambda_j = \mu_0$ for all
$j \in s$, then $\sum_{j \in s} e^{-\lambda_j \tau} (c_j + \tau d_j) =
e^{-\mu_0 \tau} \bigl(\sum_{j \in s} c_j + \tau \sum_{j \in s} d_j\bigr)$. -/
lemma sum_realExpLinearSeriesTerm_fiber {lam c d : ℕ → ℝ} {s : Finset ℕ} {μ₀ : ℝ}
    (hs : ∀ j ∈ s, lam j = μ₀) (τ : ℝ) :
    ∑ j ∈ s, realExpLinearSeriesTerm lam c d j τ =
      Real.exp (-μ₀ * τ) * ((∑ j ∈ s, c j) + τ * ∑ j ∈ s, d j) := by
  calc
    ∑ j ∈ s, realExpLinearSeriesTerm lam c d j τ =
        ∑ j ∈ s, Real.exp (-μ₀ * τ) * (c j + τ * d j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [realExpLinearSeriesTerm_apply, hs j hj, smul_eq_mul, smul_eq_mul]
    _ = Real.exp (-μ₀ * τ) * ∑ j ∈ s, (c j + τ * d j) := (Finset.mul_sum _ _ _).symm
    _ = Real.exp (-μ₀ * τ) * ((∑ j ∈ s, c j) + τ * ∑ j ∈ s, d j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma IsHalfPlaneSummable.sum_fiber_eq_zero_of_tendsto_atTop_real
    {lam c d : ℕ → ℝ} (h : IsHalfPlaneSummable lam c d) (hlam : Tendsto lam atTop atTop)
    (hzero : ∀ τ : ℝ, 0 < τ → realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) (τ : ℝ) :
    ∑ j ∈ s, realExpLinearSeriesTerm lam c d j τ = 0 := by
  classical
  suffices h_ind : ∀ n : ℕ, ∀ ν₀ : ℝ, ({j : ℕ | lam j < ν₀}).ncard = n →
      ∀ t : Finset ℕ, (∀ j : ℕ, j ∈ t ↔ lam j = ν₀) →
        ∀ τ : ℝ, ∑ j ∈ t, realExpLinearSeriesTerm lam c d j τ = 0 from
    h_ind ({j : ℕ | lam j < μ₀}).ncard μ₀ rfl s hs τ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ν₀ hn t ht
    have hlt_fin : {j : ℕ | lam j < ν₀}.Finite :=
      (finite_le_of_tendsto_atTop hlam ν₀).subset fun j (hj : lam j < ν₀) ↦ hj.le
    let L : Finset ℕ := hlt_fin.toFinset
    have hdisj : Disjoint L t := by
      rw [Finset.disjoint_left]
      intro j hjL hjt
      exact (ne_of_lt (hlt_fin.mem_toFinset.mp hjL)) ((ht j).mp hjt)
    have hL_zero : ∀ τ : ℝ, ∑ j ∈ L, realExpLinearSeriesTerm lam c d j τ = 0 := by
      intro τ
      rw [← Finset.sum_fiberwise_of_maps_to (g := lam) (t := L.image lam)
        (fun j hj ↦ Finset.mem_image_of_mem lam hj)]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      obtain ⟨j₀, hj₀L, rfl⟩ := Finset.mem_image.mp hν
      have hj₀_lt : lam j₀ < ν₀ := hlt_fin.mem_toFinset.mp hj₀L
      have hssub : {j : ℕ | lam j < lam j₀} ⊂ {j : ℕ | lam j < ν₀} :=
        ⟨fun j hj ↦ hj.trans hj₀_lt, fun hsub ↦ lt_irrefl (lam j₀) (hsub hj₀_lt)⟩
      have hncard_lt : ({j : ℕ | lam j < lam j₀}).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hssub hlt_fin
      refine ih _ hncard_lt (lam j₀) rfl (L.filter (fun j ↦ lam j = lam j₀)) (fun j ↦ ?_) τ
      simp only [Finset.mem_filter, L, hlt_fin.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
    let U : Finset ℕ := L ∪ t
    let T : Set ℕ := (U : Set ℕ)ᶜ
    obtain ⟨γ, hγ, hgap_all⟩ := exists_spectral_gap_of_tendsto_atTop hlam ν₀
    have hgap : ∀ j ∈ T, ν₀ + γ ≤ lam j := by
      intro j hj
      have hjU : j ∉ L ∧ j ∉ t := by
        simpa only [T, U, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] using hj
      have hnlt : ¬ lam j < ν₀ := fun hlt ↦ hjU.1 (hlt_fin.mem_toFinset.mpr hlt)
      have hne : lam j ≠ ν₀ := fun heq ↦ hjU.2 ((ht j).mpr heq)
      exact hgap_all j (lt_of_le_of_ne (le_of_not_gt hnlt) hne.symm)
    have hR : Tendsto (fun τ : ℝ ↦
        ∑' j : T, Real.exp ((ν₀ - lam j.val) * τ) * (c j.val + τ * d j.val))
        atTop (𝓝 0) :=
      h.tendsto_rescaled_tail_atTop_zero T hγ hgap
    have hident : ∀ τ : ℝ, 0 < τ → (∑ j ∈ t, c j) + τ * (∑ j ∈ t, d j) +
        (∑' j : T, Real.exp ((ν₀ - lam j.val) * τ) * (c j.val + τ * d j.val)) = 0 := by
      intro τ hτ
      refine h.rescaled_compl_eq_zero hτ (hzero τ hτ) ?_
      rw [Finset.sum_union hdisj, hL_zero τ, zero_add,
        sum_realExpLinearSeriesTerm_fiber (fun j hj ↦ (ht j).mp hj) τ]
    have hct : ∑ j ∈ t, c j = 0 := left_eq_zero_of_add_mul_add_tendsto_atTop_zero hident hR
    have hdt : ∑ j ∈ t, d j = 0 := right_eq_zero_of_add_mul_add_tendsto_atTop_zero hident hR
    intro τ
    rw [sum_realExpLinearSeriesTerm_fiber (fun j hj ↦ (ht j).mp hj) τ, hct, hdt]
    simp

/-- Scalar constant-mode finite-multiplicity fiber extraction: if $\lambda_j \to +\infty$,
`IsHalfPlaneSummable lam c d` holds on `ℝ`, and `realExpLinearSeries lam c d τ = 0` for all
$\tau > 0$, then for every $\mu_0 \in \mathbb{R}$ and every `s : Finset ℕ` representing the fiber
$\{j \mid \lambda_j = \mu_0\}$, the constant-mode fiber sum $\sum_{j \in s} c_j$ vanishes. -/
lemma IsHalfPlaneSummable.left_fiber_sum_eq_zero_of_tendsto_atTop_real {lam c d : ℕ → ℝ}
    (h : IsHalfPlaneSummable lam c d) (hlam : Tendsto lam atTop atTop)
    (hzero : ∀ τ : ℝ, 0 < τ → realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, c j = 0 := by
  simpa [realExpLinearSeriesTerm_apply] using
    h.sum_fiber_eq_zero_of_tendsto_atTop_real hlam hzero μ₀ s hs 0

/-- Scalar linear-secular finite-multiplicity fiber extraction: if $\lambda_j \to +\infty$,
`IsHalfPlaneSummable lam c d` holds on `ℝ`, and `realExpLinearSeries lam c d τ = 0` for all
$\tau > 0$, then for every $\mu_0 \in \mathbb{R}$ and every `s : Finset ℕ` representing the fiber
$\{j \mid \lambda_j = \mu_0\}$, the linear-secular fiber sum $\sum_{j \in s} d_j$ vanishes. -/
lemma IsHalfPlaneSummable.right_fiber_sum_eq_zero_of_tendsto_atTop_real {lam c d : ℕ → ℝ}
    (h : IsHalfPlaneSummable lam c d) (hlam : Tendsto lam atTop atTop)
    (hzero : ∀ τ : ℝ, 0 < τ → realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, d j = 0 := by
  have h1 := h.sum_fiber_eq_zero_of_tendsto_atTop_real hlam hzero μ₀ s hs 1
  rw [sum_realExpLinearSeriesTerm_fiber (fun j hj ↦ (hs j).mp hj) 1,
    h.left_fiber_sum_eq_zero_of_tendsto_atTop_real hlam hzero μ₀ s hs,
    zero_add, one_mul, mul_eq_zero] at h1
  exact h1.resolve_left (Real.exp_ne_zero _)

/-- Constant-mode finite-multiplicity spectral fiber extraction in a complete real Banach space
from pointwise vanishing on $(a, b) \subseteq (0, \infty)$: for every $\mu_0 \in \mathbb{R}$ and
any `s : Finset ℕ` enumerating the fiber $\{j \in \mathbb{N} \mid \lambda_j = \mu_0\}$, the fiber
sum $\sum_{j \in s} c_j$ vanishes. -/
theorem IsHalfPlaneSummable.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, c j = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  rw [map_sum]
  exact (h.map_continuousLinearMap ℓ).left_fiber_sum_eq_zero_of_tendsto_atTop_real hlam
    (fun _ hτ ↦ h.map_realExpLinearSeries_eq_zero_of_eqOn_Ioo ℓ ha hab hzero hτ) μ₀ s hs

/-- Linear-secular finite-multiplicity spectral fiber extraction in a complete real Banach space
from pointwise vanishing on $(a, b) \subseteq (0, \infty)$: for every $\mu_0 \in \mathbb{R}$ and
any `s : Finset ℕ` enumerating the fiber $\{j \in \mathbb{N} \mid \lambda_j = \mu_0\}$, the fiber
sum $\sum_{j \in s} d_j$ vanishes. -/
theorem IsHalfPlaneSummable.right_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, d j = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  rw [map_sum]
  exact (h.map_continuousLinearMap ℓ).right_fiber_sum_eq_zero_of_tendsto_atTop_real hlam
    (fun _ hτ ↦ h.map_realExpLinearSeries_eq_zero_of_eqOn_Ioo ℓ ha hab hzero hτ) μ₀ s hs

/-- Constant-mode finite-multiplicity spectral fiber extraction in a complete real Banach space
from almost-everywhere vanishing on $(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.left_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, c j = 0 :=
  h.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo hlam ha hab
    (h.eq_zero_of_mem_Ioo_of_ae_eq_zero_Ioo ha hae) μ₀ s hs

/-- Linear-secular finite-multiplicity spectral fiber extraction in a complete real Banach space
from almost-everywhere vanishing on $(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.right_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, d j = 0 :=
  h.right_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo hlam ha hab
    (h.eq_zero_of_mem_Ioo_of_ae_eq_zero_Ioo ha hae) μ₀ s hs

private lemma finsum_fiber_eq_zero_of_tendsto_atTop {E : Type*} [AddCommMonoid E]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {f : ℕ → E} {μ₀ : ℝ}
    (hf : ∀ s : Finset ℕ, (∀ j : ℕ, j ∈ s ↔ lam j = μ₀) → ∑ j ∈ s, f j = 0) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, f j = 0 := by
  classical
  have hfin := finite_fiber_of_tendsto_atTop hlam μ₀
  rw [← hfin.coe_toFinset, finsum_mem_coe_finset]
  exact hf hfin.toFinset fun _ ↦ hfin.mem_toFinset

/-- Intrinsic constant-mode `finsum` formulation of finite-multiplicity spectral fiber extraction
from pointwise vanishing on $(a, b) \subseteq (0, \infty)$: for every $\mu_0 \in \mathbb{R}$,
$\sum_{j \in \{j \mid \lambda_j = \mu_0\}} c_j = 0$. -/
theorem IsHalfPlaneSummable.left_finsum_fiber_eq_zero_of_tendsto_atTop_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, c j = 0 :=
  finsum_fiber_eq_zero_of_tendsto_atTop hlam
    (h.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo hlam ha hab hzero μ₀)

/-- Intrinsic linear-secular `finsum` formulation of finite-multiplicity spectral fiber extraction
from pointwise vanishing on $(a, b) \subseteq (0, \infty)$: for every $\mu_0 \in \mathbb{R}$,
$\sum_{j \in \{j \mid \lambda_j = \mu_0\}} d_j = 0$. -/
theorem IsHalfPlaneSummable.right_finsum_fiber_eq_zero_of_tendsto_atTop_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, d j = 0 :=
  finsum_fiber_eq_zero_of_tendsto_atTop hlam
    (h.right_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo hlam ha hab hzero μ₀)

/-- Intrinsic constant-mode `finsum` formulation of finite-multiplicity spectral fiber extraction
from almost-everywhere vanishing on $(a, b) \subseteq (0, \infty)$: for every
$\mu_0 \in \mathbb{R}$, $\sum_{j \in \{j \mid \lambda_j = \mu_0\}} c_j = 0$. -/
theorem IsHalfPlaneSummable.left_finsum_fiber_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, c j = 0 :=
  finsum_fiber_eq_zero_of_tendsto_atTop hlam
    (h.left_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo hlam ha hab hae μ₀)

/-- Intrinsic linear-secular `finsum` formulation of finite-multiplicity spectral fiber extraction
from almost-everywhere vanishing on $(a, b) \subseteq (0, \infty)$: for every
$\mu_0 \in \mathbb{R}$, $\sum_{j \in \{j \mid \lambda_j = \mu_0\}} d_j = 0$. -/
theorem IsHalfPlaneSummable.right_finsum_fiber_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable lam c d)
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), realExpLinearSeries lam c d τ = 0)
    (μ₀ : ℝ) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, d j = 0 :=
  finsum_fiber_eq_zero_of_tendsto_atTop hlam
    (h.right_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo hlam ha hab hae μ₀)

/-- Pure-exponential (`d = 0`) uniqueness for strictly increasing exponents from almost-everywhere
vanishing on $(a, b) \subseteq (0, \infty)$. -/
theorem eq_zero_of_tsum_exp_smul_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c : ℕ → E}
    (hsum : ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * μ k)))
    (hμ : StrictMono μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (∑' k : ℕ, Real.exp (-μ k * τ) • c k) = 0)
    (k : ℕ) :
    c k = 0 := by
  refine (isHalfPlaneSummable_zero_right_iff.mpr hsum).left_eq_zero_of_strictMono_of_ae_eq_zero_Ioo
    hμ ha hab ?_ k
  simpa only [realExpLinearSeries_zero_right] using hae

/-- Pure-exponential (`d = 0`) finite-multiplicity fiber extraction from almost-everywhere
vanishing on $(a, b) \subseteq (0, \infty)$: for every $\mu_0 \in \mathbb{R}$ and any `s : Finset ℕ`
enumerating $\{j \in \mathbb{N} \mid \lambda_j = \mu_0\}$, $\sum_{j \in s} c_j = 0$. -/
theorem fiber_sum_eq_zero_of_tsum_exp_smul_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c : ℕ → E}
    (hsum : ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * lam k)))
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (∑' k : ℕ, Real.exp (-lam k * τ) • c k) = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, c j = 0 := by
  refine
    (isHalfPlaneSummable_zero_right_iff.mpr
      hsum).left_fiber_sum_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo hlam ha hab ?_ μ₀ s hs
  simpa only [realExpLinearSeries_zero_right] using hae

/-- Pure-exponential (`d = 0`) uniqueness for strictly increasing exponents from pointwise
vanishing on $(a, b) \subseteq (0, \infty)$. -/
theorem eq_zero_of_tsum_exp_smul_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c : ℕ → E}
    (hsum : ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * μ k)))
    (hμ : StrictMono μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, (∑' k : ℕ, Real.exp (-μ k * τ) • c k) = 0)
    (k : ℕ) :
    c k = 0 :=
  (isHalfPlaneSummable_zero_right_iff.mpr hsum).left_eq_zero_of_strictMono_of_eqOn_Ioo
    hμ ha hab (fun τ hτ ↦ (realExpLinearSeries_zero_right μ c τ).trans (hzero τ hτ)) k

/-- Pure-exponential (`d = 0`) finite-multiplicity fiber extraction from pointwise vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem fiber_sum_eq_zero_of_tsum_exp_smul_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c : ℕ → E}
    (hsum : ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * lam k)))
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, (∑' k : ℕ, Real.exp (-lam k * τ) • c k) = 0)
    (μ₀ : ℝ) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∈ s ↔ lam j = μ₀) :
    ∑ j ∈ s, c j = 0 :=
  (isHalfPlaneSummable_zero_right_iff.mpr hsum).left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo
    hlam ha hab (fun τ hτ ↦ (realExpLinearSeries_zero_right lam c τ).trans (hzero τ hτ)) μ₀ s hs

/-- Pure-exponential (`d = 0`) `finsum` fiber extraction from pointwise vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem finsum_fiber_eq_zero_of_tsum_exp_smul_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c : ℕ → E}
    (hsum : ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * lam k)))
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ τ ∈ Ioo a b, (∑' k : ℕ, Real.exp (-lam k * τ) • c k) = 0)
    (μ₀ : ℝ) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, c j = 0 :=
  (isHalfPlaneSummable_zero_right_iff.mpr
    hsum).left_finsum_fiber_eq_zero_of_tendsto_atTop_of_eqOn_Ioo
    hlam ha hab (fun τ hτ ↦ (realExpLinearSeries_zero_right lam c τ).trans (hzero τ hτ)) μ₀

/-- Pure-exponential (`d = 0`) `finsum` fiber extraction from almost-everywhere vanishing on
$(a, b) \subseteq (0, \infty)$. -/
theorem finsum_fiber_eq_zero_of_tsum_exp_smul_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam : ℕ → ℝ} {c : ℕ → E}
    (hsum : ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * lam k)))
    (hlam : Tendsto lam atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (∑' k : ℕ, Real.exp (-lam k * τ) • c k) = 0)
    (μ₀ : ℝ) :
    ∑ᶠ j ∈ {j : ℕ | lam j = μ₀}, c j = 0 := by
  refine
    (isHalfPlaneSummable_zero_right_iff.mpr
      hsum).left_finsum_fiber_eq_zero_of_tendsto_atTop_of_ae_eq_zero_Ioo hlam ha hab ?_ μ₀
  simpa only [realExpLinearSeries_zero_right] using hae

end FiniteMultiplicitySpectralUniqueness
