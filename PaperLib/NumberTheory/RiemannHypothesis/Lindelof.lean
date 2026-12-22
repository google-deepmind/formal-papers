module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.NumberTheory.LSeries.HardyZ

import Mathlib.Analysis.PSeriesComplex

/-!
# Vertical-Line Growth of the Riemann Zeta Function and the Lindelöf Hypothesis

This module formalizes the canonical open-conjecture predicate for vertical-line subpolynomial
growth of the Riemann zeta function (`LindelofHypothesisOn` and `LindelofHypothesis`), together
with unconditional vertical-line symmetry and continuity, (under standard Lean axioms) equivalent
reformulations,
unconditional positive and negative abscissa witnesses, and (under standard Lean axioms) conditional
moment and
logarithmic consequences of the Lindelöf hypothesis:

1. **Canonical open conjecture predicates**: `LindelofHypothesisOn σ` asserting
   $\zeta(\sigma + it) = O(t^{\varepsilon})$ as $t \to +\infty$ for every $\varepsilon > 0$,
   and its critical-line specialization `LindelofHypothesis` at $\sigma = 1/2$.
2. **Unconditional vertical-line symmetry and continuity**: modulus conjugation symmetry
   $\lVert \zeta(\sigma - it) \rVert = \lVert \zeta(\sigma + it) \rVert$ and continuity of
   $t \mapsto \zeta(\sigma + it)$ on every vertical line $\sigma \ne 1$.
3. **Under standard Lean axioms, equivalences**: equivalence of `LindelofHypothesisOn σ` and
   `LindelofHypothesis`
   with little-$o$ growth, lower-tail ($t \to -\infty$) and cocompact ($|t| \to \infty$) big-$O$
   and little-$o$ growth, explicit tail and global bounds on $[1, \infty)$ and $\mathbb{R}$,
   positive-logarithm decay $\log^+ \lVert \zeta(\sigma + it) \rVert = o(\log t)$, and Hardy's
   $Z$-function growth $Z(t) = O(t^{\varepsilon})$.
4. **Unconditional positive and negative abscissa witnesses**: boundedness
   $\lVert \zeta(\sigma + it) \rVert \le \mathrm{Re}\,\zeta(\sigma)$ for $\sigma > 1$ (giving
   `LindelofHypothesisOn σ` for all $\sigma > 1$, in particular $\sigma = 2$), and an explicit
   quadratic lower bound on $\sigma = -3/2$ via the functional equation with exact
   $\cosh(\pi t)$ cancellation refuting `LindelofHypothesisOn (-3 / 2)`.
5. **Under standard Lean axioms, conditional consequences**: power and real-exponent modulus
   bounds, upper bounds
   $O(T^{1 + \varepsilon})$ for continuous $p$-th moments and even moments of $\zeta(1/2 + it)$
   and Hardy's $Z$-function, eventual logarithmic growth $\log \lVert \zeta(1/2 + it) \rVert
   \le \varepsilon \log t$, and vanishing of $\lVert \zeta(1/2 + it) \rVert / t^{\varepsilon}$.

## Main declarations

- `LindelofHypothesisOn`, `lindelofHypothesisOn_def`, `lindelofHypothesisOn_iff`,
  `LindelofHypothesis`, `lindelofHypothesis_def`, `lindelofHypothesis_iff`,
  `lindelofHypothesisOn_half_iff`.
- `norm_riemannZeta_add_neg_mul_I`, `continuous_riemannZeta_vertical`.
- `lindelofHypothesisOn_iff_isLittleO`, `lindelofHypothesis_iff_isLittleO`,
  `lindelofHypothesisOn_iff_isBigO_atBot`, `lindelofHypothesis_iff_isBigO_atBot`,
  `lindelofHypothesisOn_iff_isBigO_cocompact`, `lindelofHypothesis_iff_isBigO_cocompact`,
  `lindelofHypothesisOn_iff_isLittleO_cocompact`, `lindelofHypothesis_iff_isLittleO_cocompact`,
  `lindelofHypothesisOn_iff_exists_bound`, `lindelofHypothesis_iff_exists_bound`,
  `lindelofHypothesisOn_iff_forall_one_le`, `lindelofHypothesis_iff_forall_one_le`,
  `lindelofHypothesisOn_iff_forall_abs`, `lindelofHypothesis_iff_forall_abs`,
  `lindelofHypothesisOn_iff_posLog_isLittleO_log`, `lindelofHypothesis_iff_posLog_isLittleO_log`,
  `lindelofHypothesis_iff_hardyZ`.
- `norm_riemannZeta_le_re_of_one_lt`, `riemannZeta_vertical_isBigO_one_of_one_lt`,
  `lindelofHypothesisOn_of_one_lt`, `lindelofHypothesisOn_two`,
  `norm_riemannZeta_five_halves_ge`, `norm_riemannZeta_neg_three_halves_ge`,
  `not_lindelofHypothesisOn_neg_three_halves`.
- `LindelofHypothesis.pow_isBigO`, `LindelofHypothesis.pow_isLittleO`,
  `LindelofHypothesis.rpow_norm_isBigO`, `LindelofHypothesis.integral_rpow_norm_isBigO`,
  `LindelofHypothesis.integral_even_moment_isBigO`,
  `LindelofHypothesis.integral_hardyZ_pow_isBigO`,
  `LindelofHypothesis.eventually_log_norm_le`, `LindelofHypothesis.tendsto_norm_div_rpow`.

## References

* Shvo Regavim, *Minimal Gaps and Additive Energy in real-valued sequences*, arXiv:2106.04261
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter Real Topology
open scoped ComplexConjugate

/-! ### 1. Canonical Open Conjecture Definitions -/

/-- The vertical-line Lindelöf growth condition at abscissa `σ : ℝ`: for every `ε > 0`,
`ζ(σ + i t) = O(t ^ ε)` as `t → +∞`. -/
@[expose] def LindelofHypothesisOn (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε

/-- Definitional expansion of `LindelofHypothesisOn`. -/
lemma lindelofHypothesisOn_def (σ : ℝ) :
    LindelofHypothesisOn σ =
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  rfl

/-- Logical equivalence expanding `LindelofHypothesisOn`. -/
theorem lindelofHypothesisOn_iff (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  Iff.rfl

/-- The **Lindelöf hypothesis**: on the critical line `Re(s) = 1 / 2`, for every `ε > 0`,
`ζ(1 / 2 + i t) = O(t ^ ε)` as `t → +∞`. -/
@[expose] def LindelofHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε

/-- Definitional expansion of `LindelofHypothesis`. -/
lemma lindelofHypothesis_def :
    LindelofHypothesis =
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  rfl

/-- Logical equivalence expanding `LindelofHypothesis`. -/
theorem lindelofHypothesis_iff :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  Iff.rfl

/-- `LindelofHypothesisOn (1 / 2)` is equivalent to `LindelofHypothesis`. -/
theorem lindelofHypothesisOn_half_iff : LindelofHypothesisOn (1 / 2) ↔ LindelofHypothesis := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simp only [lindelofHypothesisOn_iff, lindelofHypothesis_iff, hcast]

/-! ### 2. Unconditional Vertical-Line Symmetry & Continuity -/

/-- On every vertical line `Re(s) = σ`, the modulus of `ζ(σ + i t)` is an even function of `t`. -/
theorem norm_riemannZeta_add_neg_mul_I (σ t : ℝ) :
    ‖riemannZeta (σ + (-t : ℝ) * Complex.I)‖ = ‖riemannZeta (σ + t * Complex.I)‖ := by
  have hconj : (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = conj ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    simp
  rw [hconj, riemannZeta_conj, Complex.norm_conj]

/-- On any vertical line `Re(s) = σ` with `σ ≠ 1`, the map `t ↦ ζ(σ + i t)` is continuous. -/
theorem continuous_riemannZeta_vertical {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous fun t : ℝ ↦ riemannZeta (σ + t * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    have hre : σ = 1 := by simpa using congrArg Complex.re h
    exact hσ hre
  exact (differentiableAt_riemannZeta hne).continuousAt.comp
    (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)

/-! ### 3. standard Lean axioms Equivalence Characterizations -/

private lemma isLittleO_rpow_rpow_atTop {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ a) =o[Filter.atTop] fun t : ℝ ↦ t ^ b := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht hzero
    exact absurd hzero (Real.rpow_pos_of_pos ht b).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_sub ht, neg_sub]

private lemma isLittleO_abs_rpow_cocompact {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ |t| ^ a) =o[Filter.cocompact ℝ] fun t : ℝ ↦ |t| ^ b := by
  rw [cocompact_eq_atBot_atTop, isLittleO_sup]
  have htop : (fun t : ℝ ↦ |t| ^ a) =o[Filter.atTop] fun t : ℝ ↦ |t| ^ b := by
    refine (isLittleO_rpow_rpow_atTop hab).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using by rw [abs_of_nonneg ht]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using by rw [abs_of_nonneg ht]
  refine ⟨?_, htop⟩
  have hbot := htop.comp_tendsto tendsto_neg_atBot_atTop
  exact hbot.congr (fun t ↦ by simp) (fun t ↦ by simp)

private lemma isBigO_rpow_iff_abs_atTop (f : ℝ → ℂ) (ε : ℝ) :
    (f =O[Filter.atTop] fun t : ℝ ↦ t ^ ε) ↔ f =O[Filter.atTop] fun t : ℝ ↦ |t| ^ ε := by
  refine ⟨fun h ↦ h.congr' EventuallyEq.rfl ?_, fun h ↦ h.congr' EventuallyEq.rfl ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using by rw [abs_of_nonneg ht]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using by rw [abs_of_nonneg ht]

/-- `LindelofHypothesisOn σ` is equivalent to `ζ(σ + i t) = o(t ^ ε)` as `t → +∞` for all
`ε > 0`. -/
theorem lindelofHypothesisOn_iff_isLittleO (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =o[Filter.atTop] fun t : ℝ ↦ t ^ ε := by
  rw [lindelofHypothesisOn_iff]
  refine ⟨fun h ε hε ↦ (h (ε / 2) (half_pos hε)).trans_isLittleO
    (isLittleO_rpow_rpow_atTop (half_lt_self hε)), fun h ε hε ↦ (h ε hε).isBigO⟩

/-- `LindelofHypothesis` is equivalent to `ζ(1 / 2 + i t) = o(t ^ ε)` as `t → +∞` for all
`ε > 0`. -/
theorem lindelofHypothesis_iff_isLittleO :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =o[Filter.atTop] fun t : ℝ ↦ t ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_isLittleO (1 / 2))

/-- `LindelofHypothesisOn σ` is equivalent to `ζ(σ + i t) = O(|t| ^ ε)` as `t → -∞` for all
`ε > 0`. -/
theorem lindelofHypothesisOn_iff_isBigO_atBot (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.atBot] fun t : ℝ ↦ |t| ^ ε := by
  rw [lindelofHypothesisOn_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have htop : (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.atTop]
        fun t : ℝ ↦ |t| ^ ε := (isBigO_rpow_iff_abs_atTop _ ε).mp (h ε hε)
    have hcomp := htop.comp_tendsto tendsto_neg_atBot_atTop
    rw [← isBigO_norm_left] at hcomp ⊢
    refine hcomp.congr (fun t ↦ ?_) (fun t ↦ by simp)
    exact norm_riemannZeta_add_neg_mul_I σ t
  · rw [isBigO_rpow_iff_abs_atTop]
    have hcomp := (h ε hε).comp_tendsto tendsto_neg_atTop_atBot
    rw [← isBigO_norm_left] at hcomp ⊢
    refine hcomp.congr (fun t ↦ ?_) (fun t ↦ by simp)
    exact norm_riemannZeta_add_neg_mul_I σ t

/-- `LindelofHypothesis` is equivalent to `ζ(1 / 2 + i t) = O(|t| ^ ε)` as `t → -∞` for all
`ε > 0`. -/
theorem lindelofHypothesis_iff_isBigO_atBot :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =O[Filter.atBot]
          fun t : ℝ ↦ |t| ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_isBigO_atBot (1 / 2))

/-- `LindelofHypothesisOn σ` is equivalent to two-sided growth `ζ(σ + i t) = O(|t| ^ ε)` along
`Filter.cocompact ℝ` for all `ε > 0`. -/
theorem lindelofHypothesisOn_iff_isBigO_cocompact (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.cocompact ℝ]
          fun t : ℝ ↦ |t| ^ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · rw [cocompact_eq_atBot_atTop, isBigO_sup]
    exact ⟨(lindelofHypothesisOn_iff_isBigO_atBot σ).mp h ε hε,
      (isBigO_rpow_iff_abs_atTop _ ε).mp ((lindelofHypothesisOn_iff σ).mp h ε hε)⟩
  · rw [lindelofHypothesisOn_iff]
    intro ε hε
    have hsup := h ε hε
    rw [cocompact_eq_atBot_atTop, isBigO_sup] at hsup
    exact (isBigO_rpow_iff_abs_atTop _ ε).mpr hsup.2

/-- `LindelofHypothesis` is equivalent to two-sided growth `ζ(1 / 2 + i t) = O(|t| ^ ε)` along
`Filter.cocompact ℝ` for all `ε > 0`. -/
theorem lindelofHypothesis_iff_isBigO_cocompact :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =O[Filter.cocompact ℝ]
          fun t : ℝ ↦ |t| ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_isBigO_cocompact (1 / 2))

/-- `LindelofHypothesisOn σ` is equivalent to two-sided little-$o$ growth
`ζ(σ + i t) = o(|t| ^ ε)` along `Filter.cocompact ℝ` for all `ε > 0`. -/
theorem lindelofHypothesisOn_iff_isLittleO_cocompact (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =o[Filter.cocompact ℝ]
          fun t : ℝ ↦ |t| ^ ε := by
  rw [lindelofHypothesisOn_iff_isBigO_cocompact]
  refine ⟨fun h ε hε ↦ (h (ε / 2) (half_pos hε)).trans_isLittleO
    (isLittleO_abs_rpow_cocompact (half_lt_self hε)), fun h ε hε ↦ (h ε hε).isBigO⟩

/-- `LindelofHypothesis` is equivalent to two-sided little-$o$ growth
`ζ(1 / 2 + i t) = o(|t| ^ ε)` along `Filter.cocompact ℝ` for all `ε > 0`. -/
theorem lindelofHypothesis_iff_isLittleO_cocompact :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I)) =o[Filter.cocompact ℝ]
          fun t : ℝ ↦ |t| ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_isLittleO_cocompact (1 / 2))

/-- `LindelofHypothesisOn σ` is equivalent to the existence, for each `ε > 0`, of `C > 0` and
`T ≥ 1` such that `‖ζ(σ + i t)‖ ≤ C * t ^ ε` for all `t ≥ T`. -/
theorem lindelofHypothesisOn_iff_exists_bound (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C > 0, ∃ T ≥ 1, ∀ t : ℝ, T ≤ t → ‖riemannZeta (σ + t * Complex.I)‖ ≤ C * t ^ ε := by
  rw [lindelofHypothesisOn_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (isBigO_iff).mp (h ε hε)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
      max T₀ 1, le_max_right T₀ 1, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans zero_le_one (le_trans (le_max_right T₀ 1) ht)
    have hrpow : 0 ≤ t ^ ε := Real.rpow_nonneg ht0 ε
    have hbound := hT₀ t (le_trans (le_max_left T₀ 1) ht)
    rw [Real.norm_of_nonneg hrpow] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hrpow)
  · obtain ⟨C, _, T, hT, hbound⟩ := h ε hε
    rw [isBigO_iff]
    refine ⟨C, eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩⟩
    have hrpow : 0 ≤ t ^ ε := Real.rpow_nonneg (by linarith) ε
    rw [Real.norm_of_nonneg hrpow]
    exact hbound t ht

/-- `LindelofHypothesis` is equivalent to the existence, for each `ε > 0`, of `C > 0` and `T ≥ 1`
such that `‖ζ(1 / 2 + i t)‖ ≤ C * t ^ ε` for all `t ≥ T`. -/
theorem lindelofHypothesis_iff_exists_bound :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C > 0, ∃ T ≥ 1, ∀ t : ℝ, T ≤ t → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ C * t ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_exists_bound (1 / 2))

/-- On any vertical line `σ ≠ 1`, `LindelofHypothesisOn σ` is equivalent to a uniform bound
`‖ζ(σ + i t)‖ ≤ C * t ^ ε` for all `t ≥ 1`. -/
theorem lindelofHypothesisOn_iff_forall_one_le {σ : ℝ} (hσ : σ ≠ 1) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ‖riemannZeta (σ + t * Complex.I)‖ ≤ C * t ^ ε := by
  rw [lindelofHypothesisOn_iff_exists_bound]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨C₁, hC₁, T, hT, hbound⟩ := h ε hε
    have hcont : Continuous fun t : ℝ ↦ ‖riemannZeta (σ + t * Complex.I)‖ :=
      continuous_norm.comp (continuous_riemannZeta_vertical hσ)
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (1 : ℝ)) (b := T)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C₁ (max M 1), lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ht ↦ ?_⟩
    by_cases hTt : T ≤ t
    · exact (hbound t hTt).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) ε))
    · have htIcc : t ∈ Set.Icc (1 : ℝ) T := ⟨ht, le_of_not_ge hTt⟩
      have hleM : ‖riemannZeta (σ + t * Complex.I)‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM t htIcc
      have h1le : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
      have hCle : M ≤ max C₁ (max M 1) := le_trans (le_max_left M 1) (le_max_right C₁ _)
      have hCpos : 0 ≤ max C₁ (max M 1) := le_trans hC₁.le (le_max_left _ _)
      calc ‖riemannZeta (σ + t * Complex.I)‖
          ≤ M := hleM
        _ ≤ max C₁ (max M 1) := hCle
        _ = max C₁ (max M 1) * 1 := (mul_one _).symm
        _ ≤ max C₁ (max M 1) * t ^ ε := mul_le_mul_of_nonneg_left h1le hCpos
  · obtain ⟨C, hC, hbound⟩ := h ε hε
    exact ⟨C, hC, 1, le_rfl, hbound⟩

/-- `LindelofHypothesis` is equivalent to a uniform bound `‖ζ(1 / 2 + i t)‖ ≤ C * t ^ ε` for all
`t ≥ 1`. -/
theorem lindelofHypothesis_iff_forall_one_le :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ C * t ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_forall_one_le (by norm_num : (1 / 2 : ℝ) ≠ 1))

/-- On any vertical line `σ ≠ 1`, `LindelofHypothesisOn σ` is equivalent to a global bound
`‖ζ(σ + i t)‖ ≤ C * (1 + |t|) ^ ε` for all `t : ℝ`. -/
theorem lindelofHypothesisOn_iff_forall_abs {σ : ℝ} (hσ : σ ≠ 1) :
    LindelofHypothesisOn σ ↔
      ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ t : ℝ, ‖riemannZeta (σ + t * Complex.I)‖ ≤ C * (1 + |t|) ^ ε := by
  rw [lindelofHypothesisOn_iff_forall_one_le hσ]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨C₁, hC₁, hbound⟩ := h ε hε
    have hcont : Continuous fun t : ℝ ↦ ‖riemannZeta (σ + t * Complex.I)‖ :=
      continuous_norm.comp (continuous_riemannZeta_vertical hσ)
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C₁ (max M 1), lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ↦ ?_⟩
    have hsym : ‖riemannZeta (σ + t * Complex.I)‖ = ‖riemannZeta (σ + |t| * Complex.I)‖ := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, norm_riemannZeta_add_neg_mul_I]
    rw [hsym]
    by_cases h1 : 1 ≤ |t|
    · have hpow : |t| ^ ε ≤ (1 + |t|) ^ ε :=
        Real.rpow_le_rpow (abs_nonneg t) (by linarith) hε.le
      calc ‖riemannZeta (σ + |t| * Complex.I)‖
          ≤ C₁ * |t| ^ ε := hbound |t| h1
        _ ≤ max C₁ (max M 1) * |t| ^ ε :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg t) ε)
        _ ≤ max C₁ (max M 1) * (1 + |t|) ^ ε :=
            mul_le_mul_of_nonneg_left hpow (le_trans hC₁.le (le_max_left _ _))
    · have htIcc : |t| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg t, le_of_not_ge h1⟩
      have hleM : ‖riemannZeta (σ + |t| * Complex.I)‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM |t| htIcc
      have h1le : 1 ≤ (1 + |t|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
      have hCle : M ≤ max C₁ (max M 1) := le_trans (le_max_left M 1) (le_max_right C₁ _)
      have hCpos : 0 ≤ max C₁ (max M 1) := le_trans hC₁.le (le_max_left _ _)
      calc ‖riemannZeta (σ + |t| * Complex.I)‖
          ≤ M := hleM
        _ ≤ max C₁ (max M 1) := hCle
        _ = max C₁ (max M 1) * 1 := (mul_one _).symm
        _ ≤ max C₁ (max M 1) * (1 + |t|) ^ ε := mul_le_mul_of_nonneg_left h1le hCpos
  · obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C * 2 ^ ε, mul_pos hC (Real.rpow_pos_of_pos two_pos ε), fun t ht ↦ ?_⟩
    have h1t : 1 + |t| ≤ 2 * t := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hpow : (1 + |t|) ^ ε ≤ 2 ^ ε * t ^ ε := by
      calc (1 + |t|) ^ ε ≤ (2 * t) ^ ε :=
            Real.rpow_le_rpow (by positivity) h1t hε.le
        _ = 2 ^ ε * t ^ ε := Real.mul_rpow (by norm_num) (by linarith)
    calc ‖riemannZeta (σ + t * Complex.I)‖
        ≤ C * (1 + |t|) ^ ε := hbound t
      _ ≤ C * (2 ^ ε * t ^ ε) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = C * 2 ^ ε * t ^ ε := (mul_assoc _ _ _).symm

/-- `LindelofHypothesis` is equivalent to a global bound
`‖ζ(1 / 2 + i t)‖ ≤ C * (1 + |t|) ^ ε` for all `t : ℝ`. -/
theorem lindelofHypothesis_iff_forall_abs :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C > 0, ∀ t : ℝ, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ C * (1 + |t|) ^ ε := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_forall_abs (by norm_num : (1 / 2 : ℝ) ≠ 1))

/-- `LindelofHypothesisOn σ` is equivalent to `log⁺ ‖ζ(σ + i t)‖ = o(log t)` as `t → +∞`. -/
theorem lindelofHypothesisOn_iff_posLog_isLittleO_log (σ : ℝ) :
    LindelofHypothesisOn σ ↔
      (fun t : ℝ ↦ Real.posLog ‖riemannZeta (σ + t * Complex.I)‖) =o[Filter.atTop] Real.log := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    have hlo := (lindelofHypothesisOn_iff_isLittleO σ).mp h c hc
    filter_upwards [isLittleO_iff.mp hlo zero_lt_one, eventually_ge_atTop (1 : ℝ)] with t ht h1
    have hpow : 1 ≤ t ^ c := Real.one_le_rpow h1 hc.le
    have hnorm : ‖riemannZeta (σ + t * Complex.I)‖ ≤ t ^ c := by
      simpa [Real.norm_of_nonneg (le_trans zero_le_one hpow)] using ht
    rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.norm_of_nonneg (Real.log_nonneg h1)]
    calc Real.posLog ‖riemannZeta (σ + t * Complex.I)‖
        ≤ Real.posLog (t ^ c) :=
          Real.posLog_le_posLog (by linarith [norm_nonneg (riemannZeta (σ + t * Complex.I))]) hnorm
      _ = Real.log (t ^ c) :=
          Real.posLog_eq_log (by rwa [abs_of_nonneg (le_trans zero_le_one hpow)])
      _ = c * Real.log t := by rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one h1), mul_comm]
  · rw [lindelofHypothesisOn_iff]
    intro ε hε
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [isLittleO_iff.mp h hε, eventually_ge_atTop (1 : ℝ)] with t ht h1
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one h1
    have hpow : 0 ≤ t ^ ε := Real.rpow_nonneg htpos.le ε
    rw [one_mul, Real.norm_of_nonneg hpow]
    rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.norm_of_nonneg (Real.log_nonneg h1)] at ht
    rcases eq_or_lt_of_le (norm_nonneg (riemannZeta (σ + t * Complex.I))) with hz | hpos
    · exact hz.symm ▸ hpow
    · have hlog : Real.log ‖riemannZeta (σ + t * Complex.I)‖ ≤ Real.log (t ^ ε) := by
        rw [Real.log_rpow htpos]
        rw [Real.posLog_apply] at ht
        exact (le_max_right 0 (Real.log ‖riemannZeta (σ + t * Complex.I)‖)).trans ht
      exact (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos htpos ε)).mp hlog

/-- `LindelofHypothesis` is equivalent to `log⁺ ‖ζ(1 / 2 + i t)‖ = o(log t)` as `t → +∞`. -/
theorem lindelofHypothesis_iff_posLog_isLittleO_log :
    LindelofHypothesis ↔
      (fun t : ℝ ↦ Real.posLog ‖riemannZeta (1 / 2 + t * Complex.I)‖) =o[Filter.atTop]
        Real.log := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  simpa only [hcast] using lindelofHypothesisOn_half_iff.symm.trans
    (lindelofHypothesisOn_iff_posLog_isLittleO_log (1 / 2))

/-- `LindelofHypothesis` is equivalent to `hardyZ = O(t ^ ε)` as `t → +∞` for all `ε > 0`. -/
theorem lindelofHypothesis_iff_hardyZ :
    LindelofHypothesis ↔ ∀ ε : ℝ, 0 < ε → hardyZ =O[Filter.atTop] fun t : ℝ ↦ t ^ ε := by
  rw [lindelofHypothesis_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [← isBigO_norm_left, ← isBigO_norm_left (f' := hardyZ)]
  refine ⟨fun h ↦ h.congr (fun t ↦ ?_) (fun _ ↦ rfl),
    fun h ↦ h.congr (fun t ↦ ?_) (fun _ ↦ rfl)⟩
  · exact (abs_hardyZ t).symm
  · exact abs_hardyZ t

/-! ### 4. Unconditional Base-Case Growth Bounds and Negative Witness -/

/-- On every vertical line in the half-plane `σ > 1`, `‖ζ(σ + i t)‖ ≤ Re(ζ(σ))`. -/
theorem norm_riemannZeta_le_re_of_one_lt {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta (σ + t * Complex.I)‖ ≤ (riemannZeta σ).re := by
  have hre : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  have hre0 : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_cpow hre, zeta_eq_tsum_one_div_nat_cpow hre0]
  have hsne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hstne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hnorm_term : ∀ n : ℕ, ‖1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = 1 / (n : ℝ) ^ σ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hstne, Real.zero_rpow (by linarith : σ ≠ 0)]
    · rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_pos hn, one_div]
      simp
  have hsum : Summable fun n : ℕ ↦ ‖1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    simp_rw [hnorm_term]
    exact Real.summable_one_div_nat_rpow.mpr hσ
  have hreal_term : ∀ n : ℕ, 1 / (n : ℂ) ^ (σ : ℂ) = ((1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hsne, Real.zero_rpow (by linarith : σ ≠ 0)]
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_div, Complex.ofReal_one]
  calc ‖∑' n : ℕ, 1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∑' n : ℕ, ‖1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by simp_rw [hnorm_term]
    _ = (((∑' n : ℕ, 1 / (n : ℝ) ^ σ : ℝ) : ℂ)).re := rfl
    _ = (∑' n : ℕ, ((1 / (n : ℝ) ^ σ : ℝ) : ℂ)).re := by rw [Complex.ofReal_tsum]
    _ = (∑' n : ℕ, 1 / (n : ℂ) ^ (σ : ℂ)).re := by simp_rw [hreal_term]

/-- On every vertical line `σ > 1`, `t ↦ ζ(σ + i t)` is uniformly bounded along
`Filter.cocompact ℝ`. -/
theorem riemannZeta_vertical_isBigO_one_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    (fun t : ℝ ↦ riemannZeta (σ + t * Complex.I)) =O[Filter.cocompact ℝ] fun _ : ℝ ↦ (1 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨(riemannZeta σ).re, Eventually.of_forall fun t ↦ ?_⟩
  simpa using norm_riemannZeta_le_re_of_one_lt hσ t

/-- Unconditional positive witness: `LindelofHypothesisOn σ` holds for every `σ > 1`. -/
theorem lindelofHypothesisOn_of_one_lt {σ : ℝ} (hσ : 1 < σ) : LindelofHypothesisOn σ := by
  rw [lindelofHypothesisOn_iff]
  intro ε hε
  rw [isBigO_iff]
  have hre_nonneg : 0 ≤ (riemannZeta σ).re :=
    (norm_nonneg _).trans (norm_riemannZeta_le_re_of_one_lt hσ 0)
  refine ⟨(riemannZeta σ).re, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have h1le : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
  rw [Real.norm_of_nonneg (le_trans zero_le_one h1le)]
  calc ‖riemannZeta (σ + t * Complex.I)‖
      ≤ (riemannZeta σ).re := norm_riemannZeta_le_re_of_one_lt hσ t
    _ = (riemannZeta σ).re * 1 := (mul_one _).symm
    _ ≤ (riemannZeta σ).re * t ^ ε := mul_le_mul_of_nonneg_left h1le hre_nonneg

/-- Concrete positive witness: `LindelofHypothesisOn 2` holds unconditionally. -/
theorem lindelofHypothesisOn_two : LindelofHypothesisOn 2 :=
  lindelofHypothesisOn_of_one_lt one_lt_two

private lemma hasSum_inv_mul_succ :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  have hsum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) = 1 - 1 / (N + 1 : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp_rw [hsum]
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + 1 : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub hinv

/-- Unconditional uniform lower bound on the vertical line `σ = 5 / 2`:
`1 - 1 / √2 ≤ ‖ζ(5 / 2 + i t)‖` for all `t : ℝ`. -/
theorem norm_riemannZeta_five_halves_ge (t : ℝ) :
    1 - 1 / Real.sqrt 2 ≤ ‖riemannZeta ((5 / 2 : ℝ) + t * Complex.I)‖ := by
  set s : ℂ := ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hsre : 1 < s.re := by simp [s]; norm_num
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hsre
  have hsum_tail_real : Summable fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ) ^ (5 / 2 : ℝ) := by
    have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5 / 2)).comp_injective
      (fun a b (hab : a + 2 = b + 2) ↦ Nat.add_right_cancel hab)
    simpa [Function.comp_def, Nat.cast_add] using h
  have hnorm_tail : ∀ n : ℕ, ‖1 / (n + 2 : ℂ) ^ s‖ = 1 / (n + 2 : ℝ) ^ (5 / 2 : ℝ) := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hcast : ((n + 2 : ℕ) : ℂ) = (n + 2 : ℂ) := by push_cast; rfl
    rw [one_div, norm_inv, ← hcast, Complex.norm_natCast_cpow_of_pos hpos, one_div]
    simp [s]
  have hsum_all : Summable fun n : ℕ ↦ (1 : ℂ) / (n + 1 : ℂ) ^ s := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hsre).comp_injective
      (fun a b (hab : a + 1 = b + 1) ↦ Nat.add_right_cancel hab)
    simpa [Function.comp_def, Nat.cast_add] using h
  have hsplit : riemannZeta s = 1 + ∑' n : ℕ, (1 : ℂ) / (n + 2 : ℂ) ^ s := by
    rw [hzeta, hsum_all.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, Nat.cast_add, Nat.cast_one]
    congr 1
    refine tsum_congr fun n ↦ ?_
    ring_nf
  have hsum_tail_norm : Summable fun n : ℕ ↦ ‖(1 : ℂ) / (n + 2 : ℂ) ^ s‖ := by
    simp_rw [hnorm_tail]
    exact hsum_tail_real
  have hterm_le : ∀ n : ℕ,
      (1 : ℝ) / (n + 2 : ℝ) ^ (5 / 2 : ℝ) ≤
        (1 / Real.sqrt 2) * ((1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) := by
    intro n
    have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow_eq : (n + 2 : ℝ) ^ (5 / 2 : ℝ) = (n + 2 : ℝ) ^ (2 : ℕ) * Real.sqrt (n + 2) := by
      have h52 : (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) := by norm_num
      rw [h52, Real.rpow_add (by linarith), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt 2 ≤ Real.sqrt (n + 2) := Real.sqrt_le_sqrt hn2
    have hsq : (n + 1 : ℝ) * (n + 2 : ℝ) ≤ (n + 2 : ℝ) ^ (2 : ℕ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hdenom : Real.sqrt 2 * ((n + 1 : ℝ) * (n + 2 : ℝ)) ≤ (n + 2 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [hpow_eq, mul_comm (Real.sqrt 2)]
      exact mul_le_mul hsq hsqrt (Real.sqrt_nonneg 2) (by positivity)
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hdenom
  have htail_le : ∑' n : ℕ, (1 : ℝ) / (n + 2 : ℝ) ^ (5 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    have hsum_rhs : Summable fun n : ℕ ↦
        (1 / Real.sqrt 2) * ((1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) :=
      hasSum_inv_mul_succ.summable.mul_left _
    calc ∑' n : ℕ, (1 : ℝ) / (n + 2 : ℝ) ^ (5 / 2 : ℝ)
        ≤ ∑' n : ℕ, (1 / Real.sqrt 2) * ((1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) :=
          hsum_tail_real.tsum_le_tsum hterm_le hsum_rhs
      _ = (1 / Real.sqrt 2) * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) := tsum_mul_left
      _ = 1 / Real.sqrt 2 := by rw [hasSum_inv_mul_succ.tsum_eq, mul_one]
  have hrev : 1 - ‖∑' n : ℕ, (1 : ℂ) / (n + 2 : ℂ) ^ s‖ ≤ ‖riemannZeta s‖ := by
    rw [hsplit]
    have h := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / (n + 2 : ℂ) ^ s))
    simpa [sub_neg_eq_add] using h
  have hnorm_sum_le : ‖∑' n : ℕ, (1 : ℂ) / (n + 2 : ℂ) ^ s‖ ≤ 1 / Real.sqrt 2 :=
    (norm_tsum_le_tsum_norm hsum_tail_norm).trans (by simp_rw [hnorm_tail]; exact htail_le)
  linarith

private lemma norm_Gamma_half_sub_mul_I_sq (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  set w : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  have hconj : 1 - w = conj w := by
    apply Complex.ext
    · simp [w]; norm_num
    · simp [w]
  have hmul : ‖Complex.Gamma w‖ ^ 2 = ‖Complex.Gamma w * Complex.Gamma (1 - w)‖ := by
    rw [hconj, Complex.Gamma_conj, norm_mul, Complex.norm_conj, sq]
  rw [hmul, Complex.Gamma_mul_Gamma_one_sub w]
  have hsin : Complex.sin ((Real.pi : ℂ) * w) = (Real.cosh (Real.pi * t) : ℂ) := by
    have harg : (Real.pi : ℂ) * w = (Real.pi : ℂ) / 2 - ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      simp only [w, Complex.ofReal_mul]
      ring
    rw [harg, Complex.sin_pi_div_two_sub, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.cosh_pos _).le]

private lemma norm_cos_five_pi_div_four_sub_mul_I_sq (t : ℝ) :
    ‖Complex.cos ((Real.pi : ℂ) * (((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I) / 2)‖ ^ 2 =
      Real.cosh (Real.pi * t) / 2 := by
  have harg : (Real.pi : ℂ) * (((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I) / 2 =
      ((5 * Real.pi / 4 : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hcos : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h54 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [h54, Real.cos_add_pi, Real.cos_pi_div_four]
  have hsin : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h54 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [h54, Real.sin_add_pi, Real.sin_pi_div_four]
  rw [hcos, hsin, Complex.sq_norm, Complex.normSq_apply]
  have hre : (((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * (Real.cosh (Real.pi * t / 2) : ℂ) +
      ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * ((Real.sinh (Real.pi * t / 2) : ℂ) * Complex.I)).re =
      -(Real.sqrt 2 / 2) * Real.cosh (Real.pi * t / 2) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  have him : (((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * (Real.cosh (Real.pi * t / 2) : ℂ) +
      ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * ((Real.sinh (Real.pi * t / 2) : ℂ) * Complex.I)).im =
      -(Real.sqrt 2 / 2) * Real.sinh (Real.pi * t / 2) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [hre, him]
  have hcosh : Real.cosh (Real.pi * t) =
      Real.cosh (Real.pi * t / 2) ^ 2 + Real.sinh (Real.pi * t / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cosh_two_mul (Real.pi * t / 2)
  rw [hcosh]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq2]

/-- Unconditional quadratic lower bound on the vertical line `σ = -3 / 2`, proved via the
functional equation with exact `Real.cosh (Real.pi * t)` cancellation. -/
theorem norm_riemannZeta_neg_three_halves_ge (t : ℝ) :
    2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
      (1 - 1 / Real.sqrt 2) * t ^ 2 ≤ ‖riemannZeta ((-3 / 2 : ℝ) + t * Complex.I)‖ := by
  set s : ℂ := ((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I
  have hs_arg : 1 - s = ((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    simp only [s]; push_cast; ring
  have hs_ne_neg_nat : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp [s] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_ne_one : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
    norm_num at hre
  have hfe := riemannZeta_one_sub hs_ne_neg_nat hs_ne_one
  rw [hs_arg] at hfe
  have hGamma_step : Complex.Gamma s =
      ((3 / 2 : ℂ) - (t : ℂ) * Complex.I) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
    have hne1 : (3 / 2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
    have hne2 : (1 / 2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
    have hs1 : s = ((3 / 2 : ℂ) - (t : ℂ) * Complex.I) + 1 := by
      simp only [s]; push_cast; ring
    have hs2 : (3 / 2 : ℂ) - (t : ℂ) * Complex.I = ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) + 1 := by
      ring
    rw [hs1, Complex.Gamma_add_one _ hne1, hs2, Complex.Gamma_add_one _ hne2]
    ring
  have hprod_cancel :
      ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ *
        ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ = Real.sqrt (Real.pi / 2) := by
    have hsq :
        (‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ *
          ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) ^ 2 = Real.pi / 2 := by
      rw [mul_pow, norm_Gamma_half_sub_mul_I_sq t, norm_cos_five_pi_div_four_sub_mul_I_sq t]
      have hcosh : Real.cosh (Real.pi * t) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hcosh]
    have hnonneg : 0 ≤ ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ *
        ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ := by positivity
    rw [← Real.sqrt_sq hnonneg, hsq]
  have hcpow : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ = (2 * Real.pi) ^ (-(5 / 2 : ℝ)) := by
    have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [s]
  have hpoly : t ^ 2 ≤
      ‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖ := by
    have h1 : |t| ≤ ‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ := by
      simpa [abs_neg] using Complex.abs_im_le_norm ((3 / 2 : ℂ) - (t : ℂ) * Complex.I)
    have h2 : |t| ≤ ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖ := by
      simpa [abs_neg] using Complex.abs_im_le_norm ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
    calc t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
      _ ≤ ‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖ :=
          mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)
  have hzeta_ge : 1 - 1 / Real.sqrt 2 ≤ ‖riemannZeta s‖ := by
    have hs_eq : s = ((5 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp only [s]; push_cast; ring
    rw [hs_eq]
    exact norm_riemannZeta_five_halves_ge (-t)
  have hc1_nonneg : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h1 (Real.sqrt_nonneg 2)
    linarith
  have hnorm_eq : ‖riemannZeta (((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
      2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
        (‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖) *
        ‖riemannZeta s‖ := by
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hcpow, hGamma_step,
      norm_mul, norm_mul]
    calc 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) *
          (‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖ *
            ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖) *
          ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖
        = 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) *
            (‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ *
              ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) *
            (‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖) *
            ‖riemannZeta s‖ := by ring
      _ = _ := by rw [hprod_cancel]
  rw [hnorm_eq]
  have hpref_nonneg : 0 ≤ 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) := by
    positivity
  have hmid : (1 - 1 / Real.sqrt 2) * t ^ 2 ≤
      (‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖) *
        ‖riemannZeta s‖ := by
    rw [mul_comm]
    exact mul_le_mul hpoly hzeta_ge hc1_nonneg (by positivity)
  calc 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
        (1 - 1 / Real.sqrt 2) * t ^ 2
      = 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
          ((1 - 1 / Real.sqrt 2) * t ^ 2) := by ring
    _ ≤ 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
          ((‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖) *
            ‖riemannZeta s‖) := mul_le_mul_of_nonneg_left hmid hpref_nonneg
    _ = 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
          (‖(3 / 2 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖) *
          ‖riemannZeta s‖ := by ring

/-- Unconditional negative witness: `LindelofHypothesisOn (-3 / 2)` is false. -/
theorem not_lindelofHypothesisOn_neg_three_halves : ¬ LindelofHypothesisOn (-3 / 2) := by
  intro h
  obtain ⟨C, hC, T, hT, hbound⟩ := (lindelofHypothesisOn_iff_exists_bound (-3 / 2)).mp h 1 one_pos
  set c : ℝ := 2 * (2 * Real.pi) ^ (-(5 / 2 : ℝ)) * Real.sqrt (Real.pi / 2) *
      (1 - 1 / Real.sqrt 2)
  have hc_pos : 0 < c := by
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hsub : 0 < 1 - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt2
      linarith
    positivity
  set t : ℝ := max T (C / c + 1)
  have htT : T ≤ t := le_max_left _ _
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans hT htT)
  have hupper : ‖riemannZeta ((-3 / 2 : ℝ) + t * Complex.I)‖ ≤ C * t := by
    simpa [Real.rpow_one] using hbound t htT
  have hlower : c * t ^ 2 ≤ ‖riemannZeta ((-3 / 2 : ℝ) + t * Complex.I)‖ :=
    norm_riemannZeta_neg_three_halves_ge t
  have hct : C < c * t := by
    have h1 : C / c + 1 ≤ t := le_max_right _ _
    have h2 : C / c < t := by linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hc_pos).mp h2
  have hsq : C * t < c * t ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hct htpos
  linarith

/-! ### 5. standard Lean axioms Conditional Consequences of `LindelofHypothesis` -/

namespace LindelofHypothesis

/-- Under `LindelofHypothesis`, every natural power `ζ(1 / 2 + i t) ^ k` is `O(t ^ ε)` as
`t → +∞` for every `ε > 0`. -/
theorem pow_isBigO (h : LindelofHypothesis) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I) ^ k) =O[Filter.atTop] fun t : ℝ ↦ t ^ ε := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1le : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
    simpa [Real.norm_of_nonneg (le_trans zero_le_one h1le)] using h1le
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hpow := (h (ε / k) (div_pos hε hkpos)).pow k
    refine hpow.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, div_mul_cancel₀ ε hkpos.ne']

/-- Under `LindelofHypothesis`, every natural power `ζ(1 / 2 + i t) ^ k` is `o(t ^ ε)` as
`t → +∞` for every `ε > 0`. -/
theorem pow_isLittleO (h : LindelofHypothesis) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ riemannZeta (1 / 2 + t * Complex.I) ^ k) =o[Filter.atTop] fun t : ℝ ↦ t ^ ε :=
  (h.pow_isBigO k (half_pos hε)).trans_isLittleO (isLittleO_rpow_rpow_atTop (half_lt_self hε))

/-- Under `LindelofHypothesis`, `‖ζ(1 / 2 + i t)‖ ^ p = O(t ^ ε)` as `t → +∞` for every `p ≥ 0`
and `ε > 0`. -/
theorem rpow_norm_isBigO (h : LindelofHypothesis) {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ p) =O[Filter.atTop]
      fun t : ℝ ↦ t ^ ε := by
  rcases eq_or_lt_of_le hp with rfl | hppos
  · rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1le : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
    simpa [Real.norm_of_nonneg (le_trans zero_le_one h1le)] using h1le
  · have hbase := (h (ε / p) (div_pos hε hppos)).norm_left
    have hnonneg : (0 : ℝ → ℝ) ≤ᶠ[Filter.atTop] fun t : ℝ ↦ t ^ (ε / p) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact Real.rpow_nonneg ht (ε / p)
    have hrpow := hbase.rpow hp hnonneg
    refine hrpow.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_mul ht, div_mul_cancel₀ ε hppos.ne']

/-- Under `LindelofHypothesis`, the continuous `p`-th moment
`∫ t in 0..T, ‖ζ(1 / 2 + i t)‖ ^ p` is `O(T ^ (1 + ε))` as `T → +∞` for every `p ≥ 0` and
`ε > 0`. -/
theorem integral_rpow_norm_isBigO (h : LindelofHypothesis) {p : ℝ} (hp : 0 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ p) =O[Filter.atTop]
      fun T : ℝ ↦ T ^ (1 + ε) := by
  rcases eq_or_lt_of_le hp with rfl | hppos
  · rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hpow : T ≤ T ^ (1 + ε) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hT (by linarith : (1 : ℝ) ≤ 1 + ε)
    simp only [Real.rpow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      one_mul, Real.norm_of_nonneg hTpos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le (1 + ε))]
    exact hpow
  · obtain ⟨C, hC, hbound⟩ := lindelofHypothesis_iff_forall_abs.mp h (ε / p) (div_pos hε hppos)
    rw [isBigO_iff]
    refine ⟨C ^ p * 2 ^ ε, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hconst : ∀ t ∈ Set.uIoc (0 : ℝ) T,
        ‖‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ p‖ ≤ (C ^ p * 2 ^ ε) * T ^ ε := by
      intro t ht
      rw [Set.uIoc_of_le hTpos.le] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have h1t : 1 + |t| ≤ 2 * T := by
        rw [abs_of_nonneg ht0]
        linarith [ht.2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      calc ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ p
          ≤ (C * (1 + |t|) ^ (ε / p)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hbound t) hp
        _ = C ^ p * ((1 + |t|) ^ (ε / p)) ^ p :=
            Real.mul_rpow hC.le (Real.rpow_nonneg (by positivity) _)
        _ = C ^ p * (1 + |t|) ^ ε := by
            rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ ε hppos.ne']
        _ ≤ C ^ p * (2 * T) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1t hε.le)
              (Real.rpow_nonneg hC.le p)
        _ = (C ^ p * 2 ^ ε) * T ^ ε := by
            rw [Real.mul_rpow (by norm_num) hTpos.le, mul_assoc]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    rw [sub_zero, abs_of_nonneg hTpos.le] at hint
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le (1 + ε))]
    calc ‖∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ p‖
        ≤ (C ^ p * 2 ^ ε) * T ^ ε * T := hint
      _ = (C ^ p * 2 ^ ε) * (T ^ (1 : ℝ) * T ^ ε) := by rw [Real.rpow_one]; ring
      _ = (C ^ p * 2 ^ ε) * T ^ (1 + ε) := by rw [Real.rpow_add hTpos]

/-- Under `LindelofHypothesis`, the `2k`-th moment `∫ t in 0..T, ‖ζ(1 / 2 + i t)‖ ^ (2 * k)` is
`O(T ^ (1 + ε))` as `T → +∞` for every `k : ℕ` and `ε > 0`. -/
theorem integral_even_moment_isBigO (h : LindelofHypothesis) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ (2 * k))
      =O[Filter.atTop] fun T : ℝ ↦ T ^ (1 + ε) := by
  simpa only [Real.rpow_natCast] using
    h.integral_rpow_norm_isBigO (p := (2 * k : ℕ)) (Nat.cast_nonneg _) hε

/-- Under `LindelofHypothesis`, the `2k`-th moment `∫ t in 0..T, hardyZ t ^ (2 * k)` is
`O(T ^ (1 + ε))` as `T → +∞` for every `k : ℕ` and `ε > 0`. -/
theorem integral_hardyZ_pow_isBigO (h : LindelofHypothesis) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, hardyZ t ^ (2 * k)) =O[Filter.atTop]
      fun T : ℝ ↦ T ^ (1 + ε) := by
  have heq : ∀ t : ℝ, hardyZ t ^ (2 * k) = ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ (2 * k) := by
    intro t
    rw [← abs_hardyZ t, (even_two_mul k).pow_abs]
  simpa only [heq] using h.integral_even_moment_isBigO k hε

/-- Under `LindelofHypothesis`, `log ‖ζ(1 / 2 + i t)‖ ≤ ε * log t` eventually as `t → +∞` for
every `ε > 0`. -/
theorem eventually_log_norm_le (h : LindelofHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop, Real.log ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ ε * Real.log t := by
  have hlo := lindelofHypothesis_iff_posLog_isLittleO_log.mp h
  filter_upwards [isLittleO_iff.mp hlo hε, eventually_ge_atTop (1 : ℝ)] with t ht h1
  rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.norm_of_nonneg (Real.log_nonneg h1)] at ht
  exact (le_max_right 0 _).trans ht

/-- Under `LindelofHypothesis`, `‖ζ(1 / 2 + i t)‖ / t ^ ε → 0` as `t → +∞` for every `ε > 0`. -/
theorem tendsto_norm_div_rpow (h : LindelofHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + t * Complex.I)‖ / t ^ ε)
      Filter.atTop (nhds 0) :=
  ((lindelofHypothesis_iff_isLittleO.mp h ε hε).norm_left).tendsto_div_nhds_zero

end LindelofHypothesis
