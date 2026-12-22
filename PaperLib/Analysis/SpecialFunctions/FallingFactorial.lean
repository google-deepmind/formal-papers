module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.GammaRatio

/-!
# Generalized Falling Factorials, Binomial Bridges, and Asymptotics

This module develops generalized real and complex falling factorials via Euler's Gamma function
(`PaperLib.Real.fallingFactorial`, `PaperLib.Complex.fallingFactorial`, and the $h$-step falling
factorial `PaperLib.Real.hFallingFactorial`), together with their algebraic recurrences, Caputo
fractional difference cancellation identity, bridges to `gammaChoose` and `Ring.choose` (including
upper-index negation), sectorial complex and real asymptotic power ratios, and pole/domain
sharpness witnesses.

The generalized falling factorial extends `Nat.descFactorial` to arbitrary real and complex
arguments via
$$t^{(\alpha)} := \frac{\Gamma(t + 1)}{\Gamma(t + 1 - \alpha)}, \qquad
  t^{(\alpha)}_h := h^\alpha \left(\frac{t}{h}\right)^{(\alpha)}.$$
Under Lean's totalized Gamma convention ($\Gamma(-n) = 0$ for $n \in \mathbb{N}$), the Caputo
difference identity
$(n + \alpha - 2)^{(\alpha - 1)} - (n + \alpha - 1)^{(\alpha - 1)}
  = (1 - \alpha)\,\Gamma(n + \alpha - 1)/\Gamma(n + 1)$
holds uniformly for all $n \in \mathbb{N}$ and $0 < \alpha < 1$, including $n = 0$ where the
first term vanishes because $\Gamma(0) = 0$. Sectorial complex asymptotics reuse
`exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le` from
`PaperLib.Analysis.SpecialFunctions.GammaRatio`, and the real binomial bridge reuses
`gammaChoose` from `PaperLib.Analysis.SpecialFunctions.GammaBinomial` together with
`Ring.choose` from `Mathlib.RingTheory.Binomial`.

## Main definitions

* `PaperLib.Complex.fallingFactorial`: generalized complex falling factorial via Euler's Gamma.
* `PaperLib.Real.fallingFactorial`: generalized real falling factorial via Euler's Gamma.
* `PaperLib.Real.hFallingFactorial`: $h$-step generalized real falling factorial.

## Main results

* `PaperLib.Complex.fallingFactorial_def`, `PaperLib.Complex.fallingFactorial_zero_right`,
  `PaperLib.Complex.fallingFactorial_one_right`, `PaperLib.Complex.fallingFactorial_self`.
* `PaperLib.Real.fallingFactorial_def`, `PaperLib.Real.ofReal_fallingFactorial`,
  `PaperLib.Real.hFallingFactorial_def`, `PaperLib.Real.hFallingFactorial_one`,
  `PaperLib.Real.hFallingFactorial_eq_gamma_div`.
* `PaperLib.Real.fallingFactorial_zero_right`, `PaperLib.Real.fallingFactorial_one_right`,
  `PaperLib.Real.fallingFactorial_self`, `PaperLib.Real.fallingFactorial_self_pos`,
  `PaperLib.Real.fallingFactorial_natCast`, `PaperLib.Real.fallingFactorial_add_one_left`,
  `PaperLib.Real.fallingFactorial_sub_add_one`, `PaperLib.Real.fallingFactorial_caputo_diff`,
  `PaperLib.Real.fallingFactorial_caputo_diff_of_one_le`.
* `PaperLib.Real.fallingFactorial_eq_gammaChoose_mul_factorial`,
  `PaperLib.Real.gammaChoose_natCast_right_eq_ringChoose`,
  `PaperLib.Real.gammaChoose_eq_neg_one_pow_mul_ringChoose`,
  `PaperLib.Real.gammaChoose_upper_neg`,
  `PaperLib.Real.fallingFactorial_natCast_right_eq_descPochhammer`,
  `PaperLib.Real.fallingFactorial_natCast_right_eq_ascPochhammer`.
* `PaperLib.Complex.exists_norm_fallingFactorial_div_cpow_sub_one_le`,
  `PaperLib.Real.tendsto_fallingFactorial_div_rpow`,
  `PaperLib.Real.tendsto_fallingFactorial_atTop_zero`.
* `PaperLib.Real.gammaChoose_neg_one_zero_ne_ringChoose`.

## References

* L. Comtet, *Advanced Combinatorics*, Springer, 1974.
  DOI: `10.1007/978-94-010-2196-8`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9781107325937`.
* J. B. Díaz and T. J. Osler, *Differences of fractional order*,
  Math. Comp. **28** (1974), no. 125, 185–202.
  DOI: `10.1090/s0025-5718-1974-0346352-5`.
* W. Magnus, F. Oberhettinger, and R. P. Soni,
  *Formulas and Theorems for the Special Functions of Mathematical Physics*, Springer, 1966.
  DOI: `10.1007/978-3-662-11761-3`.
* Mark Edelman, *Asymptotically periodic and bifurcation points in fractional difference maps*,
  arXiv:2412.20877 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Nat

namespace PaperLib.Complex

open _root_.Complex

/-! ### Complex falling factorial -/

/-- The generalized complex falling factorial defined via Euler's Gamma function:
`fallingFactorial z α = Γ(z + 1) / Γ(z + 1 - α)`. -/
noncomputable def fallingFactorial (z α : ℂ) : ℂ :=
  Gamma (z + 1) / Gamma (z + 1 - α)

/-- Definitional expansion of `PaperLib.Complex.fallingFactorial`. -/
theorem fallingFactorial_def (z α : ℂ) :
    fallingFactorial z α = Gamma (z + 1) / Gamma (z + 1 - α) :=
  (rfl)

/-- Right zero identity: `fallingFactorial z 0 = 1` whenever `Γ(z + 1) ≠ 0`. -/
@[simp, grind =]
theorem fallingFactorial_zero_right {z : ℂ} (hz : Gamma (z + 1) ≠ 0) :
    fallingFactorial z 0 = 1 := by
  rw [fallingFactorial_def, sub_zero, div_self hz]

/-- Evaluation at `α = 1`: `fallingFactorial z 1 = z` whenever `Γ(z) ≠ 0`. -/
@[simp, grind =]
theorem fallingFactorial_one_right {z : ℂ} (hz : Gamma z ≠ 0) :
    fallingFactorial z 1 = z := by
  have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ Gamma_zero)
  rw [fallingFactorial_def, add_sub_cancel_right, Gamma_add_one z hz0,
    mul_div_cancel_right₀ z hz]

/-- Diagonal evaluation: `fallingFactorial z z = Γ(z + 1)` for all `z : ℂ`. -/
@[simp, grind =]
theorem fallingFactorial_self (z : ℂ) : fallingFactorial z z = Gamma (z + 1) := by
  rw [fallingFactorial_def, add_sub_cancel_left, Gamma_one, div_one]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-! ### Real and $h$-step falling factorials -/

/-- The generalized real falling factorial defined via Euler's Gamma function:
`fallingFactorial t α = Γ(t + 1) / Γ(t + 1 - α)`. -/
noncomputable def fallingFactorial (t α : ℝ) : ℝ :=
  Gamma (t + 1) / Gamma (t + 1 - α)

/-- Definitional expansion of `PaperLib.Real.fallingFactorial`. -/
theorem fallingFactorial_def (t α : ℝ) :
    fallingFactorial t α = Gamma (t + 1) / Gamma (t + 1 - α) :=
  (rfl)

/-- Compatibility of real and complex falling factorials under coercion `ℝ → ℂ`. -/
theorem ofReal_fallingFactorial (t α : ℝ) :
    (fallingFactorial t α : ℂ) = PaperLib.Complex.fallingFactorial (t : ℂ) (α : ℂ) := by
  rw [fallingFactorial_def, PaperLib.Complex.fallingFactorial_def, _root_.Complex.ofReal_div,
    ← _root_.Complex.Gamma_ofReal, ← _root_.Complex.Gamma_ofReal, _root_.Complex.ofReal_sub,
    _root_.Complex.ofReal_add, _root_.Complex.ofReal_one]

/-- The $h$-step generalized falling factorial:
`hFallingFactorial t h α = h ^ α * fallingFactorial (t / h) α`. -/
noncomputable def hFallingFactorial (t h α : ℝ) : ℝ :=
  h ^ α * fallingFactorial (t / h) α

/-- Definitional expansion of `PaperLib.Real.hFallingFactorial`. -/
theorem hFallingFactorial_def (t h α : ℝ) :
    hFallingFactorial t h α = h ^ α * fallingFactorial (t / h) α :=
  (rfl)

/-- At unit step `h = 1`, `PaperLib.Real.hFallingFactorial` reduces to
`PaperLib.Real.fallingFactorial`. -/
@[simp, grind =]
theorem hFallingFactorial_one (t α : ℝ) : hFallingFactorial t 1 α = fallingFactorial t α := by
  rw [hFallingFactorial_def, one_rpow, one_mul, div_one]

/-- Explicit Gamma-quotient formula for `PaperLib.Real.hFallingFactorial`:
`hFallingFactorial t h α = h ^ α * Γ(t / h + 1) / Γ(t / h + 1 - α)`. -/
theorem hFallingFactorial_eq_gamma_div (t h α : ℝ) :
    hFallingFactorial t h α = h ^ α * Gamma (t / h + 1) / Gamma (t / h + 1 - α) := by
  rw [hFallingFactorial_def, fallingFactorial_def, mul_div_assoc']

/-! ### Algebraic, recurrence, and binomial-coefficient identities -/

/-- Right zero identity: `fallingFactorial t 0 = 1` whenever `Γ(t + 1) ≠ 0`. -/
@[simp, grind =]
theorem fallingFactorial_zero_right {t : ℝ} (ht : Gamma (t + 1) ≠ 0) :
    fallingFactorial t 0 = 1 := by
  rw [fallingFactorial_def, sub_zero, div_self ht]

/-- Evaluation at `α = 1`: `fallingFactorial t 1 = t` whenever `Γ(t) ≠ 0`. -/
@[simp, grind =]
theorem fallingFactorial_one_right {t : ℝ} (ht : Gamma t ≠ 0) :
    fallingFactorial t 1 = t := by
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Gamma_zero)
  rw [fallingFactorial_def, add_sub_cancel_right, Gamma_add_one ht0, mul_div_cancel_right₀ t ht]

/-- Diagonal evaluation: `fallingFactorial t t = Γ(t + 1)` for all `t ∈ ℝ`
(in particular for `-1 < t`). -/
@[simp, grind =]
theorem fallingFactorial_self (t : ℝ) : fallingFactorial t t = Gamma (t + 1) := by
  rw [fallingFactorial_def, add_sub_cancel_left, Gamma_one, div_one]

/-- Strict positivity of the diagonal falling factorial `fallingFactorial t t` for `-1 < t`. -/
theorem fallingFactorial_self_pos {t : ℝ} (ht : -1 < t) : 0 < fallingFactorial t t := by
  rw [fallingFactorial_self]
  exact Gamma_pos_of_pos (by linarith)

/-- Left shift recurrence:
`fallingFactorial (t + 1) α = (t + 1) / (t + 1 - α) * fallingFactorial t α`
whenever `t + 1 ≠ 0` and `t + 1 - α ≠ 0`. -/
theorem fallingFactorial_add_one_left {t α : ℝ} (ht : t + 1 ≠ 0) (htα : t + 1 - α ≠ 0) :
    fallingFactorial (t + 1) α = (t + 1) / (t + 1 - α) * fallingFactorial t α := by
  rw [fallingFactorial_def, fallingFactorial_def,
    show t + 1 + 1 = (t + 1) + 1 by ring,
    show t + 1 + 1 - α = (t + 1 - α) + 1 by ring,
    Gamma_add_one ht, Gamma_add_one htα]
  by_cases hΓ : Gamma (t + 1 - α) = 0
  · simp [hΓ]
  · field_simp [htα, hΓ]

/-- Difference identity for consecutive falling factorials:
`fallingFactorial (t - 1) α - fallingFactorial t α = -α * Γ(t) / Γ(t + 1 - α)`
whenever `t ≠ 0` and `t - α ≠ 0`. -/
theorem fallingFactorial_sub_add_one {t α : ℝ} (ht : t ≠ 0) (htα : t - α ≠ 0) :
    fallingFactorial (t - 1) α - fallingFactorial t α =
      -α * Gamma t / Gamma (t + 1 - α) := by
  rw [fallingFactorial_def, fallingFactorial_def, sub_add_cancel,
    Gamma_add_one ht, show t + 1 - α = (t - α) + 1 by ring, Gamma_add_one htα]
  by_cases hΓ : Gamma (t - α) = 0
  · simp [hΓ]
  · field_simp [htα, hΓ]
    ring

/-- Caputo fractional difference identity: for every `n : ℕ` and `0 < α < 1`,
`fallingFactorial (n + α - 2) (α - 1) - fallingFactorial (n + α - 1) (α - 1) =
  (1 - α) * Γ(n + α - 1) / Γ(n + 1)`.
At `n = 0`, the first term vanishes under `Γ(0) = 0`. -/
theorem fallingFactorial_caputo_diff (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    fallingFactorial ((n : ℝ) + α - 2) (α - 1) -
        fallingFactorial ((n : ℝ) + α - 1) (α - 1) =
      (1 - α) * Gamma ((n : ℝ) + α - 1) / Gamma ((n : ℝ) + 1) := by
  cases n with
  | zero =>
    have hα_ne : α - 1 ≠ 0 := by linarith
    rw [Nat.cast_zero, zero_add, fallingFactorial_def, fallingFactorial_def,
      show α - 2 + 1 - (α - 1) = 0 by ring, Gamma_zero, div_zero, zero_sub,
      show α - 1 + 1 = (α - 1) + 1 by ring, show (α - 1) + 1 - (α - 1) = 1 by ring,
      Gamma_one, div_one, Gamma_add_one hα_ne, zero_add, Gamma_one, div_one]
    ring
  | succ m =>
    have ht : (m + 1 : ℕ) + α - 1 ≠ 0 := by
      rw [Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have htβ : ((m + 1 : ℕ) : ℝ) + α - 1 - (α - 1) ≠ 0 := by
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [show ((m + 1 : ℕ) : ℝ) + α - 1 - (α - 1) = ((m + 1 : ℕ) : ℝ) by ring]
      exact hne
    have hdiff := fallingFactorial_sub_add_one ht htβ
    rw [show ((m + 1 : ℕ) : ℝ) + α - 1 - 1 = ((m + 1 : ℕ) : ℝ) + α - 2 by ring,
      show ((m + 1 : ℕ) : ℝ) + α - 1 + 1 - (α - 1) = ((m + 1 : ℕ) : ℝ) + 1 by ring,
      show -(α - 1) = 1 - α by ring] at hdiff
    exact hdiff

/-- One-indexed (`1 ≤ p`) form of the Caputo fractional difference identity:
for `1 ≤ p` and `0 < α < 1`,
`fallingFactorial (p + α - 3) (α - 1) - fallingFactorial (p + α - 2) (α - 1) =
  (1 - α) * Γ(p + α - 2) / Γ(p)`.
At `p = 1`, the first term vanishes under `Γ(0) = 0`. -/
theorem fallingFactorial_caputo_diff_of_one_le {p : ℕ} (hp : 1 ≤ p) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    fallingFactorial ((p : ℝ) + α - 3) (α - 1) -
        fallingFactorial ((p : ℝ) + α - 2) (α - 1) =
      (1 - α) * Gamma ((p : ℝ) + α - 2) / Gamma (p : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p ≠ 0)
  simpa only [Nat.cast_add, Nat.cast_one,
    show (n : ℝ) + 1 + α - 3 = (n : ℝ) + α - 2 by ring,
    show (n : ℝ) + 1 + α - 2 = (n : ℝ) + α - 1 by ring] using
    fallingFactorial_caputo_diff n hα0 hα1

/-- Relation between falling factorials and `gammaChoose` at natural lower indices:
`fallingFactorial a m = m! * gammaChoose a m`. -/
theorem fallingFactorial_eq_gammaChoose_mul_factorial (a : ℝ) (m : ℕ) :
    fallingFactorial a (m : ℝ) = (m ! : ℝ) * gammaChoose a (m : ℝ) := by
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [fallingFactorial_def, gammaChoose_def, Gamma_nat_eq_factorial,
    show a - (m : ℝ) + 1 = a + 1 - (m : ℝ) by ring, mul_div_assoc',
    mul_div_mul_left _ _ hm]

/-- Compatibility with `Nat.descFactorial`: for all `n, k : ℕ` (including `n < k`),
`fallingFactorial (n : ℝ) (k : ℝ) = (n.descFactorial k : ℝ)`. -/
@[simp, grind =]
theorem fallingFactorial_natCast (n k : ℕ) :
    fallingFactorial (n : ℝ) (k : ℝ) = (n.descFactorial k : ℝ) := by
  rw [fallingFactorial_eq_gammaChoose_mul_factorial, gammaChoose_natCast,
    ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]

private lemma ringChoose_real_succ (a : ℝ) (m : ℕ) :
    Ring.choose a (m + 1) = (a - (m : ℝ)) / ((m : ℝ) + 1) * Ring.choose a m := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast
  simp only [smul_eq_mul]
  field_simp

/-- Exact bridge between `gammaChoose` and `Ring.choose` at natural lower indices,
provided `a + 1 ∉ -ℕ`. -/
theorem gammaChoose_natCast_right_eq_ringChoose {a : ℝ}
    (ha : ∀ k : ℕ, a + 1 ≠ -(k : ℝ)) (m : ℕ) :
    gammaChoose a (m : ℝ) = Ring.choose a m := by
  by_cases hnat : ∃ n : ℕ, a = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hnat
    rw [gammaChoose_natCast, Ring.choose_natCast]
  · have hne_nat : ∀ m : ℕ, a - (m : ℝ) ≠ 0 := fun m h ↦ hnat ⟨m, by linarith⟩
    induction m with
    | zero =>
      rw [Nat.cast_zero, gammaChoose_zero_right (Gamma_ne_zero ha), Ring.choose_zero_right]
    | succ m ih =>
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_succ, gammaChoose_add_one_right hm1 (hne_nat m),
        ringChoose_real_succ, ih]

/-- Upper-index negation into `Ring.choose`: for `a + 1 ∉ -ℕ`,
`gammaChoose a m = (-1)^m * Ring.choose (m - a - 1) m`. -/
theorem gammaChoose_eq_neg_one_pow_mul_ringChoose {a : ℝ}
    (ha : ∀ k : ℕ, a + 1 ≠ -(k : ℝ)) (m : ℕ) :
    gammaChoose a (m : ℝ) = (-1 : ℝ) ^ m * Ring.choose ((m : ℝ) - a - 1) m := by
  have hneg := Ring.choose_neg (-a) m
  rw [neg_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    show -a + (m : ℝ) - 1 = (m : ℝ) - a - 1 by ring] at hneg
  rw [gammaChoose_natCast_right_eq_ringChoose ha m, hneg]

/-- Upper-index negation purely in `gammaChoose`: for `a + 1 ∉ -ℕ` and `m - a ∉ -ℕ`,
`gammaChoose a m = (-1)^m * gammaChoose (m - a - 1) m`. -/
theorem gammaChoose_upper_neg {a : ℝ} (ha : ∀ k : ℕ, a + 1 ≠ -(k : ℝ)) (m : ℕ)
    (hma : ∀ k : ℕ, (m : ℝ) - a ≠ -(k : ℝ)) :
    gammaChoose a (m : ℝ) = (-1 : ℝ) ^ m * gammaChoose ((m : ℝ) - a - 1) (m : ℝ) := by
  have hma' : ∀ k : ℕ, ((m : ℝ) - a - 1) + 1 ≠ -(k : ℝ) := by
    intro k
    simpa only [sub_add_cancel] using hma k
  rw [gammaChoose_eq_neg_one_pow_mul_ringChoose ha m,
    gammaChoose_natCast_right_eq_ringChoose hma' m]

/-- Polynomial descending Pochhammer representation of `PaperLib.Real.fallingFactorial` at natural
lower indices, provided `a + 1 ∉ -ℕ`. -/
theorem fallingFactorial_natCast_right_eq_descPochhammer {a : ℝ}
    (ha : ∀ k : ℕ, a + 1 ≠ -(k : ℝ)) (m : ℕ) :
    fallingFactorial a (m : ℝ) = (descPochhammer ℤ m).smeval a := by
  rw [fallingFactorial_eq_gammaChoose_mul_factorial,
    gammaChoose_natCast_right_eq_ringChoose ha m, ← nsmul_eq_mul,
    ← Ring.descPochhammer_eq_factorial_smul_choose]

/-- Shifted ascending Pochhammer representation of `PaperLib.Real.fallingFactorial` at natural
lower indices, provided `a + 1 ∉ -ℕ`. -/
theorem fallingFactorial_natCast_right_eq_ascPochhammer {a : ℝ}
    (ha : ∀ k : ℕ, a + 1 ≠ -(k : ℝ)) (m : ℕ) :
    fallingFactorial a (m : ℝ) =
      (ascPochhammer ℕ m).smeval (a - (m : ℝ) + 1) := by
  rw [fallingFactorial_natCast_right_eq_descPochhammer ha m,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer]

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Sectorial complex and real asymptotic power ratios -/

/-- **Uniform 1-term sectorial asymptotic for `PaperLib.Complex.fallingFactorial`.**
For every sector margin `0 < δ < π` and shift `α : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
`‖fallingFactorial s α / s ^ α - 1‖ ≤ C / ‖s‖`. -/
theorem exists_norm_fallingFactorial_div_cpow_sub_one_le {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < _root_.Real.pi) (α : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ _root_.Real.pi - δ → R ≤ ‖s‖ →
      ‖fallingFactorial s α / s ^ α - 1‖ ≤ C / ‖s‖ := by
  obtain ⟨R, hR, C, hC, hbound⟩ :=
    exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le hδ hδπ 1 (1 - α)
  refine ⟨R, hR, C, hC, fun s hs hRs ↦ ?_⟩
  simpa only [fallingFactorial_def, div_div, ← add_sub_assoc, sub_sub_cancel] using hbound s hs hRs

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- **Asymptotic power-ratio limit for `PaperLib.Real.fallingFactorial`:**
for every `α : ℝ`, `fallingFactorial t α / t ^ α → 1` as `t → ∞`. -/
theorem tendsto_fallingFactorial_div_rpow (α : ℝ) :
    Tendsto (fun t : ℝ ↦ fallingFactorial t α / t ^ α) atTop (𝓝 1) := by
  obtain ⟨R, _, C, _, hbound⟩ :=
    PaperLib.Complex.exists_norm_fallingFactorial_div_cpow_sub_one_le
      (half_pos _root_.Real.pi_pos) (half_lt_self _root_.Real.pi_pos) (α : ℂ)
  have hzero : Tendsto (fun t : ℝ ↦ fallingFactorial t α / t ^ α - 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (max R 1)] with t ht
    have htR : R ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht)
    have harg : |(t : ℂ).arg| ≤ _root_.Real.pi - _root_.Real.pi / 2 := by
      rw [_root_.Complex.arg_ofReal_of_nonneg ht0, abs_zero]
      linarith [_root_.Real.pi_pos]
    have hnorm : R ≤ ‖(t : ℂ)‖ := by
      rw [_root_.Complex.norm_real, _root_.Real.norm_of_nonneg ht0]
      exact htR
    have hcomplex := hbound (t : ℂ) harg hnorm
    have hcast :
        ((fallingFactorial t α / t ^ α - 1 : ℝ) : ℂ) =
          PaperLib.Complex.fallingFactorial (t : ℂ) (α : ℂ) / (t : ℂ) ^ (α : ℂ) - 1 := by
      rw [_root_.Complex.ofReal_sub, _root_.Complex.ofReal_one, _root_.Complex.ofReal_div,
        ofReal_fallingFactorial, _root_.Complex.ofReal_cpow ht0]
    rwa [← hcast, _root_.Complex.norm_real, _root_.Complex.norm_real,
      _root_.Real.norm_of_nonneg ht0] at hcomplex
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- **Decay at infinity for negative orders:**
for every `α < 0`, `fallingFactorial t α → 0` as `t → ∞`. -/
theorem tendsto_fallingFactorial_atTop_zero {α : ℝ} (hα : α < 0) :
    Tendsto (fun t : ℝ ↦ fallingFactorial t α) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ (fallingFactorial t α / t ^ α) * t ^ α) atTop (𝓝 (1 * 0)) :=
    (tendsto_fallingFactorial_div_rpow α).mul
      (by simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hα))
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact div_mul_cancel₀ _ (rpow_pos_of_pos ht α).ne'

/-! ### Sharpness witnesses -/

/-- Pole witness: at `t = -1`, `Γ(-1 + 1) = Γ(0) = 0`, so `fallingFactorial (-1) (1 / 2) = 0`. -/
private theorem fallingFactorial_pole_witness : fallingFactorial (-1) (1 / 2) = 0 := by
  rw [fallingFactorial_def]
  norm_num [Gamma_zero]

/-- Sharpness witness for `PaperLib.Real.gammaChoose_natCast_right_eq_ringChoose`:
at `a = -1`, `gammaChoose (-1) 0 = 0 ≠ 1 = Ring.choose (-1 : ℝ) 0`. -/
theorem gammaChoose_neg_one_zero_ne_ringChoose :
    gammaChoose (-1) 0 ≠ Ring.choose (-1 : ℝ) 0 := by
  rw [gammaChoose_neg_one_zero, Ring.choose_zero_right]
  exact zero_ne_one

end PaperLib.Real
