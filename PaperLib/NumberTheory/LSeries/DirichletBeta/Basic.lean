module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Dirichlet Beta Function: Character, Analytic Continuation, and Symmetries

This module defines the nontrivial primitive odd quadratic character modulo $4$ lifted to
$\mathbb{C}$, `dirichletBetaChar`, and the Dirichlet beta function
$$\beta(s) = L(s, \chi_4)$$
on the entire complex plane $\mathbb{C}$ via `DirichletCharacter.LFunction`, and establishes its
fundamental global analytic and symmetry properties:
* basic character arithmetic for `dirichletBetaChar` ($0, 1, 2, 3$, parity on even and odd natural
  numbers, periodicity modulo $4$, non-principality, oddness, and quadraticity);
* global holomorphy (entirety), continuity, and complex analyticity of `dirichletBeta` on
  $\mathbb{C}$;
* trivial zeros at the negative odd integers `-(2 * n) - 1`;
* absolute Dirichlet series representations on the half-plane $\mathrm{Re}(s) > 1$ in both complex
  and real forms;
* Schwarz reflection symmetry $\beta(\overline{s}) = \overline{\beta(s)}$ by analytic continuation
  from $\mathrm{Re}(s) > 1$, yielding real-valuedness $\mathrm{Im}\,\beta(\sigma) = 0$ on
  $\mathbb{R}$.

## Main declarations

- `PaperLib.DirichletBeta.dirichletBetaChar`, `PaperLib.DirichletBeta.dirichletBetaChar_def`,
  `PaperLib.DirichletBeta.dirichletBetaChar_apply`,
  `PaperLib.DirichletBeta.dirichletBetaChar_ne_one`,
  `PaperLib.DirichletBeta.dirichletBetaChar_odd`,
  `PaperLib.DirichletBeta.dirichletBetaChar_isQuadratic`: the primitive odd character modulo $4$
  over $\mathbb{C}$ and its evaluation API.
- `PaperLib.DirichletBeta.dirichletBeta`, `PaperLib.DirichletBeta.dirichletBeta_def`: the Dirichlet
  beta function $\beta : \mathbb{C} \to \mathbb{C}$.
- `PaperLib.DirichletBeta.differentiable_dirichletBeta`,
  `PaperLib.DirichletBeta.differentiableAt_dirichletBeta`,
  `PaperLib.DirichletBeta.continuous_dirichletBeta`,
  `PaperLib.DirichletBeta.analyticOnNhd_dirichletBeta`,
  `PaperLib.DirichletBeta.analyticAt_dirichletBeta`: entirety and complex analyticity of $\beta$ on
  $\mathbb{C}$.
- `PaperLib.DirichletBeta.dirichletBeta_neg_two_mul_add_one`,
  `PaperLib.DirichletBeta.dirichletBeta_neg_one`, `PaperLib.DirichletBeta.dirichletBeta_neg_three`:
  trivial zeros of $\beta$ at negative odd integers.
- `PaperLib.DirichletBeta.LSeries_dirichletBetaChar_eq_dirichletBeta`,
  `PaperLib.DirichletBeta.hasSum_dirichletBeta`, `PaperLib.DirichletBeta.tsum_dirichletBeta`,
  `PaperLib.DirichletBeta.hasSum_dirichletBeta_real`,
  `PaperLib.DirichletBeta.tsum_dirichletBeta_real`: absolutely convergent Dirichlet series
  representations for $\mathrm{Re}(s) > 1$.
- `PaperLib.DirichletBeta.dirichletBeta_conj`, `PaperLib.DirichletBeta.dirichletBeta_ofReal_im`:
  Schwarz reflection symmetry and reality on $\mathbb{R}$.

## References

* Sarth Chavan, Masato Kobayashi, Jorge Layja, *Integral Evaluation of Odd Euler Sums, Multiple
  $t$-Value $t\left(3,2,\ldots,2\right)$ and Multiple Zeta Value $\zeta(3,2,\ldots,2)$*,
  arXiv:2111.07097 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.DirichletBeta

section Character

/-- The nontrivial primitive odd quadratic Dirichlet character modulo $4$ valued in $\mathbb{C}$,
obtained by composing `ZMod.χ₄` with `Int.castRingHom ℂ`. -/
def dirichletBetaChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Explicit `MulChar.ringHomComp` definition of `dirichletBetaChar`. -/
theorem dirichletBetaChar_def :
    dirichletBetaChar = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by
  rfl

/-- Pointwise evaluation of `dirichletBetaChar` in terms of `ZMod.χ₄`. -/
theorem dirichletBetaChar_apply (a : ZMod 4) :
    dirichletBetaChar a = (ZMod.χ₄ a : ℂ) := by
  rfl

/-- Value of `dirichletBetaChar` at $0 \in \mathbb{Z}/4\mathbb{Z}$. -/
@[simp, grind =]
theorem dirichletBetaChar_zero : dirichletBetaChar 0 = 0 := by
  rw [dirichletBetaChar_apply]
  have h : ZMod.χ₄ 0 = 0 := by decide
  rw [h, Int.cast_zero]

/-- Value of `dirichletBetaChar` at $1 \in \mathbb{Z}/4\mathbb{Z}$. -/
@[simp, grind =]
theorem dirichletBetaChar_one : dirichletBetaChar 1 = 1 := by
  rw [dirichletBetaChar_apply]
  have h : ZMod.χ₄ 1 = 1 := by decide
  rw [h, Int.cast_one]

/-- Value of `dirichletBetaChar` at $2 \in \mathbb{Z}/4\mathbb{Z}$. -/
@[simp, grind =]
theorem dirichletBetaChar_two : dirichletBetaChar 2 = 0 := by
  rw [dirichletBetaChar_apply]
  have h : ZMod.χ₄ 2 = 0 := by decide
  rw [h, Int.cast_zero]

/-- Value of `dirichletBetaChar` at $3 \in \mathbb{Z}/4\mathbb{Z}$. -/
@[simp, grind =]
theorem dirichletBetaChar_three : dirichletBetaChar 3 = -1 := by
  rw [dirichletBetaChar_apply]
  have h : ZMod.χ₄ 3 = -1 := by decide
  rw [h, Int.cast_neg, Int.cast_one]

/-- The character `dirichletBetaChar` is nontrivial (nonprincipal). -/
theorem dirichletBetaChar_ne_one : dirichletBetaChar ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ 3) h
  have hR : (1 : DirichletCharacter ℂ 4) 3 = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  rw [dirichletBetaChar_three, hR] at h3
  norm_num at h3

/-- The character `dirichletBetaChar` is odd: `dirichletBetaChar (-1) = -1`. -/
theorem dirichletBetaChar_odd : dirichletBetaChar.Odd := by
  rw [DirichletCharacter.Odd, dirichletBetaChar_apply]
  have h : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  rw [h]
  norm_num

/-- The character `dirichletBetaChar` is quadratic, taking values in $\{0, 1, -1\}$. -/
theorem dirichletBetaChar_isQuadratic : dirichletBetaChar.IsQuadratic :=
  ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)

/-- Being quadratic, `dirichletBetaChar` equals its own inverse character. -/
@[simp, grind =]
theorem dirichletBetaChar_inv : dirichletBetaChar⁻¹ = dirichletBetaChar :=
  dirichletBetaChar_isQuadratic.inv

/-- Value of `dirichletBetaChar` at $-1 \in \mathbb{Z}/4\mathbb{Z}$. -/
@[simp, grind =]
theorem dirichletBetaChar_neg_one : dirichletBetaChar (-1) = -1 :=
  dirichletBetaChar_odd

/-- Vanishing of `dirichletBetaChar` on even integers $2k$ ($k \in \mathbb{N}$). -/
@[simp, grind =]
theorem dirichletBetaChar_two_mul (k : ℕ) :
    dirichletBetaChar (2 * (k : ZMod 4)) = 0 := by
  have hcast : 2 * (k : ZMod 4) = ((2 * k : ℕ) : ZMod 4) := by push_cast; rfl
  rw [hcast, dirichletBetaChar_apply, ZMod.χ₄_nat_eq_if_mod_four]
  simp

/-- Evaluation of `dirichletBetaChar` on odd integers $2k + 1$ ($k \in \mathbb{N}$):
`dirichletBetaChar ((2 * k + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ k`. -/
@[grind =]
theorem dirichletBetaChar_two_mul_add_one (k : ℕ) :
    dirichletBetaChar ((2 * k + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ k := by
  rw [dirichletBetaChar_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
    show (2 * k + 1) / 2 = k by omega]
  push_cast
  rfl

/-- Evaluation of `dirichletBetaChar` at `2 * (k : ZMod 4) + 1` in simp-normal form. -/
@[simp, grind =]
theorem dirichletBetaChar_two_mul_cast_add_one (k : ℕ) :
    dirichletBetaChar (2 * (k : ZMod 4) + 1) = (-1 : ℂ) ^ k := by
  have hcast : 2 * (k : ZMod 4) + 1 = ((2 * k + 1 : ℕ) : ZMod 4) := by push_cast; rfl
  rw [hcast, dirichletBetaChar_two_mul_add_one]

/-- Periodicity of `dirichletBetaChar` under shifts by multiples of $4$:
`dirichletBetaChar (k * 4 + r) = dirichletBetaChar r`. -/
@[simp, grind =]
theorem dirichletBetaChar_mul_four_add (k : ℕ) (r : ZMod 4) :
    dirichletBetaChar ((k : ZMod 4) * 4 + r) = dirichletBetaChar r := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, mul_zero, zero_add]

/-- Periodicity of `dirichletBetaChar` under left-multiplied shifts by $4$:
`dirichletBetaChar (4 * k + r) = dirichletBetaChar r`. -/
@[simp, grind =]
theorem dirichletBetaChar_four_mul_add (k : ℕ) (r : ZMod 4) :
    dirichletBetaChar (4 * (k : ZMod 4) + r) = dirichletBetaChar r := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_add]

/-- Reduction of `dirichletBetaChar (n : ZMod 4)` to the remainder `n % 4`. -/
theorem dirichletBetaChar_natCast_mod_four (n : ℕ) :
    dirichletBetaChar n = dirichletBetaChar (n % 4 : ℕ) := by
  rw [dirichletBetaChar_apply, ZMod.χ₄_nat_mod_four, dirichletBetaChar_apply]

/-- Evaluation of `dirichletBetaChar` on integers congruent to $1$ modulo $4$. -/
@[grind =]
theorem dirichletBetaChar_four_mul_add_one (k : ℕ) :
    dirichletBetaChar (4 * (k : ZMod 4) + 1) = 1 := by
  have hcast : 4 * (k : ZMod 4) + 1 = ((4 * k + 1 : ℕ) : ZMod 4) := by push_cast; rfl
  rw [hcast, dirichletBetaChar_apply, ZMod.χ₄_nat_one_mod_four (by omega), Int.cast_one]

/-- Evaluation of `dirichletBetaChar` on integers congruent to $3$ modulo $4$. -/
@[grind =]
theorem dirichletBetaChar_four_mul_add_three (k : ℕ) :
    dirichletBetaChar (4 * (k : ZMod 4) + 3) = -1 := by
  have hcast : 4 * (k : ZMod 4) + 3 = ((4 * k + 3 : ℕ) : ZMod 4) := by push_cast; rfl
  rw [hcast, dirichletBetaChar_apply, ZMod.χ₄_nat_three_mod_four (by omega), Int.cast_neg,
    Int.cast_one]

end Character

section AnalyticDefinition

open Complex Filter
open scoped Topology

/-- The Dirichlet beta function $\beta : \mathbb{C} \to \mathbb{C}$, defined as the continued
Dirichlet $L$-function `DirichletCharacter.LFunction dirichletBetaChar`. -/
noncomputable def dirichletBeta (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction dirichletBetaChar s

/-- Definitional formula for `dirichletBeta` via `DirichletCharacter.LFunction`. -/
theorem dirichletBeta_def (s : ℂ) :
    dirichletBeta s = DirichletCharacter.LFunction dirichletBetaChar s := by
  rfl

/-- The Dirichlet beta function is an entire function (complex differentiable on $\mathbb{C}$). -/
@[fun_prop]
theorem differentiable_dirichletBeta : Differentiable ℂ dirichletBeta := by
  rw [show dirichletBeta = DirichletCharacter.LFunction dirichletBetaChar from
    funext dirichletBeta_def]
  exact DirichletCharacter.differentiable_LFunction dirichletBetaChar_ne_one

/-- For every $s \in \mathbb{C}$, `dirichletBeta` is complex differentiable at $s$. -/
@[fun_prop]
theorem differentiableAt_dirichletBeta (s : ℂ) : DifferentiableAt ℂ dirichletBeta s :=
  differentiable_dirichletBeta s

/-- The Dirichlet beta function is continuous on $\mathbb{C}$. -/
@[continuity, fun_prop]
theorem continuous_dirichletBeta : Continuous dirichletBeta :=
  differentiable_dirichletBeta.continuous

/-- The Dirichlet beta function is complex analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_dirichletBeta : AnalyticOnNhd ℂ dirichletBeta Set.univ :=
  differentiable_dirichletBeta.differentiableOn.analyticOnNhd isOpen_univ

/-- For every $s \in \mathbb{C}$, the Dirichlet beta function is complex analytic at $s$. -/
theorem analyticAt_dirichletBeta (s : ℂ) : AnalyticAt ℂ dirichletBeta s :=
  analyticOnNhd_dirichletBeta s (Set.mem_univ s)

/-- Trivial zeros of the Dirichlet beta function at negative odd integers:
$\beta(-2n - 1) = 0$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem dirichletBeta_neg_two_mul_add_one (n : ℕ) :
    dirichletBeta (-(2 * n) - 1) = 0 := by
  simpa [dirichletBeta_def] using dirichletBetaChar_odd.LFunction_neg_two_mul_nat_sub_one n

/-- Trivial zero of the Dirichlet beta function at $s = -1$: $\beta(-1) = 0$. -/
theorem dirichletBeta_neg_one : dirichletBeta (-1) = 0 := by
  simpa using dirichletBeta_neg_two_mul_add_one 0

/-- Trivial zero of the Dirichlet beta function at $s = -3$: $\beta(-3) = 0$. -/
theorem dirichletBeta_neg_three : dirichletBeta (-3) = 0 := by
  simpa [show (-3 : ℂ) = -(2 * 1) - 1 by norm_num] using dirichletBeta_neg_two_mul_add_one 1

/-- On the half-plane $\mathrm{Re}(s) > 1$, `dirichletBeta s` agrees with
`LSeries dirichletBetaChar s`. -/
theorem LSeries_dirichletBetaChar_eq_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (dirichletBetaChar ·) s = dirichletBeta s :=
  (dirichletBetaChar.LFunction_eq_LSeries hs).symm

/-- On the half-plane $\mathrm{Re}(s) > 1$, the alternating odd-reciprocal Dirichlet series
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^s}$ converges unconditionally (`HasSum`) to
`dirichletBeta s`. -/
theorem hasSum_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) (dirichletBeta s) := by
  have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  have hL : HasSum (LSeries.term (dirichletBetaChar ·) s) (dirichletBeta s) := by
    rw [← LSeries_dirichletBetaChar_eq_dirichletBeta hs]
    exact (dirichletBetaChar.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by
    dsimp at hab
    omega
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 2 * n + 1) →
      LSeries.term (dirichletBetaChar ·) s m = 0 := by
    intro m hm
    have heven : m % 2 = 0 := by
      by_contra hodd
      refine hm ⟨m / 2, ?_⟩
      dsimp only
      omega
    have hm2 : m = 2 * (m / 2) := by omega
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [LSeries.term_of_ne_zero hm0, hm2, Nat.cast_mul, Nat.cast_ofNat,
        dirichletBetaChar_two_mul, zero_div]
  have hcomp := (hinj.hasSum_iff hsupp).mpr hL
  refine hcomp.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero (2 * n)), dirichletBetaChar_two_mul_add_one]
  push_cast
  rfl

/-- On the half-plane $\mathrm{Re}(s) > 1$,
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^s} = \beta(s)$. -/
theorem tsum_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) = dirichletBeta s :=
  (hasSum_dirichletBeta hs).tsum_eq

/-- For every real number $\sigma > 1$, the real series
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^\sigma}$ converges unconditionally (`HasSum`) to
$\mathrm{Re}\,\beta(\sigma)$. -/
theorem hasSum_dirichletBeta_real {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ σ) (dirichletBeta σ).re := by
  have h := Complex.reCLM.hasSum (hasSum_dirichletBeta (by simpa using hσ : 1 < (σ : ℂ).re))
  refine h.congr_fun fun n ↦ ?_
  have hbase : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  have hcast : (((-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ σ : ℝ) : ℂ) =
      (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ (σ : ℂ) := by
    rw [ofReal_div, ofReal_pow, ofReal_neg, ofReal_one, ofReal_cpow hbase]
    push_cast
    rfl
  dsimp only [Complex.reCLM_apply]
  rw [← hcast, ofReal_re]

/-- For every real number $\sigma > 1$,
$\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^\sigma} = \mathrm{Re}\,\beta(\sigma)$. -/
theorem tsum_dirichletBeta_real {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ σ) = (dirichletBeta σ).re :=
  (hasSum_dirichletBeta_real hσ).tsum_eq

/-- Schwarz reflection symmetry for the Dirichlet beta function:
$\beta(\overline{s}) = \overline{\beta(s)}$ for every $s \in \mathbb{C}$, proved by analytic
continuation from the half-plane $\mathrm{Re}(s) > 1$ where the Dirichlet series terms conjugate
cleanly. -/
@[simp]
theorem dirichletBeta_conj (s : ℂ) :
    dirichletBeta (starRingEnd ℂ s) = starRingEnd ℂ (dirichletBeta s) := by
  have hseries : ∀ {z : ℂ}, 1 < z.re →
      dirichletBeta z = starRingEnd ℂ (dirichletBeta (starRingEnd ℂ z)) := by
    intro z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have hsum1 := hasSum_dirichletBeta hz
    have hsum2 := Complex.conjCLE.toContinuousLinearMap.hasSum (hasSum_dirichletBeta hzc)
    refine hsum1.unique (hsum2.congr_fun fun n ↦ ?_)
    have harg : (2 * n + 1 : ℂ).arg ≠ Real.pi := by
      have hpos : (0 : ℝ) ≤ 2 * n + 1 := by positivity
      have hcast : (2 * n + 1 : ℂ) = ((2 * n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, arg_ofReal_of_nonneg hpos]
      exact Real.pi_ne_zero.symm
    have hconj_base : starRingEnd ℂ (2 * n + 1 : ℂ) = 2 * n + 1 := by
      have hcast : (2 * n + 1 : ℂ) = ((2 * n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, conj_ofReal]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [map_div₀, map_pow, map_neg, map_one, cpow_conj _ _ harg, hconj_base,
      Complex.conj_conj]
  have hL : AnalyticOnNhd ℂ dirichletBeta Set.univ := analyticOnNhd_dirichletBeta
  have hR_diff : Differentiable ℂ (starRingEnd ℂ ∘ dirichletBeta ∘ starRingEnd ℂ) := by
    intro z
    simpa using (differentiable_dirichletBeta (starRingEnd ℂ z)).conj_conj
  have hR : AnalyticOnNhd ℂ (starRingEnd ℂ ∘ dirichletBeta ∘ starRingEnd ℂ) Set.univ :=
    hR_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hev : dirichletBeta =ᶠ[𝓝 (2 : ℂ)] (starRingEnd ℂ ∘ dirichletBeta ∘ starRingEnd ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : 1 < (2 : ℂ).re)] with z hz
    exact hseries hz
  have hall : dirichletBeta = starRingEnd ℂ ∘ dirichletBeta ∘ starRingEnd ℂ :=
    hL.eq_of_eventuallyEq hR hev
  have hs := congrFun hall (starRingEnd ℂ s)
  simpa using hs

/-- For every real number $\sigma \in \mathbb{R}$, $\beta(\sigma)$ has zero imaginary part. -/
theorem dirichletBeta_ofReal_im (σ : ℝ) : (dirichletBeta σ).im = 0 := by
  have h := dirichletBeta_conj (σ : ℂ)
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h.symm

end AnalyticDefinition

end PaperLib.DirichletBeta
