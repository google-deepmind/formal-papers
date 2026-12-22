module

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The $\lambda$-Derivative and Partial Theta Operator

This module develops the $\lambda$-derivative operator $\mathbf{D}_{\lambda}$ and the Partial Theta
operator $\theta(y\mathbf{D}_{\lambda})$ acting on complex-valued functions, connecting
$\mathbf{D}_{\lambda}$ to Jackson's $q$-derivative `QCalculus.qDeriv` and establishing algebraic
rules, iterated Leibniz formulas, and the monomial resolvent identity
$\theta(y\mathbf{D}_{\lambda})\{x^n\} = \frac{x^{n+1}}{x - \lambda^n y}$.

## Main declarations

* `QCalculus.lambdaDeriv`, `QCalculus.lambdaDeriv_def`, `QCalculus.lambdaDeriv_of_ne_zero`,
  `QCalculus.lambdaDeriv_zero`, `QCalculus.lambdaDeriv_zero_of_tendsto`: the $\lambda$-derivative
  $(\mathbf{D}_{\lambda} f)(x) = f(\lambda x)/x$ ($x \neq 0$) and its punctured limit at $0$.
* `QCalculus.lambdaDeriv_eq_sub_qDeriv`, `QCalculus.qDeriv_eq_sub_lambdaDeriv`: exact bridge
  between `QCalculus.lambdaDeriv` and Jackson's $q$-derivative `QCalculus.qDeriv` away from $0$.
* `QCalculus.lambdaDeriv_linear_of_ne_zero`, `QCalculus.lambdaDeriv_linear`,
  `QCalculus.lambdaDeriv_const`, `QCalculus.lambdaDeriv_pow`, `QCalculus.lambdaDeriv_pow_zero`,
  `QCalculus.lambdaDeriv_mul_of_ne_zero`, `QCalculus.lambdaDeriv_mul_of_ne_zero_left`,
  `QCalculus.lambdaDeriv_mul_of_ne_zero_eq`, `QCalculus.lambdaDeriv_div_of_ne_zero`,
  `QCalculus.lambdaDeriv_div_of_ne_zero_eq`, `QCalculus.iterate_lambdaDeriv_zero`,
  `QCalculus.iterate_lambdaDeriv`, `QCalculus.iterate_lambdaDeriv_mul`: algebraic, product,
  quotient, and $n$-fold iteration identities for $\mathbf{D}_{\lambda}$.
* `QCalculus.partialTheta`, `QCalculus.partialTheta_def`,
  `QCalculus.hasSum_partialTheta_monomial`, `QCalculus.partialTheta_monomial`,
  `QCalculus.hasSum_partialTheta`, `QCalculus.partialTheta_eq_tsum`: the Partial Theta operator
  $\theta(y\mathbf{D}_{\lambda})$, its resolvent action on monomials, and its series evaluation.

## References

* Ronald Orozco López, *A Resolvent Approach to Generalized Lambert Series and $q$-Series
  Identities*, arXiv:2507.15160 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

private lemma ne_zero_of_norm_lt {x y : ℂ} (h : ‖y‖ < ‖x‖) : x ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg y) h)

private lemma hasSum_div_sub_geometric {x y lam : ℂ} (n : ℕ)
    (h : ‖lam ^ n * y‖ < ‖x‖) :
    HasSum (fun k : ℕ ↦ (y / x) ^ k * (lam ^ k * x) ^ n)
      (x ^ (n + 1) / (x - lam ^ n * y)) := by
  have hx : x ≠ 0 := ne_zero_of_norm_lt h
  have hlt : ‖lam ^ n * y / x‖ < 1 := by
    rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) h)]
    exact h
  have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left (x ^ n)
  have hsum_eq : x ^ n * (1 - lam ^ n * y / x)⁻¹ = x ^ (n + 1) / (x - lam ^ n * y) := by
    rw [one_sub_div hx, inv_div]
    ring
  rw [hsum_eq] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  ring

/-- The $\lambda$-derivative operator $\mathbf{D}_{\lambda}$ acting on complex functions, defined by
$(\mathbf{D}_{\lambda} f)(x) = f(\lambda x) / x$ for $x \neq 0$ and by the punctured limit as
$t \to 0$ when $x = 0$. -/
noncomputable def lambdaDeriv (lam : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  if x = 0 then Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun t ↦ f (lam * t) / t)
  else f (lam * x) / x

/-- Definitional unfolding lemma for `QCalculus.lambdaDeriv`. -/
theorem lambdaDeriv_def (lam : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    lambdaDeriv lam f x =
      if x = 0 then Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun t ↦ f (lam * t) / t)
      else f (lam * x) / x :=
  rfl

@[simp]
theorem lambdaDeriv_of_ne_zero (lam : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam f x = f (lam * x) / x :=
  ite_eq_right_iff.mpr fun h ↦ (hx h).elim

@[simp]
theorem lambdaDeriv_zero (lam : ℂ) (f : ℂ → ℂ) :
    lambdaDeriv lam f 0 = Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun t ↦ f (lam * t) / t) :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Evaluation of `QCalculus.lambdaDeriv` at `0` when the defining punctured limit exists. -/
theorem lambdaDeriv_zero_of_tendsto {lam : ℂ} {f : ℂ → ℂ} {l : ℂ}
    (h : Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds l)) :
    lambdaDeriv lam f 0 = l := by
  rw [lambdaDeriv_zero]
  exact h.limUnder_eq

/-- Bridge between `QCalculus.lambdaDeriv` and Jackson's $q$-derivative `QCalculus.qDeriv` away
from `0`: $(\mathbf{D}_{\lambda} f)(x) = \frac{f(x)}{x} - (1 - \lambda) (D_{\lambda} f)(x)$. -/
theorem lambdaDeriv_eq_sub_qDeriv (lam : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam f x = f x / x - (1 - lam) * qDeriv lam f x := by
  rw [lambdaDeriv_of_ne_zero lam f hx, qDeriv_of_ne_zero hx]
  by_cases hlam : lam = 1
  · subst hlam
    simp
  · have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
    field_simp
    ring

/-- Expressing Jackson's $q$-derivative `QCalculus.qDeriv` in terms of `QCalculus.lambdaDeriv`
when $x \neq 0$ and $\lambda \neq 1$. -/
theorem qDeriv_eq_sub_lambdaDeriv {lam : ℂ} (hlam : lam ≠ 1) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    qDeriv lam f x = (f x / x - lambdaDeriv lam f x) / (1 - lam) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  rw [lambdaDeriv_eq_sub_qDeriv lam f hx]
  field_simp
  ring

/-- Linearity of `QCalculus.lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_linear_of_ne_zero (lam a b : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ a * f t + b * g t) x =
      a * lambdaDeriv lam f x + b * lambdaDeriv lam g x := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx]
  ring

/-- Global linearity of `QCalculus.lambdaDeriv` when the punctured limits at `0` exist. -/
theorem lambdaDeriv_linear (lam a b : ℂ) (f g : ℂ → ℂ)
    (hf : ∃ lf, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds lf))
    (hg : ∃ lg, Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds lg))
    (x : ℂ) :
    lambdaDeriv lam (fun t ↦ a * f t + b * g t) x =
      a * lambdaDeriv lam f x + b * lambdaDeriv lam g x := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨lf, hlf⟩ := hf
    obtain ⟨lg, hlg⟩ := hg
    rw [lambdaDeriv_zero_of_tendsto hlf, lambdaDeriv_zero_of_tendsto hlg]
    apply lambdaDeriv_zero_of_tendsto
    have hlim : Filter.Tendsto
        (fun t ↦ a * (f (lam * t) / t) + b * (g (lam * t) / t))
        (nhdsWithin 0 {0}ᶜ) (nhds (a * lf + b * lg)) :=
      (hlf.const_mul a).add (hlg.const_mul b)
    refine hlim.congr fun t ↦ ?_
    ring
  · exact lambdaDeriv_linear_of_ne_zero lam a b f g hx

/-- Action of `QCalculus.lambdaDeriv` on a constant function away from `0`. -/
theorem lambdaDeriv_const (lam c : ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun _ ↦ c) x = c / x :=
  lambdaDeriv_of_ne_zero lam (fun _ ↦ c) hx

/-- Action of `QCalculus.lambdaDeriv` on the degree-`0` monomial $t \mapsto t^0$ away from `0`:
$(\mathbf{D}_{\lambda}\{1\})(x) = x^{-1}$. -/
theorem lambdaDeriv_pow_zero (lam : ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t : ℂ ↦ t ^ 0) x = x⁻¹ := by
  simp [lambdaDeriv_of_ne_zero _ _ hx]

/-- Action of `QCalculus.lambdaDeriv` on monomials $t \mapsto t^n$ ($n \ge 1$) on $\mathbb{C}$. -/
theorem lambdaDeriv_pow (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    lambdaDeriv lam (fun t ↦ t ^ n) x = lam ^ n * x ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [add_tsub_cancel_right]
  by_cases hx : x = 0
  · subst hx
    apply lambdaDeriv_zero_of_tendsto
    have hlim : Filter.Tendsto (fun t : ℂ ↦ lam ^ (k + 1) * t ^ k)
        (nhdsWithin 0 {0}ᶜ) (nhds (lam ^ (k + 1) * (0 : ℂ) ^ k)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_pow k).continuousAt).const_mul _
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : t ≠ 0 := ht
    dsimp only
    rw [mul_pow, pow_succ]
    field_simp
    ring
  · rw [lambdaDeriv_of_ne_zero _ _ hx, mul_pow, pow_succ]
    field_simp
    ring

/-- Product rule for `QCalculus.lambdaDeriv` away from `0`:
$f(\lambda x)\mathbf{D}_{\lambda} g(x)$. -/
theorem lambdaDeriv_mul_of_ne_zero (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = f (lam * x) * lambdaDeriv lam g x := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx]
  ring

/-- Product rule for `QCalculus.lambdaDeriv` away from `0`:
$\mathbf{D}_{\lambda} f(x) g(\lambda x)$. -/
theorem lambdaDeriv_mul_of_ne_zero_left (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = lambdaDeriv lam f x * g (lam * x) := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx]
  ring

/-- Symmetric product rule for `QCalculus.lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_mul_of_ne_zero_eq (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = x * lambdaDeriv lam f x * lambdaDeriv lam g x := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx]
  field_simp

/-- Quotient rule for `QCalculus.lambdaDeriv` away from `0`:
$\mathbf{D}_{\lambda} f(x) / g(\lambda x)$. -/
theorem lambdaDeriv_div_of_ne_zero (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t / g t) x = lambdaDeriv lam f x / g (lam * x) := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx, div_right_comm]

/-- Symmetric quotient rule for `QCalculus.lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_div_of_ne_zero_eq (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t / g t) x =
      lambdaDeriv lam f x / (x * lambdaDeriv lam g x) := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx, mul_div_cancel₀ _ hx, div_right_comm]

/-- Zero-th iterate of `QCalculus.lambdaDeriv` on all of $\mathbb{C}$. -/
@[simp]
theorem iterate_lambdaDeriv_zero (lam : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    (lambdaDeriv lam)^[0] f x = f x :=
  rfl

/-- Closed-form expression for the $n$-fold iterate of `QCalculus.lambdaDeriv` away from `0`
($\lambda \neq 0$). -/
theorem iterate_lambdaDeriv (lam : ℂ) (f : ℂ → ℂ) (n : ℕ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) :
    (lambdaDeriv lam)^[n] f x = f (lam ^ n * x) / (lam ^ (n.choose 2) * x ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', lambdaDeriv_of_ne_zero _ _ hx, ih (mul_ne_zero hlam hx)]
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have harg : lam ^ n * (lam * x) = lam ^ (n + 1) * x := by ring
    rw [harg, hchoose, pow_add, pow_succ, mul_pow]
    ring

/-- Multiplicativity of the $n$-fold iterate of `QCalculus.lambdaDeriv` away from `0`
($\lambda \neq 0$). -/
theorem iterate_lambdaDeriv_mul (lam : ℂ) (f g : ℂ → ℂ) (n : ℕ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) :
    (lambdaDeriv lam)^[n] (fun t ↦ f t * g t) x =
      lam ^ (n.choose 2) * x ^ n * (lambdaDeriv lam)^[n] f x * (lambdaDeriv lam)^[n] g x := by
  rw [iterate_lambdaDeriv lam (fun t ↦ f t * g t) n hx hlam,
    iterate_lambdaDeriv lam f n hx hlam, iterate_lambdaDeriv lam g n hx hlam]
  have hden : lam ^ (n.choose 2) * x ^ n ≠ 0 := mul_ne_zero (pow_ne_zero _ hlam) (pow_ne_zero _ hx)
  field_simp

/-- The Partial Theta operator $\theta(y\mathbf{D}_{\lambda}) f(x) =
\sum_{n=0}^{\infty} \lambda^{\binom{n}{2}} y^n \mathbf{D}_{\lambda}^n f(x)$. -/
noncomputable def partialTheta (y lam : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, lam ^ (n.choose 2) * y ^ n * (lambdaDeriv lam)^[n] f x

/-- Definitional unfolding lemma for `QCalculus.partialTheta`. -/
theorem partialTheta_def (y lam : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    partialTheta y lam f x =
      ∑' n : ℕ, lam ^ (n.choose 2) * y ^ n * (lambdaDeriv lam)^[n] f x :=
  rfl

private lemma partialTheta_term_eq (y lam : ℂ) (f : ℂ → ℂ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) (k : ℕ) :
    lam ^ (k.choose 2) * y ^ k * (lambdaDeriv lam)^[k] f x =
      (y / x) ^ k * f (lam ^ k * x) := by
  rw [iterate_lambdaDeriv lam f k hx hlam, div_pow]
  have hlamk : lam ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hlam
  field_simp

/-- `HasSum` version of the resolvent action of `QCalculus.partialTheta` on monomials
$t \mapsto t^n$. -/
theorem hasSum_partialTheta_monomial (y lam : ℂ) (n : ℕ) {x : ℂ}
    (hlam : lam ≠ 0) (hnorm : ‖lam ^ n * y‖ < ‖x‖) :
    HasSum
      (fun k : ℕ ↦ lam ^ (k.choose 2) * y ^ k * (lambdaDeriv lam)^[k] (fun t ↦ t ^ n) x)
      (x ^ (n + 1) / (x - lam ^ n * y)) :=
  (hasSum_div_sub_geometric n hnorm).congr_fun
    fun k ↦ partialTheta_term_eq y lam (fun t ↦ t ^ n) (ne_zero_of_norm_lt hnorm) hlam k

/-- Resolvent action of `QCalculus.partialTheta` on monomials:
$\theta(y\mathbf{D}_{\lambda})\{x^n\} = \frac{x^{n+1}}{x - \lambda^n y}$ for $\lambda \neq 0$ and
$\|\lambda^n y\| < \|x\|$. -/
theorem partialTheta_monomial (y lam : ℂ) (n : ℕ) {x : ℂ}
    (hlam : lam ≠ 0) (hnorm : ‖lam ^ n * y‖ < ‖x‖) :
    partialTheta y lam (fun t ↦ t ^ n) x = x ^ (n + 1) / (x - lam ^ n * y) :=
  (hasSum_partialTheta_monomial y lam n hlam hnorm).tsum_eq

/-- `HasSum` series representation of `QCalculus.partialTheta y lam f x` for $x \neq 0$ and
$\lambda \neq 0$. -/
theorem hasSum_partialTheta (y lam : ℂ) (f : ℂ → ℂ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0)
    (hf : Summable (fun k : ℕ ↦ (y / x) ^ k * f (lam ^ k * x))) :
    HasSum (fun k : ℕ ↦ lam ^ (k.choose 2) * y ^ k * (lambdaDeriv lam)^[k] f x)
      (∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x)) :=
  hf.hasSum.congr_fun fun k ↦ partialTheta_term_eq y lam f hx hlam k

/-- Series evaluation of `QCalculus.partialTheta`:
$\theta(y\mathbf{D}_{\lambda}) f(x) = \sum_{k=0}^{\infty} (y / x)^k f(\lambda^k x)$ for $x \neq 0$
and $\lambda \neq 0$. -/
theorem partialTheta_eq_tsum (y lam : ℂ) (f : ℂ → ℂ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) :
    partialTheta y lam f x = ∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x) :=
  tsum_congr fun k ↦ partialTheta_term_eq y lam f hx hlam k

end QCalculus
