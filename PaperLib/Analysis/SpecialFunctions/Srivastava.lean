module

public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Srivastava's General Triple Hypergeometric Series $F^{(3)}$

This module defines Srivastava's general triple hypergeometric coefficient `srivastavaLambda`,
term `srivastavaF3Term`, and triple series `srivastavaF3` over topological fields, and develops its
foundational algebraic and analytic API:

1. **Definitions, origin normalization, real compatibility, and dominated convergence**:
   `srivastavaLambda`, `srivastavaF3Term`, `srivastavaF3`, evaluation at `(0, 0, 0)`,
   real-to-complex compatibility (`ofReal_srivastavaLambda`, `ofReal_srivastavaF3Term`,
   `ofReal_srivastavaF3`), and dominated summability criteria on $\mathbb{N}^3$
   (`summable_norm_srivastavaF3Term_of_dom`, `summable_srivastavaF3Term_of_dom`).
2. **Coordinate-axis reduction and variable-exchange symmetry**:
   reduction along `(x, 0, 0)` to the generalized univariate hypergeometric series
   `Hypergeometric.generalized` (`srivastavaF3Term_zero_zero_right`,
   `srivastavaF3_zero_zero_right`), and simultaneous `(x, y)` variable-and-parameter exchange
   symmetry (`srivastavaF3_swap_xy`).
3. **Polynomial truncation for nonpositive integer upper parameter**:
   vanishing outside the finite cube `range (M + 1) ×ˢ (range (M + 1) ×ˢ range (M + 1))` and
   finite-sum reduction when a triple-sum upper parameter satisfies `a j₀ = -(M : K)`
   (`srivastavaF3Term_neg_natCast_eq_zero`, `srivastavaF3_polynomial_upper`).

## Main declarations

* `Hypergeometric.srivastavaLambda`, `Hypergeometric.srivastavaLambda_def`,
  `Hypergeometric.srivastavaLambda_zero`: general triple hypergeometric Pochhammer ratio.
* `Hypergeometric.srivastavaF3Term`, `Hypergeometric.srivastavaF3Term_def`,
  `Hypergeometric.srivastavaF3Term_zero`, `Hypergeometric.srivastavaF3`,
  `Hypergeometric.srivastavaF3_def`, `Hypergeometric.srivastavaF3_zero`: general triple
  hypergeometric term and series over topological fields.
* `Hypergeometric.ofReal_srivastavaLambda`, `Hypergeometric.ofReal_srivastavaF3Term`,
  `Hypergeometric.ofReal_srivastavaF3`: real-to-complex compatibility.
* `Hypergeometric.summable_norm_srivastavaF3Term_of_dom`,
  `Hypergeometric.summable_srivastavaF3Term_of_dom`: dominated summability criteria on
  $\mathbb{N}^3$.
* `Hypergeometric.srivastavaF3Term_zero_zero_right`,
  `Hypergeometric.srivastavaF3_zero_zero_right`, `Hypergeometric.srivastavaF3_swap_xy`:
  univariate coordinate-axis reduction to `Hypergeometric.generalized` and `(x, y)` symmetry.
* `Hypergeometric.srivastavaF3Term_neg_natCast_eq_zero`,
  `Hypergeometric.srivastavaF3_polynomial_upper`: polynomial truncation when `a j₀ = -(M : K)`.

## References

* M. A. Pathan, M. I. Qureshi, Javid Majid, *Analytical expression for the exact curved surface
  area of a frustum of hemiellipsoid, through hypergeometric function approach*,
  arXiv:2210.07964 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Hypergeometric

/-! ### 1. Definition and Basic API of Srivastava's $F^{(3)}$ -/

/-- Pochhammer parameter ratio $\Lambda(m, n, p)$ in Srivastava's general triple hypergeometric
series $F^{(3)}$. -/
def srivastavaLambda {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (m n p : ℕ) : K :=
  ((∏ j : Fin A, (ascPochhammer K (m + n + p)).eval (a j)) *
   (∏ j : Fin B, (ascPochhammer K (m + n)).eval (b j)) *
   (∏ j : Fin B', (ascPochhammer K (n + p)).eval (b' j)) *
   (∏ j : Fin B'', (ascPochhammer K (m + p)).eval (b'' j)) *
   (∏ j : Fin C, (ascPochhammer K m).eval (c j)) *
   (∏ j : Fin C', (ascPochhammer K n).eval (c' j)) *
   (∏ j : Fin C'', (ascPochhammer K p).eval (c'' j))) /
  ((∏ j : Fin E, (ascPochhammer K (m + n + p)).eval (e j)) *
   (∏ j : Fin G, (ascPochhammer K (m + n)).eval (g j)) *
   (∏ j : Fin G', (ascPochhammer K (n + p)).eval (g' j)) *
   (∏ j : Fin G'', (ascPochhammer K (m + p)).eval (g'' j)) *
   (∏ j : Fin H, (ascPochhammer K m).eval (h j)) *
   (∏ j : Fin H', (ascPochhammer K n).eval (h' j)) *
   (∏ j : Fin H'', (ascPochhammer K p).eval (h'' j)))

/-- Definitional formula for `Hypergeometric.srivastavaLambda`. -/
theorem srivastavaLambda_def {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (m n p : ℕ) :
    srivastavaLambda a b b' b'' c c' c'' e g g' g'' h h' h'' m n p =
      ((∏ j : Fin A, (ascPochhammer K (m + n + p)).eval (a j)) *
       (∏ j : Fin B, (ascPochhammer K (m + n)).eval (b j)) *
       (∏ j : Fin B', (ascPochhammer K (n + p)).eval (b' j)) *
       (∏ j : Fin B'', (ascPochhammer K (m + p)).eval (b'' j)) *
       (∏ j : Fin C, (ascPochhammer K m).eval (c j)) *
       (∏ j : Fin C', (ascPochhammer K n).eval (c' j)) *
       (∏ j : Fin C'', (ascPochhammer K p).eval (c'' j))) /
      ((∏ j : Fin E, (ascPochhammer K (m + n + p)).eval (e j)) *
       (∏ j : Fin G, (ascPochhammer K (m + n)).eval (g j)) *
       (∏ j : Fin G', (ascPochhammer K (n + p)).eval (g' j)) *
       (∏ j : Fin G'', (ascPochhammer K (m + p)).eval (g'' j)) *
        (∏ j : Fin H, (ascPochhammer K m).eval (h j)) *
        (∏ j : Fin H', (ascPochhammer K n).eval (h' j)) *
        (∏ j : Fin H'', (ascPochhammer K p).eval (h'' j))) := by
  rfl

/-- Origin value `srivastavaLambda ... 0 0 0 = 1`. -/
@[simp, grind =]
theorem srivastavaLambda_zero {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K) :
    srivastavaLambda a b b' b'' c c' c'' e g g' g'' h h' h'' 0 0 0 = 1 := by
  simp [srivastavaLambda]

/-- General term of Srivastava's triple hypergeometric series $F^{(3)}$ at `(m, n, p)`. -/
def srivastavaF3Term {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) (q : ℕ × ℕ × ℕ) : K :=
  srivastavaLambda a b b' b'' c c' c'' e g g' g'' h h' h'' q.1 q.2.1 q.2.2 *
    (x ^ q.1 / (q.1 ! : K)) * (y ^ q.2.1 / (q.2.1 ! : K)) * (z ^ q.2.2 / (q.2.2 ! : K))

/-- Definitional formula for `Hypergeometric.srivastavaF3Term`. -/
theorem srivastavaF3Term_def {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) (q : ℕ × ℕ × ℕ) :
    srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q =
      srivastavaLambda a b b' b'' c c' c'' e g g' g'' h h' h'' q.1 q.2.1 q.2.2 *
        (x ^ q.1 / (q.1 ! : K)) * (y ^ q.2.1 / (q.2.1 ! : K)) * (z ^ q.2.2 / (q.2.2 ! : K)) := by
  rfl

/-- Origin value `srivastavaF3Term ... x y z (0, 0, 0) = 1`. -/
@[simp, grind =]
theorem srivastavaF3Term_zero {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) :
    srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z (0, 0, 0) = 1 := by
  simp [srivastavaF3Term]

/-- Srivastava's general triple hypergeometric series $F^{(3)}(x, y, z)$. -/
def srivastavaF3 {K : Type*} [Field K] [TopologicalSpace K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) : K :=
  ∑' q : ℕ × ℕ × ℕ,
    srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q

/-- Definitional formula for `Hypergeometric.srivastavaF3`. -/
theorem srivastavaF3_def {K : Type*} [Field K] [TopologicalSpace K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) :
    srivastavaF3 a b b' b'' c c' c'' e g g' g'' h h' h'' x y z =
      ∑' q : ℕ × ℕ × ℕ,
        srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q := by
  rfl

/-- Origin evaluation `srivastavaF3 ... 0 0 0 = 1`. -/
@[simp, grind =]
theorem srivastavaF3_zero {K : Type*} [Field K] [TopologicalSpace K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K) :
    srivastavaF3 a b b' b'' c c' c'' e g g' g'' h h' h'' 0 0 0 = 1 := by
  rw [srivastavaF3_def, tsum_eq_single (0, 0, 0)]
  · exact srivastavaF3Term_zero a b b' b'' c c' c'' e g g' g'' h h' h'' 0 0 0
  · rintro ⟨m, n, p⟩ hq
    have hne : m ≠ 0 ∨ n ≠ 0 ∨ p ≠ 0 := by
      by_contra! hzero
      exact hq (by rw [hzero.1, hzero.2.1, hzero.2.2])
    rcases hne with hm | hn | hp
    · simp [srivastavaF3Term, zero_pow hm]
    · simp [srivastavaF3Term, zero_pow hn]
    · simp [srivastavaF3Term, zero_pow hp]

private lemma ofReal_ascPochhammer_eval (k : ℕ) (r : ℝ) :
    Complex.ofReal ((ascPochhammer ℝ k).eval r) =
      (ascPochhammer ℂ k).eval (Complex.ofReal r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, ih]

/-- Real-to-complex compatibility for `Hypergeometric.srivastavaLambda`. -/
@[norm_cast]
theorem ofReal_srivastavaLambda
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → ℝ) (b : Fin B → ℝ) (b' : Fin B' → ℝ) (b'' : Fin B'' → ℝ)
    (c : Fin C → ℝ) (c' : Fin C' → ℝ) (c'' : Fin C'' → ℝ)
    (e : Fin E → ℝ) (g : Fin G → ℝ) (g' : Fin G' → ℝ) (g'' : Fin G'' → ℝ)
    (h : Fin H → ℝ) (h' : Fin H' → ℝ) (h'' : Fin H'' → ℝ)
    (m n p : ℕ) :
    ((srivastavaLambda a b b' b'' c c' c'' e g g' g'' h h' h'' m n p : ℝ) : ℂ) =
      srivastavaLambda (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) (fun j ↦ (b' j : ℂ))
        (fun j ↦ (b'' j : ℂ)) (fun j ↦ (c j : ℂ)) (fun j ↦ (c' j : ℂ))
        (fun j ↦ (c'' j : ℂ)) (fun j ↦ (e j : ℂ)) (fun j ↦ (g j : ℂ))
        (fun j ↦ (g' j : ℂ)) (fun j ↦ (g'' j : ℂ)) (fun j ↦ (h j : ℂ))
        (fun j ↦ (h' j : ℂ)) (fun j ↦ (h'' j : ℂ)) m n p := by
  simp only [srivastavaLambda, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod]
  simp_rw [ofReal_ascPochhammer_eval]

/-- Real-to-complex compatibility for `Hypergeometric.srivastavaF3Term`. -/
@[norm_cast]
theorem ofReal_srivastavaF3Term
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → ℝ) (b : Fin B → ℝ) (b' : Fin B' → ℝ) (b'' : Fin B'' → ℝ)
    (c : Fin C → ℝ) (c' : Fin C' → ℝ) (c'' : Fin C'' → ℝ)
    (e : Fin E → ℝ) (g : Fin G → ℝ) (g' : Fin G' → ℝ) (g'' : Fin G'' → ℝ)
    (h : Fin H → ℝ) (h' : Fin H' → ℝ) (h'' : Fin H'' → ℝ)
    (x y z : ℝ) (q : ℕ × ℕ × ℕ) :
    ((srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q : ℝ) : ℂ) =
      srivastavaF3Term (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) (fun j ↦ (b' j : ℂ))
        (fun j ↦ (b'' j : ℂ)) (fun j ↦ (c j : ℂ)) (fun j ↦ (c' j : ℂ))
        (fun j ↦ (c'' j : ℂ)) (fun j ↦ (e j : ℂ)) (fun j ↦ (g j : ℂ))
        (fun j ↦ (g' j : ℂ)) (fun j ↦ (g'' j : ℂ)) (fun j ↦ (h j : ℂ))
        (fun j ↦ (h' j : ℂ)) (fun j ↦ (h'' j : ℂ)) (x : ℂ) (y : ℂ) (z : ℂ) q := by
  simp only [srivastavaF3Term, ofReal_srivastavaLambda, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Real-to-complex compatibility for `Hypergeometric.srivastavaF3`. -/
@[norm_cast]
theorem ofReal_srivastavaF3
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → ℝ) (b : Fin B → ℝ) (b' : Fin B' → ℝ) (b'' : Fin B'' → ℝ)
    (c : Fin C → ℝ) (c' : Fin C' → ℝ) (c'' : Fin C'' → ℝ)
    (e : Fin E → ℝ) (g : Fin G → ℝ) (g' : Fin G' → ℝ) (g'' : Fin G'' → ℝ)
    (h : Fin H → ℝ) (h' : Fin H' → ℝ) (h'' : Fin H'' → ℝ)
    (x y z : ℝ) :
    ((srivastavaF3 a b b' b'' c c' c'' e g g' g'' h h' h'' x y z : ℝ) : ℂ) =
      srivastavaF3 (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) (fun j ↦ (b' j : ℂ))
        (fun j ↦ (b'' j : ℂ)) (fun j ↦ (c j : ℂ)) (fun j ↦ (c' j : ℂ))
        (fun j ↦ (c'' j : ℂ)) (fun j ↦ (e j : ℂ)) (fun j ↦ (g j : ℂ))
        (fun j ↦ (g' j : ℂ)) (fun j ↦ (g'' j : ℂ)) (fun j ↦ (h j : ℂ))
        (fun j ↦ (h' j : ℂ)) (fun j ↦ (h'' j : ℂ)) (x : ℂ) (y : ℂ) (z : ℂ) := by
  rw [srivastavaF3_def, srivastavaF3_def, Complex.ofReal_tsum]
  exact tsum_congr fun q ↦ ofReal_srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q

/-- Dominated norm summability criterion for `Hypergeometric.srivastavaF3Term`. -/
theorem summable_norm_srivastavaF3Term_of_dom {K : Type*} [NormedField K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    {x y z : K} {M : ℕ × ℕ × ℕ → ℝ} (hM : Summable M)
    (hle : ∀ q : ℕ × ℕ × ℕ,
      ‖srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q‖ ≤ M q) :
    Summable (fun q : ℕ × ℕ × ℕ ↦
      ‖srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hM

/-- Dominated summability criterion for `Hypergeometric.srivastavaF3Term`. -/
theorem summable_srivastavaF3Term_of_dom {K : Type*} [NormedField K] [CompleteSpace K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    {x y z : K} {M : ℕ × ℕ × ℕ → ℝ} (hM : Summable M)
    (hle : ∀ q : ℕ × ℕ × ℕ,
      ‖srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q‖ ≤ M q) :
    Summable (srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z) :=
  Summable.of_norm_bounded hM hle

/-! ### 2. Coordinate-Axis Reduction, Variable Symmetry, and Polynomial Truncation -/

/-- Evaluation of `srivastavaF3Term` along `(x, 0, 0)` when all `m`-coupled parameter tuples
beyond `(a, e)` are empty, reducing to `Hypergeometric.generalizedCoeff a e x m` for
`(n, p) = (0, 0)`. -/
theorem srivastavaF3Term_zero_zero_right {K : Type*} [Field K] {A B' C' C'' E G' H' H'' : ℕ}
    (a : Fin A → K) (b' : Fin B' → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g' : Fin G' → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x : K) (m n p : ℕ) :
    srivastavaF3Term a ![] b' ![] ![] c' c'' e ![] g' ![] ![] h' h'' x 0 0 (m, n, p) =
      if n = 0 ∧ p = 0 then generalizedCoeff a e x m else 0 := by
  by_cases hnp : n = 0 ∧ p = 0
  · rcases hnp with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, srivastavaF3Term_def, srivastavaLambda_def,
      generalizedCoeff_def, add_zero, ascPochhammer_zero, Polynomial.eval_one,
      Finset.prod_const_one, Fin.prod_univ_zero, mul_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnp]
    have hne : n ≠ 0 ∨ p ≠ 0 := by tauto
    rcases hne with hn | hp
    · simp [srivastavaF3Term_def, zero_pow hn]
    · simp [srivastavaF3Term_def, zero_pow hp]

/-- Reduction of `srivastavaF3` along `(x, 0, 0)` to `Hypergeometric.generalized a e x` when
decoupled from the `m`-variable parameters beyond `(a, e)`. -/
theorem srivastavaF3_zero_zero_right {K : Type*} [Field K] [TopologicalSpace K]
    {A B' C' C'' E G' H' H'' : ℕ}
    (a : Fin A → K) (b' : Fin B' → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g' : Fin G' → K) (h' : Fin H' → K) (h'' : Fin H'' → K) (x : K) :
    srivastavaF3 a ![] b' ![] ![] c' c'' e ![] g' ![] ![] h' h'' x 0 0 =
      generalized a e x := by
  rw [srivastavaF3_def, generalized_def]
  refine (Eq.trans ?_ (Function.Injective.tsum_eq
    (g := fun m : ℕ ↦ ((m, 0, 0) : ℕ × ℕ × ℕ))
    (fun m₁ m₂ hm ↦ (Prod.mk.inj hm).1) ?_)).symm
  · refine tsum_congr fun m ↦ ?_
    rw [srivastavaF3Term_zero_zero_right, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
  · rintro ⟨m, n, p⟩ hq
    by_cases hnp : n = 0 ∧ p = 0
    · exact ⟨m, by simp [hnp.1, hnp.2]⟩
    · exfalso
      apply hq
      rw [srivastavaF3Term_zero_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd h hnp]

/-- Simultaneous `(x, y)` variable and parameter-tuple exchange symmetry for `srivastavaF3`. -/
theorem srivastavaF3_swap_xy {K : Type*} [Field K] [TopologicalSpace K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    (a : Fin A → K) (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) :
    srivastavaF3 a b b' b'' c c' c'' e g g' g'' h h' h'' x y z =
      srivastavaF3 a b b'' b' c' c c'' e g g'' g' h' h h'' y x z := by
  let σ : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
    { toFun := fun q ↦ (q.2.1, q.1, q.2.2)
      invFun := fun q ↦ (q.2.1, q.1, q.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [srivastavaF3_def, srivastavaF3_def, ← σ.tsum_eq]
  refine tsum_congr fun ⟨m, n, p⟩ ↦ ?_
  change srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z (n, m, p) = _
  simp only [srivastavaF3Term_def, srivastavaLambda_def, add_comm n m]
  ring

/-- Vanishing of `srivastavaF3Term` outside the finite cube
`Finset.range (M + 1) ×ˢ (Finset.range (M + 1) ×ˢ Finset.range (M + 1))` whenever one of the
triple-sum upper parameters satisfies `a j₀ = -(M : K)`. -/
theorem srivastavaF3Term_neg_natCast_eq_zero {K : Type*} [Field K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    {M : ℕ} {a : Fin A → K} {j₀ : Fin A} (ha : a j₀ = -(M : K))
    (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) {q : ℕ × ℕ × ℕ}
    (hq : q ∉ Finset.range (M + 1) ×ˢ (Finset.range (M + 1) ×ˢ Finset.range (M + 1))) :
    srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q = 0 := by
  rcases q with ⟨m, n, p⟩
  have hM : M < m + n + p := by
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hq
    omega
  have hprod_zero : (∏ j : Fin A, (ascPochhammer K (m + n + p)).eval (a j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by
      rw [ha]
      exact ascPochhammer_eval_neg_natCast_of_lt hM)
  simp [srivastavaF3Term_def, srivastavaLambda_def, hprod_zero]

/-- Polynomial truncation of `srivastavaF3` to a finite sum over
`Finset.range (M + 1) ×ˢ (Finset.range (M + 1) ×ˢ Finset.range (M + 1))` when `a j₀ = -(M : K)`. -/
theorem srivastavaF3_polynomial_upper {K : Type*} [Field K] [TopologicalSpace K]
    {A B B' B'' C C' C'' E G G' G'' H H' H'' : ℕ}
    {M : ℕ} {a : Fin A → K} {j₀ : Fin A} (ha : a j₀ = -(M : K))
    (b : Fin B → K) (b' : Fin B' → K) (b'' : Fin B'' → K)
    (c : Fin C → K) (c' : Fin C' → K) (c'' : Fin C'' → K)
    (e : Fin E → K) (g : Fin G → K) (g' : Fin G' → K) (g'' : Fin G'' → K)
    (h : Fin H → K) (h' : Fin H' → K) (h'' : Fin H'' → K)
    (x y z : K) :
    srivastavaF3 a b b' b'' c c' c'' e g g' g'' h h' h'' x y z =
      ∑ q ∈ Finset.range (M + 1) ×ˢ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)),
        srivastavaF3Term a b b' b'' c c' c'' e g g' g'' h h' h'' x y z q := by
  rw [srivastavaF3_def]
  exact tsum_eq_sum fun q hq ↦
    srivastavaF3Term_neg_natCast_eq_zero ha b b' b'' c c' c'' e g g' g'' h h' h'' x y z hq

end Hypergeometric

end
