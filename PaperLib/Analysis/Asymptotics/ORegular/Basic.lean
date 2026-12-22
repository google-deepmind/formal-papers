module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Foundations of O-Regularly Varying Functions

This module develops the foundational theory of O-regularly varying functions $f : \mathbb{R} \to
\mathbb{R}$, beginning with the quantitative window classes $S(A, B, c)$ on $[0, \infty)$
(`IsORegularWindow`, `oRegularWindowSet`), local O-regular variation on $[x_0, \infty)$
(`IsORegularOn`), and asymptotic O-regular variation at $+\infty$ (`IsORegular`).

## Main declarations

- `Asymptotics.IsORegularWindow`, `Asymptotics.isORegularWindow_iff`,
  `Asymptotics.isORegularWindow_def`, `Asymptotics.oRegularWindowSet`,
  `Asymptotics.mem_oRegularWindowSet_iff`, `Asymptotics.oRegularWindowSet_def`,
  `Asymptotics.IsORegularOn`, `Asymptotics.isORegularOn_iff`, `Asymptotics.isORegularOn_def`,
  `Asymptotics.IsORegular`, `Asymptotics.isORegular_iff`, `Asymptotics.isORegular_def`:
  window classes $S(A, B, c)$, O-regular variation on $[x_0, \infty)$, and O-regular variation at
  $+\infty$.
- `Asymptotics.isORegularWindow_mono_c`, `Asymptotics.oRegularWindowSet_mono_c`,
  `Asymptotics.isORegularWindow_square`, `Asymptotics.oRegularWindowSet_square`,
  `Asymptotics.isORegularWindow_pow_two_pow`, `Asymptotics.oRegularWindowSet_pow_two_pow`,
  `Asymptotics.IsORegularWindow.exists_bounds_for_c`, `Asymptotics.IsORegularWindow.isORegularOn`:
  monotonicity in the window parameter $c$, iterative dyadic squaring, and arbitrary ratio
  stretching for $S(A, B, c)$.
- `Asymptotics.IsORegularOn.exists_bounds_for_c`, `Asymptotics.IsORegularOn.mono_domain`,
  `Asymptotics.IsORegularOn.congr_on`, `Asymptotics.IsORegularOn.congr_eventuallyEq`,
  `Asymptotics.IsORegular.congr_eventuallyEq`, `Asymptotics.exists_common_isORegularOn_bounds`:
  ratio stretching, domain shrinking, eventual-equality invariance, and common-constants
  selection for pairs of O-regularly varying functions.
- `Asymptotics.IsORegularOn.pos_or_eq_zero_of_gt`,
  `Asymptotics.IsORegularOn.pos_or_eq_zero_of_ge`,
  `Asymptotics.IsORegularOn.exists_bounds_Icc_of_gt`,
  `Asymptotics.IsORegularOn.exists_bounds_Icc_of_pos`,
  `Asymptotics.IsORegularOn.bddAbove_Icc`,
  `Asymptotics.IsORegularOn.intervalIntegrable_rpow_mul`:
  positivity/zero dichotomy on $(x_0, \infty)$ and $[x_0, \infty)$, two-sided and upper compact
  interval bounds, and Lebesgue interval integrability against $t^q$.
- `Asymptotics.IsRegularlyVarying.isORegular`, `Asymptotics.isORegularWindow_const`,
  `Asymptotics.isORegularOn_rpow`, `Asymptotics.isORegular_rpow`, `Asymptotics.isORegular_log`,
  `Asymptotics.not_isORegular_exp`, `Asymptotics.exists_isORegular`,
  `Asymptotics.exists_not_isORegular`, `Asymptotics.isORegularWindow_id_zero`,
  `Asymptotics.isORegularOn_id_zero`, `Asymptotics.exists_isORegularOn_zero_vanishing`:
  embedding of measurable regularly varying functions via Karamata's Uniform Convergence Theorem
  together with positive, negative, and boundary-vanishing sharpness witnesses.

## References

* Carl D. Offner, *A Best Possible General Form of the "Master Theorem" for Divide-and-Conquer
  Recurrences*, arXiv:2507.16064 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Core Definitions and Equivalence API -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to the O-regular variation window class
$S(A, B, c)$ on $[0, \infty)$ if $0 < A \le 1 \le B$, $1 < c$, $f(x) \ge 0$ for all $x \ge 0$,
and $A f(x) \le f(y) \le B f(x)$ whenever $x \ge 0$, $y \ge 0$, and $x / c \le y \le x$. -/
def IsORegularWindow (f : ℝ → ℝ) (A B c : ℝ) : Prop :=
  0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧ (∀ x ≥ 0, 0 ≤ f x) ∧
    ∀ x ≥ 0, ∀ y ≥ 0, x / c ≤ y → y ≤ x → A * f x ≤ f y ∧ f y ≤ B * f x

/-- Characterization of `IsORegularWindow f A B c`. -/
@[simp, grind =]
lemma isORegularWindow_iff {f : ℝ → ℝ} {A B c : ℝ} :
    IsORegularWindow f A B c ↔
      0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧ (∀ x ≥ 0, 0 ≤ f x) ∧
        ∀ x ≥ 0, ∀ y ≥ 0, x / c ≤ y → y ≤ x → A * f x ≤ f y ∧ f y ≤ B * f x := Iff.rfl

/-- Definitional unfolding of `IsORegularWindow f A B c`. -/
lemma isORegularWindow_def (f : ℝ → ℝ) (A B c : ℝ) :
    IsORegularWindow f A B c =
      (0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧ (∀ x ≥ 0, 0 ≤ f x) ∧
        ∀ x ≥ 0, ∀ y ≥ 0, x / c ≤ y → y ≤ x → A * f x ≤ f y ∧ f y ≤ B * f x) := rfl

/-- The set $S(A, B, c)$ of functions $f : \mathbb{R} \to \mathbb{R}$ satisfying
`IsORegularWindow f A B c`. -/
def oRegularWindowSet (A B c : ℝ) : Set (ℝ → ℝ) := { f | IsORegularWindow f A B c }

/-- Membership characterization for `oRegularWindowSet A B c`. -/
@[simp, grind =]
lemma mem_oRegularWindowSet_iff {f : ℝ → ℝ} {A B c : ℝ} :
    f ∈ oRegularWindowSet A B c ↔ IsORegularWindow f A B c := Iff.rfl

/-- Definitional unfolding of `oRegularWindowSet A B c`. -/
lemma oRegularWindowSet_def (A B c : ℝ) :
    oRegularWindowSet A B c = { f | IsORegularWindow f A B c } := rfl

/-- Lower window bound constant `A` is strictly positive. -/
lemma IsORegularWindow.A_pos {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c) :
    0 < A := hf.1

/-- Lower window bound constant `A` is at most $1$. -/
lemma IsORegularWindow.A_le_one {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c) :
    A ≤ 1 := hf.2.1

/-- Upper window bound constant `B` is at least $1$. -/
lemma IsORegularWindow.one_le_B {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c) :
    1 ≤ B := hf.2.2.1

/-- Window ratio `c` is strictly greater than $1$. -/
lemma IsORegularWindow.one_lt_c {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c) :
    1 < c := hf.2.2.2.1

/-- Nonnegativity on $[0, \infty)$ for any $f \in S(A, B, c)$. -/
lemma IsORegularWindow.nonneg {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := hf.2.2.2.2.1 x hx

/-- Window inequality $A f(x) \le f(y) \le B f(x)$ on $x / c \le y \le x$ ($x, y \ge 0$). -/
lemma IsORegularWindow.bounds {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlow : x / c ≤ y) (hup : y ≤ x) :
    A * f x ≤ f y ∧ f y ≤ B * f x := hf.2.2.2.2.2 x hx y hy hlow hup

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is O-regularly varying on $[x_0, \infty)$
($x_0 \ge 0$) if $f(x) \ge 0$ for all $x \ge x_0$ and there exist constants $0 < A \le 1 \le B$
and $c > 1$ such that $A f(x) \le f(t) \le B f(x)$ whenever $x > x_0$, $t \ge x_0$, and
$x / c \le t \le x$. -/
def IsORegularOn (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  0 ≤ x₀ ∧ (∀ x ≥ x₀, 0 ≤ f x) ∧
    ∃ A B c : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧
      ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x

/-- Characterization of `IsORegularOn f x₀`. -/
@[simp, grind =]
lemma isORegularOn_iff {f : ℝ → ℝ} {x₀ : ℝ} :
    IsORegularOn f x₀ ↔
      0 ≤ x₀ ∧ (∀ x ≥ x₀, 0 ≤ f x) ∧
        ∃ A B c : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧
          ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x := Iff.rfl

/-- Definitional unfolding of `IsORegularOn f x₀`. -/
lemma isORegularOn_def (f : ℝ → ℝ) (x₀ : ℝ) :
    IsORegularOn f x₀ =
      (0 ≤ x₀ ∧ (∀ x ≥ x₀, 0 ≤ f x) ∧
        ∃ A B c : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧
          ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x) := rfl

/-- Domain lower endpoint $x_0$ of `IsORegularOn f x₀` is nonnegative. -/
lemma IsORegularOn.x₀_nonneg {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀) : 0 ≤ x₀ := hf.1

/-- Nonnegativity on $[x_0, \infty)$ for `IsORegularOn f x₀`. -/
lemma IsORegularOn.nonneg {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀)
    {x : ℝ} (hx : x₀ ≤ x) : 0 ≤ f x := hf.2.1 x hx

/-- Extraction of window constants $(A, B, c)$ from `IsORegularOn f x₀`. -/
lemma IsORegularOn.exists_window {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀) :
    ∃ A B c : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ 1 < c ∧
      ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x := hf.2.2

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is O-regularly varying at $+\infty$ if $f(x) > 0$
eventually as $x \to +\infty$ and $f$ satisfies `IsORegularOn f x₀` for some $x_0 > 0$. -/
def IsORegular (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < f x) ∧ ∃ x₀ > 0, IsORegularOn f x₀

/-- Characterization of `IsORegular f`. -/
@[simp, grind =]
lemma isORegular_iff {f : ℝ → ℝ} :
    IsORegular f ↔ (∀ᶠ x in atTop, 0 < f x) ∧ ∃ x₀ > 0, IsORegularOn f x₀ := Iff.rfl

/-- Definitional unfolding of `IsORegular f`. -/
lemma isORegular_def (f : ℝ → ℝ) :
    IsORegular f = ((∀ᶠ x in atTop, 0 < f x) ∧ ∃ x₀ > 0, IsORegularOn f x₀) := rfl

/-- An O-regularly varying function at $+\infty$ is eventually strictly positive. -/
lemma IsORegular.eventually_pos {f : ℝ → ℝ} (hf : IsORegular f) :
    ∀ᶠ x in atTop, 0 < f x := hf.1

/-- An O-regularly varying function at $+\infty$ is O-regularly varying on $[x_0, \infty)$ for
some $x_0 > 0$. -/
lemma IsORegular.exists_isORegularOn {f : ℝ → ℝ} (hf : IsORegular f) :
    ∃ x₀ > 0, IsORegularOn f x₀ := hf.2

/-! ### 2. Window Shrinking, Squaring, Stretching, and Domain Monotonicity -/

/-- Monotonicity of $S(A, B, c)$ in the window ratio: $1 < c \le d$ implies
$S(A, B, d) \subseteq S(A, B, c)$. -/
theorem isORegularWindow_mono_c {f : ℝ → ℝ} {A B c d : ℝ} (hc : 1 < c) (hcd : c ≤ d)
    (hf : IsORegularWindow f A B d) : IsORegularWindow f A B c := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hc, hf.2.2.2.2.1, fun x hx y hy hxy hyx ↦ ?_⟩
  have hxd : x / d ≤ y :=
    (div_le_div_of_nonneg_left hx (zero_lt_one.trans hc) hcd).trans hxy
  exact hf.2.2.2.2.2 x hx y hy hxd hyx

/-- Set-inclusion form of `isORegularWindow_mono_c`. -/
theorem oRegularWindowSet_mono_c {A B c d : ℝ} (hc : 1 < c) (hcd : c ≤ d) :
    oRegularWindowSet A B d ⊆ oRegularWindowSet A B c :=
  fun _ hf ↦ isORegularWindow_mono_c hc hcd hf

/-- Window squaring: $S(A, B, c) \subseteq S(A^2, B^2, c^2)$. -/
theorem isORegularWindow_square {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c) :
    IsORegularWindow f (A ^ 2) (B ^ 2) (c ^ 2) := by
  rcases hf with ⟨hA, hA1, h1B, hc, hnn, hbd⟩
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hA2_le : A ^ 2 ≤ 1 := by nlinarith
  have h1B2 : 1 ≤ B ^ 2 := by nlinarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  refine ⟨hA2, hA2_le, h1B2, hc2, hnn, fun x hx y hy hlow hup ↦ ?_⟩
  by_cases hxc : x / c ≤ y
  · have hxy := hbd x hx y hy hxc hup
    have hfx := hnn x hx
    have hA2_A : A ^ 2 ≤ A := by nlinarith
    have hB_B2 : B ≤ B ^ 2 := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hA2_A hfx).trans hxy.1,
      hxy.2.trans (mul_le_mul_of_nonneg_right hB_B2 hfx)⟩
  · have hy_lt : y < x / c := lt_of_not_ge hxc
    have hxc_nn : 0 ≤ x / c := div_nonneg hx (zero_lt_one.trans hc).le
    have hc_pos : 0 < c := zero_lt_one.trans hc
    have h1 := hbd x hx (x / c) hxc_nn le_rfl (div_le_self hx hc.le)
    have hxc2 : (x / c) / c = x / c ^ 2 := by rw [div_div, sq]
    have h2 := hbd (x / c) hxc_nn y hy (hxc2.symm ▸ hlow) hy_lt.le
    exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩

/-- Set-inclusion form of `isORegularWindow_square`. -/
theorem oRegularWindowSet_square (A B c : ℝ) :
    oRegularWindowSet A B c ⊆ oRegularWindowSet (A ^ 2) (B ^ 2) (c ^ 2) :=
  fun _ hf ↦ isORegularWindow_square hf

/-- Iterated window squaring: $S(A, B, c) \subseteq S(A^{2^n}, B^{2^n}, c^{2^n})$ for every
$n \in \mathbb{N}$. -/
theorem isORegularWindow_pow_two_pow {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c)
    (n : ℕ) : IsORegularWindow f (A ^ (2 ^ n)) (B ^ (2 ^ n)) (c ^ (2 ^ n)) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    simpa only [pow_succ, pow_mul] using isORegularWindow_square ih

/-- Set-inclusion form of `isORegularWindow_pow_two_pow`. -/
theorem oRegularWindowSet_pow_two_pow (A B c : ℝ) (n : ℕ) :
    oRegularWindowSet A B c ⊆ oRegularWindowSet (A ^ (2 ^ n)) (B ^ (2 ^ n)) (c ^ (2 ^ n)) :=
  fun _ hf ↦ isORegularWindow_pow_two_pow hf n

/-- Window stretching: any $f \in S(A, B, c)$ belongs to $S(A', B', d)$ for any prescribed
window ratio $d > 1$. -/
theorem IsORegularWindow.exists_bounds_for_c {f : ℝ → ℝ} {A B c d : ℝ}
    (hf : IsORegularWindow f A B c) (hd : 1 < d) :
    ∃ A' B' : ℝ, IsORegularWindow f A' B' d := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt d hf.one_lt_c
  have hk2 : d ≤ c ^ (2 ^ k) := hk.le.trans (pow_le_pow_right₀ hf.one_lt_c.le k.lt_two_pow_self.le)
  exact ⟨A ^ (2 ^ k), B ^ (2 ^ k),
    isORegularWindow_mono_c hd hk2 (isORegularWindow_pow_two_pow hf k)⟩

/-- Every function in $S(A, B, c)$ is O-regularly varying on $[0, \infty)$. -/
theorem IsORegularWindow.isORegularOn {f : ℝ → ℝ} {A B c : ℝ} (hf : IsORegularWindow f A B c) :
    IsORegularOn f 0 :=
  ⟨le_rfl, hf.2.2.2.2.1, A, B, c, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
    fun x hx t ht hlow hup ↦ hf.2.2.2.2.2 x hx.le t ht hlow hup⟩

private lemma isORegularOn_window_mono_c {f : ℝ → ℝ} {x₀ A B c d : ℝ}
    (hc : 1 < c) (hcd : c ≤ d) (hx₀ : 0 ≤ x₀)
    (hbd : ∀ x > x₀, ∀ t ≥ x₀, x / d ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x) :
    ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x :=
  fun x hx t ht hlow hup ↦
    hbd x hx t ht ((div_le_div_of_nonneg_left (hx₀.trans hx.le) (zero_lt_one.trans hc) hcd).trans
      hlow) hup

private lemma isORegularOn_window_square {f : ℝ → ℝ} {x₀ A B c : ℝ}
    (hx₀ : 0 ≤ x₀) (hnn : ∀ x ≥ x₀, 0 ≤ f x)
    (hA : 0 < A) (hA1 : A ≤ 1) (h1B : 1 ≤ B) (hc : 1 < c)
    (hbd : ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x) :
    ∀ x > x₀, ∀ t ≥ x₀, x / c ^ 2 ≤ t → t ≤ x → A ^ 2 * f x ≤ f t ∧ f t ≤ B ^ 2 * f x := by
  intro x hx t ht hlow hup
  by_cases hxc : x / c ≤ t
  · have hxt := hbd x hx t ht hxc hup
    have hfx := hnn x hx.le
    have hA2_A : A ^ 2 ≤ A := by nlinarith
    have hB_B2 : B ≤ B ^ 2 := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hA2_A hfx).trans hxt.1,
      hxt.2.trans (mul_le_mul_of_nonneg_right hB_B2 hfx)⟩
  · have htc : t < x / c := lt_of_not_ge hxc
    have hxc_gt : x₀ < x / c := ht.trans_lt htc
    have hxc_le : x / c ≤ x := div_le_self (hx₀.trans hx.le) hc.le
    have h1 := hbd x hx (x / c) hxc_gt.le le_rfl hxc_le
    have hxc2 : (x / c) / c = x / c ^ 2 := by rw [div_div, sq]
    have h2 := hbd (x / c) hxc_gt t ht (hxc2.symm ▸ hlow) htc.le
    exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩

private lemma isORegularOn_window_pow_two_pow {f : ℝ → ℝ} {x₀ A B c : ℝ}
    (hx₀ : 0 ≤ x₀) (hnn : ∀ x ≥ x₀, 0 ≤ f x)
    (hA : 0 < A) (hA1 : A ≤ 1) (h1B : 1 ≤ B) (hc : 1 < c)
    (hbd : ∀ x > x₀, ∀ t ≥ x₀, x / c ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x) (n : ℕ) :
    0 < A ^ (2 ^ n) ∧ A ^ (2 ^ n) ≤ 1 ∧ 1 ≤ B ^ (2 ^ n) ∧ 1 < c ^ (2 ^ n) ∧
      ∀ x > x₀, ∀ t ≥ x₀, x / c ^ (2 ^ n) ≤ t → t ≤ x →
        A ^ (2 ^ n) * f x ≤ f t ∧ f t ≤ B ^ (2 ^ n) * f x := by
  induction n with
  | zero => simpa using ⟨hA, hA1, h1B, hc, hbd⟩
  | succ n ih =>
    rcases ih with ⟨hAn, hAn1, h1Bn, hcn, hbdn⟩
    have hAn2 : 0 < A ^ (2 ^ (n + 1)) := by rw [pow_succ, pow_mul]; exact sq_pos_of_pos hAn
    have hAn2_le : A ^ (2 ^ (n + 1)) ≤ 1 := by rw [pow_succ, pow_mul]; nlinarith
    have h1Bn2 : 1 ≤ B ^ (2 ^ (n + 1)) := by rw [pow_succ, pow_mul]; nlinarith
    have hcn2 : 1 < c ^ (2 ^ (n + 1)) := by rw [pow_succ, pow_mul]; nlinarith
    refine ⟨hAn2, hAn2_le, h1Bn2, hcn2, ?_⟩
    simpa only [pow_succ, pow_mul] using
      isORegularOn_window_square hx₀ hnn hAn hAn1 h1Bn hcn hbdn

/-- Window stretching for `IsORegularOn`: if $f$ is O-regularly varying on $[x_0, \infty)$, then
for every $d > 1$ there exist $0 < A \le 1 \le B$ satisfying the window inequality on
$[x_0, \infty)$ with ratio $d$. -/
theorem IsORegularOn.exists_bounds_for_c {f : ℝ → ℝ} {x₀ d : ℝ} (hf : IsORegularOn f x₀)
    (hd : 1 < d) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧
      ∀ x > x₀, ∀ t ≥ x₀, x / d ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x := by
  rcases hf with ⟨hx₀, hnn, A, B, c, hA, hA1, h1B, hc, hbd⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt d hc
  have hk2 : d ≤ c ^ (2 ^ k) := hk.le.trans (pow_le_pow_right₀ hc.le k.lt_two_pow_self.le)
  obtain ⟨hAk, hAk1, h1Bk, _, hbd_k⟩ :=
    isORegularOn_window_pow_two_pow hx₀ hnn hA hA1 h1B hc hbd k
  exact ⟨A ^ (2 ^ k), B ^ (2 ^ k), hAk, hAk1, h1Bk,
    isORegularOn_window_mono_c hd hk2 hx₀ hbd_k⟩

/-- Domain monotonicity for `IsORegularOn`: if $x_0 \le x_1$ and $f$ is O-regularly varying on
$[x_0, \infty)$, then $f$ is O-regularly varying on $[x_1, \infty)$. -/
theorem IsORegularOn.mono_domain {f : ℝ → ℝ} {x₀ x₁ : ℝ} (hf : IsORegularOn f x₀)
    (hx : x₀ ≤ x₁) : IsORegularOn f x₁ := by
  rcases hf with ⟨hx₀, hnn, A, B, c, hA, hA1, h1B, hc, hbd⟩
  exact ⟨hx₀.trans hx, fun x hx₁ ↦ hnn x (hx.trans hx₁), A, B, c, hA, hA1, h1B, hc,
    fun x hx₁ t ht₁ hlow hup ↦ hbd x (hx.trans_lt hx₁) t (hx.trans ht₁) hlow hup⟩

/-- Congruence on $[x_0, \infty)$ for `IsORegularOn`. -/
theorem IsORegularOn.congr_on {f g : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀)
    (heq : ∀ x ≥ x₀, f x = g x) : IsORegularOn g x₀ := by
  rcases hf with ⟨hx₀, hnn, A, B, c, hA, hA1, h1B, hc, hbd⟩
  refine ⟨hx₀, fun x hx ↦ heq x hx ▸ hnn x hx, A, B, c, hA, hA1, h1B, hc,
    fun x hx t ht hlow hup ↦ ?_⟩
  rw [← heq x hx.le, ← heq t ht]
  exact hbd x hx t ht hlow hup

/-- Eventual-equality invariance for `IsORegularOn`: if $f$ is O-regularly varying on
$[x_0, \infty)$ and $f = g$ eventually as $x \to +\infty$, then $g$ is O-regularly varying on
$[x_1, \infty)$ for some $x_1 \ge x_0$. -/
theorem IsORegularOn.congr_eventuallyEq {f g : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀)
    (heq : f =ᶠ[atTop] g) : ∃ x₁ ≥ x₀, IsORegularOn g x₁ := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp heq
  exact ⟨max x₀ X, le_max_left _ _,
    (hf.mono_domain (le_max_left x₀ X)).congr_on fun x hx ↦ hX x ((le_max_right x₀ X).trans hx)⟩

/-- Eventual-equality invariance for `IsORegular`. -/
theorem IsORegular.congr_eventuallyEq {f g : ℝ → ℝ} (hf : IsORegular f)
    (heq : f =ᶠ[atTop] g) : IsORegular g := by
  rcases hf with ⟨hf_pos, x₀, hx₀, hf_on⟩
  obtain ⟨x₁, hx₀₁, hg_on⟩ := hf_on.congr_eventuallyEq heq
  exact ⟨hf_pos.mp (heq.mono fun _ h hpos ↦ h ▸ hpos), x₁, hx₀.trans_le hx₀₁, hg_on⟩

/-- Common-constants lemma: if $f$ and $g$ are both O-regularly varying on $[x_0, \infty)$ and
$c_0 > 1$, then there exist common constants $0 < A \le 1 \le B$ valid for both $f$ and $g$ on
$[x_0, \infty)$ with window ratio $c_0$. -/
theorem exists_common_isORegularOn_bounds {f g : ℝ → ℝ} {x₀ c₀ : ℝ}
    (hf : IsORegularOn f x₀) (hg : IsORegularOn g x₀) (hc₀ : 1 < c₀) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧
      (∀ x > x₀, ∀ t ≥ x₀, x / c₀ ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x) ∧
      (∀ x > x₀, ∀ t ≥ x₀, x / c₀ ≤ t → t ≤ x → A * g x ≤ g t ∧ g t ≤ B * g x) := by
  obtain ⟨A₁, B₁, hA₁, hA₁1, h1B₁, hf_bd⟩ := hf.exists_bounds_for_c hc₀
  obtain ⟨A₂, B₂, hA₂, _, h1B₂, hg_bd⟩ := hg.exists_bounds_for_c hc₀
  refine ⟨min A₁ A₂, max B₁ B₂, lt_min hA₁ hA₂, (min_le_left A₁ A₂).trans hA₁1,
    h1B₁.trans (le_max_left B₁ B₂), fun x hx t ht hlow hup ↦ ?_,
    fun x hx t ht hlow hup ↦ ?_⟩
  · have h := hf_bd x hx t ht hlow hup
    have hfx := hf.nonneg hx.le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left A₁ A₂) hfx).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) hfx)⟩
  · have h := hg_bd x hx t ht hlow hup
    have hgx := hg.nonneg hx.le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right A₁ A₂) hgx).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) hgx)⟩

/-! ### 3. Positivity Dichotomy, Compact Bounds, and Interval Integrability -/

private lemma IsORegularOn.eq_zero_of_eq_zero_of_gt {f : ℝ → ℝ} {x₀ u v : ℝ}
    (hf : IsORegularOn f x₀) (hu : x₀ < u) (hv : x₀ < v) (hfu : f u = 0) : f v = 0 := by
  have hu0 : 0 < u := hf.x₀_nonneg.trans_lt hu
  have hv0 : 0 < v := hf.x₀_nonneg.trans_lt hv
  let d : ℝ := max 2 (max (u / v) (v / u))
  have hd : 1 < d := one_lt_two.trans_le (le_max_left _ _)
  have hd_pos : 0 < d := zero_lt_one.trans hd
  obtain ⟨A, B, hA, _, _, hbd⟩ := hf.exists_bounds_for_c hd
  rcases le_total v u with hvu | huv
  · have huv_d : u / d ≤ v := (div_le_iff₀ hd_pos).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hv0).mp ((le_max_left _ _).trans (le_max_right _ _)))
    have h := hbd u hu v hv.le huv_d hvu
    simp only [hfu, mul_zero] at h
    exact le_antisymm h.2 (hf.nonneg hv.le)
  · have hvu_d : v / d ≤ u := (div_le_iff₀ hd_pos).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hu0).mp ((le_max_right _ _).trans (le_max_right _ _)))
    have h := hbd v hv u hu.le hvu_d huv
    have hprod : A * f v = 0 := le_antisymm (hfu ▸ h.1) (mul_nonneg hA.le (hf.nonneg hv.le))
    exact (mul_eq_zero.mp hprod).resolve_left hA.ne'

/-- Positivity/zero dichotomy on $(x_0, \infty)$ for any $f$ satisfying `IsORegularOn f x₀`
($x_0 \ge 0$): either $f(x) > 0$ for all $x > x_0$, or $f(x) = 0$ for all $x > x_0$. -/
theorem IsORegularOn.pos_or_eq_zero_of_gt {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀) :
    (∀ x > x₀, 0 < f x) ∨ (∀ x > x₀, f x = 0) := by
  by_cases hpos : ∀ x > x₀, 0 < f x
  · exact Or.inl hpos
  · push Not at hpos
    obtain ⟨u, hu, hfu⟩ := hpos
    have hfu0 : f u = 0 := le_antisymm hfu (hf.nonneg hu.le)
    exact Or.inr fun x hx ↦ hf.eq_zero_of_eq_zero_of_gt hu hx hfu0

/-- Positivity/zero dichotomy on $[x_0, \infty)$ when $x_0 > 0$: either $f(x) > 0$ for all
$x \ge x_0$, or $f(x) = 0$ for all $x \ge x_0$. -/
theorem IsORegularOn.pos_or_eq_zero_of_ge {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀)
    (hx₀ : 0 < x₀) : (∀ x ≥ x₀, 0 < f x) ∨ (∀ x ≥ x₀, f x = 0) := by
  obtain ⟨A, B, c, hA, _, _, hc, hbd⟩ := hf.exists_window
  have hcx₀ : x₀ < c * x₀ := lt_mul_of_one_lt_left hx₀ hc
  have hdiv : c * x₀ / c = x₀ := mul_div_cancel_left₀ x₀ (zero_lt_one.trans hc).ne'
  have hstep := hbd (c * x₀) hcx₀ x₀ le_rfl hdiv.le hcx₀.le
  rcases hf.pos_or_eq_zero_of_gt with hpos | hzero
  · refine Or.inl fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hgt
    · exact (mul_pos hA (hpos (c * x₀) hcx₀)).trans_le hstep.1
    · exact hpos x hgt
  · refine Or.inr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hgt
    · have h0 : f (c * x₀) = 0 := hzero (c * x₀) hcx₀
      simp only [h0, mul_zero] at hstep
      exact le_antisymm hstep.2 (hf.nonneg le_rfl)
    · exact hzero x hgt

private lemma IsORegularOn.exists_Icc_mul_bounds {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hf : IsORegularOn f x₀) (ha : x₀ ≤ a) (ha0 : 0 < a) (hab : a ≤ b) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ ∀ x ∈ Icc a b, A * f b ≤ f x ∧ f x ≤ B * f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨1, 1, zero_lt_one, le_rfl, le_rfl, fun x hx ↦ ?_⟩
    rw [Icc_self, mem_singleton_iff] at hx
    subst hx
    simp
  · let d : ℝ := max 2 (b / a)
    have hd : 1 < d := one_lt_two.trans_le (le_max_left _ _)
    have hd_pos : 0 < d := zero_lt_one.trans hd
    obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := hf.exists_bounds_for_c hd
    refine ⟨A, B, hA, hA1, h1B, fun x hx ↦ ?_⟩
    have hda : b / d ≤ a := (div_le_iff₀ hd_pos).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ ha0).mp (le_max_right 2 (b / a)))
    exact hbd b (ha.trans_lt hlt) x (ha.trans hx.1) (hda.trans hx.1) hx.2

/-- Two-sided positive bounds on $[a, b]$ when $x_0 < a \le b$ and $f > 0$ on $(x_0, \infty)$. -/
theorem IsORegularOn.exists_bounds_Icc_of_gt {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hf : IsORegularOn f x₀) (hpos : ∀ x > x₀, 0 < f x) (ha : x₀ < a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M := by
  have ha0 : 0 < a := hf.x₀_nonneg.trans_lt ha
  obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := hf.exists_Icc_mul_bounds ha.le ha0 hab
  have hfb : 0 < f b := hpos b (ha.trans_le hab)
  exact ⟨A * f b, B * f b, mul_pos hA hfb,
    mul_le_mul_of_nonneg_right (hA1.trans h1B) hfb.le, hbd⟩

/-- Two-sided positive bounds on $[a, b]$ when $0 < x_0 \le a \le b$ and $f > 0$ on
$[x_0, \infty)$. -/
theorem IsORegularOn.exists_bounds_Icc_of_pos {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hf : IsORegularOn f x₀) (hpos : ∀ x ≥ x₀, 0 < f x) (hx₀ : 0 < x₀)
    (ha : x₀ ≤ a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M := by
  have ha0 : 0 < a := hx₀.trans_le ha
  obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := hf.exists_Icc_mul_bounds ha ha0 hab
  have hfb : 0 < f b := hpos b (ha.trans hab)
  exact ⟨A * f b, B * f b, mul_pos hA hfb,
    mul_le_mul_of_nonneg_right (hA1.trans h1B) hfb.le, hbd⟩

/-- Upper boundedness on $[a, b]$ without strict positivity whenever $x_0 \le a$ and $0 < a$
(covering both $x_0 < a$ and $0 < x_0 \le a$). -/
theorem IsORegularOn.bddAbove_Icc {f : ℝ → ℝ} {x₀ a b : ℝ} (hf : IsORegularOn f x₀)
    (ha : x₀ ≤ a) (ha0 : 0 < a) : BddAbove (f '' Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨_, B, _, _, _, hbd⟩ := hf.exists_Icc_mul_bounds ha ha0 hab
    refine ⟨B * f b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hbd x hx).2
  · rw [Icc_eq_empty hab, image_empty]
    exact bddAbove_empty

/-- Lebesgue interval integrability of $t \mapsto t^q f(t)$ on $[a, b]$ for any $q \in \mathbb{R}$
when $f$ is O-regularly varying on $[x_0, \infty)$, `AEStronglyMeasurable` on `uIoc a b`,
$x_0 \le a$, $0 < a$, and $a \le b$. -/
theorem IsORegularOn.intervalIntegrable_rpow_mul {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hf : IsORegularOn f x₀) (hmeas : AEStronglyMeasurable f (volume.restrict (uIoc a b)))
    (ha : x₀ ≤ a) (ha0 : 0 < a) (hab : a ≤ b) (q : ℝ) :
    IntervalIntegrable (fun t ↦ t ^ q * f t) volume a b := by
  obtain ⟨M, hM⟩ := hf.bddAbove_Icc ha ha0
  let M' : ℝ := max M 0
  let C : ℝ := max (a ^ q) (b ^ q) * M'
  have hpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ q) (volume.restrict (uIoc a b)) :=
    (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ uIoc a b) ↦ by
      rw [uIoc_of_le hab] at ht
      exact Or.inl (ha0.trans ht.1).ne').aestronglyMeasurable measurableSet_uIoc
  refine (intervalIntegrable_const (c := C)).mono_fun' (hpow_meas.mul hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hab] at ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have ht0 : 0 < t := ha0.trans ht.1
  have hft_nn : 0 ≤ f t := hf.nonneg (ha.trans ht.1.le)
  have hft_le : f t ≤ M' := (hM (mem_image_of_mem f ht_Icc)).trans (le_max_left M 0)
  have hpow_le : t ^ q ≤ max (a ^ q) (b ^ q) := by
    rcases le_or_gt 0 q with hq | hq
    · exact (Real.rpow_le_rpow ht0.le ht.2 hq).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha0 ht.1.le hq.le).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le q) hft_nn)]
  exact mul_le_mul hpow_le hft_le hft_nn (le_trans (Real.rpow_nonneg ha0.le q) (le_max_left _ _))

/-! ### 4. Connection to Regular Variation and Concrete Benchmarks -/

/-- Every Borel measurable regularly varying function at $+\infty$ is O-regularly varying at
$+\infty$, proved via Karamata's Uniform Convergence Theorem on $[1/2, 1]$. -/
theorem IsRegularlyVarying.isORegular {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ)
    (hmeas : Measurable f) : IsORegular f := by
  refine ⟨hf.eventually_pos, ?_⟩
  have h_unif := hf.tendstoUniformlyOn_div hmeas (by norm_num : (0 : ℝ) < 1 / 2) (b := 1)
  let m₀ : ℝ := min ((1 / 2 : ℝ) ^ ρ) 1
  let M₀ : ℝ := max ((1 / 2 : ℝ) ^ ρ) 1
  have hm₀_pos : 0 < m₀ := lt_min (Real.rpow_pos_of_pos (by norm_num) ρ) zero_lt_one
  have hm₀_le : m₀ ≤ 1 := min_le_right _ _
  have h1_le_M₀ : 1 ≤ M₀ := le_max_right _ _
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp h_unif) (m₀ / 2) (half_pos hm₀_pos))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hf.eventually_pos
  let x₀ : ℝ := max 1 (max X₀ X₁)
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨x₀, hx₀_pos, hx₀_pos.le,
    fun x hx ↦ (hX₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)).le,
    m₀ / 2, M₀ + m₀ / 2, 2, half_pos hm₀_pos, by linarith, by linarith, one_lt_two,
    fun x hx t ht hlow hup ↦ ?_⟩
  have hx_pos : 0 < x := hx₀_pos.trans hx
  have hx_X₀ : X₀ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx.le
  have hx_X₁ : X₁ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx.le
  have hfx_pos : 0 < f x := hX₀ x hx_X₀
  let u : ℝ := t / x
  have hu_mem : u ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hx_pos).mpr (by linarith), (div_le_one hx_pos).mpr hup⟩
  have hu_rpow : m₀ ≤ u ^ ρ ∧ u ^ ρ ≤ M₀ := by
    rcases le_or_gt 0 ρ with hρ | hρ
    · refine ⟨(min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hu_mem.1 hρ), ?_⟩
      exact (Real.rpow_le_one (by linarith [hu_mem.1]) hu_mem.2 hρ).trans h1_le_M₀
    · refine ⟨hm₀_le.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (by linarith [hu_mem.1]) hu_mem.2 hρ.le), ?_⟩
      exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu_mem.1 hρ.le).trans (le_max_left _ _)
  have hdist := hX₁ x hx_X₁ u hu_mem
  rw [Real.dist_eq, abs_sub_lt_iff, div_mul_cancel₀ t hx_pos.ne'] at hdist
  have hdiv_low : m₀ / 2 ≤ f t / f x := by linarith [hu_rpow.1, hdist.2]
  have hdiv_up : f t / f x ≤ M₀ + m₀ / 2 := by linarith [hu_rpow.2, hdist.1]
  exact ⟨(le_div_iff₀ hfx_pos).mp hdiv_low, (div_le_iff₀ hfx_pos).mp hdiv_up⟩

/-- Every nonnegative constant function belongs to $S(1, 1, c)$ for every $c > 1$. -/
theorem isORegularWindow_const {a c : ℝ} (ha : 0 ≤ a) (hc : 1 < c) :
    IsORegularWindow (fun _ ↦ a) 1 1 c :=
  ⟨zero_lt_one, le_rfl, le_rfl, hc, fun _ _ ↦ ha,
    fun _ _ _ _ _ _ ↦ ⟨by rw [one_mul], by rw [one_mul]⟩⟩

/-- For every $\rho \in \mathbb{R}$ and $x_0 \ge 0$, the power function $x \mapsto x^\rho$ is
O-regularly varying on $[x_0, \infty)$. -/
theorem isORegularOn_rpow (ρ : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    IsORegularOn (fun x : ℝ ↦ x ^ ρ) x₀ := by
  let A : ℝ := min ((1 / 2 : ℝ) ^ ρ) 1
  let B : ℝ := max ((1 / 2 : ℝ) ^ ρ) 1
  have hA : 0 < A := lt_min (Real.rpow_pos_of_pos (by norm_num) ρ) zero_lt_one
  refine ⟨hx₀, fun x hx ↦ Real.rpow_nonneg (hx₀.trans hx) ρ,
    A, B, 2, hA, min_le_right _ _, le_max_right _ _, one_lt_two, fun x hx t ht hlow hup ↦ ?_⟩
  have hx_pos : 0 < x := hx₀.trans_lt hx
  have hhalf_pos : 0 < x / 2 := half_pos hx_pos
  have ht_pos : 0 < t := hhalf_pos.trans_le hlow
  have hhalf_pow : (x / 2) ^ ρ = (1 / 2 : ℝ) ^ ρ * x ^ ρ := by
    rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hx_pos.le]
  rcases le_or_gt 0 ρ with hρ | hρ
  · have h1 : (x / 2) ^ ρ ≤ t ^ ρ := Real.rpow_le_rpow hhalf_pos.le hlow hρ
    have h2 : t ^ ρ ≤ x ^ ρ := Real.rpow_le_rpow ht_pos.le hup hρ
    have hA_le : A * x ^ ρ ≤ (1 / 2 : ℝ) ^ ρ * x ^ ρ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx_pos.le ρ)
    have hB_ge : x ^ ρ ≤ B * x ^ ρ :=
      le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le ρ) (le_max_right _ _)
    exact ⟨hA_le.trans (hhalf_pow ▸ h1), h2.trans hB_ge⟩
  · have h1 : x ^ ρ ≤ t ^ ρ := Real.rpow_le_rpow_of_nonpos ht_pos hup hρ.le
    have h2 : t ^ ρ ≤ (x / 2) ^ ρ := Real.rpow_le_rpow_of_nonpos hhalf_pos hlow hρ.le
    have hA_le : A * x ^ ρ ≤ x ^ ρ :=
      mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le ρ) (min_le_right _ _)
    have hB_ge : (1 / 2 : ℝ) ^ ρ * x ^ ρ ≤ B * x ^ ρ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le ρ)
    exact ⟨hA_le.trans h1, h2.trans (hhalf_pow.symm ▸ hB_ge)⟩

/-- For every $\rho \in \mathbb{R}$, the power function $x \mapsto x^\rho$ is O-regularly varying
at $+\infty$. -/
theorem isORegular_rpow (ρ : ℝ) : IsORegular (fun x : ℝ ↦ x ^ ρ) :=
  ⟨(eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_pos_of_pos hx ρ,
    1, zero_lt_one, isORegularOn_rpow ρ zero_le_one⟩

/-- The natural logarithm $x \mapsto \log x$ is O-regularly varying at $+\infty$. -/
theorem isORegular_log : IsORegular Real.log :=
  isSlowlyVarying_log.isRegularlyVarying.isORegular Real.measurable_log

/-- The exponential function $x \mapsto \mathrm{e}^x$ is not O-regularly varying at $+\infty$. -/
theorem not_isORegular_exp : ¬ IsORegular Real.exp := by
  rintro ⟨_, x₀, hx₀, hf_on⟩
  obtain ⟨A, B, hA, _, _, hbd⟩ := hf_on.exists_bounds_for_c one_lt_two
  let y : ℝ := max x₀ (|Real.log A| + 1)
  have hy_x₀ : x₀ ≤ y := le_max_left _ _
  have hy_gt : -Real.log A < y := by
    have : -Real.log A ≤ |Real.log A| := neg_le_abs (Real.log A)
    linarith [le_max_right x₀ (|Real.log A| + 1)]
  have h2y_gt : x₀ < 2 * y := by linarith
  have hstep := (hbd (2 * y) h2y_gt y hy_x₀ (by linarith) (by linarith)).1
  have hAy : 1 < A * Real.exp y := by
    have hexp : A⁻¹ < Real.exp y := by
      rw [← Real.exp_log hA, ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr hy_gt
    exact (inv_lt_iff_one_lt_mul₀' hA).mp hexp
  have h2y : Real.exp (2 * y) = Real.exp y * Real.exp y := by
    rw [two_mul, Real.exp_add]
  nlinarith [Real.exp_pos y]

/-- Non-vacuity witness for `IsORegular`. -/
theorem exists_isORegular : ∃ f : ℝ → ℝ, IsORegular f := ⟨Real.log, isORegular_log⟩

/-- Non-tautology witness for `IsORegular`. -/
theorem exists_not_isORegular : ∃ f : ℝ → ℝ, ¬ IsORegular f :=
  ⟨Real.exp, not_isORegular_exp⟩

/-- Explicit boundary-vanishing witness: `id` belongs to $S(1/2, 1, 2)$ on $[0, \infty)$. -/
theorem isORegularWindow_id_zero : IsORegularWindow id (1 / 2) 1 2 :=
  ⟨by norm_num, by norm_num, le_rfl, one_lt_two, fun _ hx ↦ hx,
    fun _ _ _ _ hlow hup ↦ ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

/-- Explicit boundary-vanishing witness: `id` is O-regularly varying on $[0, \infty)$. -/
theorem isORegularOn_id_zero : IsORegularOn id 0 := isORegularWindow_id_zero.isORegularOn

/-- Sharpness witness for `IsORegularOn.pos_or_eq_zero_of_ge`: at $x_0 = 0$, a function in
`IsORegularOn f 0` can vanish at $0$ while taking value $1$ at $1$. -/
theorem exists_isORegularOn_zero_vanishing :
    ∃ f : ℝ → ℝ, IsORegularOn f 0 ∧ f 0 = 0 ∧ f 1 = 1 :=
  ⟨id, isORegularOn_id_zero, rfl, rfl⟩

end Asymptotics
