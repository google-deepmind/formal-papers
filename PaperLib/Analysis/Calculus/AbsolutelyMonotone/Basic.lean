module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import all Mathlib.Analysis.Calculus.AbsolutelyMonotone
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Absolutely Monotone Functions: Characterizations, Monotonicity, and Algebraic Closure

This module develops the foundational calculus and algebraic closure properties of Mathlib's
`AbsolutelyMonotoneOn` predicate (`Mathlib.Analysis.Calculus.AbsolutelyMonotone`), bridging it with
`TauCeti.CompletelyMonotoneOn` under reflection and establishing restriction, congruence,
open-neighborhood and open-set derivative characterizations, monotonicity and convexity on convex
domains, semiring/power/differential closure, and absolute monotonicity of polynomials with
nonnegative real coefficients on subsets of `[0, ∞)`.

## Main results

* Reflection duality and open-set characterization:
  `PaperLib.absolutelyMonotoneOn_iff_completelyMonotoneOn_comp_neg`,
  `PaperLib.AbsolutelyMonotoneOn.completelyMonotoneOn_comp_neg`, and
  `PaperLib.absolutelyMonotoneOn_iff_contDiffOn_and_iteratedDeriv_nonneg`.
* Restriction, congruence, nonnegativity, monotonicity, and convexity:
  `PaperLib.AbsolutelyMonotoneOn.empty`, `PaperLib.AbsolutelyMonotoneOn.mono`,
  `PaperLib.AbsolutelyMonotoneOn.of_contDiffOn_isOpen`, `PaperLib.AbsolutelyMonotoneOn.congr`,
  `PaperLib.AbsolutelyMonotoneOn.nonneg`, `PaperLib.AbsolutelyMonotoneOn.iteratedDeriv_nonneg`,
  `PaperLib.AbsolutelyMonotoneOn.iteratedDeriv_nonneg_Ioo`,
  `PaperLib.AbsolutelyMonotoneOn.derivWithin_nonneg`, `PaperLib.AbsolutelyMonotoneOn.deriv_nonneg`,
  `PaperLib.AbsolutelyMonotoneOn.monotoneOn_iteratedDeriv`,
  `PaperLib.AbsolutelyMonotoneOn.monotoneOn_iteratedDeriv_Ioo`,
  `PaperLib.AbsolutelyMonotoneOn.monotoneOn`, `PaperLib.AbsolutelyMonotoneOn.monotoneOn_Ioo`,
  `PaperLib.AbsolutelyMonotoneOn.monotoneOn_Ico`, and `PaperLib.AbsolutelyMonotoneOn.convexOn`.
* Algebraic, differential, and nonnegative-polynomial closure:
  `PaperLib.AbsolutelyMonotoneOn.const`, `PaperLib.AbsolutelyMonotoneOn.id_of_subset_Ici`,
  `PaperLib.AbsolutelyMonotoneOn.id_Ici`, `PaperLib.AbsolutelyMonotoneOn.finset_sum`,
  `PaperLib.AbsolutelyMonotoneOn.mul`, `PaperLib.AbsolutelyMonotoneOn.mul_of_isOpen`,
  `PaperLib.AbsolutelyMonotoneOn.mul_Ioo`, `PaperLib.AbsolutelyMonotoneOn.finset_prod`,
  `PaperLib.AbsolutelyMonotoneOn.pow`, `PaperLib.AbsolutelyMonotoneOn.pow_of_isOpen`,
  `PaperLib.AbsolutelyMonotoneOn.iteratedDerivWithin`,
  `PaperLib.AbsolutelyMonotoneOn.iteratedDeriv`, `PaperLib.AbsolutelyMonotoneOn.deriv`, and
  `PaperLib.Polynomial.absolutelyMonotoneOn_eval_of_coeff_nonneg`.
* Positive and negative benchmark witnesses:
  `PaperLib.AbsolutelyMonotoneOn.exp`, `PaperLib.AbsolutelyMonotoneOn.inv_one_sub_Iio`,
  `PaperLib.AbsolutelyMonotoneOn.inv_one_sub_Ioo`, `PaperLib.AbsolutelyMonotoneOn.not_sub_sq_Ioo`,
  and `PaperLib.AbsolutelyMonotoneOn.not_pow_three_Ioo`.

## References

* D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series, Vol. 6,
  Princeton University Press, Princeton, NJ, 1941.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 5th ed.,
  Cambridge University Press, Cambridge, 2021.
* Oleksandr Volkov, Yurii Volkov, Nataliia Voinalovych, *Study of power series distributions
  with specified covariances*, arXiv:2511.01081 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped Pointwise

open Set
open scoped ContDiff Nat

/-! ### Reflection Duality and Open-Set Characterization -/

/-- A function `f : ℝ → ℝ` is absolutely monotone on `s` if and only if its reflection
`u ↦ f (-u)` is completely monotone on `-s`. -/
theorem absolutelyMonotoneOn_iff_completelyMonotoneOn_comp_neg {f : ℝ → ℝ} {s : Set ℝ} :
    AbsolutelyMonotoneOn f s ↔ TauCeti.CompletelyMonotoneOn (fun u ↦ f (-u)) (-s) := by
  rw [TauCeti.completelyMonotoneOn_iff_absolutelyMonotoneOn_comp_neg, neg_neg]
  simp only [neg_neg]

/-- On an open set `s ⊆ ℝ`, `f` is absolutely monotone on `s` if and only if `f` is `C^∞` on `s`
and every ordinary iterated derivative `iteratedDeriv n f` is nonnegative on `s`. -/
theorem absolutelyMonotoneOn_iff_contDiffOn_and_iteratedDeriv_nonneg {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) :
    AbsolutelyMonotoneOn f s ↔ ContDiffOn ℝ ∞ f s ∧ ∀ n : ℕ, ∀ x ∈ s, 0 ≤ iteratedDeriv n f x := by
  rw [_root_.AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs.uniqueDiffOn]
  refine and_congr_right' (forall_congr' fun n ↦ forall₂_congr fun x hx ↦ ?_)
  rw [iteratedDerivWithin_of_isOpen hs hx]

namespace AbsolutelyMonotoneOn

/-! ### Restriction, Congruence, Nonnegativity, Monotonicity, and Convexity -/

section Basic

variable {f g : ℝ → ℝ} {s t : Set ℝ}

/-- Reflection of an absolutely monotone function on `s` is completely monotone on `-s`. -/
theorem completelyMonotoneOn_comp_neg (hf : AbsolutelyMonotoneOn f s) :
    TauCeti.CompletelyMonotoneOn (fun u ↦ f (-u)) (-s) :=
  absolutelyMonotoneOn_iff_completelyMonotoneOn_comp_neg.mp hf

/-- Every function `f : ℝ → ℝ` is vacuously absolutely monotone on the empty set `∅`. -/
theorem empty (f : ℝ → ℝ) : AbsolutelyMonotoneOn f ∅ :=
  ⟨0, by simp, fun _ _ hx ↦ False.elim hx⟩

/-- Absolute monotonicity is preserved by restricting to a subset `s ⊆ t`. -/
theorem mono (hf : AbsolutelyMonotoneOn f t) (hst : s ⊆ t) : AbsolutelyMonotoneOn f s := by
  obtain ⟨p, hp, hp_nn⟩ := hf
  exact ⟨p, hp.mono hst, fun n _ hx ↦ hp_nn n (hst hx)⟩

/-- If `f` is `C^∞` on an open neighborhood `u ⊇ s` and all ordinary iterated derivatives of `f`
are nonnegative at every point of `s`, then `f` is absolutely monotone on `s` (without requiring
`UniqueDiffOn ℝ s`). -/
theorem of_contDiffOn_isOpen {u : Set ℝ} (hu : IsOpen u) (hsu : s ⊆ u) (hf : ContDiffOn ℝ ∞ f u)
    (h : ∀ n : ℕ, ∀ x ∈ s, 0 ≤ iteratedDeriv n f x) : AbsolutelyMonotoneOn f s := by
  refine ⟨ftaylorSeriesWithin ℝ f u, (hf.ftaylorSeriesWithin hu.uniqueDiffOn).mono hsu,
    fun n x hx ↦ ?_⟩
  have h1 := iteratedDerivWithin_eq_iteratedFDerivWithin (𝕜 := ℝ) (f := f) (s := u) (n := n)
    (x := x)
  change 0 ≤ iteratedFDerivWithin ℝ n f u x fun _ ↦ 1
  rw [← h1, iteratedDerivWithin_of_isOpen hu (hsu hx)]
  exact h n x hx

/-- On a uniquely differentiable set `s`, absolute monotonicity depends only on the values of the
function on `s`. -/
theorem congr (hf : AbsolutelyMonotoneOn f s) (h : Set.EqOn f g s) (hs : UniqueDiffOn ℝ s) :
    AbsolutelyMonotoneOn g s := by
  rw [_root_.AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs] at hf ⊢
  refine ⟨hf.1.congr h.symm, fun n x hx ↦ ?_⟩
  rw [iteratedDerivWithin_congr h.symm hx]
  exact hf.2 n x hx

/-- An absolutely monotone function on an arbitrary set `s` is nonnegative at every point of `s`. -/
theorem nonneg (hf : AbsolutelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : 0 ≤ f x := by
  obtain ⟨p, hp, hp_nn⟩ := hf
  have h0 := hp_nn 0 hx
  rw [Subsingleton.elim (fun _ : Fin 0 ↦ (1 : ℝ)) 0] at h0
  exact (hp.zero_eq x hx) ▸ h0

/-- On an open set `s`, every ordinary iterated derivative of an absolutely monotone function is
nonnegative on `s`. -/
theorem iteratedDeriv_nonneg (hf : AbsolutelyMonotoneOn f s) (hs : IsOpen s) (n : ℕ) {x : ℝ}
    (hx : x ∈ s) : 0 ≤ iteratedDeriv n f x :=
  ((absolutelyMonotoneOn_iff_contDiffOn_and_iteratedDeriv_nonneg hs).mp hf).2 n x hx

/-- On an open interval `(a, b)`, every ordinary iterated derivative of an absolutely monotone
function is nonnegative. -/
theorem iteratedDeriv_nonneg_Ioo {a b : ℝ} (hf : AbsolutelyMonotoneOn f (Ioo a b)) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo a b) : 0 ≤ iteratedDeriv n f x :=
  iteratedDeriv_nonneg hf isOpen_Ioo n hx

/-- Under `UniqueDiffOn ℝ s`, the first derivative within `s` of an absolutely monotone function is
nonnegative on `s`. -/
theorem derivWithin_nonneg (hf : AbsolutelyMonotoneOn f s) (hs : UniqueDiffOn ℝ s) {x : ℝ}
    (hx : x ∈ s) : 0 ≤ derivWithin f s x := by
  simpa [iteratedDerivWithin_one] using hf.iteratedDerivWithin_nonneg hs 1 hx

/-- On an open set `s`, the first derivative of an absolutely monotone function is nonnegative on
`s`. -/
theorem deriv_nonneg (hf : AbsolutelyMonotoneOn f s) (hs : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    0 ≤ deriv f x := by
  simpa [iteratedDeriv_one] using iteratedDeriv_nonneg hf hs 1 hx

private lemma contDiffOn_iteratedDeriv_of_isOpen (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s)
    (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv n f) s := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hs (by simp)

/-- On a convex open set `s`, every iterated derivative `iteratedDeriv n f` of an absolutely
monotone function `f` is nondecreasing on `s`. -/
theorem monotoneOn_iteratedDeriv (hf : AbsolutelyMonotoneOn f s) (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (n : ℕ) : MonotoneOn (iteratedDeriv n f) s := by
  have hcd : ContDiffOn ℝ ∞ (iteratedDeriv n f) s :=
    contDiffOn_iteratedDeriv_of_isOpen hf.contDiffOn hs_open n
  refine monotoneOn_of_deriv_nonneg hs_conv hcd.continuousOn ?_ ?_
  · rw [hs_open.interior_eq]
    exact hcd.differentiableOn (by simp)
  · rw [hs_open.interior_eq]
    intro x hx
    rw [← iteratedDeriv_succ]
    exact iteratedDeriv_nonneg hf hs_open (n + 1) hx

/-- On `(a, b)`, every iterated derivative `iteratedDeriv n f` of an absolutely monotone function
`f` is nondecreasing. -/
theorem monotoneOn_iteratedDeriv_Ioo {a b : ℝ} (hf : AbsolutelyMonotoneOn f (Ioo a b)) (n : ℕ) :
    MonotoneOn (iteratedDeriv n f) (Ioo a b) :=
  monotoneOn_iteratedDeriv hf isOpen_Ioo (convex_Ioo a b) n

/-- On any convex set `s ⊆ ℝ`, an absolutely monotone function `f` is nondecreasing on `s`. -/
theorem monotoneOn (hf : AbsolutelyMonotoneOn f s) (hs : Convex ℝ s) : MonotoneOn f s := by
  have hint : AbsolutelyMonotoneOn f (interior s) := mono hf interior_subset
  refine monotoneOn_of_deriv_nonneg hs hf.contDiffOn.continuousOn
    (hint.contDiffOn.differentiableOn (by simp)) fun x hx ↦ ?_
  exact deriv_nonneg hint isOpen_interior hx

/-- An absolutely monotone function on `(a, b)` is nondecreasing on `(a, b)`. -/
theorem monotoneOn_Ioo {a b : ℝ} (hf : AbsolutelyMonotoneOn f (Ioo a b)) :
    MonotoneOn f (Ioo a b) :=
  monotoneOn hf (convex_Ioo a b)

/-- An absolutely monotone function on `[a, b)` is nondecreasing on `[a, b)`. -/
theorem monotoneOn_Ico {a b : ℝ} (hf : AbsolutelyMonotoneOn f (Ico a b)) :
    MonotoneOn f (Ico a b) :=
  monotoneOn hf (convex_Ico a b)

/-- On any convex set `s ⊆ ℝ`, an absolutely monotone function `f` is convex on `s`. -/
theorem convexOn (hf : AbsolutelyMonotoneOn f s) (hs : Convex ℝ s) : ConvexOn ℝ s f := by
  have hint : AbsolutelyMonotoneOn f (interior s) := mono hf interior_subset
  have hd1 : ContDiffOn ℝ ∞ (deriv f) (interior s) :=
    hint.contDiffOn.deriv_of_isOpen isOpen_interior (by simp)
  refine convexOn_of_deriv2_nonneg hs hf.contDiffOn.continuousOn
    (hint.contDiffOn.differentiableOn (by simp)) (hd1.differentiableOn (by simp)) fun x hx ↦ ?_
  simpa [iteratedDeriv_eq_iterate] using iteratedDeriv_nonneg hint isOpen_interior 2 hx

end Basic

/-! ### Algebraic and Differential Closure -/

section Closure

variable {f g : ℝ → ℝ} {s : Set ℝ}

/-- Every nonnegative constant function `x ↦ c` (`0 ≤ c`) is absolutely monotone on any set `s`. -/
theorem const {c : ℝ} (hc : 0 ≤ c) (s : Set ℝ) : AbsolutelyMonotoneOn (fun _ ↦ c) s := by
  refine _root_.AbsolutelyMonotoneOn.of_contDiff contDiff_const fun n x _ ↦ ?_
  rcases n with _ | n
  · simpa [iteratedDeriv_zero] using hc
  · simp [iteratedDeriv_const]

/-- The identity function `id : ℝ → ℝ` is absolutely monotone on every subset `s ⊆ [0, ∞)`. -/
theorem id_of_subset_Ici (hs : s ⊆ Ici 0) : AbsolutelyMonotoneOn id s := by
  refine _root_.AbsolutelyMonotoneOn.of_contDiff contDiff_id fun n x hx ↦ ?_
  match n with
  | 0 => exact hs hx
  | 1 => simp [iteratedDeriv_one]
  | n + 2 =>
    rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', deriv_id', iteratedDeriv_const]
    simp

/-- The identity function `id : ℝ → ℝ` is absolutely monotone on `[0, ∞)`. -/
theorem id_Ici : AbsolutelyMonotoneOn id (Ici 0) :=
  id_of_subset_Ici Subset.rfl

/-- Absolutely monotone functions on `s` are closed under finite pointwise sums (without requiring
`UniqueDiffOn ℝ s`). -/
theorem finset_sum {ι : Type*} {t : Finset ι} {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ t, AbsolutelyMonotoneOn (F i) s) :
    AbsolutelyMonotoneOn (fun x ↦ ∑ i ∈ t, F i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using const (c := 0) le_rfl s
  | @insert i t hi ih =>
    have hadd := (hF i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    have heq : (F i + fun x ↦ ∑ j ∈ t, F j x) = fun x ↦ ∑ j ∈ insert i t, F j x := by
      ext x
      simp [hi]
    rwa [← heq]

/-- Under `UniqueDiffOn ℝ s`, absolutely monotone functions on `s` are closed under pointwise
multiplication. -/
theorem mul (hf : AbsolutelyMonotoneOn f s) (hg : AbsolutelyMonotoneOn g s)
    (hs : UniqueDiffOn ℝ s) : AbsolutelyMonotoneOn (f * g) s := by
  rw [_root_.AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs]
  refine ⟨hf.contDiffOn.mul hg.contDiffOn, fun n x hx ↦ ?_⟩
  have hfn : ContDiffWithinAt ℝ n f s x :=
    (hf.contDiffOn.contDiffWithinAt hx).of_le (by exact_mod_cast le_top)
  have hgn : ContDiffWithinAt ℝ n g s x :=
    (hg.contDiffOn.contDiffWithinAt hx).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_mul hx hs hfn hgn]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hf.iteratedDerivWithin_nonneg hs i hx))
    (hg.iteratedDerivWithin_nonneg hs (n - i) hx)

/-- On an open set `s`, absolutely monotone functions are closed under pointwise multiplication. -/
theorem mul_of_isOpen (hf : AbsolutelyMonotoneOn f s) (hg : AbsolutelyMonotoneOn g s)
    (hs : IsOpen s) : AbsolutelyMonotoneOn (f * g) s :=
  mul hf hg hs.uniqueDiffOn

/-- On an open interval `(a, b)`, absolutely monotone functions are closed under pointwise
multiplication. -/
theorem mul_Ioo {a b : ℝ} (hf : AbsolutelyMonotoneOn f (Ioo a b))
    (hg : AbsolutelyMonotoneOn g (Ioo a b)) : AbsolutelyMonotoneOn (f * g) (Ioo a b) :=
  mul_of_isOpen hf hg isOpen_Ioo

/-- Under `UniqueDiffOn ℝ s`, absolutely monotone functions on `s` are closed under finite
pointwise products. -/
theorem finset_prod {ι : Type*} {t : Finset ι} {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ t, AbsolutelyMonotoneOn (F i) s) (hs : UniqueDiffOn ℝ s) :
    AbsolutelyMonotoneOn (fun x ↦ ∏ i ∈ t, F i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using const (c := 1) zero_le_one s
  | @insert i t hi ih =>
    have hmul := mul (hF i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hs
    have heq : (F i * fun x ↦ ∏ j ∈ t, F j x) = fun x ↦ ∏ j ∈ insert i t, F j x := by
      ext x
      simp [hi]
    rwa [← heq]

/-- Under `UniqueDiffOn ℝ s`, absolutely monotone functions on `s` are closed under natural-number
powers. -/
theorem pow (hf : AbsolutelyMonotoneOn f s) (hs : UniqueDiffOn ℝ s) (k : ℕ) :
    AbsolutelyMonotoneOn (f ^ k) s := by
  induction k with
  | zero => rw [pow_zero]; exact const zero_le_one s
  | succ k ih => rw [pow_succ]; exact mul ih hf hs

/-- On an open set `s`, absolutely monotone functions are closed under natural-number powers. -/
theorem pow_of_isOpen (hf : AbsolutelyMonotoneOn f s) (hs : IsOpen s) (k : ℕ) :
    AbsolutelyMonotoneOn (f ^ k) s :=
  pow hf hs.uniqueDiffOn k

/-- Under `UniqueDiffOn ℝ s`, every within-set iterated derivative `iteratedDerivWithin k f s` of
an absolutely monotone function `f` on `s` is absolutely monotone on `s`. -/
theorem iteratedDerivWithin (hf : AbsolutelyMonotoneOn f s) (hs : UniqueDiffOn ℝ s) (k : ℕ) :
    AbsolutelyMonotoneOn (_root_.iteratedDerivWithin k f s) s := by
  rw [_root_.AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs]
  have hcont : ContDiffOn ℝ ∞ (_root_.iteratedDerivWithin k f s) s := by
    induction k with
    | zero => simpa [iteratedDerivWithin_zero] using hf.contDiffOn
    | succ k ih => simpa [iteratedDerivWithin_succ] using ih.derivWithin (m := ∞) hs (by simp)
  refine ⟨hcont, fun n x hx ↦ ?_⟩
  have hshift :
      _root_.iteratedDerivWithin n (_root_.iteratedDerivWithin k f s) s =
        _root_.iteratedDerivWithin (n + k) f s := by
    induction n with
    | zero => simp [iteratedDerivWithin_zero]
    | succ n ih =>
      rw [iteratedDerivWithin_succ, ih, ← iteratedDerivWithin_succ]
      congr 1
      omega
  rw [hshift]
  exact hf.iteratedDerivWithin_nonneg hs (n + k) hx

/-- On an open set `s`, every ordinary iterated derivative `iteratedDeriv k f` of an absolutely
monotone function `f` on `s` is absolutely monotone on `s`. -/
theorem iteratedDeriv (hf : AbsolutelyMonotoneOn f s) (hs : IsOpen s) (k : ℕ) :
    AbsolutelyMonotoneOn (_root_.iteratedDeriv k f) s :=
  congr (iteratedDerivWithin hf hs.uniqueDiffOn k)
    (fun _ hx ↦ iteratedDerivWithin_of_isOpen hs hx) hs.uniqueDiffOn

/-- On an open set `s`, the first derivative `deriv f` of an absolutely monotone function `f` on
`s` is absolutely monotone on `s`. -/
theorem deriv (hf : AbsolutelyMonotoneOn f s) (hs : IsOpen s) :
    AbsolutelyMonotoneOn (_root_.deriv f) s := by
  simpa [iteratedDeriv_one] using iteratedDeriv hf hs 1

end Closure

/-! ### Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- The real exponential `Real.exp` is absolutely monotone on every set `s ⊆ ℝ`. -/
theorem exp (s : Set ℝ) : AbsolutelyMonotoneOn Real.exp s := by
  refine _root_.AbsolutelyMonotoneOn.of_contDiff Real.contDiff_exp fun n x _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  exact Real.exp_nonneg x

private lemma iteratedDeriv_inv_one_sub (n : ℕ) {x : ℝ} (hx : x < 1) :
    _root_.iteratedDeriv n (fun y : ℝ ↦ (1 - y)⁻¹) x = (n ! : ℝ) / (1 - x) ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp [div_eq_inv_mul]
  | succ n ih =>
    have hnhds : Iio (1 : ℝ) ∈ nhds x := isOpen_Iio.mem_nhds hx
    have hev : _root_.iteratedDeriv n (fun y : ℝ ↦ (1 - y)⁻¹) =ᶠ[nhds x]
        fun y : ℝ ↦ (n ! : ℝ) / (1 - y) ^ (n + 1) := by
      filter_upwards [hnhds] with y hy using ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
    have hpow : (1 - x) ^ (n + 1) ≠ 0 := pow_ne_zero _ hsub
    have hd : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (n + 1))
        (-((n + 1 : ℝ) * (1 - x) ^ n)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      convert h1.fun_pow (n + 1) using 1
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      ring
    have hdiv : HasDerivAt (fun y : ℝ ↦ (n ! : ℝ) / (1 - y) ^ (n + 1))
        (((n + 1)! : ℝ) / (1 - x) ^ (n + 2)) x := by
      convert (hasDerivAt_const x (n ! : ℝ)).fun_div hd hpow using 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    exact hdiv.deriv

/-- The rational function `x ↦ (1 - x)⁻¹` is absolutely monotone on `(-∞, 1)`. -/
theorem inv_one_sub_Iio : AbsolutelyMonotoneOn (fun x : ℝ ↦ (1 - x)⁻¹) (Iio 1) := by
  rw [absolutelyMonotoneOn_iff_contDiffOn_and_iteratedDeriv_nonneg isOpen_Iio]
  refine ⟨?_, fun n x hx ↦ ?_⟩
  · refine (contDiffOn_const.sub contDiffOn_id).inv fun x hx ↦ ?_
    exact sub_ne_zero.mpr (mem_Iio.mp hx).ne'
  · rw [iteratedDeriv_inv_one_sub n hx]
    have hpos : 0 < 1 - x := sub_pos.mpr hx
    positivity

/-- The rational function `x ↦ (1 - x)⁻¹` is absolutely monotone on `(0, 1)`. -/
theorem inv_one_sub_Ioo : AbsolutelyMonotoneOn (fun x : ℝ ↦ (1 - x)⁻¹) (Ioo 0 1) :=
  mono inv_one_sub_Iio Ioo_subset_Iio_self

/-- Sharpness witness: `x ↦ x - x ^ 2` is positive on `(0, 1)` (and increasing on `(0, 1/2)`), yet
is not absolutely monotone on `(0, 1)` because its second derivative is `-2 < 0`. -/
theorem not_sub_sq_Ioo : ¬AbsolutelyMonotoneOn (fun x : ℝ ↦ x - x ^ 2) (Ioo 0 1) := by
  intro hf
  have h2 := iteratedDeriv_nonneg_Ioo hf 2 (x := 1 / 2) (by norm_num)
  have hd1 : _root_.deriv (fun x : ℝ ↦ x - x ^ 2) = fun x : ℝ ↦ 1 - 2 * x := by
    ext x
    have hsub := (hasDerivAt_id' x).fun_sub ((hasDerivAt_id' x).fun_pow 2)
    exact hsub.deriv.trans (by ring)
  have hd2 : _root_.iteratedDeriv 2 (fun x : ℝ ↦ x - x ^ 2) (1 / 2) = -2 := by
    rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, hd1, Function.iterate_one]
    have hsub := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2)
    exact hsub.deriv.trans (by ring)
  linarith

/-- Sharpness witness for `s ⊆ [0, ∞)` on nonnegative-coefficient polynomials: `x ↦ x ^ 3` has
nonnegative coefficients and nonnegative first derivative everywhere on `ℝ`, yet is not absolutely
monotone on `(-1, 1)` because `(-1/2) ^ 3 = -1/8 < 0`. -/
theorem not_pow_three_Ioo : ¬AbsolutelyMonotoneOn (fun x : ℝ ↦ x ^ 3) (Ioo (-1) 1) := by
  intro hf
  have h0 := nonneg hf (x := -1 / 2) (by norm_num)
  norm_num at h0

end Witnesses

end AbsolutelyMonotoneOn

/-! ### Polynomials with Nonnegative Real Coefficients -/

namespace Polynomial

private lemma coeff_iterate_derivative_nonneg {P : _root_.Polynomial ℝ}
    (hP : ∀ k : ℕ, 0 ≤ P.coeff k) (n k : ℕ) :
    0 ≤ (_root_.Polynomial.derivative^[n] P).coeff k := by
  induction n generalizing P k with
  | zero => exact hP k
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih (fun m ↦ ?_) k
    rw [_root_.Polynomial.coeff_derivative]
    exact mul_nonneg (hP (m + 1)) (by positivity)

private lemma iteratedDeriv_eval (P : _root_.Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ P.eval x) =
      fun x : ℝ ↦ (_root_.Polynomial.derivative^[n] P).eval x := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : _root_.deriv (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ P.derivative.eval x := by
      ext x
      exact P.deriv
    rw [hd, ih]

/-- Every polynomial `P : Polynomial ℝ` with nonnegative coefficients (`∀ k, 0 ≤ P.coeff k`)
defines an absolutely monotone function `x ↦ P.eval x` on any subset `s ⊆ [0, ∞)` (without
requiring `UniqueDiffOn ℝ s`). -/
theorem absolutelyMonotoneOn_eval_of_coeff_nonneg {P : _root_.Polynomial ℝ}
    (hP : ∀ k : ℕ, 0 ≤ P.coeff k) {s : Set ℝ} (hs : s ⊆ Ici 0) :
    AbsolutelyMonotoneOn (fun x ↦ P.eval x) s := by
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ P.eval x) := by
    have heq : (fun x : ℝ ↦ P.eval x) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
      ext x
      exact P.eval_eq_sum_range x
    rw [heq]
    fun_prop
  refine _root_.AbsolutelyMonotoneOn.of_contDiff hcd fun n x hx ↦ ?_
  rw [iteratedDeriv_eval]
  dsimp only
  let Q := _root_.Polynomial.derivative^[n] P
  have hQ : ∀ k : ℕ, 0 ≤ Q.coeff k := coeff_iterate_derivative_nonneg hP n
  have hx0 : 0 ≤ x := hs hx
  change 0 ≤ Q.eval x
  rw [Q.eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hQ k) (pow_nonneg hx0 k)

end Polynomial

end PaperLib
