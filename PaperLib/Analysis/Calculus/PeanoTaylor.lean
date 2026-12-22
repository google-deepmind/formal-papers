module

public import Mathlib.Analysis.Calculus.Taylor
public import PaperLib.Analysis.Calculus.PeanoTaylor.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import PaperLib.Analysis.Calculus.IteratedDifferentiable

/-!
# Pointwise Higher-Order Differentiability and Peano Taylor Expansions

Pointwise $n$-th order differentiability `Calculus.HasIteratedDerivAt` at a base point $x_0 \in
\mathbb{R}$ (factored onto `PaperLib.PeanoTaylor.IteratedDifferentiableAt`) and Taylor's theorem
with the Peano remainder $o((x - x_0)^n)$ without requiring local $C^n$ continuity of the top
derivative.

## Main declarations

- `Calculus.HasIteratedDerivAt`: pointwise $n$-th order differentiability of `f : ℝ → E` at `x₀`.
- `Calculus.hasIteratedDerivAt_iff_peanoTaylor`, `Calculus.hasIteratedDerivAt_def`,
  `Calculus.hasIteratedDerivAt_zero`, `Calculus.hasIteratedDerivAt_one`,
  `Calculus.hasIteratedDerivAt_add_two`, `Calculus.hasIteratedDerivAt_iff_iteratedDeriv`,
  `Calculus.HasIteratedDerivAt.of_le`, `Calculus.HasIteratedDerivAt.differentiableAt`,
  `Calculus.HasIteratedDerivAt.continuousAt`, `Calculus.HasIteratedDerivAt.iteratedDeriv`,
  `Calculus.HasIteratedDerivAt.congr_of_eventuallyEq`, `Calculus.HasIteratedDerivAt.add`,
  `Calculus.HasIteratedDerivAt.neg`, `Calculus.HasIteratedDerivAt.sub`,
  `Calculus.HasIteratedDerivAt.const_smul`, `Calculus.HasIteratedDerivAt.const`,
  `Calculus.contDiffAt_hasIteratedDerivAt`: structural and algebraic API.
- `Calculus.taylorWithinEval_univ_eq_sum`: explicit finite-sum formula for
  `taylorWithinEval f n Set.univ x₀ x`.
- `Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt_pos`,
  `Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt`,
  `Calculus.tendsto_sub_taylorWithinEval_div_pow`: Taylor's theorem with Peano remainder under
  pointwise `HasIteratedDerivAt` (resp. `ContinuousAt` at order `0`).
- `Calculus.exists_hasIteratedDerivAt_one_not_contDiffAt`: concrete separation witness
  $x^2 \sin(1 / x)$ exhibiting `HasIteratedDerivAt 1` without `ContDiffAt ℝ 1`.

## References

* Ulrich Abel, Octavian Agratini, Radu Paltanea, *A complete asymptotic expansion for the
  semi-exponential Post-Widder operators*, arXiv:2509.12270 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology
open scoped Nat

namespace Calculus

section HasIteratedDerivAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise $n$-th order differentiability of `f : ℝ → E` at `x₀ : ℝ`, defined as the
one-dimensional specialization of `PaperLib.PeanoTaylor.IteratedDifferentiableAt`: vacuous at order
`0`, `DifferentiableAt ℝ f x₀` at order `1`, and at order `n + 2` differentiability of `f` on a
neighborhood of `x₀` together with `(n + 1)`-th order differentiability of `deriv f` at `x₀`. -/
def HasIteratedDerivAt (n : ℕ) (f : ℝ → E) (x₀ : ℝ) : Prop :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt n f x₀

/-- Equivalence between `Calculus.HasIteratedDerivAt` and
`PaperLib.PeanoTaylor.IteratedDifferentiableAt`. -/
theorem hasIteratedDerivAt_iff_peanoTaylor (n : ℕ) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt n f x₀ ↔ PaperLib.PeanoTaylor.IteratedDifferentiableAt n f x₀ :=
  Iff.rfl

/-- Order-$0$ pointwise differentiability is trivially satisfied. -/
@[simp]
theorem hasIteratedDerivAt_zero (f : ℝ → E) (x₀ : ℝ) : HasIteratedDerivAt 0 f x₀ ↔ True :=
  iff_of_true (PaperLib.PeanoTaylor.iteratedDifferentiableAt_zero f x₀) trivial

/-- Order-$1$ pointwise differentiability reduces to `DifferentiableAt ℝ f x₀`. -/
@[simp]
theorem hasIteratedDerivAt_one (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt 1 f x₀ ↔ DifferentiableAt ℝ f x₀ :=
  PaperLib.PeanoTaylor.iteratedDifferentiableAt_one f x₀

/-- Recursive characterization of `HasIteratedDerivAt (n + 2) f x₀`. -/
theorem hasIteratedDerivAt_add_two (n : ℕ) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt (n + 2) f x₀ ↔
      (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ HasIteratedDerivAt (n + 1) (deriv f) x₀ := by
  simp_rw [hasIteratedDerivAt_iff_peanoTaylor, ← _root_.iteratedDifferentiableAt_iff_peanoTaylor]
  exact _root_.iteratedDifferentiableAt_succ_succ

/-- Definitional unfolding of `Calculus.HasIteratedDerivAt`. -/
theorem hasIteratedDerivAt_def (n : ℕ) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt n f x₀ =
      match n with
      | 0 => True
      | 1 => DifferentiableAt ℝ f x₀
      | m + 2 =>
          (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ HasIteratedDerivAt (m + 1) (deriv f) x₀ := by
  rcases n with _ | _ | m
  · exact propext (hasIteratedDerivAt_zero f x₀)
  · exact propext (hasIteratedDerivAt_one f x₀)
  · exact propext (hasIteratedDerivAt_add_two m f x₀)

/-- Characterization of `HasIteratedDerivAt n f x₀` for `1 ≤ n` in terms of `iteratedDeriv`. -/
theorem hasIteratedDerivAt_iff_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) (f : ℝ → E) (x₀ : ℝ) :
    HasIteratedDerivAt n f x₀ ↔
      (∀ k < n - 1, ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (iteratedDeriv k f) y) ∧
        DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀ := by
  rw [hasIteratedDerivAt_iff_peanoTaylor, ← _root_.iteratedDifferentiableAt_iff_peanoTaylor,
    _root_.iteratedDifferentiableAt_iff_iteratedDeriv]
  refine ⟨fun ⟨hnhd, hpt⟩ ↦ ⟨fun k hk ↦ hnhd k (by omega), hpt (n - 1) (by omega)⟩, ?_⟩
  rintro ⟨hnhd, htop⟩
  refine ⟨fun k hk ↦ hnhd k (by omega), fun k hk ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hk) with hk' | rfl
  · exact (hnhd k hk').self_of_nhds
  · exact htop

/-- Monotonicity of `HasIteratedDerivAt` in the differentiation order `m ≤ n`. -/
theorem HasIteratedDerivAt.of_le {m n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hmn : m ≤ n) (hf : HasIteratedDerivAt n f x₀) : HasIteratedDerivAt m f x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.of_le hf hmn

/-- Pointwise differentiability of order `1 ≤ n` implies `DifferentiableAt ℝ f x₀`. -/
theorem HasIteratedDerivAt.differentiableAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hn : 1 ≤ n) (hf : HasIteratedDerivAt n f x₀) : DifferentiableAt ℝ f x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.differentiableAt hf hn

/-- Pointwise differentiability of order `1 ≤ n` implies `ContinuousAt f x₀`. -/
theorem HasIteratedDerivAt.continuousAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hn : 1 ≤ n) (hf : HasIteratedDerivAt n f x₀) : ContinuousAt f x₀ :=
  (hf.differentiableAt hn).continuousAt

/-- For `k < n`, `iteratedDeriv k f` is differentiable at `x₀`. -/
theorem HasIteratedDerivAt.iteratedDeriv {k n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hkn : k < n) (hf : HasIteratedDerivAt n f x₀) :
    DifferentiableAt ℝ (iteratedDeriv k f) x₀ :=
  _root_.IteratedDifferentiableAt.differentiableAt_iteratedDeriv
    (_root_.iteratedDifferentiableAt_iff_peanoTaylor.mpr hf) hkn

/-- Local congruence of `HasIteratedDerivAt` under `f =ᶠ[𝓝 x₀] g`. -/
theorem HasIteratedDerivAt.congr_of_eventuallyEq {n : ℕ} {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) (hfg : f =ᶠ[𝓝 x₀] g) : HasIteratedDerivAt n g x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.congr_of_eventuallyEq hf hfg.symm

/-- Constant functions admit pointwise derivatives of every order. -/
theorem HasIteratedDerivAt.const (n : ℕ) (c : E) (x₀ : ℝ) :
    HasIteratedDerivAt n (fun _ ↦ c) x₀ :=
  PaperLib.PeanoTaylor.iteratedDifferentiableAt_const n c x₀

/-- Sum of two functions admitting `n`-th order derivatives at `x₀`. -/
theorem HasIteratedDerivAt.add {n : ℕ} {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) (hg : HasIteratedDerivAt n g x₀) :
    HasIteratedDerivAt n (fun x ↦ f x + g x) x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.add hf hg

/-- Constant scalar multiple of a function admitting `n`-th order derivative at `x₀`. -/
theorem HasIteratedDerivAt.const_smul {n : ℕ} (c : ℝ) {f : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) : HasIteratedDerivAt n (fun x ↦ c • f x) x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.const_smul hf c

/-- Negation of a function admitting `n`-th order derivative at `x₀`. -/
theorem HasIteratedDerivAt.neg {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) : HasIteratedDerivAt n (fun x ↦ -f x) x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.neg hf

/-- Difference of two functions admitting `n`-th order derivatives at `x₀`. -/
theorem HasIteratedDerivAt.sub {n : ℕ} {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasIteratedDerivAt n f x₀) (hg : HasIteratedDerivAt n g x₀) :
    HasIteratedDerivAt n (fun x ↦ f x - g x) x₀ :=
  PaperLib.PeanoTaylor.IteratedDifferentiableAt.sub hf hg

/-- `ContDiffAt ℝ n f x₀` implies pointwise `HasIteratedDerivAt n f x₀`. -/
theorem contDiffAt_hasIteratedDerivAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) : HasIteratedDerivAt n f x₀ :=
  PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hf (by exact_mod_cast le_rfl)

end HasIteratedDerivAt

section PeanoTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit finite-sum form of `taylorWithinEval f n Set.univ x₀ x`. -/
theorem taylorWithinEval_univ_eq_sum (f : ℝ → E) (n : ℕ) (x₀ x : ℝ) :
    taylorWithinEval f n Set.univ x₀ x =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDeriv k f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ]

private lemma taylorWithinEval_univ_eq_peanoTaylorPoly (f : ℝ → E) (n : ℕ) (x₀ x : ℝ) :
    taylorWithinEval f n Set.univ x₀ x = PaperLib.PeanoTaylor.peanoTaylorPoly f n x₀ x := by
  rw [taylorWithinEval_univ_eq_sum, PaperLib.PeanoTaylor.peanoTaylorPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
    smul_smul]

/-- **Taylor's theorem with the Peano remainder** for `1 ≤ n` under pointwise `HasIteratedDerivAt`:
$f(x) - T_n f(x_0; x) = o((x - x_0)^n)$ as $x \to x_0$. -/
theorem taylorWithinEval_isLittleO_of_hasIteratedDerivAt_pos {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → E} {x₀ : ℝ} (hf : HasIteratedDerivAt n f x₀) :
    (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ n := by
  have hlo : (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝 x₀]
      fun x ↦ ‖(x - x₀) ^ n‖ := by
    simpa only [← taylorWithinEval_univ_eq_peanoTaylorPoly, norm_pow] using
      PaperLib.PeanoTaylor.IteratedDifferentiableAt.taylor_isLittleO hn hf
  exact Asymptotics.isLittleO_norm_right.mp hlo

/-- **Taylor's theorem with the Peano remainder** for every `n : ℕ`: at order `n = 0` assuming
`ContinuousAt f x₀`, and for `1 ≤ n` assuming pointwise `HasIteratedDerivAt n f x₀`. -/
theorem taylorWithinEval_isLittleO_of_hasIteratedDerivAt {n : ℕ} {f : ℝ → E} {x₀ : ℝ}
    (hf : 1 ≤ n → HasIteratedDerivAt n f x₀) (h0 : n = 0 → ContinuousAt f x₀) :
    (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [taylor_within_zero_eval] using (h0 rfl).isLittleO (F := ℝ)
  · exact taylorWithinEval_isLittleO_of_hasIteratedDerivAt_pos hn (hf hn)

/-- Division limit form of Taylor's theorem with the Peano remainder for real-valued functions:
$(f(x) - T_n f(x_0; x)) / (x - x_0)^n \to 0$ as $x \to x_0$ with $x \ne x_0$. -/
theorem tendsto_sub_taylorWithinEval_div_pow {n : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : 1 ≤ n → HasIteratedDerivAt n f x₀) (h0 : n = 0 → ContinuousAt f x₀) :
    Tendsto (fun x ↦ (f x - taylorWithinEval f n Set.univ x₀ x) / (x - x₀) ^ n)
      (𝓝[≠] x₀) (𝓝 0) := by
  have hlo : (fun x ↦ f x - taylorWithinEval f n Set.univ x₀ x) =o[𝓝[≠] x₀]
      fun x ↦ (x - x₀) ^ n :=
    (taylorWithinEval_isLittleO_of_hasIteratedDerivAt hf h0).mono nhdsWithin_le_nhds
  rw [Asymptotics.isLittleO_iff_tendsto'] at hlo
  · exact hlo
  · refine eventually_nhdsWithin_of_forall fun x hx hpow ↦ ?_
    exact absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)) (Set.mem_compl_singleton_iff.mp hx)

end PeanoTaylor

section SeparationWitness

/-- Separation witness on `ℝ`: the oscillatory map $x \mapsto x^2 \sin(1 / x)$ (with value $0$ at
$0$) satisfies `Calculus.HasIteratedDerivAt 1 f 0` (so Peano Taylor holds at order $1$), whereas its
derivative fails to be continuous at $0$ and therefore `¬ ContDiffAt ℝ 1 f 0`. -/
theorem exists_hasIteratedDerivAt_one_not_contDiffAt :
    ∃ f : ℝ → ℝ, HasIteratedDerivAt 1 f 0 ∧ deriv f 0 = 0 ∧ ¬ ContDiffAt ℝ 1 f 0 :=
  ⟨Real.sqMulSinInv,
    _root_.iteratedDifferentiableAt_iff_peanoTaylor.mp
      Real.iteratedDifferentiableAt_one_sqMulSinInv_zero,
    Real.deriv_sqMulSinInv_zero,
    Real.not_contDiffAt_one_sqMulSinInv_zero⟩

end SeparationWitness

end Calculus

end
