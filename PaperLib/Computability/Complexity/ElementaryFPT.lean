module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Computability.ParameterizedComplexity.PromiseFPT

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Exponential Towers and Elementary Fixed-Parameter Tractability

This module develops iterated base-`2` exponential towers `expTower`, Kalmár elementary growth
bounds `IsElementaryBounded`, unary tower padding on finite-alphabet multi-stack Turing machines
(`Turing.FinTM2`), and the parameterized complexity class `ElementaryFPT` of decision problems
solvable in time `O(f(κ(a)) · (|enc(a)| + 1)^c)` for an elementary function `f`, proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.expTower`: iterated base-`2` exponential tower `expTower 0 n = n`,
  `expTower (i + 1) n = 2 ^ expTower i n`.
* `PaperLib.Complexity.IsElementaryBounded`: predicate asserting that `f : ℕ → ℕ` is bounded
  above by `expTower i` for some fixed height `i : ℕ`.
* `PaperLib.Complexity.ComputableInO`, `PaperLib.Complexity.DecidableInTimeO`,
  `PaperLib.Complexity.DecidableInExpTime`: asymptotic multi-stack Turing machine time complexity
  predicates.
* `PaperLib.Complexity.ElementaryFPT`: fixed-parameter tractable decision problems whose
  parameter dependence is bounded by an elementary function.

## Main results

* `PaperLib.Complexity.expTower_add`: composition identity
  `expTower i (expTower j n) = expTower (i + j) n`.
* `PaperLib.Complexity.IsElementaryBounded.add`, `PaperLib.Complexity.IsElementaryBounded.mul`,
  `PaperLib.Complexity.IsElementaryBounded.pow_const`,
  `PaperLib.Complexity.IsElementaryBounded.two_pow`,
  `PaperLib.Complexity.IsElementaryBounded.self_pow`,
  `PaperLib.Complexity.IsElementaryBounded.factorial`,
  `PaperLib.Complexity.IsElementaryBounded.comp`,
  `PaperLib.Complexity.IsElementaryBounded.sum_range`: closure laws for elementary bounds.
* `PaperLib.Complexity.computableInO_unary_expTower`: multi-stack Turing machine computing
  `expTower i` in unary within time `O(2 * expTower (i + 1) n)`.
* `PaperLib.Complexity.exists_computableInO_expTower_pad`: polynomial-time computation on inputs
  padded in unary by `expTower i (ν a)` runs in elementary FPT time.
* `PaperLib.Complexity.elementaryFPT_subset_FPT`, `PaperLib.Complexity.P_subset_elementaryFPT`,
  `PaperLib.Complexity.elementaryFPT_subset_of_elementary_le`,
  `PaperLib.Complexity.mem_elementaryFPT_of_computableInPolyTime_expTower_pad`: structural
  inclusions, parameter change, Boolean closure, and tower-padding criterion for `ElementaryFPT`.

## References

* J. Flum and M. Grohe, *Parameterized Complexity Theory*, Texts in Theoretical Computer Science,
  Springer, 2006, ISBN 978-3-540-29952-3, doi:10.1007/3-540-29953-X.
* M. Frick and M. Grohe, *The complexity of first-order and monadic second-order logic revisited*,
  Ann. Pure Appl. Logic 130 (2004), no. 1–3, 3–31, doi:10.1016/j.apal.2004.01.007.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, ISBN 978-3-319-21274-6,
  doi:10.1007/978-3-319-21275-3.

## Tags

parameterized complexity, elementary functions, exponential tower, fixed-parameter tractability
-/

public section

namespace PaperLib.Complexity

open _root_.Computability Turing StateTransition PaperLib.Computability

/-! ### Iterated base-`2` exponential towers -/

/-- Iterated base-`2` exponential tower: `expTower 0 n = n` and
`expTower (i + 1) n = 2 ^ expTower i n`. -/
@[expose]
def expTower : ℕ → ℕ → ℕ
  | 0, n => n
  | i + 1, n => 2 ^ expTower i n

@[simp]
theorem expTower_zero (n : ℕ) : expTower 0 n = n := rfl

@[simp]
theorem expTower_succ (i n : ℕ) : expTower (i + 1) n = 2 ^ expTower i n := rfl

/-- Adding one level to `expTower` strictly increases its value. -/
theorem lt_expTower_succ (i n : ℕ) : expTower i n < expTower (i + 1) n :=
  Nat.lt_two_pow_self

/-- Every tower of positive height is strictly positive. -/
theorem expTower_succ_pos (i n : ℕ) : 0 < expTower (i + 1) n :=
  Nat.two_pow_pos _

/-- The argument `n` is at most `expTower i n` for every height `i`. -/
theorem le_expTower (i n : ℕ) : n ≤ expTower i n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (lt_expTower_succ i n).le

/-- The height `i` is at most `expTower i n` for every argument `n`. -/
theorem height_le_expTower (i n : ℕ) : i ≤ expTower i n := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (lt_expTower_succ i n))

/-- `expTower i n` is strictly increasing in the height `i`. -/
theorem expTower_strictMono_left (n : ℕ) : StrictMono fun i ↦ expTower i n :=
  strictMono_nat_of_lt_succ fun i ↦ lt_expTower_succ i n

/-- `expTower i n` is monotone in the height `i`. -/
@[gcongr]
theorem expTower_mono_left {i j : ℕ} (hij : i ≤ j) (n : ℕ) : expTower i n ≤ expTower j n :=
  (expTower_strictMono_left n).monotone hij

/-- `expTower i n` is strictly increasing in the argument `n`. -/
theorem expTower_strictMono_right (i : ℕ) : StrictMono (expTower i) := by
  induction i with
  | zero => exact fun _ _ h ↦ h
  | succ i ih => exact fun _ _ h ↦ Nat.pow_lt_pow_right (by norm_num) (ih h)

/-- `expTower i n` is monotone in the argument `n`. -/
@[gcongr]
theorem expTower_mono_right (i : ℕ) {m n : ℕ} (hmn : m ≤ n) : expTower i m ≤ expTower i n :=
  (expTower_strictMono_right i).monotone hmn

/-- Joint monotonicity of `expTower` in both arguments. -/
theorem expTower_mono {i j m n : ℕ} (hij : i ≤ j) (hmn : m ≤ n) :
    expTower i m ≤ expTower j n :=
  (expTower_mono_left hij m).trans (expTower_mono_right j hmn)

/-- Composing two exponential towers adds their heights. -/
theorem expTower_add (i j n : ℕ) : expTower (i + j) n = expTower i (expTower j n) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- For every `n : ℕ`, `2 * n ≤ 2 ^ n`. -/
private lemma two_mul_le_two_pow_of_two_le : ∀ {n : ℕ}, 2 ≤ n → 2 * n ≤ 2 ^ n
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := two_mul_le_two_pow_of_two_le (n := n + 2) (by omega)
    rw [Nat.pow_succ]
    omega

/-- For every `n : ℕ`, `n + n ≤ expTower 2 n`. -/
theorem add_self_le_expTower_two (n : ℕ) : n + n ≤ expTower 2 n := by
  rcases n with _ | _ | n
  · decide
  · decide
  · change (n + 2) + (n + 2) ≤ 2 ^ 2 ^ (n + 2)
    have h1 : 2 * (n + 2) ≤ 2 ^ (n + 2) := two_mul_le_two_pow_of_two_le (by omega)
    have h2 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ (n + 2) := (Nat.lt_two_pow_self (n := 2 ^ (n + 2))).le
    omega

/-- For every `n : ℕ`, `n + 1 ≤ expTower 2 n`. -/
theorem succ_le_expTower_two (n : ℕ) : n + 1 ≤ expTower 2 n := by
  cases n with
  | zero => decide
  | succ n => exact (by omega : n + 2 ≤ (n + 1) + (n + 1)).trans (add_self_le_expTower_two _)

/-- For every `n : ℕ`, `n * n ≤ expTower 2 n`. -/
theorem mul_self_le_expTower_two (n : ℕ) : n * n ≤ expTower 2 n := by
  rcases n with _ | _ | n
  · decide
  · decide
  · simp only [expTower_succ, expTower_zero]
    have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
    have h2 : 2 * (n + 2) ≤ 2 ^ (n + 2) := two_mul_le_two_pow_of_two_le (by omega)
    calc (n + 2) * (n + 2)
        ≤ 2 ^ (n + 2) * 2 ^ (n + 2) := Nat.mul_le_mul h1 h1
      _ = 2 ^ (2 * (n + 2)) := by rw [← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) h2

/-- For every `n : ℕ`, `n ^ n ≤ expTower 3 n`. -/
theorem self_pow_le_expTower_three (n : ℕ) : n ^ n ≤ expTower 3 n := by
  rcases n with _ | _ | n
  · decide
  · decide
  · simp only [expTower_succ, expTower_zero]
    have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
    have h2 : (n + 2) * 2 ^ (n + 2) ≤ 2 ^ 2 ^ (n + 2) := by
      have hmul : (n + 2) * 2 ^ (n + 2) ≤ 2 ^ (2 * (n + 2)) :=
        calc (n + 2) * 2 ^ (n + 2)
            ≤ 2 ^ (n + 2) * 2 ^ (n + 2) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (2 * (n + 2)) := by rw [← Nat.pow_add]; ring_nf
      exact hmul.trans (Nat.pow_le_pow_right (by norm_num)
        (two_mul_le_two_pow_of_two_le (by omega)))
    calc (n + 2) ^ (n + 2)
        ≤ (2 ^ (n + 2)) ^ (n + 2) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((n + 2) * (n + 2)) := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ ((n + 2) * 2 ^ (n + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h1)
      _ ≤ 2 ^ 2 ^ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) h2

/-- For every `n : ℕ`, `n.factorial ≤ expTower 3 n`. -/
theorem factorial_le_expTower_three (n : ℕ) : n.factorial ≤ expTower 3 n :=
  (Nat.factorial_le_pow n).trans (self_pow_le_expTower_three n)

/-! ### Elementary growth bounds -/

/-- A function `f : ℕ → ℕ` is *elementarily bounded* (in the Kalmár hierarchy sense) if it is
bounded above pointwise by an exponential tower `expTower i` of some fixed height `i`. -/
def IsElementaryBounded (f : ℕ → ℕ) : Prop :=
  ∃ i : ℕ, ∀ n : ℕ, f n ≤ expTower i n

/-- Characterization of `IsElementaryBounded`. -/
theorem isElementaryBounded_iff {f : ℕ → ℕ} :
    IsElementaryBounded f ↔ ∃ i : ℕ, ∀ n : ℕ, f n ≤ expTower i n := Iff.rfl

/-- The identity function is elementarily bounded (at height `0`). -/
theorem IsElementaryBounded.id : IsElementaryBounded fun n ↦ n :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- Every exponential tower of fixed height `i` is elementarily bounded. -/
theorem isElementaryBounded_expTower (i : ℕ) : IsElementaryBounded (expTower i) :=
  ⟨i, fun _ ↦ le_rfl⟩

/-- Every constant function is elementarily bounded. -/
theorem IsElementaryBounded.const (c : ℕ) : IsElementaryBounded fun _ ↦ c :=
  ⟨c, fun n ↦ height_le_expTower c n⟩

/-- Pointwise domination preserves elementary boundedness. -/
theorem IsElementaryBounded.of_le {f g : ℕ → ℕ} (hg : IsElementaryBounded g)
    (hfg : ∀ n, f n ≤ g n) : IsElementaryBounded f :=
  let ⟨i, hi⟩ := hg
  ⟨i, fun n ↦ (hfg n).trans (hi n)⟩

/-- Elementary bounds are closed under pointwise addition. -/
theorem IsElementaryBounded.add {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f n + g n := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨2 + max i j, fun n ↦ ?_⟩
  rw [expTower_add]
  have hfi : f n ≤ expTower (max i j) n := (hi n).trans (expTower_mono_left (le_max_left i j) n)
  have hgj : g n ≤ expTower (max i j) n := (hj n).trans (expTower_mono_left (le_max_right i j) n)
  exact (Nat.add_le_add hfi hgj).trans (add_self_le_expTower_two _)

/-- Elementary bounds are closed under pointwise maximum. -/
theorem IsElementaryBounded.max {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ Max.max (f n) (g n) :=
  (hf.add hg).of_le fun _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Elementary bounds are closed under pointwise multiplication. -/
theorem IsElementaryBounded.mul {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f n * g n := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨2 + Max.max i j, fun n ↦ ?_⟩
  rw [expTower_add]
  have hfi : f n ≤ expTower (Max.max i j) n := (hi n).trans (expTower_mono_left (le_max_left i j) n)
  have hgj : g n ≤ expTower (Max.max i j) n :=
    (hj n).trans (expTower_mono_left (le_max_right i j) n)
  exact (Nat.mul_le_mul hfi hgj).trans (mul_self_le_expTower_two _)

/-- Elementary bounds are closed under raising to a fixed natural exponent. -/
theorem IsElementaryBounded.pow_const {f : ℕ → ℕ} (hf : IsElementaryBounded f) (d : ℕ) :
    IsElementaryBounded fun n ↦ f n ^ d := by
  induction d with
  | zero => exact .const 1
  | succ d ih => simpa only [Nat.pow_succ] using ih.mul hf

/-- Elementary bounds are closed under base-`2` exponentiation. -/
theorem IsElementaryBounded.two_pow {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    IsElementaryBounded fun n ↦ 2 ^ f n := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i + 1, fun n ↦ Nat.pow_le_pow_right (by norm_num) (hi n)⟩

/-- Elementary bounds are closed under composition. -/
theorem IsElementaryBounded.comp {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f (g n) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨i + j, fun n ↦ ?_⟩
  rw [expTower_add]
  exact (hi (g n)).trans (expTower_mono_right i (hj n))

/-- Elementary bounds are closed under `n ↦ f n ^ g n`. -/
theorem IsElementaryBounded.pow {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f n ^ g n := by
  have hm := hf.max hg
  exact ((isElementaryBounded_expTower 3).comp hm).of_le fun n ↦ by
    set M := Max.max (f n) (g n)
    rcases eq_or_ne M 0 with hM | hM
    · have hf0 : f n = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hM.le)
      have hg0 : g n = 0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans hM.le)
      simp [hf0, hg0, hM, expTower]
    · calc f n ^ g n
          ≤ M ^ g n := Nat.pow_le_pow_left (le_max_left _ _) _
        _ ≤ M ^ M := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (le_max_right _ _)
        _ ≤ expTower 3 M := self_pow_le_expTower_three M

/-- Elementary bounds are closed under `n ↦ f n ^ f n`. -/
theorem IsElementaryBounded.self_pow {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    IsElementaryBounded fun n ↦ f n ^ f n :=
  hf.pow hf

/-- Elementary bounds are closed under factorial composition `n ↦ (f n).factorial`. -/
theorem IsElementaryBounded.factorial {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    IsElementaryBounded fun n ↦ (f n).factorial :=
  ((isElementaryBounded_expTower 3).comp hf).of_le fun n ↦ factorial_le_expTower_three (f n)

/-- Elementary bounds are closed under prefix summation `n ↦ ∑ j ∈ range (g n + 1), f j`. -/
theorem IsElementaryBounded.sum_range {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) :
    IsElementaryBounded fun n ↦ ∑ j ∈ Finset.range (g n + 1), f j := by
  obtain ⟨i, hi⟩ := hf
  have hbound : IsElementaryBounded fun n ↦ (g n + 1) * expTower i (g n) :=
    (hg.add (.const 1)).mul ((isElementaryBounded_expTower i).comp hg)
  refine hbound.of_le fun n ↦ ?_
  calc ∑ j ∈ Finset.range (g n + 1), f j
      ≤ ∑ _j ∈ Finset.range (g n + 1), expTower i (g n) :=
        Finset.sum_le_sum fun j hj ↦
          (hi j).trans (expTower_mono_right i (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = (g n + 1) * expTower i (g n) := by simp

/-! ### Asymptotic multi-stack time complexity predicates -/

/-- Asymptotic deterministic time computability on finite-alphabet multi-stack Turing machines
(`Turing.FinTM2`): `f` is computable within time `O(T a + 1)`. -/
@[expose] def ComputableInO {α β : Type} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (T : α → ℕ) : Prop :=
  ∃ C : ℕ, Nonempty (TM2ComputableInParamTime encIn encOut (fun a ↦ C * (T a + 1)) f)

/-- Asymptotic deterministic time decidability: `A` is decided by a Boolean indicator computable
within time `O(T a + 1)`. -/
@[expose] def DecidableInTimeO {α : Type} (A : Set α) (enc : α ↪ List Bool) (T : α → ℕ) : Prop :=
  ∃ g : α → Bool, (∀ a, a ∈ A ↔ g a = true) ∧ ComputableInO g enc encBool T

/-- Single-exponential parameterized time decidability: `A` is decidable in time
`O(⌈2^(δ · κ a)⌉₊ · (|enc a| + 1)^e)` for some constant `e : ℕ`. -/
@[expose] def DecidableInExpTime {α : Type} (A : Set α) (enc : α ↪ List Bool) (κ : α → ℕ)
    (δ : ℝ) : Prop :=
  ∃ e : ℕ, DecidableInTimeO A enc fun a ↦ ⌈(2 : ℝ) ^ (δ * (κ a : ℝ))⌉₊ * ((enc a).length + 1) ^ e

private lemma ComputableInO.mono_le {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {T₁ T₂ : α → ℕ} (h : ComputableInO f encIn encOut T₁)
    (hle : ∀ a, T₁ a ≤ T₂ a) : ComputableInO f encIn encOut T₂ := by
  rcases h with ⟨C, ⟨M⟩⟩
  exact ⟨C, ⟨M.mono fun a ↦ Nat.mul_le_mul_left C (Nat.add_le_add_right (hle a) 1)⟩⟩

private lemma DecidableInTimeO.mono_le {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {T₁ T₂ : α → ℕ} (h : DecidableInTimeO A enc T₁) (hle : ∀ a, T₁ a ≤ T₂ a) :
    DecidableInTimeO A enc T₂ := by
  rcases h with ⟨g, hgA, hgO⟩
  exact ⟨g, hgA, hgO.mono_le hle⟩

/-! ### Unary exponential tower machines on `encUnary` -/

private lemma cfg_ext_aux {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iter_step_aux {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ} {m : ℕ}
    (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  refine ⟨s + 1, Nat.add_le_add_right hs 1, ?_⟩
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[s] (f c) = d
  rw [hstep, hev]

private lemma iter_trans_aux {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩
  rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private def idUnaryProg : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => .pop false (fun _ o ↦ o)
      (.branch Option.isSome
        (.push true (fun _ ↦ true) (.load (fun _ ↦ none) (.goto fun _ ↦ ())))
        (.load (fun _ ↦ none) .halt))

private def idUnaryCfg (l : Option Unit) (s0 s1 : List Bool) :
    TM2.Cfg (fun _ : Bool ↦ Bool) Unit (Option Bool) :=
  ⟨l, none, fun | false => s0 | true => s1⟩

private lemma idUnary_loop (a b : ℕ) :
    ∃ s ≤ a + 1, (flip bind (TM2.step idUnaryProg))^[s]
      (some (idUnaryCfg (some ()) (List.replicate a true) (List.replicate b true))) =
      some (idUnaryCfg none [] (List.replicate (a + b) true)) := by
  induction a generalizing b with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      cases k <;> simp [idUnaryProg, idUnaryCfg, TM2.stepAux])
  | succ a ih =>
    have hstep : TM2.step idUnaryProg
        (idUnaryCfg (some ()) (List.replicate (a + 1) true) (List.replicate b true)) =
        some (idUnaryCfg (some ()) (List.replicate a true) (List.replicate (b + 1) true)) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      cases k <;> simp [idUnaryProg, idUnaryCfg, TM2.stepAux, List.replicate_succ]
    have hnext := ih (b + 1)
    rw [show a + (b + 1) = (a + 1) + b by omega] at hnext
    exact iter_step_aux hstep hnext

private noncomputable def idUnaryTM :
    TM2ComputableInParamTime encUnary encUnary (fun n ↦ n + 1) id :=
  let tm₀ : FinTM2 :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none, m := idUnaryProg }
  { tm := tm₀
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    outputsFun := fun n ↦ by
      have hloop := idUnary_loop n 0
      simp only [add_zero] at hloop
      have hinit : initList tm₀ ((encUnary n).map (Equiv.refl Bool).invFun) =
          idUnaryCfg (some ()) (List.replicate n true) [] :=
        cfg_ext_aux rfl rfl fun k ↦ by cases k <;> simp [initList, tm₀, idUnaryCfg]
      have hhalt : haltList tm₀ ((encUnary n).map (Equiv.refl Bool).invFun) =
          idUnaryCfg none [] (List.replicate n true) :=
        cfg_ext_aux rfl rfl fun k ↦ by cases k <;> simp [haltList, tm₀, idUnaryCfg]
      refine ⟨⟨Classical.choose hloop, ?_⟩, (Classical.choose_spec hloop).1⟩
      change (flip bind (TM2.step idUnaryProg))^[Classical.choose hloop]
        (some (initList tm₀ ((encUnary n).map (Equiv.refl Bool).invFun))) =
        some (haltList tm₀ ((encUnary n).map (Equiv.refl Bool).invFun))
      rw [hinit, hhalt]
      exact (Classical.choose_spec hloop).2 }

private def pow2BoolProg : Fin 4 → TM2.Stmt (fun _ : Fin 3 ↦ Bool) (Fin 4) (Option Bool)
  | 0 => .push 1 (fun _ ↦ true) (.goto fun _ ↦ 1)
  | 1 => .pop 0 (fun _ o ↦ o)
      (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
        (.load (fun _ ↦ none) .halt))
  | 2 => .pop 1 (fun _ o ↦ o)
      (.branch Option.isSome
        (.push 2 (fun _ ↦ true) (.push 2 (fun _ ↦ true) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
        (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 => .pop 2 (fun _ o ↦ o)
      (.branch Option.isSome
        (.push 1 (fun _ ↦ true) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))

private def pow2BoolCfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) :
    TM2.Cfg (fun _ : Fin 3 ↦ Bool) (Fin 4) (Option Bool) :=
  ⟨l, none, fun | 0 => s0 | 1 => s1 | 2 => s2⟩

private lemma pow2Bool_phase2 (s0 : List Bool) (a b : ℕ) :
    ∃ s ≤ a + 1, (flip bind (TM2.step pow2BoolProg))^[s]
      (some (pow2BoolCfg (some 2) s0 (List.replicate a true) (List.replicate b true))) =
      some (pow2BoolCfg (some 3) s0 [] (List.replicate (2 * a + b) true)) := by
  induction a generalizing b with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      fin_cases k <;> simp [pow2BoolProg, pow2BoolCfg, TM2.stepAux])
  | succ a ih =>
    have hstep : TM2.step pow2BoolProg
        (pow2BoolCfg (some 2) s0 (List.replicate (a + 1) true) (List.replicate b true)) =
        some (pow2BoolCfg (some 2) s0 (List.replicate a true) (List.replicate (b + 2) true)) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [pow2BoolProg, pow2BoolCfg, TM2.stepAux, List.replicate_succ]
    have hnext := ih (b + 2)
    rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega] at hnext
    simpa only [show a + 1 + 1 = (a + 1) + 1 by omega] using iter_step_aux hstep hnext

private lemma pow2Bool_phase3 (s0 : List Bool) (a b : ℕ) :
    ∃ s ≤ a + 1, (flip bind (TM2.step pow2BoolProg))^[s]
      (some (pow2BoolCfg (some 3) s0 (List.replicate b true) (List.replicate a true))) =
      some (pow2BoolCfg (some 1) s0 (List.replicate (a + b) true) []) := by
  induction a generalizing b with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      fin_cases k <;> simp [pow2BoolProg, pow2BoolCfg, TM2.stepAux])
  | succ a ih =>
    have hstep : TM2.step pow2BoolProg
        (pow2BoolCfg (some 3) s0 (List.replicate b true) (List.replicate (a + 1) true)) =
        some (pow2BoolCfg (some 3) s0 (List.replicate (b + 1) true) (List.replicate a true)) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [pow2BoolProg, pow2BoolCfg, TM2.stepAux, List.replicate_succ]
    have hnext := ih (b + 1)
    rw [show a + (b + 1) = (a + 1) + b by omega] at hnext
    exact iter_step_aux hstep hnext

private lemma pow2Bool_loop (n m : ℕ) :
    ∃ s ≤ 6 * m * (2 ^ n - 1) + 3 * n + 1, (flip bind (TM2.step pow2BoolProg))^[s]
      (some (pow2BoolCfg (some 1) (List.replicate n true) (List.replicate m true) [])) =
      some (pow2BoolCfg none [] (List.replicate (m * 2 ^ n) true) []) := by
  induction n generalizing m with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      fin_cases k <;> simp [pow2BoolProg, pow2BoolCfg, TM2.stepAux])
  | succ n ih =>
    have hstep1 : TM2.step pow2BoolProg
        (pow2BoolCfg (some 1) (List.replicate (n + 1) true) (List.replicate m true) []) =
        some (pow2BoolCfg (some 2) (List.replicate n true) (List.replicate m true) []) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [pow2BoolProg, pow2BoolCfg, TM2.stepAux, List.replicate_succ]
    have h2 := pow2Bool_phase2 (List.replicate n true) m 0
    simp only [add_zero] at h2
    have h3 := pow2Bool_phase3 (List.replicate n true) (2 * m) 0
    simp only [add_zero] at h3
    have hrec := ih (2 * m)
    rw [show 2 * m * 2 ^ n = m * 2 ^ (n + 1) by ring] at hrec
    have hcomb := iter_step_aux hstep1 (iter_trans_aux h2 (iter_trans_aux h3 hrec))
    rcases hcomb with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans ?_, hev⟩
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hmul : 6 * (2 * m) * (2 ^ n - 1) + 6 * m = 6 * m * (2 ^ (n + 1) - 1) := by
      zify [hpow, hpow1]; ring
    omega

private noncomputable def pow2EncUnaryTM :
    TM2ComputableInParamTime encUnary encUnary (fun n ↦ 9 * 2 ^ n + 2) (fun n ↦ 2 ^ n) :=
  let tm₀ : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 1, Γ := fun _ ↦ Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none, m := pow2BoolProg }
  { tm := tm₀
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    outputsFun := fun n ↦ by
      have h0 : TM2.step pow2BoolProg (pow2BoolCfg (some 0) (List.replicate n true) [] []) =
          some (pow2BoolCfg (some 1) (List.replicate n true) (List.replicate 1 true) []) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by fin_cases k <;> rfl)
      have hloop := pow2Bool_loop n 1
      simp only [mul_one, one_mul] at hloop
      have hall := iter_step_aux h0 hloop
      have hinit : initList tm₀ ((encUnary n).map (Equiv.refl Bool).invFun) =
          pow2BoolCfg (some 0) (List.replicate n true) [] [] :=
        cfg_ext_aux rfl rfl fun k ↦ by fin_cases k <;> simp [initList, tm₀, pow2BoolCfg]
      have hhalt : haltList tm₀ ((encUnary (2 ^ n)).map (Equiv.refl Bool).invFun) =
          pow2BoolCfg none [] (List.replicate (2 ^ n) true) [] :=
        cfg_ext_aux rfl rfl fun k ↦ by fin_cases k <;> simp [haltList, tm₀, pow2BoolCfg]
      refine ⟨⟨Classical.choose hall, ?_⟩, (Classical.choose_spec hall).1.trans ?_⟩
      · change (flip bind (TM2.step pow2BoolProg))^[Classical.choose hall]
          (some (initList tm₀ ((encUnary n).map (Equiv.refl Bool).invFun))) =
          some (haltList tm₀ ((encUnary (2 ^ n)).map (Equiv.refl Bool).invFun))
        rw [hinit, hhalt]
        exact (Classical.choose_spec hall).2
      · have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
        omega }

private lemma poly_eval_le_const_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))

private lemma computable_pow2 : Computable (fun n : ℕ ↦ 2 ^ n) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ 2 * p.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec Computable.id (Computable.const 1) hstep).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (2 * ·) ih).trans (pow_succ' 2 n).symm

private lemma computable_expTower (i : ℕ) : Computable (expTower i) := by
  induction i with
  | zero => exact Computable.id
  | succ i ih => exact computable_pow2.comp ih

/-- For every fixed height `i`, a deterministic multi-stack Turing machine computes `expTower i`
from unary to unary within time `O(2 * expTower (i + 1) n)`. -/
theorem computableInO_unary_expTower (i : ℕ) :
    ComputableInO (expTower i) encUnary encUnary (fun n ↦ 2 * expTower (i + 1) n) := by
  induction i with
  | zero =>
    refine ⟨1, ⟨idUnaryTM.mono fun n ↦ ?_⟩⟩
    have hn : n < 2 ^ n := Nat.lt_two_pow_self
    simp only [expTower_succ, expTower_zero]
    omega
  | succ i ih =>
    rcases ih with ⟨C, ⟨Mi⟩⟩
    refine ⟨C + 6, ⟨(Mi.comp pow2EncUnaryTM).mono fun n ↦ ?_⟩⟩
    have h1 : expTower i n ≤ expTower (i + 1) n := (lt_expTower_succ i n).le
    have h2 : expTower (i + 1) n ≤ expTower (i + 2) n := (lt_expTower_succ (i + 1) n).le
    have hlen : (encUnary (expTower i n)).length = expTower i n := by simp
    rw [hlen]
    change C * (2 * expTower (i + 1) n + 1) + 2 * expTower i n + 2 + (9 * expTower (i + 1) n + 2)
      ≤ (C + 6) * (2 * expTower (i + 2) n + 1)
    nlinarith

/-- If `f` is computable in polynomial time on inputs `(a, N)` with `N` encoded in unary and
`ν : α → ℕ` is computable in polynomial time in unary, then for every fixed height `i : ℕ` the
tower-padded function `a ↦ f (a, expTower i (ν a))` is computable on a multi-stack Turing machine
within time `O(g (ν a) * (|encIn a| + 1) ^ D)` for an elementarily bounded `g` and constant `D`. -/
theorem exists_computableInO_expTower_pad {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : MultiTapePolyTime f (encPair encIn encUnary) encOut)
    (hν : MultiTapePolyTime ν encIn encUnary) (i : ℕ) :
    ∃ (g : ℕ → ℕ) (D : ℕ), IsElementaryBounded g ∧
      ComputableInO (fun a ↦ f (a, expTower i (ν a))) encIn encOut
        (fun a ↦ g (ν a) * ((encIn a).length + 1) ^ D) := by
  have hfProd : ComputableInPolyTime (encodeProdList encIn encUnary) encOut f :=
    (instHasCslibEncodingProd (ea := fun a ↦ encIn a) (eb := fun n ↦ encUnary n)).to_cslib.comp hf
  rcases computableInPolyTime_iff.mp hν with ⟨Mν⟩
  rcases computableInPolyTime_iff.mp hfProd with ⟨Mf⟩
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encIn) with ⟨Mid⟩
  rcases computableInO_unary_expTower i with ⟨Ci, ⟨Mexp⟩⟩
  let Mpad0 := (TM2ComputableInParamTime.of_polyTime Mν).comp Mexp
  let Mpair := (TM2ComputableInParamTime.of_polyTime Mid).prodMk Mpad0
  let M := Mpair.comp (TM2ComputableInParamTime.of_polyTime Mf)
  let d₀ := Mid.time.natDegree
  let d₁ := Mν.time.natDegree
  let d₁' := Mν.outputBoundPoly.natDegree
  let d₂ := Mf.time.natDegree
  let c₀ := Mid.time.eval 1
  let c₁ := Mν.time.eval 1
  let c₁' := Mν.outputBoundPoly.eval 1
  let c₂ := Mf.time.eval 1
  let D : ℕ := max (max d₀ (max d₁ d₁')) 1 + d₂
  let K : ℕ := 22 + c₀ + c₁ + 2 * c₁' + 2 * Ci + c₂ * 2 ^ d₂
  let g : ℕ → ℕ := fun n ↦ K * (expTower (i + 1) n + 1) ^ (d₂ + 1)
  have hg : IsElementaryBounded g :=
    (IsElementaryBounded.const K).mul
      (((isElementaryBounded_expTower (i + 1)).add (.const 1)).pow_const (d₂ + 1))
  refine ⟨g, D, hg, 1, ⟨M.mono fun a ↦ ?_⟩⟩
  set L := (encIn a).length
  set N := L + 1
  set E := expTower (i + 1) (ν a) + 1
  have hN1 : 1 ≤ N := Nat.succ_pos L
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hD0 : d₀ ≤ D := by omega
  have hD1 : d₁ ≤ D := by omega
  have hD1' : d₁' ≤ D := by omega
  have hD_ge1 : 1 ≤ D := by omega
  have hD2 : d₂ ≤ D := by omega
  have hMid : Mid.time.eval L ≤ c₀ * N ^ D :=
    (poly_eval_le_const_pow Mid.time L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hD0))
  have hMν : Mν.time.eval L ≤ c₁ * N ^ D :=
    (poly_eval_le_const_pow Mν.time L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hD1))
  have hlenν : (encUnary (ν a)).length ≤ c₁' * N ^ D :=
    (Mν.length_output_le a).trans <|
      (poly_eval_le_const_pow Mν.outputBoundPoly L).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hD1'))
  have hlenExp : (encUnary (expTower i (ν a))).length ≤ E := by
    simp only [encUnary_apply, List.length_replicate]
    exact (lt_expTower_succ i (ν a)).le.trans (Nat.le_succ _)
  have hlenPair : (encodeProdList encIn encUnary (a, expTower i (ν a))).length =
      L + expTower i (ν a) := by
    simp [L]
  have hPair1 : (encodeProdList encIn encUnary (a, expTower i (ν a))).length + 1 ≤ 2 * (E * N) := by
    rw [hlenPair]
    have hi : expTower i (ν a) ≤ expTower (i + 1) (ν a) := (lt_expTower_succ i (ν a)).le
    have hEN : E + N ≤ 2 * (E * N) := by nlinarith
    omega
  have hMf : Mf.time.eval (encodeProdList encIn encUnary (a, expTower i (ν a))).length ≤
      c₂ * 2 ^ d₂ * E ^ d₂ * N ^ D := by
    calc Mf.time.eval (encodeProdList encIn encUnary (a, expTower i (ν a))).length
        ≤ c₂ * ((encodeProdList encIn encUnary (a, expTower i (ν a))).length + 1) ^ d₂ :=
          poly_eval_le_const_pow Mf.time _
      _ ≤ c₂ * (2 * (E * N)) ^ d₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPair1 d₂)
      _ = c₂ * 2 ^ d₂ * E ^ d₂ * N ^ d₂ := by rw [mul_pow, mul_pow]; ring
      _ ≤ c₂ * 2 ^ d₂ * E ^ d₂ * N ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hD2)
  have hEpow : E ≤ E ^ (d₂ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) E
  have hEpow2 : E ^ d₂ ≤ E ^ (d₂ + 1) := Nat.pow_le_pow_right hE1 (Nat.le_succ d₂)
  have hEpow1 : 1 ≤ E ^ (d₂ + 1) := Nat.one_le_pow _ _ hE1
  have hNpow : N ≤ N ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hN1 hD_ge1
  have hNpow1 : 1 ≤ N ^ D := Nat.one_le_pow _ _ hN1
  have hL_le : L ≤ N ^ D := (Nat.le_succ L).trans hNpow
  have hEN_mul : E ^ (d₂ + 1) * N ^ D ≥ N ^ D := Nat.le_mul_of_pos_left _ hEpow1
  have hNE_mul : E ^ (d₂ + 1) * N ^ D ≥ E ^ (d₂ + 1) := Nat.le_mul_of_pos_right _ hNpow1
  have hCi : Ci * (2 * expTower (i + 1) (ν a) + 1) ≤ 2 * Ci * (E ^ (d₂ + 1) * N ^ D) := by
    have h0 : 2 * expTower (i + 1) (ν a) + 1 ≤ 2 * E := by omega
    calc Ci * (2 * expTower (i + 1) (ν a) + 1)
        ≤ Ci * (2 * E) := Nat.mul_le_mul_left _ h0
      _ = 2 * Ci * E := by ring
      _ ≤ 2 * Ci * (E ^ (d₂ + 1) * N ^ D) := Nat.mul_le_mul_left _ (hEpow.trans hNE_mul)
  have hMf' : Mf.time.eval (encodeProdList encIn encUnary (a, expTower i (ν a))).length ≤
      c₂ * 2 ^ d₂ * (E ^ (d₂ + 1) * N ^ D) :=
    hMf.trans <| by
      rw [mul_assoc (c₂ * 2 ^ d₂)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hEpow2)
  have hMid' : Mid.time.eval L ≤ c₀ * (E ^ (d₂ + 1) * N ^ D) :=
    hMid.trans (Nat.mul_le_mul_left _ hEN_mul)
  have hMν' : Mν.time.eval L ≤ c₁ * (E ^ (d₂ + 1) * N ^ D) :=
    hMν.trans (Nat.mul_le_mul_left _ hEN_mul)
  have hlenν' : 2 * (encUnary (ν a)).length ≤ 2 * c₁' * (E ^ (d₂ + 1) * N ^ D) :=
    (Nat.mul_le_mul_left 2 hlenν).trans <| by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hEN_mul
  have h2E : 4 * (encUnary (expTower i (ν a))).length ≤ 4 * (E ^ (d₂ + 1) * N ^ D) :=
    Nat.mul_le_mul_left 4 (hlenExp.trans (hEpow.trans hNE_mul))
  have hL7 : 7 * L + 11 ≤ 18 * (E ^ (d₂ + 1) * N ^ D) := by
    have : 7 * L + 11 ≤ 18 * N ^ D := by omega
    exact this.trans (Nat.mul_le_mul_left 18 hEN_mul)
  have h2Pair : 2 * (encodeProdList encIn encUnary (a, expTower i (ν a))).length =
      2 * L + 2 * (encUnary (expTower i (ν a))).length := by
    rw [hlenPair]; simp; ring
  change 3 * L + 7 + Mid.time.eval L +
      (Mν.time.eval L + 2 * (encUnary (ν a)).length + 2 + Ci * (2 * expTower (i + 1) (ν a) + 1)) +
      2 * L + 2 * (encUnary (expTower i (ν a))).length +
      2 * (encodeProdList encIn encUnary (a, expTower i (ν a))).length + 2 +
      Mf.time.eval (encodeProdList encIn encUnary (a, expTower i (ν a))).length ≤
      1 * (K * E ^ (d₂ + 1) * N ^ D + 1)
  have hKeq : 1 * (K * E ^ (d₂ + 1) * N ^ D + 1) =
      (22 + c₀ + c₁ + 2 * c₁' + 2 * Ci + c₂ * 2 ^ d₂) * (E ^ (d₂ + 1) * N ^ D) + 1 := by
    dsimp only [K]; ring
  rw [hKeq]
  nlinarith

/-! ### Elementary fixed-parameter tractability -/

section Class

variable {α : Type}

/-- **Elementary fixed-parameter tractability**: `A ∈ ElementaryFPT enc κ` when `A` is decidable
on a deterministic multi-stack Turing machine within time `O(f (κ a) * (|enc a| + 1) ^ c)` for
some elementarily bounded function `f : ℕ → ℕ` and constant `c : ℕ`. -/
def ElementaryFPT (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (f : ℕ → ℕ) (c : ℕ), IsElementaryBounded f ∧
    DecidableInTimeO A enc fun a ↦ f (κ a) * ((enc a).length + 1) ^ c}

variable {enc : α ↪ List Bool} {κ κ' : α → ℕ} {A B : Set α}

/-- Membership characterization for `ElementaryFPT`. -/
theorem mem_elementaryFPT_iff :
    A ∈ ElementaryFPT enc κ ↔ ∃ (f : ℕ → ℕ) (c : ℕ), IsElementaryBounded f ∧
      DecidableInTimeO A enc fun a ↦ f (κ a) * ((enc a).length + 1) ^ c := Iff.rfl

/-- Equivalent characterization directly in terms of a fixed tower height `i : ℕ`. -/
theorem mem_elementaryFPT_iff_exists_expTower :
    A ∈ ElementaryFPT enc κ ↔ ∃ (i c : ℕ),
      DecidableInTimeO A enc fun a ↦ expTower i (κ a) * ((enc a).length + 1) ^ c := by
  constructor
  · rintro ⟨f, c, ⟨i, hi⟩, hA⟩
    refine ⟨i, c, hA.mono_le fun a ↦ Nat.mul_le_mul_right _ (hi (κ a))⟩
  · rintro ⟨i, c, hA⟩
    exact ⟨expTower i, c, isElementaryBounded_expTower i, hA⟩

/-- Every elementarily FPT problem is in `FPT`. -/
theorem elementaryFPT_subset_FPT : ElementaryFPT enc κ ⊆ FPT enc κ := by
  intro A hA
  obtain ⟨i, c, g, hgA, C, ⟨M⟩⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
  refine inFPT_iff.mpr ⟨g, hgA, computableInFPTTime_iff.mpr
    ⟨fun k ↦ C * (expTower i k + 1), c,
      Primrec.nat_mul.to_comp.comp (Computable.const C)
        (Primrec.nat_add.to_comp.comp (computable_expTower i) (Computable.const 1)),
      ⟨M.mono fun a ↦ ?_⟩⟩⟩
  have h1 : 1 ≤ ((enc a).length + 1) ^ c := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : expTower i (κ a) * ((enc a).length + 1) ^ c + 1 ≤
      (expTower i (κ a) + 1) * ((enc a).length + 1) ^ c := by
    rw [Nat.add_one_mul]; omega
  calc C * (expTower i (κ a) * ((enc a).length + 1) ^ c + 1)
      ≤ C * ((expTower i (κ a) + 1) * ((enc a).length + 1) ^ c) := Nat.mul_le_mul_left C h2
    _ = C * (expTower i (κ a) + 1) * ((enc a).length + 1) ^ c := (mul_assoc _ _ _).symm

/-- Every polynomial-time problem is in `ElementaryFPT` for every parameterization. -/
theorem P_subset_elementaryFPT : PClass enc ⊆ ElementaryFPT enc κ := fun _ hA ↦ by
  rcases inP_iff.mp hA with ⟨g, hgA, hgP⟩
  rcases computableInPolyTime_iff.mp hgP with ⟨M⟩
  refine ⟨fun _ ↦ 1, M.time.natDegree, .const 1, g, hgA, M.time.eval 1,
    ⟨(TM2ComputableInParamTime.of_polyTime M).mono fun a ↦ ?_⟩⟩
  calc M.time.eval (enc a).length
      ≤ M.time.eval 1 * ((enc a).length + 1) ^ M.time.natDegree :=
        poly_eval_le_const_pow M.time _
    _ ≤ M.time.eval 1 * (1 * ((enc a).length + 1) ^ M.time.natDegree + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- If `κ a ≤ h (κ' a)` for an elementarily bounded function `h`, then
`ElementaryFPT enc κ ⊆ ElementaryFPT enc κ'`. -/
theorem elementaryFPT_subset_of_elementary_le {h : ℕ → ℕ} (hh : IsElementaryBounded h)
    (hκ : ∀ a, κ a ≤ h (κ' a)) : ElementaryFPT enc κ ⊆ ElementaryFPT enc κ' := by
  intro A hA
  obtain ⟨i, c, hdec⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
  refine ⟨fun k ↦ expTower i (h k), c, (isElementaryBounded_expTower i).comp hh,
    hdec.mono_le fun a ↦ Nat.mul_le_mul_right _ (expTower_mono_right i (hκ a))⟩

/-- The parameter-dependence function in `ElementaryFPT` can always be chosen monotone. -/
theorem mem_elementaryFPT_iff_exists_monotone :
    A ∈ ElementaryFPT enc κ ↔ ∃ f : ℕ → ℕ, Monotone f ∧ IsElementaryBounded f ∧
      ∃ c : ℕ, DecidableInTimeO A enc fun a ↦ f (κ a) * ((enc a).length + 1) ^ c := by
  constructor
  · intro hA
    obtain ⟨i, c, hdec⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
    exact ⟨expTower i, (expTower_strictMono_right i).monotone,
      isElementaryBounded_expTower i, c, hdec⟩
  · rintro ⟨f, _, hf, c, hdec⟩
    exact ⟨f, c, hf, hdec⟩

/-- Single-exponential parameterized time `2 ^ (δ · κ a) · poly(|enc a|)` belongs to
`ElementaryFPT`. -/
theorem mem_elementaryFPT_of_decidableInExpTime {δ : ℝ} (h : DecidableInExpTime A enc κ δ) :
    A ∈ ElementaryFPT enc κ := by
  obtain ⟨e, hdec⟩ := h
  set b : ℕ := ⌈(2 : ℝ) ^ δ⌉₊
  have hfb : IsElementaryBounded fun k ↦ b ^ k :=
    (IsElementaryBounded.const b).pow .id
  refine ⟨fun k ↦ b ^ k, e, hfb, hdec.mono_le fun a ↦ Nat.mul_le_mul_right _ ?_⟩
  refine Nat.ceil_le.mpr ?_
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) (κ a)

end Class

section BooleanAndPadding

variable {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A B : Set α}

/-- `ElementaryFPT` is closed under complementation. -/
theorem compl_mem_elementaryFPT (hA : A ∈ ElementaryFPT enc κ) :
    Aᶜ ∈ ElementaryFPT enc κ := by
  obtain ⟨i, c, g, hgA, C, ⟨Mg⟩⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
  rcases computableInPolyTime_iff.mp
    ((computableInPolyTime_id encBool).not.of_eq fun b ↦ rfl) with ⟨Mnot⟩
  let M := Mg.comp (TM2ComputableInParamTime.of_polyTime Mnot)
  refine mem_elementaryFPT_iff_exists_expTower.mpr ⟨i, c, Bool.not ∘ g,
    fun a ↦ by simp [Set.mem_compl_iff, hgA a], C + 4 + Mnot.time.eval 1, ⟨M.mono fun a ↦ ?_⟩⟩
  have hlen : (encBool (g a)).length = 1 := rfl
  rw [hlen]
  have h1 : 1 ≤ expTower i (κ a) * ((enc a).length + 1) ^ c + 1 := Nat.succ_pos _
  change C * (expTower i (κ a) * ((enc a).length + 1) ^ c + 1) + 2 * 1 + 2 + Mnot.time.eval 1 ≤
    (C + 4 + Mnot.time.eval 1) * (expTower i (κ a) * ((enc a).length + 1) ^ c + 1)
  nlinarith

/-- **Elementary FPT via unary tower padding**: if `Ψ : α × ℕ → Bool` is computable in
polynomial time with its second component encoded in unary, `ν : α → ℕ` is computable in
polynomial time in unary with `ν a ≤ h (κ a)` for an elementarily bounded `h`, and `Ψ` decides `A`
when given budget `expTower i (ν a)`, then `A ∈ ElementaryFPT enc κ`. -/
theorem mem_elementaryFPT_of_computableInPolyTime_expTower_pad
    {ν : α → ℕ} {h : ℕ → ℕ} {Ψ : α × ℕ → Bool} (i : ℕ)
    (hΨ : MultiTapePolyTime Ψ (encPair enc encUnary) encBool)
    (hν : MultiTapePolyTime ν enc encUnary)
    (hh : IsElementaryBounded h) (hνκ : ∀ a, ν a ≤ h (κ a))
    (hA : ∀ a, a ∈ A ↔ Ψ (a, expTower i (ν a)) = true) :
    A ∈ ElementaryFPT enc κ := by
  obtain ⟨g, D, hg, hO⟩ := exists_computableInO_expTower_pad hΨ hν i
  have hmemν : A ∈ ElementaryFPT enc ν := ⟨g, D, hg, _, hA, hO⟩
  exact elementaryFPT_subset_of_elementary_le hh hνκ hmemν

end BooleanAndPadding

-- Sanity check: the empty language belongs to `ElementaryFPT` for every encoding and parameter.
private theorem empty_mem_elementaryFPT {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) :
    (∅ : Set α) ∈ ElementaryFPT enc κ :=
  P_subset_elementaryFPT (InP.empty enc)

end PaperLib.Complexity
