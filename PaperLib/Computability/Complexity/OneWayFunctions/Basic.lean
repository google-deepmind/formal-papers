module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# One-Way Function Definitions and Inversion Probabilities

Formalizes the unary length-padding string encoding `PaperLib.Computability.unaryOneString`,
uniform random-coin and input-length average inversion success probabilities
(`PaperLib.Computability.inversionSuccessCoinFinset`,
`PaperLib.Computability.inversionSuccessProbOnInput`,
`PaperLib.Computability.avgInversionSuccessProb`), the average-case cryptographic, polynomially
honest, worst-case complexity-theoretic, and length-aware worst-case one-way function predicates
over binary strings `List Bool` under the identity encoding in `Turing.FinTM2`, together with
uniform prefix-truncation invariance, the implication hierarchy, and explicit negative witnesses.

## Main definitions

- `PaperLib.Computability.unaryOneString`: canonical unary binary-string encoding $\mathrm{true}^n$.
- `PaperLib.Computability.inversionSuccessCoinFinset`,
  `PaperLib.Computability.inversionSuccessProbOnInput`,
  `PaperLib.Computability.avgInversionSuccessProb`: uniform random-coin and input-length average
  inversion success probabilities.
- `PaperLib.Computability.IsAverageCaseOneWay`, `PaperLib.Computability.IsHonest`,
  `PaperLib.Computability.IsWorstCaseOneWay`, `PaperLib.Computability.IsLengthWorstCaseOneWay`:
  average-case, polynomially honest, worst-case, and length-aware worst-case one-way function
  predicates.

## Main results

- `PaperLib.Computability.computableInPolyTime_unaryOneString`,
  `PaperLib.Computability.computableInPolyTime_length_unaryOneString`: polynomial-time
  computability of unary length padding.
- `PaperLib.Computability.card_inversionSuccessCoinFinset_prefix_truncation`,
  `PaperLib.Computability.inversionSuccessProbOnInput_prefix_truncation`,
  `PaperLib.Computability.avgInversionSuccessProb_prefix_truncation`: uniform coin-tape
  prefix-truncation invariance.
- `PaperLib.Computability.IsLengthWorstCaseOneWay.isWorstCaseOneWay`,
  `PaperLib.Computability.IsAverageCaseOneWay.isLengthWorstCaseOneWay`,
  `PaperLib.Computability.IsAverageCaseOneWay.isWorstCaseOneWay`: implication hierarchy among
  one-way function notions.
- `PaperLib.Computability.isHonest_id`, `PaperLib.Computability.not_isHonest_const`,
  `PaperLib.Computability.not_isAverageCaseOneWay_id`,
  `PaperLib.Computability.not_isWorstCaseOneWay_id`,
  `PaperLib.Computability.not_isAverageCaseOneWay_const`,
  `PaperLib.Computability.not_isWorstCaseOneWay_const`: elementary witnesses.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
- L. A. Levin, "One way functions and pseudorandom generators," *Combinatorica* **7** (1987),
  357–363, DOI `10.1007/bf02579323`.
- L. A. Levin, "The Tale of One-Way Functions," *Probl. Inf. Transm.* **39** (2003), 92–103,
  DOI `10.1023/a:1023634616182`.
- A. L. Selman, "A survey of one-way functions in complexity theory," *Math. Systems Theory* **25**
  (1992), 203–221.
* Mandar Juvekar, David E. Narváez, Melissa Welsh, *On Arroyo-Figueroa's Proof that $\mathrm{P}
  \neq \mathrm{NP}$*, arXiv:2103.15246 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Unary String Encoding (`unaryOneString`) -/

/-- Canonical unary binary-string encoding $\mathrm{unary}_1(n) = \mathrm{true}^n$ of a natural
number `n : ℕ`. -/
def unaryOneString (n : ℕ) : List Bool := List.replicate n true

/-- Definitional unfolding of `PaperLib.Computability.unaryOneString`. -/
lemma unaryOneString_def (n : ℕ) : unaryOneString n = List.replicate n true := by rfl

/-- The length of `unaryOneString n` equals `n`. -/
@[simp, grind =]
lemma length_unaryOneString (n : ℕ) : (unaryOneString n).length = n := by
  simp [unaryOneString]

/-- `unaryOneString 0` is the empty binary string. -/
@[simp, grind =]
lemma unaryOneString_zero : unaryOneString 0 = [] := by rfl

/-- `unaryOneString (n + 1)` prepends `true` to `unaryOneString n`. -/
@[simp, grind =]
lemma unaryOneString_succ (n : ℕ) : unaryOneString (n + 1) = true :: unaryOneString n := by rfl

/-- Conversion from the canonical unary encoding `unaryUnit` to the binary string `unaryOneString`
is computable in polynomial time. -/
theorem computableInPolyTime_unaryOneString :
    ComputableInPolyTime unaryUnit id unaryOneString :=
  (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by
    rw [unaryOneString, id_eq, unaryUnit_def, List.map_replicate]

/-- Computing the unary length string `x ↦ unaryOneString x.length` on `List Bool` is computable in
polynomial time. -/
theorem computableInPolyTime_length_unaryOneString :
    ComputableInPolyTime id id (fun x : List Bool ↦ unaryOneString x.length) :=
  (computableInPolyTime_length (id : List Bool → List Bool)).comp
    computableInPolyTime_unaryOneString

/-! ### Section 2: Probabilistic Polynomial-Time Inversion Probabilities -/

/-- The finite set of length-`m` binary coin tapes `coins : Fin m → Bool` on which `F`
successfully inverts `f` on input `x` given `(f x, unaryOneString x.length)` and
`List.ofFn coins`. -/
def inversionSuccessCoinFinset (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun coins : Fin m → Bool ↦
    f (F ((f x, unaryOneString x.length), List.ofFn coins)) = f x

/-- Definitional unfolding of `PaperLib.Computability.inversionSuccessCoinFinset`. -/
lemma inversionSuccessCoinFinset_def (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) (m : ℕ) :
    inversionSuccessCoinFinset F f x m =
      Finset.univ.filter (fun coins : Fin m → Bool ↦
        f (F ((f x, unaryOneString x.length), List.ofFn coins)) = f x) := by rfl

/-- Membership characterization for `PaperLib.Computability.inversionSuccessCoinFinset`. -/
@[simp, grind =]
lemma mem_inversionSuccessCoinFinset {F : (List Bool × List Bool) × List Bool → List Bool}
    {f : List Bool → List Bool} {x : List Bool} {m : ℕ} {coins : Fin m → Bool} :
    coins ∈ inversionSuccessCoinFinset F f x m ↔
      f (F ((f x, unaryOneString x.length), List.ofFn coins)) = f x := by
  simp [inversionSuccessCoinFinset]

/-- The cardinality of `inversionSuccessCoinFinset F f x m` is at most `2 ^ m`. -/
theorem card_inversionSuccessCoinFinset_le (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) (m : ℕ) :
    (inversionSuccessCoinFinset F f x m).card ≤ 2 ^ m :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Inversion success probability $\sigma_{r, F, f}(x)$ on input `x` over uniformly random coin
tapes of length `r.eval ((f x).length + x.length)`. -/
noncomputable def inversionSuccessProbOnInput (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) : ℝ :=
  ((inversionSuccessCoinFinset F f x (r.eval ((f x).length + x.length))).card : ℝ) /
    (2 : ℝ) ^ (r.eval ((f x).length + x.length))

/-- Definitional unfolding of `PaperLib.Computability.inversionSuccessProbOnInput`. -/
lemma inversionSuccessProbOnInput_def (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) :
    inversionSuccessProbOnInput r F f x =
      ((inversionSuccessCoinFinset F f x (r.eval ((f x).length + x.length))).card : ℝ) /
        (2 : ℝ) ^ (r.eval ((f x).length + x.length)) := by rfl

/-- Nonnegativity of `inversionSuccessProbOnInput`. -/
theorem inversionSuccessProbOnInput_nonneg (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) :
    0 ≤ inversionSuccessProbOnInput r F f x := by
  rw [inversionSuccessProbOnInput_def]
  positivity

/-- Upper bound `inversionSuccessProbOnInput r F f x ≤ 1`. -/
theorem inversionSuccessProbOnInput_le_one (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) :
    inversionSuccessProbOnInput r F f x ≤ 1 := by
  rw [inversionSuccessProbOnInput_def, div_le_one (by positivity)]
  exact_mod_cast card_inversionSuccessCoinFinset_le F f x (r.eval ((f x).length + x.length))

/-- If `F` inverts `f` on input `x` for all coin tapes of length `r.eval ((f x).length + x.length)`,
then `inversionSuccessProbOnInput r F f x = 1`. -/
theorem inversionSuccessProbOnInput_eq_one_of_forall {r : Polynomial ℕ}
    {F : (List Bool × List Bool) × List Bool → List Bool} {f : List Bool → List Bool}
    {x : List Bool}
    (h : ∀ coins : Fin (r.eval ((f x).length + x.length)) → Bool,
      f (F ((f x, unaryOneString x.length), List.ofFn coins)) = f x) :
    inversionSuccessProbOnInput r F f x = 1 := by
  rw [inversionSuccessProbOnInput_def]
  have huniv :
      inversionSuccessCoinFinset F f x (r.eval ((f x).length + x.length)) = Finset.univ := by
    ext coins
    simp [h coins]
  rw [huniv]
  simp

/-- Average inversion success probability $\bar{\sigma}_{r, F, f}(n)$ over uniformly random
$n$-bit inputs `x : Fin n → Bool`. -/
noncomputable def avgInversionSuccessProb (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (n : ℕ) : ℝ :=
  (∑ x : Fin n → Bool, inversionSuccessProbOnInput r F f (List.ofFn x)) / (2 : ℝ) ^ n

/-- Definitional unfolding of `PaperLib.Computability.avgInversionSuccessProb`. -/
lemma avgInversionSuccessProb_def (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (n : ℕ) :
    avgInversionSuccessProb r F f n =
      (∑ x : Fin n → Bool, inversionSuccessProbOnInput r F f (List.ofFn x)) / (2 : ℝ) ^ n := by
  rfl

/-- Nonnegativity of `avgInversionSuccessProb`. -/
theorem avgInversionSuccessProb_nonneg (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (n : ℕ) :
    0 ≤ avgInversionSuccessProb r F f n := by
  rw [avgInversionSuccessProb_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ inversionSuccessProbOnInput_nonneg _ _ _ _)
    (by positivity)

/-- Upper bound `avgInversionSuccessProb r F f n ≤ 1`. -/
theorem avgInversionSuccessProb_le_one (r : Polynomial ℕ)
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (n : ℕ) :
    avgInversionSuccessProb r F f n ≤ 1 := by
  rw [avgInversionSuccessProb_def, div_le_one (by positivity)]
  calc
    ∑ x : Fin n → Bool, inversionSuccessProbOnInput r F f (List.ofFn x)
      ≤ ∑ _x : Fin n → Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ inversionSuccessProbOnInput_le_one r F f (List.ofFn x)
    _ = (2 : ℝ) ^ n := by simp

/-- If `F` achieves inversion success probability `1` on a single `n`-bit input `List.ofFn x₀`,
then `avgInversionSuccessProb r F f n ≥ (1 : ℝ) / (2 : ℝ) ^ n`. -/
theorem inv_two_pow_le_avgInversionSuccessProb_of_prob_one {r : Polynomial ℕ}
    {F : (List Bool × List Bool) × List Bool → List Bool} {f : List Bool → List Bool}
    {n : ℕ} {x₀ : Fin n → Bool}
    (hx₀ : inversionSuccessProbOnInput r F f (List.ofFn x₀) = 1) :
    (1 : ℝ) / (2 : ℝ) ^ n ≤ avgInversionSuccessProb r F f n := by
  rw [avgInversionSuccessProb_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← hx₀]
  exact Finset.single_le_sum
    (fun x _ ↦ inversionSuccessProbOnInput_nonneg r F f (List.ofFn x)) (Finset.mem_univ x₀)

/-- If `F` inverts `f` on every length-`n` input `x` and every coin tape of length
`r.eval ((f x).length + x.length)`, then `avgInversionSuccessProb r F f n = 1`. -/
theorem avgInversionSuccessProb_eq_one_of_forall {r : Polynomial ℕ}
    {F : (List Bool × List Bool) × List Bool → List Bool} {f : List Bool → List Bool}
    {n : ℕ}
    (h : ∀ x : List Bool, x.length = n →
      ∀ coins : Fin (r.eval ((f x).length + x.length)) → Bool,
        f (F ((f x, unaryOneString x.length), List.ofFn coins)) = f x) :
    avgInversionSuccessProb r F f n = 1 := by
  rw [avgInversionSuccessProb_def]
  have hsum : ∑ x : Fin n → Bool, inversionSuccessProbOnInput r F f (List.ofFn x) =
      ∑ _x : Fin n → Bool, (1 : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦
      inversionSuccessProbOnInput_eq_one_of_forall (h (List.ofFn x) (by simp))
  rw [hsum]
  simp

/-- Pointwise monotonicity of `avgInversionSuccessProb` over length-`n` inputs. -/
theorem avgInversionSuccessProb_le_of_pointwise {r₁ r₂ : Polynomial ℕ}
    {F₁ F₂ : (List Bool × List Bool) × List Bool → List Bool}
    {f₁ f₂ : List Bool → List Bool} {n : ℕ}
    (h : ∀ x : Fin n → Bool,
      inversionSuccessProbOnInput r₁ F₁ f₁ (List.ofFn x) ≤
        inversionSuccessProbOnInput r₂ F₂ f₂ (List.ofFn x)) :
    avgInversionSuccessProb r₁ F₁ f₁ n ≤ avgInversionSuccessProb r₂ F₂ f₂ n := by
  rw [avgInversionSuccessProb_def, avgInversionSuccessProb_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h x) (by positivity)

private lemma card_filter_prefix_ofFn {m M : ℕ} (hmM : m ≤ M) (P : List Bool → Bool) :
    (Finset.univ.filter (fun coins : Fin M → Bool ↦ P ((List.ofFn coins).take m) = true)).card =
      2 ^ (M - m) *
        (Finset.univ.filter (fun pre : Fin m → Bool ↦ P (List.ofFn pre) = true)).card := by
  let splitEquiv : (Fin M → Bool) ≃ (Fin m → Bool) × (Fin (M - m) → Bool) :=
    { toFun := fun c ↦ (fun i ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩,
        fun j ↦ c ⟨m + j.val, by omega⟩)
      invFun := fun pq k ↦
        if h : k.val < m then pq.1 ⟨k.val, h⟩ else pq.2 ⟨k.val - m, by omega⟩
      left_inv := fun c ↦ by
        ext k
        by_cases h : k.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨p, q⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (m + i.val < m) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  have htake : ∀ coins : Fin M → Bool,
      (List.ofFn coins).take m = List.ofFn (splitEquiv coins).1 := fun coins ↦ by
    refine List.ext_getElem (by simp [hmM]) fun i h1 _ ↦ ?_
    simp [splitEquiv]
  let S := Finset.univ.filter (fun pre : Fin m → Bool ↦ P (List.ofFn pre) = true)
  let T : Finset (Fin (M - m) → Bool) := Finset.univ
  have hbij : (Finset.univ.filter
      (fun coins : Fin M → Bool ↦ P ((List.ofFn coins).take m) = true)).card =
      (S ×ˢ T).card := by
    refine Finset.card_bij (fun coins _ ↦ splitEquiv coins) ?_ ?_ ?_
    · intro coins hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake] at hc
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
        Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ heq
      exact splitEquiv.injective heq
    · intro pq hpq
      rcases Finset.mem_product.mp hpq with ⟨hp, _⟩
      refine ⟨splitEquiv.symm pq, ?_, splitEquiv.apply_symm_apply pq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake,
        splitEquiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hp).2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- Uniform coin-tape prefix truncation multiplies `inversionSuccessCoinFinset` cardinality by
`2 ^ (m₂ - m₁)`. -/
theorem card_inversionSuccessCoinFinset_prefix_truncation
    (F : (List Bool × List Bool) × List Bool → List Bool)
    (f : List Bool → List Bool) (x : List Bool) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (inversionSuccessCoinFinset (fun p ↦ F (p.1, p.2.take m₁)) f x m₂).card =
      2 ^ (m₂ - m₁) * (inversionSuccessCoinFinset F f x m₁).card := by
  let P : List Bool → Bool := fun w ↦ decide (f (F ((f x, unaryOneString x.length), w)) = f x)
  have hL : inversionSuccessCoinFinset (fun p ↦ F (p.1, p.2.take m₁)) f x m₂ =
      Finset.univ.filter (fun coins : Fin m₂ → Bool ↦ P ((List.ofFn coins).take m₁) = true) := by
    ext coins
    simp [P]
  have hR : inversionSuccessCoinFinset F f x m₁ =
      Finset.univ.filter (fun pre : Fin m₁ → Bool ↦ P (List.ofFn pre) = true) := by
    ext pre
    simp [P]
  rw [hL, hR]
  exact card_filter_prefix_ofFn hm P

/-- Coin-tape truncation to a smaller polynomial bound `r₁` preserves
`inversionSuccessProbOnInput`. -/
theorem inversionSuccessProbOnInput_prefix_truncation {r₁ r₂ : Polynomial ℕ}
    {F : (List Bool × List Bool) × List Bool → List Bool}
    {f : List Bool → List Bool} {x : List Bool}
    (hr : r₁.eval ((f x).length + x.length) ≤ r₂.eval ((f x).length + x.length)) :
    inversionSuccessProbOnInput r₂
      (fun p ↦ F (p.1, p.2.take (r₁.eval (p.1.1.length + p.1.2.length)))) f x =
      inversionSuccessProbOnInput r₁ F f x := by
  rw [inversionSuccessProbOnInput_def, inversionSuccessProbOnInput_def]
  set m₁ := r₁.eval ((f x).length + x.length)
  set m₂ := r₂.eval ((f x).length + x.length)
  have hfin :
      inversionSuccessCoinFinset
        (fun p ↦ F (p.1, p.2.take (r₁.eval (p.1.1.length + p.1.2.length)))) f x m₂ =
        inversionSuccessCoinFinset (fun p ↦ F (p.1, p.2.take m₁)) f x m₂ := by
    ext coins
    simp only [mem_inversionSuccessCoinFinset, length_unaryOneString, m₁]
  rw [hfin, card_inversionSuccessCoinFinset_prefix_truncation F f x hr]
  have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ (m₂ - m₁) * (2 : ℝ) ^ m₁ := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  push_cast
  rw [hpow, mul_div_mul_left _ _ (by positivity)]

/-- Coin-tape truncation to a smaller polynomial bound `r₁` preserves `avgInversionSuccessProb`. -/
theorem avgInversionSuccessProb_prefix_truncation {r₁ r₂ : Polynomial ℕ}
    {F : (List Bool × List Bool) × List Bool → List Bool}
    {f : List Bool → List Bool} {n : ℕ}
    (hr : ∀ x : List Bool, x.length = n →
      r₁.eval ((f x).length + x.length) ≤ r₂.eval ((f x).length + x.length)) :
    avgInversionSuccessProb r₂
      (fun p ↦ F (p.1, p.2.take (r₁.eval (p.1.1.length + p.1.2.length)))) f n =
      avgInversionSuccessProb r₁ F f n := by
  rw [avgInversionSuccessProb_def, avgInversionSuccessProb_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact inversionSuccessProbOnInput_prefix_truncation (hr (List.ofFn x) (by simp))

/-! ### Section 3: One-Way Function Predicates -/

/-- Average-case (cryptographic) one-way function: `f : List Bool → List Bool` is computable in
polynomial time and every probabilistic polynomial-time inverter `F` given
`(f x, unaryOneString x.length)` and random coins succeeds with negligible probability
`avgInversionSuccessProb r F f n < n ^ (-c)` for all sufficiently large `n`. -/
def IsAverageCaseOneWay (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
      ComputableInPolyTime
        (encodeProdList (encodeProdList (id : List Bool → List Bool) id) id) id F →
        ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧
          ∀ n : ℕ, N ≤ n → avgInversionSuccessProb r F f n < (n : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `PaperLib.Computability.IsAverageCaseOneWay`. -/
lemma isAverageCaseOneWay_def (f : List Bool → List Bool) :
    IsAverageCaseOneWay f =
      (ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          ComputableInPolyTime
            (encodeProdList (encodeProdList (id : List Bool → List Bool) id) id) id F →
            ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧
              ∀ n : ℕ, N ≤ n → avgInversionSuccessProb r F f n < (n : ℝ) ^ (-(c : ℤ))) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.IsAverageCaseOneWay`. -/
lemma isAverageCaseOneWay_iff {f : List Bool → List Bool} :
    IsAverageCaseOneWay f ↔
      ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          ComputableInPolyTime
            (encodeProdList (encodeProdList (id : List Bool → List Bool) id) id) id F →
            ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧
              ∀ n : ℕ, N ≤ n → avgInversionSuccessProb r F f n < (n : ℝ) ^ (-(c : ℤ)) := by rfl

/-- Polynomial honesty: `f : List Bool → List Bool` does not shrink inputs more than polynomially,
i.e. `x.length ≤ p.eval (f x).length` for some polynomial `p : Polynomial ℕ`. -/
def IsHonest (f : List Bool → List Bool) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x : List Bool, x.length ≤ p.eval (f x).length

/-- Definitional unfolding of `PaperLib.Computability.IsHonest`. -/
lemma isHonest_def (f : List Bool → List Bool) :
    IsHonest f = (∃ p : Polynomial ℕ, ∀ x : List Bool, x.length ≤ p.eval (f x).length) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.IsHonest`. -/
lemma isHonest_iff {f : List Bool → List Bool} :
    IsHonest f ↔ ∃ p : Polynomial ℕ, ∀ x : List Bool, x.length ≤ p.eval (f x).length := by rfl

/-- Worst-case (complexity-theoretic) one-way function: `f : List Bool → List Bool` is computable
in polynomial time, polynomially honest, and cannot be inverted on all inputs by any deterministic
polynomial-time algorithm `g`. -/
def IsWorstCaseOneWay (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    IsHonest f ∧
    ∀ g : List Bool → List Bool, ComputableInPolyTime (id : List Bool → List Bool) id g →
      ∃ x : List Bool, f (g (f x)) ≠ f x

/-- Definitional unfolding of `PaperLib.Computability.IsWorstCaseOneWay`. -/
lemma isWorstCaseOneWay_def (f : List Bool → List Bool) :
    IsWorstCaseOneWay f =
      (ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        IsHonest f ∧
        ∀ g : List Bool → List Bool, ComputableInPolyTime (id : List Bool → List Bool) id g →
          ∃ x : List Bool, f (g (f x)) ≠ f x) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.IsWorstCaseOneWay`. -/
lemma isWorstCaseOneWay_iff {f : List Bool → List Bool} :
    IsWorstCaseOneWay f ↔
      ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        IsHonest f ∧
        ∀ g : List Bool → List Bool, ComputableInPolyTime (id : List Bool → List Bool) id g →
          ∃ x : List Bool, f (g (f x)) ≠ f x := by rfl

/-- Length-aware worst-case one-way function: `f : List Bool → List Bool` is computable in
polynomial time and cannot be inverted on all pairs `(f x, unaryOneString x.length)` by any
deterministic polynomial-time algorithm `g`. -/
def IsLengthWorstCaseOneWay (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    ∀ g : List Bool × List Bool → List Bool,
      ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id g →
        ∃ x : List Bool, f (g (f x, unaryOneString x.length)) ≠ f x

/-- Definitional unfolding of `PaperLib.Computability.IsLengthWorstCaseOneWay`. -/
lemma isLengthWorstCaseOneWay_def (f : List Bool → List Bool) :
    IsLengthWorstCaseOneWay f =
      (ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ g : List Bool × List Bool → List Bool,
          ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id g →
            ∃ x : List Bool, f (g (f x, unaryOneString x.length)) ≠ f x) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.IsLengthWorstCaseOneWay`. -/
lemma isLengthWorstCaseOneWay_iff {f : List Bool → List Bool} :
    IsLengthWorstCaseOneWay f ↔
      ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ g : List Bool × List Bool → List Bool,
          ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id g →
            ∃ x : List Bool, f (g (f x, unaryOneString x.length)) ≠ f x := by rfl

/-! ### Section 4: Implication Hierarchy and Negative Witnesses -/

/-- Every polynomially honest length-aware worst-case one-way function is a worst-case one-way
function. -/
theorem IsLengthWorstCaseOneWay.isWorstCaseOneWay {f : List Bool → List Bool}
    (hf : IsLengthWorstCaseOneWay f) (hHonest : IsHonest f) : IsWorstCaseOneWay f := by
  rcases isLengthWorstCaseOneWay_iff.mp hf with ⟨hfP, hfHard⟩
  refine isWorstCaseOneWay_iff.mpr ⟨hfP, hHonest, fun g hgP ↦ ?_⟩
  have hg'P : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (g ∘ Prod.fst) :=
    (computableInPolyTime_fst (id : List Bool → List Bool) id).comp hgP
  simpa only [Function.comp_apply] using hfHard (g ∘ Prod.fst) hg'P

/-- Every average-case one-way function is a length-aware worst-case one-way function. -/
theorem IsAverageCaseOneWay.isLengthWorstCaseOneWay {f : List Bool → List Bool}
    (hf : IsAverageCaseOneWay f) : IsLengthWorstCaseOneWay f := by
  rcases isAverageCaseOneWay_iff.mp hf with ⟨hfP, hfHard⟩
  refine isLengthWorstCaseOneWay_iff.mpr ⟨hfP, fun g hgP ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hFP : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) id) id) id (g ∘ Prod.fst) :=
    (computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) id)
      (id : List Bool → List Bool)).comp hgP
  rcases hfHard 0 (g ∘ Prod.fst) hFP 1 le_rfl with ⟨N, hN1, hbound⟩
  have hlt := hbound N le_rfl
  have hone : avgInversionSuccessProb 0 (g ∘ Prod.fst) f N = 1 :=
    avgInversionSuccessProb_eq_one_of_forall fun x _ _ ↦ hnot x
  rw [hone] at hlt
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hle : (N : ℝ) ^ (-(1 : ℤ)) ≤ 1 := by
    rw [zpow_neg_one]
    exact inv_le_one_of_one_le₀ hNreal
  exact not_lt_of_ge hle (by simpa using hlt)

/-- Every polynomially honest average-case one-way function is a worst-case one-way function. -/
theorem IsAverageCaseOneWay.isWorstCaseOneWay {f : List Bool → List Bool}
    (hf : IsAverageCaseOneWay f) (hHonest : IsHonest f) : IsWorstCaseOneWay f :=
  hf.isLengthWorstCaseOneWay.isWorstCaseOneWay hHonest

/-- The identity map on `List Bool` is polynomially honest. -/
theorem isHonest_id : IsHonest id :=
  ⟨Polynomial.X, fun x ↦ by simp⟩

/-- Constant maps on `List Bool` are not polynomially honest. -/
theorem not_isHonest_const (y₀ : List Bool) : ¬ IsHonest (fun _ : List Bool ↦ y₀) := by
  rintro ⟨p, hp⟩
  have h := hp (List.replicate (p.eval y₀.length + 1) false)
  simp only [List.length_replicate] at h
  omega

/-- The identity map on `List Bool` is not an average-case one-way function. -/
theorem not_isAverageCaseOneWay_id : ¬ IsAverageCaseOneWay id := by
  intro h
  have hl := h.isLengthWorstCaseOneWay
  rcases (isLengthWorstCaseOneWay_iff.mp hl).2 Prod.fst
      (computableInPolyTime_fst (id : List Bool → List Bool) id) with ⟨x, hx⟩
  exact hx rfl

/-- The identity map on `List Bool` is not a worst-case one-way function. -/
theorem not_isWorstCaseOneWay_id : ¬ IsWorstCaseOneWay id := by
  intro h
  rcases (isWorstCaseOneWay_iff.mp h).2.2 id
      (computableInPolyTime_id (id : List Bool → List Bool)) with ⟨x, hx⟩
  exact hx rfl

/-- Constant maps on `List Bool` are not average-case one-way functions. -/
theorem not_isAverageCaseOneWay_const (y₀ : List Bool) :
    ¬ IsAverageCaseOneWay (fun _ : List Bool ↦ y₀) := by
  intro h
  have hl := h.isLengthWorstCaseOneWay
  rcases (isLengthWorstCaseOneWay_iff.mp hl).2 (fun _ ↦ [])
      (computableInPolyTime_const
        (encodeProdList (id : List Bool → List Bool) id) (id : List Bool → List Bool) []) with
    ⟨_, hx⟩
  exact hx rfl

/-- Constant maps on `List Bool` are not worst-case one-way functions. -/
theorem not_isWorstCaseOneWay_const (y₀ : List Bool) :
    ¬ IsWorstCaseOneWay (fun _ : List Bool ↦ y₀) := by
  intro h
  rcases (isWorstCaseOneWay_iff.mp h).2.2 (fun _ ↦ [])
      (computableInPolyTime_const (id : List Bool → List Bool) id []) with ⟨_, hx⟩
  exact hx rfl

end PaperLib.Computability
