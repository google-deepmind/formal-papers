/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BPP
public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.ThreeSAT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Self-Reducibility Collapse of `NP ∩ BPP` to `RP`

If 3-SAT belongs to `BPP`, then 3-SAT belongs to `RP`, and consequently `RP = NP` on every encoded
instance type (Ko 1982; Zachos 1983; Motwani and Raghavan 1995, Exercise 1.15). The proof amplifies
the `BPP` decider for `threeSATLanguage` via independent majority voting to error `≤ 2 ^ -(L + 2)`,
runs deterministic polynomial-time downward self-reduction over `ThreeSATInstance`, and checks the
candidate truth assignment deterministically so unsatisfiable formulas have zero acceptance
probability. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Computability.InRP`: one-sided-error randomized polynomial time over a finite-alphabet
  encoding.
* `PaperLib.Computability.RP`, `PaperLib.Computability.BPP`, `PaperLib.Computability.NP`:
  complexity classes for injective binary encodings `enc : α ↪ List Bool`.
* `PaperLib.Computability.encThreeSAT`: canonical injective binary embedding of `ThreeSATInstance`.

## Main results

* `PaperLib.Computability.sat_mem_RP_of_mem_BPP`: if `threeSATLanguage ∈ BPP encThreeSAT`, then
  `threeSATLanguage ∈ RP encThreeSAT`.
* `PaperLib.Computability.RP_eq_NP_of_SAT_mem_BPP`: if `threeSATLanguage ∈ BPP encThreeSAT`, then
  `RP enc = NP enc` for every injective binary encoding `enc`.
* `PaperLib.Computability.RP_eq_NP_of_NP_subset_BPP`: if `NP encThreeSAT ⊆ BPP encThreeSAT`, then
  `RP enc = NP enc` for every injective binary encoding `enc`.

## References

* Ker-I Ko, *Some observations on the probabilistic algorithms and NP-hard problems*,
  Information Processing Letters 14(1):39–43, 1982, doi:10.1016/0020-0190(82)90139-9.
* Rajeev Motwani and Prabhakar Raghavan, *Randomized Algorithms*, Cambridge University Press,
  1995, ISBN 978-0-521-47465-8, Exercise 1.15.
-/

public section

namespace PaperLib.Computability

open _root_.Computability
open scoped BigOperators

/-! ### 1. Complexity Classes `RP`, `BPP`, `NP` and Basic Closure Properties -/

/-- One-sided-error randomized polynomial time ($\mathrm{RP}$) over an encoding `ea : α → List αΓ`:
yes-instances are accepted on at least half of random tapes, while no-instances are rejected on
every random tape. -/
def InRP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (r : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
      ∀ x : α,
        let m := r.eval (ea x).length
        (x ∈ L → 2 ^ m ≤ 2 * (acceptCoinFinset V x m).card) ∧
        (x ∉ L → ∀ coins : Fin m → Bool, V (x, List.ofFn coins) = false)

/-- One-sided-error randomized polynomial time for an injective binary encoding. -/
@[expose] def RP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | InRP enc L}

/-- Bounded-error probabilistic polynomial time for an injective binary encoding. -/
@[expose] def BPP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | InBPP enc L}

/-- Nondeterministic polynomial time for an injective binary encoding. -/
@[expose] def NP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | InNP enc L}

/-- Canonical injective binary embedding of `ThreeSATInstance`. -/
@[expose] def encThreeSAT : ThreeSATInstance ↪ List Bool :=
  ⟨encodeThreeSAT, encodeThreeSAT_injective⟩

@[simp]
theorem encThreeSAT_apply (Φ : ThreeSATInstance) : encThreeSAT Φ = encodeThreeSAT Φ := rfl

private lemma polynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b hab
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp hab) (hq hab)
  | monomial d c =>
    intro a b hab
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

private lemma card_filter_take_eq_mul {n m : ℕ} (hnm : n ≤ m) (P : List Bool → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun r : Fin m → Bool ↦ P ((List.ofFn r).take n)).card =
      2 ^ (m - n) * (Finset.univ.filter fun u : Fin n → Bool ↦ P (List.ofFn u)).card := by
  let splitEquiv : (Fin m → Bool) ≃ (Fin n → Bool) × (Fin (m - n) → Bool) :=
    { toFun := fun r ↦ (fun i ↦ r ⟨i.val, i.isLt.trans_le hnm⟩,
        fun j ↦ r ⟨n + j.val, by omega⟩)
      invFun := fun pq i ↦
        if hi : i.val < n then pq.1 ⟨i.val, hi⟩ else pq.2 ⟨i.val - n, by omega⟩
      left_inv := fun r ↦ by
        ext i
        by_cases hi : i.val < n
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨p, q⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hn : ¬ (n + i.val < n) := by omega
          simp [hn] }
  have htake : ∀ r : Fin m → Bool, (List.ofFn r).take n = List.ofFn (splitEquiv r).1 := by
    intro r
    apply List.ext_getElem
    · simp [Nat.min_eq_left hnm]
    · intro i hi1 hi2
      simp [splitEquiv]
  have hbij :
      (Finset.univ.filter fun r : Fin m → Bool ↦ P ((List.ofFn r).take n)).card =
        (Finset.univ.filter fun pq : (Fin n → Bool) × (Fin (m - n) → Bool) ↦
          P (List.ofFn pq.1)).card := by
    refine Finset.card_bij (fun r _ ↦ splitEquiv r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [← htake r]
    · intro r₁ _ r₂ _ heq
      exact splitEquiv.injective heq
    · intro pq hpq
      refine ⟨splitEquiv.symm pq, ?_, splitEquiv.apply_symm_apply pq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
      rwa [htake, splitEquiv.apply_symm_apply]
  rw [hbij]
  have hprod :
      (Finset.univ.filter fun pq : (Fin n → Bool) × (Fin (m - n) → Bool) ↦
        P (List.ofFn pq.1)) =
        (Finset.univ.filter fun u : Fin n → Bool ↦ P (List.ofFn u)) ×ˢ
          (Finset.univ : Finset (Fin (m - n) → Bool)) := by
    ext ⟨u, v⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_comm]

private lemma card_filter_true_add_false {α : Type*} [Fintype α] (f : α → Bool) :
    (Finset.univ.filter fun a ↦ f a = true).card +
      (Finset.univ.filter fun a ↦ f a = false).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ Bool.false_ne_true (h2.symm.trans h1))]
  have hun : (Finset.univ.filter fun a ↦ f a = true) ∪
      (Finset.univ.filter fun a ↦ f a = false) = Finset.univ := by
    ext a; cases f a <;> simp
  rw [hun, Finset.card_univ]

/-- **`RP ⊆ NP`** for every finite-alphabet encoding. -/
theorem InRP.inNP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (hL : InRP ea L) : InNP ea L := by
  rcases hL with ⟨r, V, hVP, hVL⟩
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hlen : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
    (computableInPolyTime_snd ea (id : List Bool → List Bool)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hr : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ r.eval (ea p.1).length) :=
    (computableInPolyTime_fst ea (id : List Bool → List Bool)).comp
      (computableInPolyTime_evalPoly_unary ea r)
  let V' : α × List Bool → Bool := fun p ↦ decide (p.2.length = r.eval (ea p.1).length) && V p
  have hV' : ComputableInPolyTime enc encodeBool V' := (polyTime_eq hlen hr).and hVP
  refine inNP_iff.mpr ⟨r, V', hV', fun x ↦ ?_⟩
  obtain ⟨hyes, hno⟩ := hVL x
  constructor
  · intro hx
    have hcard := hyes hx
    have hpos : 0 < (acceptCoinFinset V x (r.eval (ea x).length)).card := by
      have : 0 < 2 ^ r.eval (ea x).length := by positivity
      omega
    obtain ⟨coins, hcoins⟩ := Finset.card_pos.mp hpos
    refine ⟨List.ofFn coins, by simp, ?_⟩
    simp only [V', List.length_ofFn, decide_true, Bool.true_and]
    exact mem_acceptCoinFinset.mp hcoins
  · rintro ⟨w, -, hw⟩
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hw
    by_contra hx
    let coins : Fin (r.eval (ea x).length) → Bool := fun i ↦ w[i.val]'(by omega)
    have hof : List.ofFn coins = w := by
      apply List.ext_getElem
      · simp [hw.1]
      · intro i hi1 hi2
        simp [coins]
    have hf := hno hx coins
    rw [hof, hw.2] at hf
    cases hf

/-- `RP` is closed downward under polynomial-time many-one reductions. -/
theorem InRP.of_manyOneReducible {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InRP eb L₂) : InRP ea L₁ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hfP, hfL⟩
  rcases computableInPolyTime_iff.mp hfP with ⟨Mf⟩
  rcases h₂ with ⟨r₂, V₂, hVP, hVL⟩
  let B : Polynomial ℕ := Mf.outputBoundPoly
  let r₁ : Polynomial ℕ := r₂.comp B
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hfx : ComputableInPolyTime enc eb (fun p : α × List Bool ↦ f p.1) :=
    (computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hfP
  have hm : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ r₂.eval (eb (f p.1)).length) :=
    hfx.comp (computableInPolyTime_evalPoly_unary eb r₂)
  have hcoins : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2) :=
    computableInPolyTime_snd ea (id : List Bool → List Bool)
  have htrunc : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (r₂.eval (eb (f p.1)).length)) :=
    (hcoins.prodMk hm).comp computableInPolyTime_list_take
  let V₁ : α × List Bool → Bool := fun p ↦ V₂ (f p.1, p.2.take (r₂.eval (eb (f p.1)).length))
  have hV₁P : ComputableInPolyTime enc encodeBool V₁ := (hfx.prodMk htrunc).comp hVP
  refine ⟨r₁, V₁, hV₁P, fun x ↦ ?_⟩
  dsimp only
  set m := r₂.eval (eb (f x)).length
  set M := r₁.eval (ea x).length
  have hmM : m ≤ M := by
    dsimp only [m, M, r₁]
    rw [Polynomial.eval_comp]
    exact polynomial_eval_mono r₂ (Mf.length_output_le x)
  have hpow : 2 ^ M = 2 ^ (M - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmM]
  obtain ⟨hyes, hno⟩ := hVL (f x)
  rw [hfL x]
  refine ⟨fun hx ↦ ?_, fun hx coins ↦ ?_⟩
  · have hcard : (acceptCoinFinset V₁ x M).card =
        2 ^ (M - m) * (acceptCoinFinset V₂ (f x) m).card := by
      simpa only [acceptCoinFinset, V₁] using
        card_filter_take_eq_mul hmM (fun w ↦ V₂ (f x, w) = true)
    rw [hcard, hpow]
    calc 2 ^ (M - m) * 2 ^ m ≤ 2 ^ (M - m) * (2 * (acceptCoinFinset V₂ (f x) m).card) :=
          Nat.mul_le_mul_left _ (hyes hx)
      _ = 2 * (2 ^ (M - m) * (acceptCoinFinset V₂ (f x) m).card) := by ring
  · dsimp only [V₁]
    let u : Fin m → Bool := fun i ↦ coins ⟨i.val, i.isLt.trans_le hmM⟩
    have htake : (List.ofFn coins).take m = List.ofFn u := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hmM]
      · intro i hi1 hi2
        simp [u]
    rw [htake]
    exact hno hx u

/-- `RP enc ⊆ NP enc` for every injective binary encoding `enc`. -/
theorem RP_subset_NP {α : Type} (enc : α ↪ List Bool) : RP enc ⊆ NP enc :=
  fun _ hA ↦ hA.inNP

/-! ### 2. Exponential Error Amplification for `BPP` via Independent Majority Voting -/

private lemma nine_mul_le_two_mul_sq {b g : ℕ} (h3b : 3 * b ≤ b + g) :
    9 * (b * g) ≤ 2 * (b + g) ^ 2 := by
  zify at h3b ⊢
  nlinarith

private lemma majority_bad_count_le {m t : ℕ} {Bad : Finset (Fin m → Bool)}
    (hBad : 3 * Bad.card ≤ 2 ^ m) :
    let K := 2 * t + 1
    9 ^ t * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
        t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Bad).card).card ≤
      8 ^ t * (2 ^ m) ^ K := by
  intro K
  set b := Bad.card
  set g := 2 ^ m - b
  have hbg : b + g = 2 ^ m := Nat.add_sub_of_le (by omega)
  have h3b : 3 * b ≤ b + g := by omega
  have hbleg : b ≤ g := by omega
  have h9bg : 9 * (b * g) ≤ 2 * (2 ^ m) ^ 2 := by
    rw [← hbg]; exact nine_mul_le_two_mul_sq h3b
  have hcard_compl : (Badᶜ : Finset (Fin m → Bool)).card = g := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  let badSet (F : Fin K → Fin m → Bool) : Finset (Fin K) :=
    Finset.univ.filter fun j : Fin K ↦ F j ∈ Bad
  let fiber (S : Finset (Fin K)) : Finset (Fin K → Fin m → Bool) :=
    Finset.univ.filter fun F ↦ badSet F = S
  have hfiber_card (S : Finset (Fin K)) :
      (fiber S).card = b ^ S.card * g ^ (K - S.card) := by
    have hmem : fiber S = Fintype.piFinset fun j : Fin K ↦ if j ∈ S then Bad else Badᶜ := by
      ext F
      simp only [fiber, badSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.ext_iff]
      constructor
      · intro h j
        have hj := h j
        by_cases hjS : j ∈ S
        · simp [hjS, hj.mpr hjS]
        · simp [hjS, mt hj.mp hjS]
      · intro h j
        have hj := h j
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte] at hj; simp [hjS, hj]
        · simp only [hjS, ↓reduceIte, Finset.mem_compl] at hj; simp [hjS, hj]
    rw [hmem, Fintype.card_piFinset]
    have hprod : (∏ j : Fin K, (if j ∈ S then Bad else Badᶜ).card) =
        (∏ j ∈ S, b) * (∏ j ∈ Sᶜ, g) := by
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ by simp [hj, b]
      · refine Finset.prod_congr rfl fun j hj ↦ by
          have hj' : j ∉ S := Finset.mem_compl.mp hj
          simp [hj', hcard_compl]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  have hsingle (S : Finset (Fin K)) (hS : t + 1 ≤ S.card) :
      3 * 9 ^ t * (fiber S).card ≤ 2 ^ t * (2 ^ m) ^ K := by
    rw [hfiber_card S]
    have hSle : S.card ≤ K := by simpa using Finset.card_le_univ S
    set d := S.card - (t + 1)
    have hS_eq : S.card = (t + 1) + d := by omega
    have hKS_eq : K - S.card = t - d := by omega
    have hd_le : d ≤ t := by omega
    have hterm : b ^ S.card * g ^ (K - S.card) ≤ b * (b * g) ^ t := by
      calc b ^ S.card * g ^ (K - S.card)
          = b ^ (t + 1) * b ^ d * g ^ (t - d) := by rw [hKS_eq, hS_eq, pow_add, mul_assoc]
        _ ≤ b ^ (t + 1) * g ^ d * g ^ (t - d) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbleg d))
        _ = b ^ (t + 1) * g ^ (d + (t - d)) := by rw [mul_assoc, ← pow_add]
        _ = b * (b * g) ^ t := by
            rw [Nat.add_sub_of_le hd_le, pow_succ', mul_assoc, mul_pow]
    calc 3 * 9 ^ t * (b ^ S.card * g ^ (K - S.card))
        ≤ 3 * 9 ^ t * (b * (b * g) ^ t) := Nat.mul_le_mul_left _ hterm
      _ = (3 * b) * (9 * (b * g)) ^ t := by rw [mul_pow]; ring
      _ ≤ 2 ^ m * (2 * (2 ^ m) ^ 2) ^ t :=
          Nat.mul_le_mul hBad (Nat.pow_le_pow_left h9bg t)
      _ = 2 ^ t * (2 ^ m) ^ K := by
          rw [mul_pow, ← pow_mul, show 2 * t = K - 1 by omega]
          have hK1 : K = (K - 1) + 1 := by omega
          conv_rhs => rw [hK1, pow_succ]
          ring
  have hdecomp :
      (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦ t + 1 ≤ (badSet F).card).card =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) ↦ t + 1 ≤ S.card), (fiber S).card := by
    have hbi :
        (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦ t + 1 ≤ (badSet F).card) =
          (Finset.univ.filter fun S : Finset (Fin K) ↦ t + 1 ≤ S.card).biUnion fiber := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
      exact ⟨fun h ↦ ⟨badSet F, h, rfl⟩, fun ⟨S, hS, hEq⟩ ↦ hEq ▸ hS⟩
    rw [hbi, Finset.card_biUnion]
    intro S₁ _ S₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hsum :
      3 * 9 ^ t * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
          t + 1 ≤ (badSet F).card).card ≤
        3 * 8 ^ t * (2 ^ m) ^ K := by
    rw [hdecomp, Finset.mul_sum]
    have hpowK : 2 ^ K * 2 ^ t = 2 * 8 ^ t := by
      have h2t : 2 ^ (2 * t) * 2 ^ t = 8 ^ t := by
        rw [← pow_add, show 2 * t + t = 3 * t by omega, pow_mul]
        norm_num
      dsimp only [K]
      rw [pow_succ, mul_assoc, mul_comm 2 (2 ^ t), ← mul_assoc, h2t, mul_comm]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) ↦ t + 1 ≤ S.card),
            3 * 9 ^ t * (fiber S).card
        ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin K) ↦ t + 1 ≤ S.card),
            2 ^ t * (2 ^ m) ^ K :=
          Finset.sum_le_sum fun S hS ↦ hsingle S (Finset.mem_filter.mp hS).2
      _ = (Finset.univ.filter (fun S : Finset (Fin K) ↦ t + 1 ≤ S.card)).card *
            (2 ^ t * (2 ^ m) ^ K) := by simp
      _ ≤ (Finset.univ : Finset (Finset (Fin K))).card * (2 ^ t * (2 ^ m) ^ K) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = 2 ^ K * (2 ^ t * (2 ^ m) ^ K) := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      _ = 2 * 8 ^ t * (2 ^ m) ^ K := by rw [← mul_assoc, hpowK]
      _ ≤ 3 * 8 ^ t * (2 ^ m) ^ K := by
          have : 0 ≤ 8 ^ t * (2 ^ m) ^ K := Nat.zero_le _
          nlinarith
  have h3 : 3 * (9 ^ t * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
      t + 1 ≤ (badSet F).card).card) ≤ 3 * (8 ^ t * (2 ^ m) ^ K) := by
    simpa only [mul_assoc] using hsum
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

private lemma amplify_exp_of_inBPP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (hBPP : InBPP ea L) (q : Polynomial ℕ) :
    ∃ (p₀ : Polynomial ℕ) (V₀ : α × List Bool → Bool),
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V₀ ∧
      ∀ x : α,
        let N := p₀.eval (ea x).length
        (x ∈ L → 2 ^ q.eval (ea x).length *
          (Finset.univ.filter fun u : Fin N → Bool ↦ V₀ (x, List.ofFn u) = false).card ≤ 2 ^ N) ∧
        (x ∉ L → 2 ^ q.eval (ea x).length *
          (Finset.univ.filter fun u : Fin N → Bool ↦ V₀ (x, List.ofFn u) = true).card ≤ 2 ^ N) := by
  rcases inBPP_iff.mp hBPP with ⟨r, V, hVP, hVL⟩
  let repsPoly : Polynomial ℕ := Polynomial.C 12 * q + Polynomial.C 1
  let p₀ : Polynomial ℕ := repsPoly * r
  let V₀ : α × List Bool → Bool := fun p ↦
    let n := (ea p.1).length
    let t := 6 * q.eval n
    let m := r.eval n
    let cnt := ((List.range (2 * t + 1)).filter fun j ↦
      V (p.1, (p.2.drop (j * m)).take m)).length
    decide (t + 1 ≤ cnt)
  have hV₀P : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool V₀ := by
    let enc := encodeProdList ea (id : List Bool → List Bool)
    have hx := computableInPolyTime_fst ea (id : List Bool → List Bool)
    have hcoins := computableInPolyTime_snd ea (id : List Bool → List Bool)
    have ht : ComputableInPolyTime enc unaryUnit
        (fun p : α × List Bool ↦ 6 * q.eval (ea p.1).length) :=
      polyTime_mul (computableInPolyTime_const enc unaryUnit 6)
        (hx.comp (computableInPolyTime_evalPoly_unary ea q))
    have hK : ComputableInPolyTime enc unaryUnit
        (fun p : α × List Bool ↦ 2 * (6 * q.eval (ea p.1).length) + 1) :=
      polyTime_add (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) ht)
        (computableInPolyTime_const enc unaryUnit 1)
    have hm : ComputableInPolyTime enc unaryUnit
        (fun p : α × List Bool ↦ r.eval (ea p.1).length) :=
      hx.comp (computableInPolyTime_evalPoly_unary ea r)
    have hpred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
        (fun z : (α × List Bool) × ℕ ↦
          V (z.1.1, (z.1.2.drop (z.2 * r.eval (ea z.1.1).length)).take
            (r.eval (ea z.1.1).length))) := by
      have hp := computableInPolyTime_fst enc unaryUnit
      have hj := computableInPolyTime_snd enc unaryUnit
      have hdrop := polyTime_list_drop (hp.comp hcoins) (polyTime_mul hj (hp.comp hm))
      have hblk := (hdrop.prodMk (hp.comp hm)).comp computableInPolyTime_list_take
      exact ((hp.comp hx).prodMk hblk).comp hVP
    have hcnt : ComputableInPolyTime enc unaryUnit
        (fun p : α × List Bool ↦
          ((List.range (2 * (6 * q.eval (ea p.1).length) + 1)).filter fun j ↦
            V (p.1, (p.2.drop (j * r.eval (ea p.1).length)).take
              (r.eval (ea p.1).length))).length) :=
      hK.count_lt hpred
    exact polyTime_le (polyTime_add ht (computableInPolyTime_const enc unaryUnit 1)) hcnt
  refine ⟨p₀, V₀, hV₀P, fun x ↦ ?_⟩
  set n := (ea x).length
  set qv := q.eval n
  set t := 6 * qv
  set K := 2 * t + 1
  set m := r.eval n
  have hN_eq : p₀.eval n = K * m := by
    simp only [p₀, repsPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, K, t, qv,
      m]
    ring
  let splitEquiv : (Fin (K * m) → Bool) ≃ (Fin K → Fin m → Bool) :=
    { toFun := fun u j k ↦ u ⟨j.val * m + k.val, by
        have hj := j.isLt; have hk := k.isLt
        calc j.val * m + k.val < j.val * m + m := Nat.add_lt_add_left hk _
          _ = (j.val + 1) * m := by ring
          _ ≤ K * m := Nat.mul_le_mul_right m hj⟩
      invFun := fun F idx ↦
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
          have hlt := idx.isLt; simp [h] at hlt
        F ⟨idx.val / m, Nat.div_lt_of_lt_mul (mul_comm K m ▸ idx.isLt)⟩
          ⟨idx.val % m, Nat.mod_lt idx.val hm0⟩
      left_inv := fun u ↦ by
        funext idx
        dsimp only
        congr 1; apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
      right_inv := fun F ↦ by
        funext j k
        have hm0 : 0 < m := Nat.zero_lt_of_lt k.isLt
        dsimp only
        congr 1
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt] }
  have hblock (u : Fin (K * m) → Bool) (j : Fin K) :
      ((List.ofFn u).drop (j.val * m)).take m = List.ofFn (splitEquiv u j) := by
    apply List.ext_getElem
    · have hle : j.val * m + m ≤ K * m := by
        calc j.val * m + m = (j.val + 1) * m := by ring
          _ ≤ K * m := Nat.mul_le_mul_right m j.isLt
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, splitEquiv,
        Equiv.coe_fn_mk]
  have hcnt_eq (u : Fin (K * m) → Bool) :
      ((List.range K).filter fun j ↦ V (x, ((List.ofFn u).drop (j * m)).take m)).length =
        (Finset.univ.filter fun j : Fin K ↦ V (x, List.ofFn (splitEquiv u j)) = true).card := by
    have hnodup : ((List.range K).filter fun j ↦
        V (x, ((List.ofFn u).drop (j * m)).take m)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun j hj ↦ ⟨j, List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hj)).1⟩) ?_ ?_ ?_
    · intro j hj
      have hjm := List.mem_filter.mp (List.mem_toFinset.mp hj)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hblock u ⟨j, List.mem_range.mp hjm.1⟩]
      exact hjm.2
    · intro j₁ _ j₂ _ h
      exact congrArg (Fin.val : Fin K → ℕ) h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.val, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨j.isLt, ?_⟩
      rw [hblock u j]
      exact hj
  have hpow_step : 2 ^ qv * 8 ^ t ≤ 9 ^ t := by
    have h6 : 2 * 8 ^ 6 ≤ 9 ^ 6 := by norm_num
    calc 2 ^ qv * 8 ^ t = 2 ^ qv * (8 ^ 6) ^ qv := by rw [← pow_mul]
      _ = (2 * 8 ^ 6) ^ qv := (mul_pow _ _ _).symm
      _ ≤ (9 ^ 6) ^ qv := Nat.pow_le_pow_left h6 qv
      _ = 9 ^ t := by rw [← pow_mul]
  have hstep_from_bad (bval : Bool)
      (hBad : 3 * (Finset.univ.filter fun c : Fin m → Bool ↦ V (x, List.ofFn c) = bval).card ≤
        2 ^ m) :
      2 ^ qv * (Finset.univ.filter fun u : Fin (K * m) → Bool ↦
          t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦
            V (x, List.ofFn (splitEquiv u j)) = bval).card).card ≤ 2 ^ (K * m) := by
    set Bad := Finset.univ.filter fun c : Fin m → Bool ↦ V (x, List.ofFn c) = bval
    have hcard_eq :
        (Finset.univ.filter fun u : Fin (K * m) → Bool ↦
          t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦
            V (x, List.ofFn (splitEquiv u j)) = bval).card).card =
        (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
          t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Bad).card).card := by
      refine Finset.card_bij (fun u _ ↦ splitEquiv u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h; exact splitEquiv.injective h
      · intro F hF
        refine ⟨splitEquiv.symm F, ?_, splitEquiv.apply_symm_apply F⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad,
          splitEquiv.apply_symm_apply] at hF ⊢
        exact hF
    rw [hcard_eq]
    have hmaj : 9 ^ t * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
        t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Bad).card).card ≤
        8 ^ t * 2 ^ (K * m) := by
      have h1 := majority_bad_count_le (t := t) hBad
      dsimp only at h1
      have hpowM : (2 ^ m) ^ (2 * t + 1) = 2 ^ (K * m) := by
        dsimp only [K]; rw [← pow_mul, mul_comm]
      rwa [hpowM] at h1
    have h9 : 9 ^ t * (2 ^ qv * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
        t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Bad).card).card) ≤
        9 ^ t * 2 ^ (K * m) := by
      calc 9 ^ t * (2 ^ qv * _)
          = 2 ^ qv * (9 ^ t * _) := by ring
        _ ≤ 2 ^ qv * (8 ^ t * 2 ^ (K * m)) := Nat.mul_le_mul_left _ hmaj
        _ = (2 ^ qv * 8 ^ t) * 2 ^ (K * m) := by ring
        _ ≤ 9 ^ t * 2 ^ (K * m) := Nat.mul_le_mul_right _ hpow_step
    exact Nat.le_of_mul_le_mul_left h9 (by positivity)
  obtain ⟨hyes, hno⟩ := hVL x
  dsimp only
  rw [hN_eq]
  constructor
  · intro hx
    have hacc := hyes hx
    have htot := card_filter_true_add_false (fun c : Fin m → Bool ↦ V (x, List.ofFn c))
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at htot
    have hbad_le : 3 * (Finset.univ.filter fun c : Fin m → Bool ↦
        V (x, List.ofFn c) = false).card ≤ 2 ^ m := by
      change 2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun c : Fin m → Bool ↦
        V (x, List.ofFn c) = true).card at hacc
      omega
    have hsub : (Finset.univ.filter fun u : Fin (K * m) → Bool ↦ V₀ (x, List.ofFn u) = false) =
        (Finset.univ.filter fun u : Fin (K * m) → Bool ↦
          t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦
            V (x, List.ofFn (splitEquiv u j)) = false).card) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change decide (t + 1 ≤ ((List.range K).filter fun j ↦
        V (x, ((List.ofFn u).drop (j * m)).take m)).length) = false ↔ _
      rw [hcnt_eq u, decide_eq_false_iff_not, not_le]
      have hsumK := card_filter_true_add_false
        (fun j : Fin K ↦ V (x, List.ofFn (splitEquiv u j)))
      simp only [Fintype.card_fin] at hsumK
      omega
    rw [hsub]
    exact hstep_from_bad false hbad_le
  · intro hx
    have hbad_le : 3 * (Finset.univ.filter fun c : Fin m → Bool ↦
        V (x, List.ofFn c) = true).card ≤ 2 ^ m := hno hx
    have hsub : (Finset.univ.filter fun u : Fin (K * m) → Bool ↦ V₀ (x, List.ofFn u) = true) =
        (Finset.univ.filter fun u : Fin (K * m) → Bool ↦
          t + 1 ≤ (Finset.univ.filter fun j : Fin K ↦
            V (x, List.ofFn (splitEquiv u j)) = true).card) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change decide (t + 1 ≤ ((List.range K).filter fun j ↦
        V (x, ((List.ofFn u).drop (j * m)).take m)).length) = true ↔ _
      rw [hcnt_eq u, decide_eq_true_eq]
    rw [hsub]
    exact hstep_from_bad true hbad_le

/-! ### 3. Downward Self-Reduction on `ThreeSATInstance` and Ko's Theorem -/

private def unitClause3 {n : ℕ} (i : Fin n) (b : Bool) : ThreeSATClause n :=
  ((i, b), (i, b), (i, b))

private lemma satisfies_unitClause3 {n : ℕ} (i : Fin n) (b : Bool) (τ : Fin n → Bool) :
    (unitClause3 i b).Satisfies τ ↔ τ i = b := by
  simp [unitClause3, ThreeSATClause.Satisfies]

private def withPrefix (Φ : ThreeSATInstance) (bits : List Bool) : ThreeSATInstance where
  numVars := Φ.numVars
  clauses := Φ.clauses ++
    (List.finRange (min bits.length Φ.numVars)).map fun i ↦
      unitClause3 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩ (bits.getD i.val false)

private lemma encodeThreeSAT_withPrefix (Φ : ThreeSATInstance) (bits : List Bool) :
    encodeThreeSAT (withPrefix Φ bits) =
      encodeThreeSAT Φ ++
        (List.range (min bits.length Φ.numVars)).flatMap fun i ↦
          let u := encodeUnaryNat i ++ encodeUnaryNat (cond (bits.getD i false) 1 0)
          u ++ u ++ u := by
  simp only [encodeThreeSAT, withPrefix, List.flatMap_append, List.append_assoc]
  congr 1; congr 1
  rw [List.flatMap_map]
  have hfr : (List.finRange (min bits.length Φ.numVars)).map Fin.val =
      List.range (min bits.length Φ.numVars) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [← hfr, List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  simp only [unitClause3]

private noncomputable def satQueryBoundPoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X * Polynomial.X + Polynomial.C 7 * Polynomial.X

private lemma length_encodeThreeSAT_le_withPrefix (Φ : ThreeSATInstance) (bits : List Bool) :
    (encodeThreeSAT Φ).length ≤ (encodeThreeSAT (withPrefix Φ bits)).length := by
  rw [encodeThreeSAT_withPrefix, List.length_append]
  omega

private lemma length_withPrefix_le (Φ : ThreeSATInstance) (bits : List Bool) :
    (encodeThreeSAT (withPrefix Φ bits)).length ≤
      satQueryBoundPoly.eval (encodeThreeSAT Φ).length := by
  rw [encodeThreeSAT_withPrefix, List.length_append]
  set L := (encodeThreeSAT Φ).length
  have hnv : Φ.numVars ≤ L := le_length_encodeThreeSAT Φ
  have hflat : ∀ (l : List ℕ) (M : ℕ), (∀ i ∈ l, i < M) →
      (l.flatMap fun i ↦
        let u := encodeUnaryNat i ++ encodeUnaryNat (cond (bits.getD i false) 1 0)
        u ++ u ++ u).length ≤ l.length * (3 * M + 6) := by
    intro l M hM
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hx : x < M := hM x List.mem_cons_self
      have hxs := ih fun y hy ↦ hM y (List.mem_cons_of_mem _ hy)
      have hu : (encodeUnaryNat x ++ encodeUnaryNat (cond (bits.getD x false) 1 0)).length ≤
          M + 2 := by
        simp only [encodeUnaryNat, List.length_append, List.length_replicate, List.length_singleton]
        cases bits.getD x false <;> simp <;> omega
      have h3u : ((encodeUnaryNat x ++ encodeUnaryNat (cond (bits.getD x false) 1 0)) ++
          (encodeUnaryNat x ++ encodeUnaryNat (cond (bits.getD x false) 1 0)) ++
          (encodeUnaryNat x ++ encodeUnaryNat (cond (bits.getD x false) 1 0))).length ≤
          3 * M + 6 := by
        simp only [List.length_append] at hu ⊢; omega
      nlinarith
  have h1 := hflat (List.range (min bits.length Φ.numVars)) Φ.numVars
    fun i hi ↦ by have := List.mem_range.mp hi; omega
  rw [List.length_range] at h1
  have hmin : min bits.length Φ.numVars ≤ L := (Nat.min_le_right _ _).trans hnv
  have h2 : min bits.length Φ.numVars * (3 * Φ.numVars + 6) ≤ L * (3 * L + 6) :=
    Nat.mul_le_mul hmin (by omega)
  simp only [satQueryBoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  nlinarith

private lemma computableInPolyTime_withPrefix :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
      encodeThreeSAT (fun p : ThreeSATInstance × List Bool ↦ withPrefix p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  have hΦ := computableInPolyTime_fst encodeThreeSAT (id : List Bool → List Bool)
  have hbits := computableInPolyTime_snd encodeThreeSAT (id : List Bool → List Bool)
  have hnv : ComputableInPolyTime enc unaryUnit
      (fun p : ThreeSATInstance × List Bool ↦ p.1.numVars) :=
    hΦ.comp computableInPolyTime_numVars_threeSAT
  have hblen : ComputableInPolyTime enc unaryUnit
      (fun p : ThreeSATInstance × List Bool ↦ p.2.length) :=
    hbits.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hmin : ComputableInPolyTime enc unaryUnit
      (fun p : ThreeSATInstance × List Bool ↦ min p.2.length p.1.numVars) :=
    (ComputableInPolyTime.ite (polyTime_le hblen hnv) hblen hnv).of_eq fun p ↦ by
      simp only [decide_eq_true_eq, min_def]
  have hchunk : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (ThreeSATInstance × List Bool) × ℕ ↦
        let u := encodeUnaryNat q.2 ++ encodeUnaryNat (cond (q.1.2.getD q.2 false) 1 0)
        u ++ u ++ u) := by
    have hp := computableInPolyTime_fst enc unaryUnit
    have hi := computableInPolyTime_snd enc unaryUnit
    have hb := polyTime_list_getD (hp.comp hbits) hi
    have hbitU : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
        (fun q : (ThreeSATInstance × List Bool) × ℕ ↦ cond (q.1.2.getD q.2 false) 1 0) :=
      (ComputableInPolyTime.ite hb (computableInPolyTime_const _ unaryUnit 1)
        (computableInPolyTime_const _ unaryUnit 0)).of_eq fun q ↦ by
          simp
    have hencU : ∀ {f : (ThreeSATInstance × List Bool) × ℕ → ℕ},
        ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit f →
        ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
          (fun q ↦ encodeUnaryNat (f q)) := fun hf ↦
      polyTime_list_append
        (polyTime_list_replicate hf (computableInPolyTime_const _ encodeBool true))
        (computableInPolyTime_const _ id [false])
    have hu := polyTime_list_append (hencU hi) (hencU hbitU)
    exact polyTime_list_append (polyTime_list_append hu hu) hu
  have hflat := hmin.build_flatMap_bool hchunk
  have hΦraw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × List Bool ↦ encodeThreeSAT p.1) :=
    computableInPolyTime_of_encode_eq hΦ fun _ ↦ rfl
  exact computableInPolyTime_of_encode_eq (polyTime_list_append hΦraw hflat) fun ⟨Φ, bits⟩ ↦
    encodeThreeSAT_withPrefix Φ bits

private def verifyThreeSAT (Φ : ThreeSATInstance) (w : List Bool) : Bool :=
  (List.range Φ.clauses.length).all fun j ↦
    (w.getD (clauseLit1Var Φ j) false == clauseLit1Pol Φ j) ||
    (w.getD (clauseLit2Var Φ j) false == clauseLit2Pol Φ j) ||
    (w.getD (clauseLit3Var Φ j) false == clauseLit3Pol Φ j)

private lemma verifyThreeSAT_eq_true_iff (Φ : ThreeSATInstance) (w : List Bool) :
    verifyThreeSAT Φ w = true ↔
      ∀ c ∈ Φ.clauses, c.Satisfies (fun i : Fin Φ.numVars ↦ w.getD i.val false) := by
  simp only [verifyThreeSAT, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have h1 := h j hj
    simp only [clauseLit1Var, clauseLit1Pol, clauseLit2Var, clauseLit2Pol, clauseLit3Var,
      clauseLit3Pol, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at h1
    rcases h1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · intro h j hj
    have h1 := h Φ.clauses[j] (List.getElem_mem hj)
    simp only [clauseLit1Var, clauseLit1Pol, clauseLit2Var, clauseLit2Pol, clauseLit3Var,
      clauseLit3Pol, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rcases h1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1

private lemma computableInPolyTime_verifyThreeSAT :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
      encodeBool (fun p : ThreeSATInstance × List Bool ↦ verifyThreeSAT p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  have hΦ := computableInPolyTime_fst encodeThreeSAT (id : List Bool → List Bool)
  have hw := computableInPolyTime_snd encodeThreeSAT (id : List Bool → List Bool)
  have hnc := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hpred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (ThreeSATInstance × List Bool) × ℕ ↦
        (q.1.2.getD (clauseLit1Var q.1.1 q.2) false == clauseLit1Pol q.1.1 q.2) ||
        (q.1.2.getD (clauseLit2Var q.1.1 q.2) false == clauseLit2Pol q.1.1 q.2) ||
        (q.1.2.getD (clauseLit3Var q.1.1 q.2) false == clauseLit3Pol q.1.1 q.2)) := by
    have hp := computableInPolyTime_fst enc unaryUnit
    have hj := computableInPolyTime_snd enc unaryUnit
    have hΦj := (hp.comp hΦ).prodMk hj
    have hlit1 := (polyTime_list_getD (hp.comp hw)
      (hΦj.comp computableInPolyTime_clauseLit1Var)).beq_bool
      (hΦj.comp computableInPolyTime_clauseLit1Pol)
    have hlit2 := (polyTime_list_getD (hp.comp hw)
      (hΦj.comp computableInPolyTime_clauseLit2Var)).beq_bool
      (hΦj.comp computableInPolyTime_clauseLit2Pol)
    have hlit3 := (polyTime_list_getD (hp.comp hw)
      (hΦj.comp computableInPolyTime_clauseLit3Var)).beq_bool
      (hΦj.comp computableInPolyTime_clauseLit3Pol)
    exact (hlit1.or hlit2).or hlit3
  exact (hnc.forall_lt hpred).of_eq fun _ ↦ rfl

private def searchStep (D : ThreeSATInstance → Bool) (Φ : ThreeSATInstance)
    (acc : List Bool) : List Bool :=
  acc ++ [D (withPrefix Φ (acc ++ [true]))]

private def searchThreeSAT (D : ThreeSATInstance → Bool) (Φ : ThreeSATInstance) : List Bool :=
  iterUnary (fun q ↦ searchStep D q.1.1 q.2) (fun _ ↦ []) Φ Φ.numVars

private lemma length_iterUnary_searchStep (D : ThreeSATInstance → Bool)
    (Φ : ThreeSATInstance) (k : ℕ) :
    (iterUnary (fun q ↦ searchStep D q.1.1 q.2) (fun _ ↦ []) Φ k).length = k := by
  induction k with
  | zero => rw [iterUnary_zero]; rfl
  | succ k ih =>
    rw [iterUnary_succ]
    set acc := iterUnary (fun q ↦ searchStep D q.1.1 q.2) (fun _ ↦ []) Φ k
    change (acc ++ [D (withPrefix Φ (acc ++ [true]))]).length = k + 1
    rw [List.length_append, List.length_singleton, ih]

private lemma computableInPolyTime_searchVerifier {p₀ : Polynomial ℕ}
    {V₀ : ThreeSATInstance × List Bool → Bool}
    (hV₀ : ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
      encodeBool V₀) :
    let D : List Bool → ThreeSATInstance → Bool := fun r ψ ↦
      V₀ (ψ, r.take (p₀.eval (encodeThreeSAT ψ).length))
    ComputableInPolyTime (encodeProdList encThreeSAT (id : List Bool → List Bool)) encodeBool
      (fun x : ThreeSATInstance × List Bool ↦ verifyThreeSAT x.1 (searchThreeSAT (D x.2) x.1)) := by
  intro D
  let enc := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  have hΦ := computableInPolyTime_fst encodeThreeSAT (id : List Bool → List Bool)
  have hr := computableInPolyTime_snd encodeThreeSAT (id : List Bool → List Bool)
  have hnv : ComputableInPolyTime enc unaryUnit
      (fun x : ThreeSATInstance × List Bool ↦ x.1.numVars) :=
    hΦ.comp computableInPolyTime_numVars_threeSAT
  let step : ((ThreeSATInstance × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ searchStep (D q.1.1.2) q.1.1.1 q.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have hfst := computableInPolyTime_fst (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)
    have hacc := computableInPolyTime_snd (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)
    have hx := hfst.comp (computableInPolyTime_fst enc unaryUnit)
    have hacc1 := polyTime_list_append hacc (computableInPolyTime_const _ id [true])
    have hψ := ((hx.comp hΦ).prodMk hacc1).comp computableInPolyTime_withPrefix
    have hlen := hψ.comp (computableInPolyTime_evalPoly_unary encodeThreeSAT p₀)
    have htake := ((hx.comp hr).prodMk hlen).comp computableInPolyTime_list_take
    have hbit := (hψ.prodMk htake).comp hV₀
    exact polyTime_list_append hacc
      (polyTime_list_cons hbit (computableInPolyTime_const _ id []))
  have hiter_eq : ∀ (Φ : ThreeSATInstance) (r : List Bool) (j : ℕ),
      iterUnary step (fun _ ↦ []) (Φ, r) j =
        iterUnary (fun q : (ThreeSATInstance × ℕ) × List Bool ↦
          searchStep (D r) q.1.1 q.2) (fun _ ↦ []) Φ j := by
    intro Φ r j
    induction j with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ j ih => rw [iterUnary_succ, iterUnary_succ, ih]
  have hiter := hnv.iterate_unary (computableInPolyTime_const enc id []) hstep Polynomial.X
    fun ⟨Φ, r⟩ j hj ↦ by
      rw [hiter_eq Φ r j, length_iterUnary_searchStep]
      have h1 : Φ.numVars ≤ (encodeThreeSAT Φ).length := le_length_encodeThreeSAT Φ
      simp only [enc, length_encodeProdList, Polynomial.eval_X] at hj ⊢
      omega
  have hsearch : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun x : ThreeSATInstance × List Bool ↦ searchThreeSAT (D x.2) x.1) :=
    hiter.of_eq fun ⟨Φ, r⟩ ↦ hiter_eq Φ r Φ.numVars
  exact (hΦ.prodMk hsearch).comp computableInPolyTime_verifyThreeSAT

private lemma card_branchIndex_lt_two_pow (m : ℕ) :
    Fintype.card (Σ k : Fin m, (Fin k.val → Bool)) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have ih' : (∑ i : Fin m, 2 ^ i.val) < 2 ^ m := by
      simpa [Fintype.card_sigma] using ih
    rw [pow_succ']
    omega

private lemma mem_withPrefix_clauses_iff (Φ : ThreeSATInstance) (bits : List Bool)
    (c : ThreeSATClause Φ.numVars) :
    c ∈ (withPrefix Φ bits).clauses ↔
      c ∈ Φ.clauses ∨
        ∃ (i : ℕ) (hi : i < min bits.length Φ.numVars),
          c = unitClause3 ⟨i, lt_of_lt_of_le hi (Nat.min_le_right _ _)⟩ (bits.getD i false) := by
  change c ∈ Φ.clauses ++
    (List.finRange (min bits.length Φ.numVars)).map (fun i ↦
      unitClause3 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩ (bits.getD i.val false)) ↔ _
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (hc | ⟨i, rfl⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨i.val, i.isLt, rfl⟩
  · rintro (hc | ⟨i, hi, rfl⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩

private lemma verify_searchThreeSAT_of_branchQueries {D : ThreeSATInstance → Bool}
    {Φ : ThreeSATInstance}
    (hD : ∀ (k : Fin Φ.numVars) (bits : Fin k.val → Bool),
      D (withPrefix Φ (List.ofFn bits ++ [true])) = true ↔
        withPrefix Φ (List.ofFn bits ++ [true]) ∈ threeSATLanguage)
    (hΦ : Φ ∈ threeSATLanguage) :
    verifyThreeSAT Φ (searchThreeSAT D Φ) = true := by
  have hsat_prefix : ∀ k ≤ Φ.numVars,
      withPrefix Φ (iterUnary (fun q ↦ searchStep D q.1.1 q.2) (fun _ ↦ []) Φ k) ∈
        threeSATLanguage := by
    intro k hk
    induction k with
    | zero =>
      rw [iterUnary_zero]
      obtain ⟨τ, hτ⟩ := hΦ
      refine ⟨τ, fun c hc ↦ ?_⟩
      rcases (mem_withPrefix_clauses_iff Φ [] c).mp hc with hc | ⟨i, hi, -⟩
      · exact hτ c hc
      · simp at hi
    | succ k ih =>
      have hk_lt : k < Φ.numVars := Nat.lt_of_succ_le hk
      have hprev := ih hk_lt.le
      set acc := iterUnary (fun q ↦ searchStep D q.1.1 q.2) (fun _ ↦ []) Φ k
      have hacc_len : acc.length = k := length_iterUnary_searchStep D Φ k
      let bits : Fin k → Bool := fun i ↦ acc[i.val]'(by omega)
      have hacc_eq : acc = List.ofFn bits := by
        apply List.ext_getElem
        · simp [hacc_len]
        · intro i hi1 hi2; simp [bits]
      rw [iterUnary_succ]
      change withPrefix Φ (acc ++ [D (withPrefix Φ (acc ++ [true]))]) ∈ threeSATLanguage
      have hiff := hD ⟨k, hk_lt⟩ bits
      rw [← hacc_eq] at hiff
      cases hb : D (withPrefix Φ (acc ++ [true]))
      · obtain ⟨τ, hτ⟩ := hprev
        have hτ_prev : ∀ (i : ℕ) (hi : i < k),
            τ ⟨i, hi.trans hk_lt⟩ = acc.getD i false := by
          intro i hi
          have hc' : unitClause3 ⟨i, hi.trans hk_lt⟩ (acc.getD i false) ∈
              (withPrefix Φ acc).clauses :=
            (mem_withPrefix_clauses_iff Φ acc _).mpr (Or.inr ⟨i, by omega, rfl⟩)
          exact (satisfies_unitClause3 _ _ τ).mp (hτ _ hc')
        have hτk : τ ⟨k, hk_lt⟩ = false := by
          apply Bool.eq_false_iff.2 fun htrue ↦
            Bool.false_ne_true <| hb.symm.trans <| hiff.2 ⟨τ, fun c hc ↦ ?_⟩
          rcases (mem_withPrefix_clauses_iff Φ (acc ++ [true]) c).mp hc with hc | ⟨i, hi, rfl⟩
          · exact hτ c ((mem_withPrefix_clauses_iff Φ acc c).mpr (Or.inl hc))
          · have hi_le : i ≤ k := by
              simp only [List.length_append, hacc_len, List.length_singleton] at hi; omega
            refine (satisfies_unitClause3 ⟨i, lt_of_lt_of_le hi (Nat.min_le_right _ _)⟩ _ τ).mpr ?_
            by_cases hik : i < k
            · have hget : (acc ++ [true]).getD i false = acc.getD i false := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega)]
              rw [hget]
              exact hτ_prev i hik
            · have hik_eq : i = k := by omega
              have hfin : (⟨i, lt_of_lt_of_le hi (Nat.min_le_right _ _)⟩ : Fin Φ.numVars) =
                  ⟨k, hk_lt⟩ := Fin.ext hik_eq
              have hget : (acc ++ [true]).getD i false = true := by
                rw [hik_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  hacc_len, Nat.sub_self]; rfl
              exact (congrArg τ hfin).trans (htrue.trans hget.symm)
        refine ⟨τ, fun c hc ↦ ?_⟩
        rcases (mem_withPrefix_clauses_iff Φ (acc ++ [false]) c).mp hc with hc | ⟨i, hi, rfl⟩
        · exact hτ c ((mem_withPrefix_clauses_iff Φ acc c).mpr (Or.inl hc))
        · have hi_le : i ≤ k := by
            simp only [List.length_append, hacc_len, List.length_singleton] at hi; omega
          refine (satisfies_unitClause3 ⟨i, lt_of_lt_of_le hi (Nat.min_le_right _ _)⟩ _ τ).mpr ?_
          by_cases hik : i < k
          · have hget : (acc ++ [false]).getD i false = acc.getD i false := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
            rw [hget]
            exact hτ_prev i hik
          · have hik_eq : i = k := by omega
            have hfin : (⟨i, lt_of_lt_of_le hi (Nat.min_le_right _ _)⟩ : Fin Φ.numVars) =
                ⟨k, hk_lt⟩ := Fin.ext hik_eq
            have hget : (acc ++ [false]).getD i false = false := by
              rw [hik_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                hacc_len, Nat.sub_self]; rfl
            exact (congrArg τ hfin).trans (hτk.trans hget.symm)
      · exact hiff.1 hb
  obtain ⟨τ, hτ⟩ := hsat_prefix Φ.numVars le_rfl
  have hlen : (searchThreeSAT D Φ).length = Φ.numVars :=
    length_iterUnary_searchStep D Φ Φ.numVars
  have hτ_eq : τ = fun i : Fin Φ.numVars ↦ (searchThreeSAT D Φ).getD i.val false := by
    funext i
    have hi_lt : i.val < Φ.numVars := i.isLt
    have hc : unitClause3 i ((searchThreeSAT D Φ).getD i.val false) ∈
        (withPrefix Φ (searchThreeSAT D Φ)).clauses :=
      (mem_withPrefix_clauses_iff Φ (searchThreeSAT D Φ) _).mpr (Or.inr ⟨i.val, by omega, rfl⟩)
    exact (satisfies_unitClause3 i _ τ).mp (hτ _ hc)
  rw [verifyThreeSAT_eq_true_iff, ← hτ_eq]
  intro c hc
  exact hτ c ((mem_withPrefix_clauses_iff Φ (searchThreeSAT D Φ) c).mpr (Or.inl hc))

/-- **Ko's self-reducibility lemma for `3-SAT`**: if `threeSATLanguage` belongs to `BPP`, then
`threeSATLanguage` belongs to `RP`. Running the downward self-reduction against an amplified `BPP`
procedure with error `≤ 2 ^ (-(L + 2))` and checking the candidate assignment deterministically
eliminates all false positives while succeeding on at least three quarters (hence at least half) of
random tapes on every satisfiable formula. -/
theorem sat_mem_RP_of_mem_BPP (hSAT : threeSATLanguage ∈ BPP encThreeSAT) :
    threeSATLanguage ∈ RP encThreeSAT := by
  classical
  obtain ⟨p₀, V₀, hV₀, herr⟩ :=
    amplify_exp_of_inBPP hSAT (Polynomial.X + Polynomial.C 2)
  let p : Polynomial ℕ := p₀.comp satQueryBoundPoly
  let D : List Bool → ThreeSATInstance → Bool := fun r ψ ↦
    V₀ (ψ, r.take (p₀.eval (encodeThreeSAT ψ).length))
  let V : ThreeSATInstance × List Bool → Bool := fun x ↦
    verifyThreeSAT x.1 (searchThreeSAT (D x.2) x.1)
  have hV_poly : ComputableInPolyTime
      (encodeProdList encThreeSAT (id : List Bool → List Bool)) encodeBool V :=
    computableInPolyTime_searchVerifier hV₀
  refine ⟨p, V, hV_poly, fun Φ ↦ ⟨fun hΦ ↦ ?_, fun hΦ r ↦ ?_⟩⟩
  · set L := (encodeThreeSAT Φ).length
    set N := p.eval L
    let Idx := Σ k : Fin Φ.numVars, (Fin k.val → Bool)
    let bq (idx : Idx) : ThreeSATInstance := withPrefix Φ (List.ofFn idx.2 ++ [true])
    let badAt (idx : Idx) : Finset (Fin N → Bool) :=
      Finset.univ.filter fun r : Fin N → Bool ↦
        D (List.ofFn r) (bq idx) != decide (bq idx ∈ threeSATLanguage)
    have hbad_single : ∀ idx : Idx, 4 * 2 ^ L * (badAt idx).card ≤ 2 ^ N := by
      intro idx
      set ψ := bq idx
      have hL_le : L ≤ (encodeThreeSAT ψ).length := length_encodeThreeSAT_le_withPrefix Φ _
      have hψ_le : (encodeThreeSAT ψ).length ≤ satQueryBoundPoly.eval L :=
        length_withPrefix_le Φ _
      have hp_le : p₀.eval (encodeThreeSAT ψ).length ≤ N := by
        dsimp only [N, p]
        rw [Polynomial.eval_comp]
        exact polynomial_eval_mono p₀ hψ_le
      have hcard_eq : (badAt idx).card =
          2 ^ (N - p₀.eval (encodeThreeSAT ψ).length) *
            (Finset.univ.filter fun u : Fin (p₀.eval (encodeThreeSAT ψ).length) → Bool ↦
              V₀ (ψ, List.ofFn u) = !decide (ψ ∈ threeSATLanguage)).card := by
        have hbne : ∀ a b : Bool, ((a != b) = true) ↔ (a = !b) := by decide
        have h := card_filter_take_eq_mul hp_le
          (fun w ↦ V₀ (ψ, w) = !decide (ψ ∈ threeSATLanguage))
        dsimp only [badAt, D]
        simp_rw [hbne]
        exact h
      have herr_ψ : 2 ^ ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval
            (encodeThreeSAT ψ).length) *
          (Finset.univ.filter fun u : Fin (p₀.eval (encodeThreeSAT ψ).length) → Bool ↦
            V₀ (ψ, List.ofFn u) = !decide (ψ ∈ threeSATLanguage)).card ≤
          2 ^ p₀.eval (encodeThreeSAT ψ).length := by
        by_cases hsat : ψ ∈ threeSATLanguage
        · simp only [hsat, decide_true, Bool.not_true]
          exact (herr ψ).1 hsat
        · simp only [hsat, decide_false, Bool.not_false]
          exact (herr ψ).2 hsat
      have hpow_le : 4 * 2 ^ L ≤
          2 ^ ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval (encodeThreeSAT ψ).length) := by
        have h1 : L + 2 ≤ (Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval
            (encodeThreeSAT ψ).length := by
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          omega
        calc 4 * 2 ^ L = 2 ^ (L + 2) := by ring
          _ ≤ 2 ^ ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval
              (encodeThreeSAT ψ).length) :=
            Nat.pow_le_pow_right (by norm_num) h1
      calc 4 * 2 ^ L * (badAt idx).card
          = 2 ^ (N - p₀.eval (encodeThreeSAT ψ).length) *
              ((4 * 2 ^ L) * (Finset.univ.filter fun u :
                Fin (p₀.eval (encodeThreeSAT ψ).length) → Bool ↦
                V₀ (ψ, List.ofFn u) = !decide (ψ ∈ threeSATLanguage)).card) := by
              rw [hcard_eq]; ring
        _ ≤ 2 ^ (N - p₀.eval (encodeThreeSAT ψ).length) *
              (2 ^ ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval (encodeThreeSAT ψ).length) *
                (Finset.univ.filter fun u :
                  Fin (p₀.eval (encodeThreeSAT ψ).length) → Bool ↦
                  V₀ (ψ, List.ofFn u) = !decide (ψ ∈ threeSATLanguage)).card) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
        _ ≤ 2 ^ (N - p₀.eval (encodeThreeSAT ψ).length) * 2 ^ p₀.eval (encodeThreeSAT ψ).length :=
              Nat.mul_le_mul_left _ herr_ψ
        _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hp_le]
    let badAll : Finset (Fin N → Bool) := Finset.univ.biUnion badAt
    have hsum_le : 4 * 2 ^ L * badAll.card ≤ Fintype.card Idx * 2 ^ N := by
      calc 4 * 2 ^ L * badAll.card
          ≤ 4 * 2 ^ L * ∑ idx : Idx, (badAt idx).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ idx : Idx, 4 * 2 ^ L * (badAt idx).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _idx : Idx, 2 ^ N := Finset.sum_le_sum fun idx _ ↦ hbad_single idx
        _ = Fintype.card Idx * 2 ^ N := by simp
    have hcard_idx : Fintype.card Idx < 2 ^ L :=
      (card_branchIndex_lt_two_pow Φ.numVars).trans_le
        (Nat.pow_le_pow_right (by norm_num) (le_length_encodeThreeSAT Φ))
    have hbad_lt : 2 * badAll.card ≤ 2 ^ N := by
      have hmul : Fintype.card Idx * 2 ^ N ≤ 2 ^ L * 2 ^ N :=
        Nat.mul_le_mul_right _ hcard_idx.le
      have hpos : 0 < 2 ^ L := by positivity
      have h4 : 4 * badAll.card * 2 ^ L ≤ 1 * 2 ^ N * 2 ^ L := by
        nlinarith [hsum_le, hmul]
      have h4' : 4 * badAll.card ≤ 2 ^ N := by
        simpa using Nat.le_of_mul_le_mul_right h4 hpos
      omega
    have hsub : (Finset.univ.filter fun r : Fin N → Bool ↦ V (Φ, List.ofFn r) = false) ⊆
        badAll := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_contra hnot
      simp only [badAll, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, badAt,
        Finset.mem_filter] at hnot
      have hexact : ∀ (k : Fin Φ.numVars) (bits : Fin k.val → Bool),
          D (List.ofFn r) (withPrefix Φ (List.ofFn bits ++ [true])) = true ↔
            withPrefix Φ (List.ofFn bits ++ [true]) ∈ threeSATLanguage := by
        intro k bits
        have h := hnot ⟨k, bits⟩
        dsimp only [bq] at h
        cases hDval : D (List.ofFn r) (withPrefix Φ (List.ofFn bits ++ [true]))
        · rw [hDval] at h
          constructor
          · intro htf; cases htf
          · intro hsat; exfalso; apply h; simp [hsat]
        · rw [hDval] at h
          constructor
          · intro _; by_contra hsat; apply h; simp [hsat]
          · intro _; rfl
      have hv := verify_searchThreeSAT_of_branchQueries hexact hΦ
      exact Bool.false_ne_true (hr.symm.trans hv)
    have hfalse_le : 2 * (Finset.univ.filter fun r : Fin N → Bool ↦
        V (Φ, List.ofFn r) = false).card ≤ 2 ^ N :=
      (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbad_lt
    have htot := card_filter_true_add_false (fun r : Fin N → Bool ↦ V (Φ, List.ofFn r))
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at htot
    change 2 ^ N ≤ 2 * (Finset.univ.filter fun r : Fin N → Bool ↦ V (Φ, List.ofFn r) = true).card
    omega
  · by_contra htrue
    have hv : V (Φ, List.ofFn r) = true := Bool.eq_true_of_not_eq_false htrue
    exact hΦ ⟨fun i ↦ (searchThreeSAT (D (List.ofFn r)) Φ).getD i.val false,
      (verifyThreeSAT_eq_true_iff Φ _).mp hv⟩

/-- **Collapse of `NP` to `RP` from `3-SAT ∈ BPP`**: if `threeSATLanguage` admits a `BPP`
algorithm, then `RP enc = NP enc` for every type `α` and injective encoding `enc : α ↪ List Bool`.
-/
theorem RP_eq_NP_of_SAT_mem_BPP (hSAT : threeSATLanguage ∈ BPP encThreeSAT)
    {α : Type} (enc : α ↪ List Bool) : RP enc = NP enc := by
  have hSAT_RP : InRP encodeThreeSAT threeSATLanguage := sat_mem_RP_of_mem_BPP hSAT
  refine Set.Subset.antisymm (RP_subset_NP enc) fun A hA ↦ ?_
  exact InRP.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hA) hSAT_RP

/-- **Ko's Theorem (`NP ⊆ BPP → RP = NP`)**: if every `NP` problem over `ThreeSATInstance` lies in
`BPP`, then `RP enc = NP enc` for every type `α` and injective encoding `enc : α ↪ List Bool`. -/
theorem RP_eq_NP_of_NP_subset_BPP (hsub : NP encThreeSAT ⊆ BPP encThreeSAT) {α : Type}
    (enc : α ↪ List Bool) : RP enc = NP enc :=
  RP_eq_NP_of_SAT_mem_BPP (hsub threeSATLanguage_inNP) enc

-- Non-vacuity check: `threeSATLanguage ∈ NP encThreeSAT` and `RP_subset_NP` holds unconditionally.
example : RP encThreeSAT ⊆ NP encThreeSAT ∧ threeSATLanguage ∈ NP encThreeSAT :=
  ⟨RP_subset_NP encThreeSAT, threeSATLanguage_inNP⟩

end PaperLib.Computability
