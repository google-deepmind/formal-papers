/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.ParameterizedComplexity.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-!
# Base-Exponential Parameterized Time Bounds and Fine-Grained $q$-CSP-$B$ Hardness

Parameterized running-time bounds $\mathcal{O}^*(b^{\mu(x)})$ on multi-stack Turing machines
(`DecidableInBaseExpTime`), base monotonicity, logarithmic conversion to `DecidableInExpTime`,
finite-intersection closure, additive/linear reduction transfers, and Lampis's (2020) fine-grained
block-grouping reduction from $k$-SAT to $q$-CSP-$B$ under standard Lean axioms.

## References

* M. Lampis, *Fine-grained complexity of parameterized problems: pathwidth vs. treewidth*, SIAM
  J. Discrete Math. 34(3) (2020), 1538–1554, doi:10.1137/19M1280326.
* R. Impagliazzo, R. Paturi, *On the complexity of $k$-SAT*, J. Comput. System Sci. 62(2) (2001),
  367–375, doi:10.1006/jcss.2000.1727.
* M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, ISBN 978-3-319-21274-6.
-/

public section

namespace PaperLib.Computability.BaseExpTime

open _root_.Computability Turing

/-! ### 1. Base-Exponential Parameterized Time Bounds -/

section BaseExpTime

variable {α β : Type} {enc : α ↪ List Bool} {A A₁ A₂ : Set α} {μ μ' : α → ℕ}

/-- Decision of `A` within big-O step time `f : α → ℝ` on deterministic multi-stack Turing
machines (`Turing.TM2ComputableInParamTime`). -/
@[expose] def DecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (f : α → ℝ) : Prop :=
  ∃ (g : α → Bool) (T : α → ℕ) (c : ℕ),
    Nonempty (TM2ComputableInParamTime enc encodeBool T g) ∧
    (∀ a, a ∈ A ↔ g a = true) ∧
    ∀ a, (T a : ℝ) ≤ (c : ℝ) * f a + c

/-- Monotone weakening of `DecidableInTimeO` up to a positive constant factor `K`. -/
theorem DecidableInTimeO.mono {f₁ f₂ : α → ℝ} (h : DecidableInTimeO A enc f₁) (K : ℕ)
    (hle : ∀ a, f₁ a ≤ (K : ℝ) * f₂ a) (h2 : ∀ a, 0 ≤ f₂ a) :
    DecidableInTimeO A enc f₂ := by
  obtain ⟨g, T, c, hM, hgA, hT⟩ := h
  refine ⟨g, T, c * K + c, hM, hgA, fun a ↦ ?_⟩
  have h1 := hT a; have hmul := mul_le_mul_of_nonneg_left (hle a) (Nat.cast_nonneg c)
  have hnonneg : (0 : ℝ) ≤ (c : ℝ) * f₂ a := mul_nonneg (Nat.cast_nonneg c) (h2 a)
  push_cast; nlinarith

/-- Decision in parameterized exponential time $\mathcal{O}^*(2^{\delta \mu(a)})$. -/
@[expose] def DecidableInExpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) (δ : ℝ) : Prop :=
  ∃ e : ℕ, DecidableInTimeO A enc fun a ↦ (2 : ℝ) ^ (δ * μ a) * ((enc a).length + 1) ^ e

/-- Monotonicity of `DecidableInExpTime` in the exponent `δ`. -/
theorem DecidableInExpTime.mono {δ₁ δ₂ : ℝ} (h : DecidableInExpTime A enc μ δ₁)
    (hδ : δ₁ ≤ δ₂) : DecidableInExpTime A enc μ δ₂ := by
  obtain ⟨e, hO⟩ := h
  refine ⟨e, hO.mono 1 (fun a ↦ ?_) (fun a ↦ by positivity)⟩
  have hexp : (2 : ℝ) ^ (δ₁ * μ a) ≤ (2 : ℝ) ^ (δ₂ * μ a) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
  have hm := mul_le_mul_of_nonneg_right hexp
    (by positivity : (0 : ℝ) ≤ ((enc a).length + 1 : ℝ) ^ e)
  push_cast; linarith

/-- Envelope factor `max 1 ((max 0 b) ^ n)` guarding nonpositive or sub-unit bases so that
$\mathcal{O}^*(b^{\mu(x)})$ agrees with $b^{\mu(x)} \cdot \mathrm{poly}(|x|)$ for all $b \ge 1$ and
degrades cleanly to polynomial time $\mathrm{poly}(|x|)$ when $b \le 1$. -/
@[expose] noncomputable def baseExpFactor (b : ℝ) (n : ℕ) : ℝ :=
  max 1 ((max 0 b) ^ n)

@[simp] theorem baseExpFactor_zero (b : ℝ) : baseExpFactor b 0 = 1 := by simp [baseExpFactor]

theorem one_le_baseExpFactor (b : ℝ) (n : ℕ) : 1 ≤ baseExpFactor b n := le_max_left 1 _

theorem baseExpFactor_nonneg (b : ℝ) (n : ℕ) : 0 ≤ baseExpFactor b n :=
  zero_le_one.trans (one_le_baseExpFactor b n)

theorem baseExpFactor_eq_pow_of_one_le {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    baseExpFactor b n = b ^ n := by
  rw [baseExpFactor, max_eq_right (zero_le_one.trans hb), max_eq_right (one_le_pow₀ hb)]

theorem baseExpFactor_eq_one_of_le_one {b : ℝ} (hb : b ≤ 1) (n : ℕ) :
    baseExpFactor b n = 1 :=
  max_eq_left (pow_le_one₀ (le_max_left 0 b) (max_le zero_le_one hb))

theorem baseExpFactor_mono {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (n : ℕ) :
    baseExpFactor b₁ n ≤ baseExpFactor b₂ n :=
  max_le_max_left 1 (pow_le_pow_left₀ (le_max_left 0 b₁) (max_le_max_left 0 hb) n)

/-- `A` is decidable in parameterized base-exponential time $\mathcal{O}^*(b^{\mu(a)})$ if some
multi-stack Turing machine decides `A` within time
$\mathcal{O}(\max(1, \max(0, b)^{\mu(a)}) \cdot (|\mathrm{enc}(a)| + 1)^e)$. -/
@[expose] def DecidableInBaseExpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) (b : ℝ) : Prop :=
  ∃ e : ℕ, DecidableInTimeO A enc fun a ↦ baseExpFactor b (μ a) * ((enc a).length + 1) ^ e

/-- For `1 ≤ b`, `DecidableInBaseExpTime A enc μ b` unfolds to time
`O(b ^ μ a * ((enc a).length + 1) ^ e)`. -/
theorem decidableInBaseExpTime_iff_of_one_le {b : ℝ} (hb : 1 ≤ b) :
    DecidableInBaseExpTime A enc μ b ↔
      ∃ e : ℕ, DecidableInTimeO A enc fun a ↦ b ^ μ a * ((enc a).length + 1) ^ e := by
  simp only [DecidableInBaseExpTime, baseExpFactor_eq_pow_of_one_le hb]

/-- For `b ≤ 1`, `DecidableInBaseExpTime A enc μ b` coincides with polynomial time
`DecidableInExpTime A enc μ 0`. -/
theorem decidableInBaseExpTime_iff_of_le_one {b : ℝ} (hb : b ≤ 1) :
    DecidableInBaseExpTime A enc μ b ↔ DecidableInExpTime A enc μ 0 := by
  simp only [DecidableInBaseExpTime, DecidableInExpTime, baseExpFactor_eq_one_of_le_one hb,
    zero_mul, Real.rpow_zero]

/-- For `1 ≤ b`, `DecidableInBaseExpTime A enc μ b` is equivalent to
`DecidableInExpTime A enc μ (Real.log b / Real.log 2)`. -/
theorem decidableInBaseExpTime_iff_decidableInExpTime_logb {b : ℝ} (hb : 1 ≤ b) :
    DecidableInBaseExpTime A enc μ b ↔
      DecidableInExpTime A enc μ (Real.log b / Real.log 2) := by
  rw [decidableInBaseExpTime_iff_of_one_le hb, DecidableInExpTime]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ ((Real.log b / Real.log 2) * n) = b ^ n := fun n ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : Real.log 2 * (Real.log b / Real.log 2 * (n : ℝ)) = Real.log b * n := by
      field_simp [hlog2_ne]
    rw [hmul, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hb), Real.rpow_natCast]
  simp only [hpow]

/-- Monotonicity of `DecidableInBaseExpTime` in the exponential base `b`. -/
theorem DecidableInBaseExpTime.mono {b₁ b₂ : ℝ} (h : DecidableInBaseExpTime A enc μ b₁)
    (hb : b₁ ≤ b₂) : DecidableInBaseExpTime A enc μ b₂ := by
  obtain ⟨e, hO⟩ := h
  refine ⟨e, hO.mono 1 (fun a ↦ ?_)
    fun a ↦ mul_nonneg (baseExpFactor_nonneg b₂ (μ a)) (by positivity)⟩
  have hm := mul_le_mul_of_nonneg_right (baseExpFactor_mono hb (μ a))
    (by positivity : (0 : ℝ) ≤ ((enc a).length + 1) ^ e)
  push_cast; linarith

/-- Monotonicity of `DecidableInBaseExpTime` under an additive parameter bound `μ a ≤ μ' a + c`. -/
theorem DecidableInBaseExpTime.mono_add_measure {c : ℕ} (hμ : ∀ a, μ a ≤ μ' a + c) {b : ℝ}
    (h : DecidableInBaseExpTime A enc μ b) : DecidableInBaseExpTime A enc μ' b := by
  by_cases hb : 1 ≤ b
  · rw [decidableInBaseExpTime_iff_of_one_le hb] at h ⊢
    obtain ⟨e, hO⟩ := h
    let K : ℕ := ⌈b ^ c⌉₊
    refine ⟨e, hO.mono K (fun a ↦ ?_)
      fun a ↦ mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) (by positivity)⟩
    have hpow : b ^ μ a ≤ (K : ℝ) * b ^ μ' a := by
      calc b ^ μ a ≤ b ^ (μ' a + c) := pow_le_pow_right₀ hb (hμ a)
        _ = b ^ c * b ^ μ' a := by rw [pow_add, mul_comm]
        _ ≤ (K : ℝ) * b ^ μ' a :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (pow_nonneg (zero_le_one.trans hb) _)
    have hm := mul_le_mul_of_nonneg_right hpow
      (by positivity : (0 : ℝ) ≤ ((enc a).length + 1) ^ e)
    nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  · push Not at hb
    rw [decidableInBaseExpTime_iff_of_le_one hb.le] at h ⊢
    simp only [DecidableInExpTime, zero_mul] at h ⊢
    exact h

end BaseExpTime

section MachineCombinators

variable {α β : Type} {enc : α ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {A A₁ A₂ : Set α} {B : Set β} {μ μA : α → ℕ} {μB : β → ℕ}

private lemma poly_eval_le_eval_one_mul_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))

/-- Every polynomial-time decidable set belongs to `DecidableInBaseExpTime` for every base `b`. -/
theorem DecidableInBaseExpTime.of_computableInPolyTime {p : α → Bool}
    (hp : ComputableInPolyTime enc encodeBool p) (hA : ∀ a, a ∈ A ↔ p a = true) (μ : α → ℕ)
    (b : ℝ) : DecidableInBaseExpTime A enc μ b := by
  rcases computableInPolyTime_iff.mp hp with ⟨M⟩
  refine ⟨M.time.natDegree, p, fun a ↦ M.time.eval (enc a).length, M.time.eval 1,
    ⟨TM2ComputableInParamTime.of_polyTime M⟩, hA, fun a ↦ ?_⟩
  have hpolyN :
      M.time.eval (enc a).length ≤ M.time.eval 1 * ((enc a).length + 1) ^ M.time.natDegree :=
    poly_eval_le_eval_one_mul_pow M.time (enc a).length
  have hpoly : ((M.time.eval (enc a).length : ℕ) : ℝ) ≤
      ((M.time.eval 1 : ℕ) : ℝ) * (((enc a).length : ℝ) + (1 : ℝ)) ^ M.time.natDegree := by
    exact_mod_cast hpolyN
  have hbase : (1 : ℝ) ≤ baseExpFactor b (μ a) := one_le_baseExpFactor b (μ a)
  have hpow : (0 : ℝ) ≤ (((enc a).length : ℝ) + (1 : ℝ)) ^ M.time.natDegree := by positivity
  have hmul : (((enc a).length : ℝ) + (1 : ℝ)) ^ M.time.natDegree ≤
      baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ M.time.natDegree := by nlinarith
  have hM1 : (0 : ℝ) ≤ ((M.time.eval 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  change ((M.time.eval (enc a).length : ℕ) : ℝ) ≤ _; nlinarith

/-- Binary intersection preserves `DecidableInBaseExpTime` at the same base `b`. -/
theorem DecidableInBaseExpTime.inter {b : ℝ}
    (h₁ : DecidableInBaseExpTime A₁ enc μ b) (h₂ : DecidableInBaseExpTime A₂ enc μ b) :
    DecidableInBaseExpTime (A₁ ∩ A₂) enc μ b := by
  obtain ⟨e₁, g₁, T₁, c₁, ⟨M₁⟩, hg₁, hT₁⟩ := h₁; obtain ⟨e₂, g₂, T₂, c₂, ⟨M₂⟩, hg₂, hT₂⟩ := h₂
  let Mcomb := (M₁.prodMk M₂).comp (TM2ComputableInParamTime.of_polyTime andComputableInPolyTime)
  let C_and : ℕ := andComputableInPolyTime.time.eval 2; let e : ℕ := max (max e₁ e₂) 1
  refine ⟨e, fun a ↦ g₁ a && g₂ a, _, c₁ + c₂ + 20 + C_and, ⟨Mcomb⟩,
    fun a ↦ by simp [Set.mem_inter_iff, hg₁ a, hg₂ a], fun a ↦ ?_⟩
  have hlen_prod : (encodeProdList encodeBool encodeBool (g₁ a, g₂ a)).length = 2 := by
    simp [encodeProdList_apply, encodeBool]
  have hlen_b1 : (encodeBool (g₁ a)).length = 1 := by simp [encodeBool]
  have hlen_b2 : (encodeBool (g₂ a)).length = 1 := by simp [encodeBool]
  have hT_eq : (3 * (enc a).length + 7 + T₁ a + T₂ a + 2 * (encodeBool (g₁ a)).length +
      2 * (encodeBool (g₂ a)).length +
      2 * (encodeProdList encodeBool encodeBool (g₁ a, g₂ a)).length + 2 +
      andComputableInPolyTime.time.eval
        (encodeProdList encodeBool encodeBool (g₁ a, g₂ a)).length : ℕ) =
      3 * (enc a).length + 17 + C_and + T₁ a + T₂ a := by
    rw [hlen_b1, hlen_b2, hlen_prod]; dsimp only [C_and]; omega
  change ((3 * (enc a).length + 7 + T₁ a + T₂ a + 2 * (encodeBool (g₁ a)).length +
      2 * (encodeBool (g₂ a)).length +
      2 * (encodeProdList encodeBool encodeBool (g₁ a, g₂ a)).length + 2 +
      andComputableInPolyTime.time.eval
        (encodeProdList encodeBool encodeBool (g₁ a, g₂ a)).length : ℕ) : ℝ) ≤ _
  rw [hT_eq]
  have hN1 : (1 : ℝ) ≤ ((enc a).length : ℝ) + (1 : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((enc a).length : ℝ) := Nat.cast_nonneg _; linarith
  have hF1 : baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ e₁ ≤
      baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ e :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hN1 ((le_max_left e₁ e₂).trans (le_max_left _ 1)))
      (baseExpFactor_nonneg b (μ a))
  have hF2 : baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ e₂ ≤
      baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ e :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hN1 ((le_max_right e₁ e₂).trans (le_max_left _ 1)))
      (baseExpFactor_nonneg b (μ a))
  have hN_le : ((enc a).length : ℝ) + (1 : ℝ) ≤
      baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ e := by
    have hp : ((enc a).length : ℝ) + (1 : ℝ) ≤ (((enc a).length : ℝ) + (1 : ℝ)) ^ e := by
      simpa only [pow_one] using pow_le_pow_right₀ hN1 (le_max_right (max e₁ e₂) 1)
    have hb1 : (1 : ℝ) ≤ baseExpFactor b (μ a) := one_le_baseExpFactor b (μ a); nlinarith
  have h1 := hT₁ a; have h2 := hT₂ a
  have hFe1 : (1 : ℝ) ≤ baseExpFactor b (μ a) * (((enc a).length : ℝ) + (1 : ℝ)) ^ e := by nlinarith
  push_cast
  have hc1 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg c₁; have hc2 : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg c₂
  have hCa : (0 : ℝ) ≤ C_and := Nat.cast_nonneg C_and
  nlinarith [mul_le_mul_of_nonneg_left hF1 hc1, mul_le_mul_of_nonneg_left hF2 hc2]

/-- Finite indexed intersection over `Fin m` preserves `DecidableInBaseExpTime` under any common
upper bound `B` on the component bases `b i`. -/
theorem DecidableInBaseExpTime.iInter_fin :
    ∀ {m : ℕ} {F : Fin m → Set α} {b : Fin m → ℝ} {B : ℝ},
      (∀ i, b i ≤ B) →
      (∀ i, DecidableInBaseExpTime (F i) enc μ (b i)) →
      DecidableInBaseExpTime (⋂ i, F i) enc μ B
  | 0, F, _, B, _, _ => by
      have huniv : (⋂ i : Fin 0, F i) = Set.univ := by simp
      rw [huniv]
      exact DecidableInBaseExpTime.of_computableInPolyTime
        (computableInPolyTime_const enc encodeBool true) (fun _ ↦ by simp) μ B
  | m + 1, F, b, B, hbB, hdec => by
      have heq : (⋂ i : Fin (m + 1), F i) = F 0 ∩ ⋂ i : Fin m, F i.succ := by
        ext a; simp [Fin.forall_fin_succ]
      rw [heq]
      exact ((hdec 0).mono (hbB 0)).inter
        (DecidableInBaseExpTime.iInter_fin (fun i ↦ hbB i.succ) (fun i ↦ hdec i.succ))

private theorem decidableInExpTime_of_reduction_aux {f : α → β}
    (hf : ComputableInPolyTime encA encB f) (hfA : ∀ a, a ∈ A ↔ f a ∈ B)
    {δ₁ δ₂ : ℝ} {C : ℝ} (hC : 0 ≤ C) (hδ₁ : 0 ≤ δ₁)
    (hexp : ∀ a, (2 : ℝ) ^ (δ₂ * μB (f a)) ≤ C * (2 : ℝ) ^ (δ₁ * μA a))
    (h : DecidableInExpTime B encB μB δ₂) :
    DecidableInExpTime A encA μA δ₁ := by
  obtain ⟨e, g, T, k, ⟨Mg⟩, hgB, hT⟩ := h; rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩
  let Mcomp := (TM2ComputableInParamTime.of_polyTime Mf).comp Mg
  let d₁ := Mf.time.natDegree; let K₁ := Mf.time.eval 1
  let d₂ := Mf.outputBoundPoly.natDegree; let K₂ := Mf.outputBoundPoly.eval 1
  let d := max d₁ d₂; let E := max d (d * e)
  let Mconst : ℕ := K₁ + 2 * K₂ + 2 + k + ⌈(k : ℝ) * C * (((K₂ : ℝ) + (1 : ℝ)) ^ e)⌉₊
  refine ⟨E, g ∘ f, _, Mconst, ⟨Mcomp⟩, fun a ↦ (hfA a).trans (hgB (f a)), fun a ↦ ?_⟩
  set N : ℝ := ((encA a).length : ℝ) + (1 : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by
    have h0 : (0 : ℝ) ≤ ((encA a).length : ℝ) := Nat.cast_nonneg _; linarith
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ₁ * μA a) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hδ₁ (Nat.cast_nonneg _))
  have hNE_ge1 : (1 : ℝ) ≤ N ^ E := one_le_pow₀ hN1
  have hpow_d₁ : N ^ d₁ ≤ N ^ E :=
    pow_le_pow_right₀ hN1 ((le_max_left d₁ d₂).trans (le_max_left d _))
  have hpow_d₂ : N ^ d₂ ≤ N ^ E :=
    pow_le_pow_right₀ hN1 ((le_max_right d₁ d₂).trans (le_max_left d _))
  have hpow_d₂e : N ^ (d₂ * e) ≤ N ^ E :=
    pow_le_pow_right₀ hN1 ((Nat.mul_le_mul_right e (le_max_right d₁ d₂)).trans (le_max_right d _))
  have htime_f : ((Mf.time.eval (encA a).length : ℕ) : ℝ) ≤ (K₁ : ℝ) * N ^ E := by
    have h1 : ((Mf.time.eval (encA a).length : ℕ) : ℝ) ≤
        (K₁ : ℝ) * (((encA a).length : ℝ) + (1 : ℝ)) ^ d₁ := by
      exact_mod_cast poly_eval_le_eval_one_mul_pow Mf.time (encA a).length
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_d₁ (Nat.cast_nonneg _))
  have hlen_f : ((encB (f a)).length : ℝ) ≤ (K₂ : ℝ) * N ^ d₂ := by
    have h12 : (encB (f a)).length ≤ K₂ * ((encA a).length + 1) ^ d₂ :=
      (Mf.length_output_le a).trans
        (poly_eval_le_eval_one_mul_pow Mf.outputBoundPoly (encA a).length)
    exact (by exact_mod_cast h12 :
      ((encB (f a)).length : ℝ) ≤ (K₂ : ℝ) * (((encA a).length : ℝ) + (1 : ℝ)) ^ d₂)
  have hlen_fE : ((encB (f a)).length : ℝ) ≤ (K₂ : ℝ) * N ^ E :=
    hlen_f.trans (mul_le_mul_of_nonneg_left hpow_d₂ (Nat.cast_nonneg _))
  have hlen_f1 : ((encB (f a)).length : ℝ) + 1 ≤ ((K₂ : ℝ) + 1) * N ^ d₂ := by
    have : (1 : ℝ) ≤ N ^ d₂ := one_le_pow₀ hN1; nlinarith
  have hlen_f1_pow : (((encB (f a)).length : ℝ) + 1) ^ e ≤ ((K₂ : ℝ) + 1) ^ e * N ^ E :=
    (pow_le_pow_left₀ (by positivity) hlen_f1 e).trans <| by
      rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left hpow_d₂e (by positivity)
  have hT_f : (T (f a) : ℝ) ≤
      ((k : ℝ) * C * ((K₂ : ℝ) + 1) ^ e) * ((2 : ℝ) ^ (δ₁ * μA a) * N ^ E) + (k : ℝ) := by
    have hTf := hT (f a)
    have hprod := mul_le_mul (hexp a) hlen_f1_pow (by positivity) (mul_nonneg hC (by positivity))
    have hm := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg k); linarith
  have hceil : (k : ℝ) * C * ((K₂ : ℝ) + 1) ^ e ≤
      (⌈(k : ℝ) * C * (((K₂ : ℝ) + 1) ^ e)⌉₊ : ℝ) := Nat.le_ceil _
  have hbase_ge : N ^ E ≤ (2 : ℝ) ^ (δ₁ * μA a) * N ^ E := by nlinarith
  have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ (δ₁ * μA a) * N ^ E := by nlinarith
  change ((Mf.time.eval (encA a).length + 2 * (encB (f a)).length + 2 + T (f a) : ℕ) : ℝ) ≤
    (Mconst : ℝ) * ((2 : ℝ) ^ (δ₁ * μA a) * N ^ E) + (Mconst : ℝ)
  push_cast
  have hMcast : (Mconst : ℝ) = (K₁ : ℝ) + 2 * (K₂ : ℝ) + 2 + (k : ℝ) +
      (⌈(k : ℝ) * C * (((K₂ : ℝ) + 1) ^ e)⌉₊ : ℝ) := by dsimp only [Mconst]; push_cast; ring
  rw [hMcast]
  have hK1 : (0 : ℝ) ≤ K₁ := Nat.cast_nonneg K₁; have hK2 : (0 : ℝ) ≤ K₂ := Nat.cast_nonneg K₂
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hceil0 : (0 : ℝ) ≤ (⌈(k : ℝ) * C * (((K₂ : ℝ) + 1) ^ e)⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Additive-parameter reduction transfer**: if `f` reduces `A` to `B` in polynomial time with
`μB (f a) ≤ μA a + c` for a constant `c`, then `DecidableInBaseExpTime B encB μB b` transfers to
`DecidableInBaseExpTime A encA μA b` with the exact same base `b`. -/
theorem DecidableInBaseExpTime.of_addReduction {f : α → β}
    (hf : ComputableInPolyTime encA encB f) (hfA : ∀ a, a ∈ A ↔ f a ∈ B) {c : ℕ}
    (hμ : ∀ a, μB (f a) ≤ μA a + c) {b : ℝ}
    (h : DecidableInBaseExpTime B encB μB b) : DecidableInBaseExpTime A encA μA b := by
  by_cases hb : 1 ≤ b
  · rw [decidableInBaseExpTime_iff_decidableInExpTime_logb hb] at h ⊢
    let δ : ℝ := Real.log b / Real.log 2
    have hδ : 0 ≤ δ :=
      div_nonneg (Real.log_nonneg hb) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    refine decidableInExpTime_of_reduction_aux hf hfA (C := (2 : ℝ) ^ (δ * c)) (by positivity) hδ
      (fun a ↦ ?_) h
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hμ' : (μB (f a) : ℝ) ≤ μA a + c := by exact_mod_cast hμ a
    nlinarith
  · push Not at hb
    rw [decidableInBaseExpTime_iff_of_le_one hb.le] at h ⊢
    exact decidableInExpTime_of_reduction_aux hf hfA (C := 1) zero_le_one le_rfl
      (fun _ ↦ by simp) h

/-- **Linear-parameter reduction transfer**: if `f` reduces `A` to `B` in polynomial time with
`t * μB (f a) ≤ p * μA a + c` (`1 ≤ t`, `1 ≤ b`), then `DecidableInBaseExpTime B encB μB b` implies
`DecidableInExpTime A encA μA ((p / t) * (Real.log b / Real.log 2))`. -/
theorem DecidableInBaseExpTime.of_linearReduction {f : α → β}
    (hf : ComputableInPolyTime encA encB f) (hfA : ∀ a, a ∈ A ↔ f a ∈ B)
    {p t c : ℕ} (ht : 0 < t) (hμ : ∀ a, t * μB (f a) ≤ p * μA a + c)
    {b : ℝ} (hb : 1 ≤ b) (h : DecidableInBaseExpTime B encB μB b) :
    DecidableInExpTime A encA μA (((p : ℝ) / t) * (Real.log b / Real.log 2)) := by
  rw [decidableInBaseExpTime_iff_decidableInExpTime_logb hb] at h
  let δ : ℝ := Real.log b / Real.log 2
  have hδ : 0 ≤ δ :=
    div_nonneg (Real.log_nonneg hb) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  refine decidableInExpTime_of_reduction_aux hf hfA (C := (2 : ℝ) ^ (δ * ((c : ℝ) / t)))
    (by positivity) (by positivity) (fun a ↦ ?_) h
  rw [← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hdiv : (μB (f a) : ℝ) ≤ ((p : ℝ) / t) * μA a + (c : ℝ) / t := by
    have : (μB (f a) : ℝ) = ((t : ℝ) * μB (f a)) / t := by field_simp
    rw [this]
    calc ((t : ℝ) * μB (f a)) / t ≤ (p * μA a + c) / t := div_le_div_of_nonneg_right
            (by exact_mod_cast hμ a) htR.le
      _ = ((p : ℝ) / t) * μA a + (c : ℝ) / t := by ring
  nlinarith

end MachineCombinators

/-! ### 2. Self-Contained Propositional CNF, CSP, Encodings, and SETH -/

section CNFCspEncodings

/-- A signed propositional literal `(var, polarity)` over variable type `V`. -/
abbrev Literal (V : Type*) := V × Bool

/-- A disjunctive clause over `V`. -/
abbrev Clause (V : Type*) := List (Literal V)

/-- A CNF formula over `V`. -/
abbrev CNF (V : Type*) := List (Clause V)

/-- Evaluate a literal under truth assignment `σ`. -/
@[expose] def Literal.eval {V : Type*} (σ : V → Bool) (l : Literal V) : Bool := σ l.1 == l.2

/-- Evaluate a clause under truth assignment `σ`. -/
@[expose] def Clause.eval {V : Type*} (σ : V → Bool) (c : Clause V) : Bool :=
  c.any (Literal.eval σ)

/-- Evaluate a CNF formula under truth assignment `σ`. -/
@[expose] def CNF.eval {V : Type*} (σ : V → Bool) (φ : CNF V) : Bool :=
  φ.all (Clause.eval σ)

/-- Satisfiability of a CNF formula. -/
@[expose] def CNF.Satisfiable {V : Type*} (φ : CNF V) : Prop := ∃ σ : V → Bool, φ.eval σ = true

/-- All variable occurrences of a CNF formula. -/
@[expose] def CNF.vars {V : Type*} (φ : CNF V) : List V := φ.flatMap fun c ↦ c.map Prod.fst

/-- Deduplicated list of variables occurring in `φ` preserving first occurrence. -/
@[expose] def dedupNatList (vs : List ℕ) : List ℕ :=
  ((List.range vs.length).filter fun i ↦
    (List.range i).all fun j ↦ !decide (vs.getD j 0 = vs.getD i 0)).map fun i ↦ vs.getD i 0

/-- Distinct variables of a CNF formula over `ℕ`. -/
@[expose] def CNF.distinctVars (φ : CNF ℕ) : List ℕ := dedupNatList φ.vars

/-- Number of distinct variables of a CNF formula over `ℕ`. -/
@[expose] def CNF.numVars (φ : CNF ℕ) : ℕ := φ.distinctVars.length

/-- The $k$-SAT language over `CNF ℕ`. -/
@[expose] def KSAT (k : ℕ) : Set (CNF ℕ) := {φ | (∀ c ∈ φ, c.length ≤ k) ∧ φ.Satisfiable}

private theorem mem_dedupNatList_iff {vs : List ℕ} {v : ℕ} :
    v ∈ dedupNatList vs ↔ v ∈ vs := by
  simp only [dedupNatList, List.mem_map, List.mem_filter, List.mem_range, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨i, ⟨hi, _⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · intro hv
    have hex : ∃ i < vs.length, vs.getD i 0 = v := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
    classical
    let i₀ := Nat.find hex
    have hi₀ := Nat.find_spec hex
    refine ⟨i₀, ⟨hi₀.1, fun j hj heq ↦ ?_⟩, hi₀.2⟩
    exact Nat.find_min hex hj ⟨hj.trans hi₀.1, heq.trans hi₀.2⟩

private theorem CNF.mem_distinctVars {φ : CNF ℕ} {v : ℕ} :
    v ∈ φ.distinctVars ↔ v ∈ φ.vars := mem_dedupNatList_iff

private theorem CNF.mem_vars {φ : CNF ℕ} {v : ℕ} :
    v ∈ φ.vars ↔ ∃ c ∈ φ, ∃ b : Bool, (v, b) ∈ c := by
  simp only [CNF.vars, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨c, hc, ⟨_, b⟩, h, rfl⟩ ↦ ⟨c, hc, b, h⟩, fun ⟨c, hc, b, h⟩ ↦ ⟨c, hc, (v, b), h, rfl⟩⟩

/-- A CSP constraint pairing a relation description `rel` with its variable `scope`. -/
@[ext]
structure Constraint (R V : Type*) where
  /-- Relation descriptor. -/
  rel : R
  /-- Ordered scope of variables. -/
  scope : List V
  deriving DecidableEq

/-- A CSP instance is a finite list of constraints. -/
abbrev CSP (R V : Type*) := List (Constraint R V)

/-- Evaluate a constraint under semantics `sem` and assignment `γ`. -/
@[expose] def Constraint.eval {R V D : Type*} (sem : R → List D → Bool)
    (γ : V → D) (c : Constraint R V) : Bool := sem c.rel (c.scope.map γ)

/-- Evaluate a CSP instance under semantics `sem` and assignment `γ`. -/
@[expose] def CSP.eval {R V D : Type*} (sem : R → List D → Bool)
    (γ : V → D) (F : CSP R V) : Bool := F.all (Constraint.eval sem γ)

/-- Variables occurring in a CSP instance. -/
@[expose] def CSP.vars {R V : Type*} (F : CSP R V) : List V := F.flatMap Constraint.scope

/-- Number of distinct variables in a CSP instance. -/
@[expose] def CSP.numVars {R V : Type*} [DecidableEq V] (F : CSP R V) : ℕ := F.vars.toFinset.card

/-- The `q`-arity CSP language under semantics `sem`. -/
@[expose] def CSP.KCSP {R V D : Type*} (q : ℕ) (sem : R → List D → Bool) : Set (CSP R V) :=
  {F | (∀ c ∈ F, c.scope.length ≤ q) ∧ ∃ γ : V → D, F.eval sem γ = true}

/-! #### Compact binary encodings `encCNF` and `encTableCSP` -/

private def litToCode (l : Literal ℕ) : ℕ :=
  2 * l.1 + if l.2 then 1 else 0

private theorem litToCode_injective : Function.Injective litToCode := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  unfold litToCode at h
  cases b₁ <;> cases b₂ <;> simp at h
  · exact Prod.ext (by omega) rfl
  · omega
  · omega
  · exact Prod.ext (by omega) rfl

private def flatCNF (φ : CNF ℕ) : List ℕ :=
  φ.flatMap fun c ↦ c.map (fun l ↦ litToCode l + 1) ++ [0]

private theorem flatCNF_append_inj :
    ∀ {c₁ c₂ : Clause ℕ} {r₁ r₂ : List ℕ},
      c₁.map (fun l ↦ litToCode l + 1) ++ 0 :: r₁ =
        c₂.map (fun l ↦ litToCode l + 1) ++ 0 :: r₂ → c₁ = c₂ ∧ r₁ = r₂
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | l₁ :: c₁, l₂ :: c₂, r₁, r₂, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    rcases flatCNF_append_inj h.2 with ⟨hc, hr⟩
    exact ⟨congrArg₂ List.cons (litToCode_injective (by omega)) hc, hr⟩

private theorem flatCNF_injective : Function.Injective flatCNF := by
  intro φ₁ φ₂ h
  induction φ₁ generalizing φ₂ with
  | nil =>
    cases φ₂ with
    | nil => rfl
    | cons c₂ φ₂ =>
      simp only [flatCNF, List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congrArg List.length h; simp at hlen
  | cons c₁ φ₁ ih =>
    cases φ₂ with
    | nil =>
      simp only [flatCNF, List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congrArg List.length h; simp at hlen
    | cons c₂ φ₂ =>
      simp only [flatCNF, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      rcases flatCNF_append_inj h with ⟨hc, hrest⟩
      exact congrArg₂ List.cons hc (ih hrest)

/-- Canonical `0`-delimited binary encoding of `CNF ℕ` via `encodeBinaryNatList`. -/
def encCNF : CNF ℕ ↪ List Bool where
  toFun φ := encodeBinaryNatList (flatCNF φ)
  inj' _ _ h := flatCNF_injective (encodeBinaryNatList_injective h)

private def encNatListBE : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩

private def encTableConstraint : Constraint (List (List ℕ)) ℕ ↪ List Bool where
  toFun c := encPair (encList encNatListBE) encNatListBE (c.rel, c.scope)
  inj' _ _ h := by
    have hp := (encPair (encList encNatListBE) encNatListBE).injective h
    exact Constraint.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Framed binary encoding of explicit-table CSP instances `CSP (List (List ℕ)) ℕ`. -/
def encTableCSP : CSP (List (List ℕ)) ℕ ↪ List Bool :=
  encList encTableConstraint

/-- **Strong Exponential Time Hypothesis (SETH)** (Impagliazzo–Paturi 2001): for every `δ > 0`,
there exists `k` such that `KSAT k` is not decidable in time `O^*(2^((1 - δ) * numVars))`. -/
@[expose] def SETH : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ¬ DecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - δ)

end CNFCspEncodings

/-! ### 3. Explicit-Table $q$-CSP-$B$ and Lampis's $k$-SAT Block-Grouping Reduction -/

section LampisQCSPB

/-- Explicit allowed-tuple table semantics over domain `Fin B`: a constraint `⟨rel, scope⟩` holds
under `γ : ℕ → Fin B` iff `(scope.map γ).map Fin.val ∈ rel`. -/
@[expose] def finTableSem (B : ℕ) (rel : List (List ℕ)) (vals : List (Fin B)) : Bool :=
  decide (vals.map Fin.val ∈ rel)

@[simp] theorem finTableSem_eq_true_iff {B : ℕ} {rel : List (List ℕ)} {vals : List (Fin B)} :
    finTableSem B rel vals = true ↔ vals.map Fin.val ∈ rel := decide_eq_true_iff

/-- The $q$-arity explicit-table CSP decision problem over domain `Fin B`: instances `F` where every
constraint scope has length at most `q` and some assignment `γ : ℕ → Fin B` satisfies `F`. -/
@[expose] def QCSPB (q B : ℕ) : Set (CSP (List (List ℕ)) ℕ) :=
  CSP.KCSP q (finTableSem B)

/-- Enumerate all length-`r` lists of natural numbers in `{0, …, B - 1}`. -/
def enumTuples (B : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 => (List.range B).flatMap fun d ↦ (enumTuples B r).map (d :: ·)

private theorem mem_enumTuples_iff {B : ℕ} :
    ∀ {r : ℕ} {ds : List ℕ}, ds ∈ enumTuples B r ↔ ds.length = r ∧ ∀ d ∈ ds, d < B
  | 0, [] => by simp [enumTuples]
  | 0, _ :: _ => by simp [enumTuples]
  | r + 1, [] => by simp [enumTuples]
  | r + 1, d :: ds => by
      simp only [enumTuples, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons]
      constructor
      · rintro ⟨d', hd', ds', hds', ⟨rfl, rfl⟩⟩
        obtain ⟨hlen, hall⟩ := mem_enumTuples_iff.mp hds'
        exact ⟨by omega, fun x hx ↦ hx.elim (fun h ↦ h ▸ hd') (hall x)⟩
      · rintro ⟨hlen, hall⟩
        refine ⟨d, hall d (Or.inl rfl), ds, mem_enumTuples_iff.mpr ⟨by omega,
          fun x hx ↦ hall x (Or.inr hx)⟩, rfl, rfl⟩

/-- Little-endian base-`B` evaluation of a digit list. -/
def baseBDecode (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + B * baseBDecode B ds

/-- Little-endian length-`p` base-`B` digit expansion of `N : ℕ`. -/
def baseBEncode (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | p + 1, N => (N % B) :: baseBEncode B p (N / B)

private theorem length_baseBEncode (B : ℕ) : ∀ (p N : ℕ), (baseBEncode B p N).length = p
  | 0, _ => rfl
  | p + 1, N => congrArg Nat.succ (length_baseBEncode B p (N / B))

private theorem baseBEncode_lt {B : ℕ} (hB : 0 < B) :
    ∀ {p N d : ℕ}, d ∈ baseBEncode B p N → d < B
  | 0, _, _, h => by simp [baseBEncode] at h
  | p + 1, N, d, h => (List.mem_cons.mp h).elim (fun h ↦ h ▸ Nat.mod_lt N hB) (baseBEncode_lt hB)

private theorem baseBDecode_baseBEncode (B : ℕ) :
    ∀ (p N : ℕ), N < B ^ p → baseBDecode B (baseBEncode B p N) = N
  | 0, N, hN => by have h0 : N = 0 := by simpa using hN
                   subst h0; rfl
  | p + 1, N, hN => by
      have hB : 0 < B := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0, pow_succ] at hN
      have hdiv : N / B < B ^ p := (Nat.div_lt_iff_lt_mul hB).mpr (pow_succ B p ▸ hN)
      simp only [baseBEncode, baseBDecode, baseBDecode_baseBEncode B p (N / B) hdiv]
      exact Nat.mod_add_div N B

private def litAt (i : ℕ) (c : Clause ℕ) : Literal ℕ := (c.drop i).headD (0, false)

private theorem litAt_eq_getElem :
    ∀ {i : ℕ} {c : Clause ℕ} (hi : i < c.length), litAt i c = c[i]
  | 0, _ :: _, _ => rfl
  | _ + 1, _ :: _, hi => litAt_eq_getElem (Nat.lt_of_succ_lt_succ hi)

private theorem litAt_eq_getD (i : ℕ) (c : Clause ℕ) : litAt i c = c.getD i (0, false) := by
  by_cases hi : i < c.length
  · rw [litAt_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  · rw [litAt, List.drop_eq_nil_of_le (Nat.le_of_not_lt hi),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; rfl

private def chunkDecodeBits (B t p i : ℕ) (ds : List ℕ) : List Bool :=
  let val := baseBDecode B ((ds.drop (i * p)).take p)
  (List.range t).map val.testBit

private def tupleValidForClause (B t p len : ℕ) (ds : List ℕ) : Bool :=
  (List.range len).all fun i ↦ decide (baseBDecode B ((ds.drop (i * p)).take p) < 2 ^ t)

private def tupleSatisfiesAt (B t p len : ℕ) (ds : List ℕ) (dvars : List ℕ) (c : Clause ℕ) : Bool :=
  tupleValidForClause B t p len ds &&
    (List.range len).any fun i ↦
      let lit := litAt i c
      let off := (dvars.idxOf lit.1) % t
      (chunkDecodeBits B t p i ds).getD off false == lit.2

private def compileClauseAt (B t p len : ℕ) (dvars : List ℕ) (c : Clause ℕ) :
    Constraint (List (List ℕ)) ℕ where
  rel := (enumTuples B (len * p)).filter fun ds ↦ tupleSatisfiesAt B t p len ds dvars c
  scope := (List.range len).flatMap fun i ↦
    let blk := (dvars.idxOf (litAt i c).1) / t
    (List.range p).map fun r ↦ p * blk + r

private def compileClauseBounded (B t p : ℕ) :
    ℕ → List ℕ → Clause ℕ → Constraint (List (List ℕ)) ℕ
  | 0, dvars, c => if c.length == 0 then compileClauseAt B t p 0 dvars c else ⟨[], []⟩
  | k + 1, dvars, c =>
      if c.length == k + 1 then compileClauseAt B t p (k + 1) dvars c
      else compileClauseBounded B t p k dvars c

private theorem compileClauseBounded_eq_at {B t p : ℕ} :
    ∀ {k : ℕ} {dvars : List ℕ} {c : Clause ℕ}, c.length ≤ k →
      compileClauseBounded B t p k dvars c = compileClauseAt B t p c.length dvars c
  | 0, _, c, hle => by simp [compileClauseBounded, Nat.eq_zero_of_le_zero hle]
  | k + 1, _, c, hle => by
      by_cases htop : c.length = k + 1
      · simp [compileClauseBounded, htop]
      · have hle' : c.length ≤ k := by omega
        simp [compileClauseBounded, htop, compileClauseBounded_eq_at hle']

/-- Block-grouping compiler mapping a `k`-CNF formula `φ` into an explicit-table `(k * p)`-CSP-`B`
instance. Formulas having any clause of width `> k` map to `[⟨[], []⟩]`. -/
def cnfToQCSP (B k t p : ℕ) (φ : CNF ℕ) : CSP (List (List ℕ)) ℕ :=
  if φ.all (fun c ↦ decide (c.length ≤ k)) then
    let dvars := φ.distinctVars
    φ.map (compileClauseBounded B t p k dvars)
  else
    [⟨[], []⟩]

section PolyTimeCompiler

private theorem encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  induction l₁ with
  | nil => simp [encodeBinaryNatList_def]
  | cons a l₁ ih =>
    rw [List.cons_append, encodeBinaryNatList_cons, encodeBinaryNatList_cons, ih]
    simp [List.append_assoc]

private theorem encodeBinaryNatList_filter_map {α : Type*} (L : List α) (P : α → Bool)
    (f : α → ℕ) :
    encodeBinaryNatList ((L.filter P).map f) =
      L.flatMap fun x ↦ if P x then encodeBinaryNatList [f x] else [] := by
  induction L with
  | nil => simp [encodeBinaryNatList_def]
  | cons a L ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    · simp only [↓reduceIte, List.map_cons]
      rw [show f a :: (L.filter P).map f = [f a] ++ (L.filter P).map f from rfl,
        encodeBinaryNatList_append, ih]

private theorem idxOf_le_of_getElem_eq (v : ℕ) :
    ∀ (xs : List ℕ) (k : ℕ) (hk : k < xs.length), xs[k] = v → xs.idxOf v ≤ k
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | a :: xs, 0, _, h => by simp only [List.getElem_cons_zero] at h; rw [h, List.idxOf_cons_self]
  | a :: xs, k + 1, hk, h => by
    by_cases hv : a = v
    · rw [hv, List.idxOf_cons_self]; exact Nat.zero_le _
    · rw [List.idxOf_cons_ne _ hv]
      exact Nat.succ_le_succ (idxOf_le_of_getElem_eq v xs k (Nat.lt_of_succ_lt_succ hk) h)

private theorem idxOf_eq_length_of_notMem (v : ℕ) :
    ∀ (xs : List ℕ), v ∉ xs → xs.idxOf v = xs.length
  | [], _ => rfl
  | a :: xs, h => by
    have hne : a ≠ v := fun heq ↦ h (heq ▸ List.mem_cons_self)
    rw [List.idxOf_cons_ne _ hne,
      idxOf_eq_length_of_notMem v xs (fun hv ↦ h (List.mem_cons_of_mem a hv)), List.length_cons]

private theorem idxOf_eq_findFirstLt (xs : List ℕ) (v : ℕ) :
    xs.idxOf v = findFirstLt xs.length (fun j ↦ decide (xs.getD j 0 = v)) := by
  by_cases hv : v ∈ xs
  · have hex : ∃ k < xs.length, decide (xs.getD k 0 = v) = true := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; simp⟩
    obtain ⟨hlt, heq, hmin⟩ := (findFirstLt_spec xs.length _).1 hex
    simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ hlt] at heq
    have hle := idxOf_le_of_getElem_eq v xs _ hlt heq
    by_contra hne
    have hlt' : xs.idxOf v < findFirstLt xs.length (fun j ↦ decide (xs.getD j 0 = v)) := by omega
    have hfalse := hmin (xs.idxOf v) hlt'
    have hidx_lt : xs.idxOf v < xs.length := List.idxOf_lt_length_iff.mpr hv
    rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf hidx_lt] at hfalse; simp at hfalse
  · rw [idxOf_eq_length_of_notMem v xs hv]
    refine ((findFirstLt_spec xs.length _).2 fun k hk ↦ ?_).symm
    rw [List.getD_eq_getElem _ _ hk]
    exact decide_eq_false fun h ↦ hv (h ▸ List.getElem_mem hk)

private theorem encList_eq_flatMap {α : Type} (e : α ↪ List Bool) (xs : List α) :
    encList e xs = xs.flatMap fun x ↦ frameBits (e x) := by
  induction xs with
  | nil => exact encList_nil e
  | cons x xs ih => rw [encList_cons, ih, List.flatMap_cons]

private theorem computableInPolyTime_frameBits_be :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  let hbody : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
        (computableInPolyTime_const _ id []))
  have hbuild := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hbody
  refine (polyTime_list_append hbuild (computableInPolyTime_const _ id [false])).of_eq fun w ↦ ?_
  have hflat : (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := by
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]; simpa using congrArg ([true, b] ++ ·) ih
  simp only [frameBits, id_eq, hflat]

private theorem computableInPolyTime_build_encList {γ α αΓ : Type} [Finite αΓ]
    {ea : γ → List αΓ} (e : α ↪ List Bool) {bound : γ → ℕ} {item : γ × ℕ → α}
    (hb : ComputableInPolyTime ea unaryUnit bound)
    (hi : ComputableInPolyTime (encodeProdList ea unaryUnit) e item) :
    ComputableInPolyTime ea (encList e) (fun x ↦ (List.range (bound x)).map fun i ↦ item (x, i)) :=
  computableInPolyTime_of_raw
    (hb.build_flatMap_bool ((hi.comp (computableInPolyTime_encode_raw e)).comp
      computableInPolyTime_frameBits_be))
    fun x ↦ by rw [encList_eq_flatMap, List.flatMap_map]; rfl

private theorem list_range_add_be (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem flatCNF_cons_props (c : Clause ℕ) (φ : CNF ℕ) :
    let m := c.length
    (flatCNF (c :: φ)).length = m + 1 + (flatCNF φ).length ∧
      (∀ p (hp : p < m), (flatCNF (c :: φ)).getD p 0 = litToCode (c[p]'hp) + 1) ∧
      (flatCNF (c :: φ)).getD m 0 = 0 ∧
      ∀ q, (flatCNF (c :: φ)).getD (m + 1 + q) 0 = (flatCNF φ).getD q 0 := by
  have hcons : flatCNF (c :: φ) = (c.map (fun l ↦ litToCode l + 1) ++ [0]) ++ flatCNF φ := by
    simp [flatCNF]
  have hlen : (c.map (fun l ↦ litToCode l + 1) ++ [0]).length = c.length + 1 := by simp
  refine ⟨by rw [hcons, List.length_append, hlen], fun p hp ↦ ?_, ?_, fun q ↦ ?_⟩
  · rw [hcons, List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp [hp]), List.getElem_map]
  · rw [hcons, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
  · rw [hcons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

private theorem flatCNF_zeroCount (φ : CNF ℕ) :
    ((List.range (flatCNF φ).length).filter fun p ↦ decide ((flatCNF φ).getD p 0 = 0)).length =
      φ.length := by
  induction φ with
  | nil => simp [flatCNF]
  | cons c φ ih =>
    obtain ⟨hsplit, hpre_g, hmid_g, hpost_g⟩ := flatCNF_cons_props c φ; set m := c.length
    rw [hsplit, list_range_add_be (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have hpre :
        ((List.range m).filter fun p ↦ decide ((flatCNF (c :: φ)).getD p 0 = 0)).length = 0 :=
      List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun p hp ↦ by
        rw [hpre_g p (List.mem_range.mp hp)]; simp)
    have hmid : ([m].filter fun p ↦ decide ((flatCNF (c :: φ)).getD p 0 = 0)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hmid_g]; rfl
    have hpost : (((List.range (flatCNF φ).length).map (m + 1 + ·)).filter
        fun p ↦ decide ((flatCNF (c :: φ)).getD p 0 = 0)).length = φ.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by rw [Function.comp_apply, hpost_g q]
    rw [hpre, hmid, hpost, List.length_cons]; omega

private def extractClauseCodes (a : List ℕ) (i : ℕ) : List ℕ :=
  ((List.range a.length).filter fun p ↦
    decide (((List.range p).filter fun q ↦ decide (a.getD q 0 = 0)).length = i) &&
    !decide (a.getD p 0 = 0)).map fun p ↦ a.getD p 0 - 1

private theorem extractClauseCodes_flatCNF (φ : CNF ℕ) (i : ℕ) :
    extractClauseCodes (flatCNF φ) i = (φ.getD i []).map litToCode := by
  induction φ generalizing i with
  | nil => simp [extractClauseCodes, flatCNF]
  | cons c φ ih =>
    obtain ⟨hsplit, hget_pre, hget_mid, hget_post⟩ := flatCNF_cons_props c φ; set m := c.length
    have hzc_pre : ∀ p ≤ m,
        ((List.range p).filter fun q ↦ decide ((flatCNF (c :: φ)).getD q 0 = 0)).length = 0 :=
      fun p hp ↦ List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun q hq ↦ by
        rw [hget_pre q (lt_of_lt_of_le (List.mem_range.mp hq) hp)]; simp)
    have hzc_post : ∀ q,
        ((List.range (m + 1 + q)).filter fun r ↦ decide ((flatCNF (c :: φ)).getD r 0 = 0)).length =
          1 + ((List.range q).filter fun r ↦ decide ((flatCNF φ).getD r 0 = 0)).length := fun q ↦ by
      rw [list_range_add_be (m + 1), List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append, hzc_pre m le_rfl]
      have hm1 : ([m].filter fun r ↦ decide ((flatCNF (c :: φ)).getD r 0 = 0)).length = 1 := by
        rw [List.filter_cons, List.filter_nil, hget_mid]; rfl
      have hp1 : (((List.range q).map (m + 1 + ·)).filter
          fun r ↦ decide ((flatCNF (c :: φ)).getD r 0 = 0)).length =
          ((List.range q).filter fun r ↦ decide ((flatCNF φ).getD r 0 = 0)).length := by
        rw [List.filter_map, List.length_map]; congr 1
        exact List.filter_congr fun r _ ↦ by rw [Function.comp_apply, hget_post r]
      rw [hm1, hp1, zero_add]
    unfold extractClauseCodes
    rw [hsplit, list_range_add_be (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.map_append, List.map_append]
    have hmid_nil : ([m].filter fun p ↦
        decide (((List.range p).filter fun q ↦ decide ((flatCNF (c :: φ)).getD q 0 = 0)).length = i)
        && !decide ((flatCNF (c :: φ)).getD p 0 = 0)) = [] := by
      rw [List.filter_cons, List.filter_nil, hget_mid]; simp
    rw [hmid_nil, List.map_nil, List.append_nil]
    cases i with
    | zero =>
      have hpost_nil : ((List.range (flatCNF φ).length).map (m + 1 + ·)).filter (fun p ↦
          decide (((List.range p).filter
            fun q ↦ decide ((flatCNF (c :: φ)).getD q 0 = 0)).length = 0)
          && !decide ((flatCNF (c :: φ)).getD p 0 = 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp ↦ by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; rw [hzc_post q]; simp
      have hpre_eq : ((List.range m).filter fun p ↦
          decide (((List.range p).filter
            fun q ↦ decide ((flatCNF (c :: φ)).getD q 0 = 0)).length = 0)
          && !decide ((flatCNF (c :: φ)).getD p 0 = 0)) = List.range m :=
        List.filter_eq_self.mpr fun p hp ↦ by
          have hpm : p < m := List.mem_range.mp hp; rw [hzc_pre p hpm.le, hget_pre p hpm]; simp
      rw [hpost_nil, List.map_nil, List.append_nil, hpre_eq]
      refine List.ext_getElem (by simp [m]) fun p hp _ ↦ ?_
      simp only [List.length_map, List.length_range] at hp
      rw [List.getElem_map, List.getElem_range, hget_pre p hp]; simp
    | succ i =>
      have hpre_nil : (List.range m).filter (fun p ↦
          decide (((List.range p).filter fun q ↦ decide ((flatCNF (c :: φ)).getD q 0 = 0)).length =
            i + 1) && !decide ((flatCNF (c :: φ)).getD p 0 = 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp ↦ by rw [hzc_pre p (List.mem_range.mp hp).le]; simp
      rw [hpre_nil, List.map_nil, List.nil_append, List.filter_map, List.map_map]
      have hfilt_eq : (List.range (flatCNF φ).length).filter (fun q ↦
          decide (((List.range (m + 1 + q)).filter
            fun r ↦ decide ((flatCNF (c :: φ)).getD r 0 = 0)).length = i + 1) &&
            !decide ((flatCNF (c :: φ)).getD (m + 1 + q) 0 = 0)) =
          (List.range (flatCNF φ).length).filter (fun q ↦
            decide (((List.range q).filter fun r ↦ decide ((flatCNF φ).getD r 0 = 0)).length = i) &&
              !decide ((flatCNF φ).getD q 0 = 0)) := List.filter_congr fun q _ ↦ by
        rw [hzc_post q, hget_post q]
        have heq : decide (1 + ((List.range q).filter
            fun r ↦ decide ((flatCNF φ).getD r 0 = 0)).length = i + 1) =
            decide (((List.range q).filter fun r ↦ decide ((flatCNF φ).getD r 0 = 0)).length = i) :=
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
        rw [heq]
      change (((List.range (flatCNF φ).length).filter (fun q ↦
          decide (((List.range (m + 1 + q)).filter
            fun r ↦ decide ((flatCNF (c :: φ)).getD r 0 = 0)).length = i + 1) &&
            !decide ((flatCNF (c :: φ)).getD (m + 1 + q) 0 = 0))).map
          fun q ↦ (flatCNF (c :: φ)).getD (m + 1 + q) 0 - 1) = _
      rw [hfilt_eq]
      exact (List.map_congr_left fun q _ ↦ by rw [hget_post q]).trans (ih i)

private theorem flatCNF_vars_eq (φ : CNF ℕ) :
    ((flatCNF φ).filter fun x ↦ !decide (x = 0)).map (fun x ↦ (x - 1) / 2) = φ.vars := by
  induction φ with
  | nil => simp [flatCNF, CNF.vars]
  | cons c φ ih =>
    rw [show flatCNF (c :: φ) = (c.map (fun l ↦ litToCode l + 1) ++ [0]) ++ flatCNF φ by
        simp [flatCNF],
      List.filter_append, List.filter_append, List.map_append, List.map_append, ih]
    have hfilt : (c.map (fun l ↦ litToCode l + 1)).filter (fun x ↦ !decide (x = 0)) =
        c.map (fun l ↦ litToCode l + 1) :=
      List.filter_eq_self.mpr fun x hx ↦ by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; simp
    rw [hfilt]
    have hmap : (c.map (fun l ↦ litToCode l + 1)).map (fun x ↦ (x - 1) / 2) = c.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun ⟨v, b⟩ _ ↦ ?_
      cases b <;> simp [litToCode]
      omega
    simp [hmap, CNF.vars]

private theorem computableInPolyTime_cnf_len :
    ComputableInPolyTime encCNF unaryUnit (fun φ : CNF ℕ ↦ φ.length) := by
  have hflat : ComputableInPolyTime encCNF encodeBinaryNatList flatCNF :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encCNF) fun _ ↦ rfl
  let e1 := encodeProdList encCNF unaryUnit
  have hp := (((computableInPolyTime_fst encCNF unaryUnit).comp hflat).prodMk
    (computableInPolyTime_snd encCNF unaryUnit)).comp computableInPolyTime_getD_binNatList
  have hzero := (hp.prodMk (computableInPolyTime_const e1 encodeBinaryNat 0)).comp
    computableInPolyTime_eq_binNat
  exact ((hflat.comp computableInPolyTime_length_binNatList).count_lt hzero).of_eq fun φ ↦
    flatCNF_zeroCount φ

private theorem computableInPolyTime_cnf_getD_codes :
    ComputableInPolyTime (encodeProdList encCNF unaryUnit) encodeBinaryNatList
      (fun p : CNF ℕ × ℕ ↦ (p.1.getD p.2 []).map litToCode) := by
  have hflat : ComputableInPolyTime encCNF encodeBinaryNatList flatCNF :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encCNF) fun _ ↦ rfl
  let e1 := encodeProdList encCNF unaryUnit; let e2 := encodeProdList e1 unaryUnit
  have hφ1 := computableInPolyTime_fst encCNF unaryUnit
  have hi1 := computableInPolyTime_snd encCNF unaryUnit
  have hp2 := computableInPolyTime_fst e1 unaryUnit
  have hpos2 := computableInPolyTime_snd e1 unaryUnit
  have hflat2 := (hp2.comp hφ1).comp hflat
  have hval2 := (hflat2.prodMk hpos2).comp computableInPolyTime_getD_binNatList
  have hzc : ComputableInPolyTime e2 unaryUnit
      (fun q : (CNF ℕ × ℕ) × ℕ ↦
        ((List.range q.2).filter fun r ↦ decide ((flatCNF q.1.1).getD r 0 = 0)).length) :=
    hpos2.count_lt ((((computableInPolyTime_fst e2 unaryUnit).comp hflat2).prodMk
      (computableInPolyTime_snd e2 unaryUnit)).comp computableInPolyTime_getD_binNatList |>.prodMk
      (computableInPolyTime_const (encodeProdList e2 unaryUnit) encodeBinaryNat 0) |>.comp
      computableInPolyTime_eq_binNat)
  have hkeep : ComputableInPolyTime e2 encodeBool
      (fun q : (CNF ℕ × ℕ) × ℕ ↦
        decide (((List.range q.2).filter fun r ↦ decide ((flatCNF q.1.1).getD r 0 = 0)).length =
          q.1.2) && !decide ((flatCNF q.1.1).getD q.2 0 = 0)) :=
    (polyTime_eq hzc (hp2.comp hi1)).and
      ((hval2.prodMk (computableInPolyTime_const e2 encodeBinaryNat 0)).comp
        computableInPolyTime_eq_binNat).not
  have hsub1 := ((hval2.prodMk (computableInPolyTime_const e2 encodeBinaryNat 1)).comp
    computableInPolyTime_sub_binNat).comp computableInPolyTime_singleton_binNatList
  have hchunk := ComputableInPolyTime.ite hkeep
    (hsub1.comp computableInPolyTime_encodeBinaryNatList_raw) (computableInPolyTime_const e2 id [])
  exact computableInPolyTime_of_raw
    (((hφ1.comp hflat).comp computableInPolyTime_length_binNatList).build_flatMap_bool hchunk)
    fun ⟨φ, i⟩ ↦ by
      rw [← extractClauseCodes_flatCNF φ i, extractClauseCodes, encodeBinaryNatList_filter_map]; rfl

private theorem computableInPolyTime_cnf_vars :
    ComputableInPolyTime encCNF encodeBinaryNatList CNF.vars := by
  have hflat : ComputableInPolyTime encCNF encodeBinaryNatList flatCNF :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encCNF) fun _ ↦ rfl
  let e1 := encodeProdList encCNF unaryUnit
  have hval := (((computableInPolyTime_fst encCNF unaryUnit).comp hflat).prodMk
    (computableInPolyTime_snd encCNF unaryUnit)).comp computableInPolyTime_getD_binNatList
  have hkeep := ((hval.prodMk (computableInPolyTime_const e1 encodeBinaryNat 0)).comp
    computableInPolyTime_eq_binNat).not
  have hvar := (((hval.prodMk (computableInPolyTime_const e1 encodeBinaryNat 1)).comp
    computableInPolyTime_sub_binNat).comp computableInPolyTime_div2_binNat).comp
    computableInPolyTime_singleton_binNatList
  have hchunk := ComputableInPolyTime.ite hkeep
    (hvar.comp computableInPolyTime_encodeBinaryNatList_raw) (computableInPolyTime_const e1 id [])
  refine computableInPolyTime_of_raw
    ((hflat.comp computableInPolyTime_length_binNatList).build_flatMap_bool hchunk) fun φ ↦ ?_
  rw [← flatCNF_vars_eq φ, encodeBinaryNatList_filter_map]
  have hgen : ∀ L : List ℕ,
      (List.range L.length).flatMap (fun p ↦
          if !decide (L.getD p 0 = 0) then encodeBinaryNatList [(L.getD p 0 - 1) / 2] else []) =
        L.flatMap fun x ↦ if !decide (x = 0) then encodeBinaryNatList [(x - 1) / 2] else [] := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.getD_cons_zero, List.flatMap_cons, ← ih]; rfl
  exact hgen (flatCNF φ)

private theorem computableInPolyTime_dedupNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList dedupNatList := by
  have hlen := computableInPolyTime_length_binNatList
  let e1 := encodeProdList encodeBinaryNatList unaryUnit
  have hvs1 := computableInPolyTime_fst encodeBinaryNatList unaryUnit
  have hi1 := computableInPolyTime_snd encodeBinaryNatList unaryUnit
  have hkeep : ComputableInPolyTime e1 encodeBool
      (fun p : List ℕ × ℕ ↦
        (List.range p.2).all fun j ↦ !decide (p.1.getD j 0 = p.1.getD p.2 0)) := by
    have hp2 := computableInPolyTime_fst e1 unaryUnit
    have hj2 := computableInPolyTime_snd e1 unaryUnit
    have hvj := ((hp2.comp hvs1).prodMk hj2).comp computableInPolyTime_getD_binNatList
    have hvi := ((hp2.comp hvs1).prodMk (hp2.comp hi1)).comp computableInPolyTime_getD_binNatList
    exact hi1.forall_lt (((hvj.prodMk hvi).comp computableInPolyTime_eq_binNat).not)
  have hsingle : ComputableInPolyTime e1 id
      (fun p : List ℕ × ℕ ↦ encodeBinaryNatList [p.1.getD p.2 0]) :=
    (((hvs1.prodMk hi1).comp computableInPolyTime_getD_binNatList).comp
      computableInPolyTime_singleton_binNatList).comp computableInPolyTime_encodeBinaryNatList_raw
  have hchunk := ComputableInPolyTime.ite hkeep hsingle (computableInPolyTime_const e1 id [])
  exact computableInPolyTime_of_raw (hlen.build_flatMap_bool hchunk) fun vs ↦ by
    rw [dedupNatList, encodeBinaryNatList_filter_map]

private theorem computableInPolyTime_filterConst {γ α αΓ : Type} [Finite αΓ]
    {ea : γ → List αΓ} (e : α ↪ List Bool) (L : List α) {P : γ → α → Bool}
    (hP : ∀ a ∈ L, ComputableInPolyTime ea encodeBool (fun x ↦ P x a)) :
    ComputableInPolyTime ea (encList e) (fun x ↦ L.filter (P x)) := by
  induction L with
  | nil => exact computableInPolyTime_const ea (encList e) []
  | cons a L ih =>
    have hPa := hP a List.mem_cons_self
    have hrest := ih fun b hb ↦ hP b (List.mem_cons_of_mem a hb)
    have hcons : ComputableInPolyTime ea (encList e) (fun x ↦ a :: L.filter (P x)) :=
      computableInPolyTime_of_raw
        (polyTime_list_append (computableInPolyTime_const ea id (frameBits (e a)))
          (hrest.comp (computableInPolyTime_encode_raw (encList e))))
        fun x ↦ by simp [encList_cons]
    exact (ComputableInPolyTime.ite hPa hcons hrest).of_eq fun x ↦ (List.filter_cons ..).symm

private def encClauseCodes : Clause ℕ ↪ List Bool where
  toFun c := encodeBinaryNatList (c.map litToCode)
  inj' _ _ h := List.map_injective_iff.mpr litToCode_injective (encodeBinaryNatList_injective h)

private theorem computableInPolyTime_clause_raw :
    ComputableInPolyTime encClauseCodes encodeBinaryNatList (fun c : Clause ℕ ↦ c.map litToCode) :=
  computableInPolyTime_of_raw (computableInPolyTime_encode_raw encClauseCodes) fun _ ↦ rfl

private theorem computableInPolyTime_clause_litVar (i : ℕ) :
    ComputableInPolyTime encClauseCodes encodeBinaryNat (fun c : Clause ℕ ↦ (litAt i c).1) :=
  (((computableInPolyTime_clause_raw.prodMk
    (computableInPolyTime_const encClauseCodes unaryUnit i)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_div2_binNat).of_eq fun c ↦ by
    simp only [Function.comp_apply, litAt_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hc : c[i]? with
    | none => simp
    | some l => rcases l with ⟨v, b⟩; cases b <;> simp [litToCode]; omega

private theorem computableInPolyTime_clause_litPol (i : ℕ) :
    ComputableInPolyTime encClauseCodes encodeBool (fun c : Clause ℕ ↦ (litAt i c).2) :=
  (((computableInPolyTime_clause_raw.prodMk
    (computableInPolyTime_const encClauseCodes unaryUnit i)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_mod2_eq_zero_binNat).not.of_eq
    fun c ↦ by
    simp only [Function.comp_apply, litAt_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hc : c[i]? with
    | none => simp
    | some l => rcases l with ⟨v, b⟩; cases b <;> simp [litToCode]

private theorem computableInPolyTime_compileClauseAt (B t p len : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encClauseCodes) encTableConstraint
      (fun q : List ℕ × Clause ℕ ↦ compileClauseAt B t p len q.1 q.2) := by
  let eIn := encodeProdList encodeBinaryNatList encClauseCodes
  have hdvars := computableInPolyTime_fst encodeBinaryNatList encClauseCodes
  have hcl := computableInPolyTime_snd encodeBinaryNatList encClauseCodes
  have hidxOf (i : ℕ) : ComputableInPolyTime eIn unaryUnit
      (fun q : List ℕ × Clause ℕ ↦ q.1.idxOf (litAt i q.2).1) := by
    have hq := computableInPolyTime_fst eIn unaryUnit
    have hj := computableInPolyTime_snd eIn unaryUnit
    have hvar := (hq.comp hcl).comp (computableInPolyTime_clause_litVar i)
    have hget := ((hq.comp hdvars).prodMk hj).comp computableInPolyTime_getD_binNatList
    exact (computableInPolyTime_findFirst_lt (hdvars.comp computableInPolyTime_length_binNatList)
      ((hget.prodMk hvar).comp computableInPolyTime_eq_binNat)).of_eq fun q ↦
        (idxOf_eq_findFirstLt q.1 (litAt i q.2).1).symm
  have hrel : ComputableInPolyTime eIn (encList encNatListBE)
      (fun q : List ℕ × Clause ℕ ↦
        (enumTuples B (len * p)).filter fun ds ↦ tupleSatisfiesAt B t p len ds q.1 q.2) := by
    refine computableInPolyTime_filterConst encNatListBE (enumTuples B (len * p)) fun ds _ ↦ ?_
    have hany : ∀ m : ℕ, ComputableInPolyTime eIn encodeBool
        (fun q : List ℕ × Clause ℕ ↦ (List.range m).any fun i ↦
          (chunkDecodeBits B t p i ds).getD ((q.1.idxOf (litAt i q.2).1) % t) false ==
            (litAt i q.2).2) := by
      intro m
      induction m with
      | zero => exact computableInPolyTime_const eIn encodeBool false
      | succ m ih =>
        have hoff := ((hidxOf m).prodMk (computableInPolyTime_const eIn unaryUnit t)).comp
          computableInPolyTime_mod_unary
        have hbit := polyTime_list_getD
          (computableInPolyTime_const eIn id (chunkDecodeBits B t p m ds)) hoff
        have hpol := hcl.comp (computableInPolyTime_clause_litPol m)
        exact (ih.or (hbit.beq_bool hpol)).of_eq fun q ↦ by simp [List.range_succ, List.any_append]
    exact ((computableInPolyTime_const eIn encodeBool
      (tupleValidForClause B t p len ds)).and (hany len)).of_eq fun _ ↦ rfl
  have hscope : ComputableInPolyTime eIn encNatListBE
      (fun q : List ℕ × Clause ℕ ↦
        (List.range len).flatMap fun i ↦
          (List.range p).map fun r ↦ p * ((q.1.idxOf (litAt i q.2).1) / t) + r) := by
    have hblock (i : ℕ) : ∀ m : ℕ, ComputableInPolyTime eIn encodeBinaryNatList
        (fun q : List ℕ × Clause ℕ ↦
          (List.range m).map fun r ↦ p * ((q.1.idxOf (litAt i q.2).1) / t) + r) := by
      intro m
      induction m with
      | zero => exact computableInPolyTime_const eIn encodeBinaryNatList []
      | succ m ih =>
        have hblk := polyTime_div (hidxOf i) (computableInPolyTime_const eIn unaryUnit t)
        have hval := polyTime_add (polyTime_mul (computableInPolyTime_const eIn unaryUnit p) hblk)
          (computableInPolyTime_const eIn unaryUnit m)
        have hsingle := (hval.comp computableInPolyTime_unary_to_binary).comp
          computableInPolyTime_singleton_binNatList
        exact ((ih.prodMk hsingle).comp computableInPolyTime_append_binNatList).of_eq fun q ↦ by
          simp [List.range_succ]
    have hflat : ∀ m : ℕ, ComputableInPolyTime eIn encodeBinaryNatList
        (fun q : List ℕ × Clause ℕ ↦
          (List.range m).flatMap fun i ↦
            (List.range p).map fun r ↦ p * ((q.1.idxOf (litAt i q.2).1) / t) + r) := by
      intro m
      induction m with
      | zero => exact computableInPolyTime_const eIn encodeBinaryNatList []
      | succ m ih =>
        exact ((ih.prodMk (hblock m p)).comp computableInPolyTime_append_binNatList).of_eq fun q ↦
          by simp [List.range_succ]
    exact hflat len
  have hbridge : HasCslibEncoding (encodeProdList (encList encNatListBE) encNatListBE)
      (encPair (encList encNatListBE) encNatListBE) := inferInstance
  exact computableInPolyTime_of_encode_eq ((hrel.prodMk hscope).comp hbridge.to_cslib) fun _ ↦ rfl

private theorem computableInPolyTime_compileClauseBounded (B t p : ℕ) :
    ∀ k : ℕ,
      ComputableInPolyTime (encodeProdList encodeBinaryNatList encClauseCodes) encTableConstraint
        (fun q : List ℕ × Clause ℕ ↦ compileClauseBounded B t p k q.1 q.2)
  | 0 => (ComputableInPolyTime.ite (polyTime_eq
      (((computableInPolyTime_snd encodeBinaryNatList encClauseCodes).comp
        computableInPolyTime_clause_raw).comp computableInPolyTime_length_binNatList)
      (computableInPolyTime_const _ unaryUnit 0))
      (computableInPolyTime_compileClauseAt B t p 0)
      (computableInPolyTime_const _ encTableConstraint ⟨[], []⟩)).of_eq fun q ↦ by
        simp [compileClauseBounded, beq_eq_decide]
  | k + 1 => (ComputableInPolyTime.ite (polyTime_eq
      (((computableInPolyTime_snd encodeBinaryNatList encClauseCodes).comp
        computableInPolyTime_clause_raw).comp computableInPolyTime_length_binNatList)
      (computableInPolyTime_const _ unaryUnit (k + 1)))
      (computableInPolyTime_compileClauseAt B t p (k + 1))
      (computableInPolyTime_compileClauseBounded B t p k)).of_eq fun q ↦ by
        simp [compileClauseBounded, beq_eq_decide]

/-- `cnfToQCSP B k t p` is computable in polynomial time. -/
theorem computableInPolyTime_cnfToQCSP (B k t p : ℕ) :
    ComputableInPolyTime encCNF encTableCSP (cnfToQCSP B k t p) := by
  have hlen := computableInPolyTime_cnf_len
  have hdvars : ComputableInPolyTime encCNF encodeBinaryNatList CNF.distinctVars :=
    computableInPolyTime_cnf_vars.comp computableInPolyTime_dedupNatList
  let e1 := encodeProdList encCNF unaryUnit
  have hφ1 := computableInPolyTime_fst encCNF unaryUnit
  have hci : ComputableInPolyTime e1 encClauseCodes (fun p0 : CNF ℕ × ℕ ↦ p0.1.getD p0.2 []) :=
    computableInPolyTime_of_encode_eq computableInPolyTime_cnf_getD_codes fun _ ↦ rfl
  have hclen :
      ComputableInPolyTime e1 unaryUnit (fun p0 : CNF ℕ × ℕ ↦ (p0.1.getD p0.2 []).length) :=
    (computableInPolyTime_cnf_getD_codes.comp computableInPolyTime_length_binNatList).of_eq fun _ ↦
      by simp
  have hcond : ComputableInPolyTime encCNF encodeBool
      (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ k)) :=
    (hlen.forall_lt (polyTime_le hclen (computableInPolyTime_const e1 unaryUnit k))).of_eq
      fun φ ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h c hc ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have h' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at h',
        fun h i hi ↦ by rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)⟩
  have hitem : ComputableInPolyTime e1 encTableConstraint
      (fun p0 : CNF ℕ × ℕ ↦ compileClauseBounded B t p k p0.1.distinctVars (p0.1.getD p0.2 [])) :=
    ((hφ1.comp hdvars).prodMk hci).comp (computableInPolyTime_compileClauseBounded B t p k)
  have hmap : ComputableInPolyTime encCNF encTableCSP
      (fun φ : CNF ℕ ↦ φ.map (compileClauseBounded B t p k φ.distinctVars)) :=
    (computableInPolyTime_build_encList encTableConstraint hlen hitem).of_eq fun φ ↦ by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getD_eq_getElem _ _ hi]
  exact ComputableInPolyTime.ite hcond hmap
    (computableInPolyTime_const encCNF encTableCSP [⟨[], []⟩])

end PolyTimeCompiler

private theorem take_drop_flatMap_eq {α β : Type*} (p : ℕ) :
    ∀ (l : List α) (f : α → List β), (∀ x ∈ l, (f x).length = p) → ∀ (i : ℕ) (hi : i < l.length),
      (((l.flatMap f).drop (i * p)).take p) = f l[i]
  | a :: l, f, hf, 0, _ => by
      simp only [List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (le_of_eq (hf a (List.mem_cons_self ..)).symm),
        List.take_of_length_le (le_of_eq (hf a (List.mem_cons_self ..)))]
  | a :: l, f, hf, i + 1, hi => by
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hfa : (f a).length = p := hf a (List.mem_cons_self ..)
      have hmul : (i + 1) * p = (f a).length + i * p := by rw [hfa]; ring
      rw [hmul, List.drop_append]
      simp only [List.drop_of_length_le (Nat.le_add_right (f a).length (i * p)), List.nil_append,
        Nat.add_sub_cancel_left]
      exact take_drop_flatMap_eq p l f (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) i
        (Nat.lt_of_succ_lt_succ hi)

private theorem sum_two_pow_lt (P : ℕ → Bool) :
    ∀ t : ℕ, (∑ r ∈ Finset.range t, if P r then 2 ^ r else 0) < 2 ^ t
  | 0 => by simp
  | t + 1 => by
      have ih := sum_two_pow_lt P t
      rw [Finset.sum_range_succ, pow_succ]; split_ifs <;> omega

private def packBlockBits (σ : ℕ → Bool) (dvars : List ℕ) (t blk : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, if σ (dvars.getD (blk * t + r) 0) then 2 ^ r else 0

private theorem packBlockBits_lt (σ : ℕ → Bool) (dvars : List ℕ) (t blk : ℕ) :
    packBlockBits σ dvars t blk < 2 ^ t :=
  sum_two_pow_lt (fun r ↦ σ (dvars.getD (blk * t + r) 0)) t

private theorem testBit_sum_two_pow (P : ℕ → Bool) :
    ∀ (t off : ℕ), off < t →
      (∑ r ∈ Finset.range t, if P r then 2 ^ r else 0).testBit off = P off
  | 0, _, hoff => absurd hoff (Nat.not_lt_zero _)
  | t + 1, off, hoff => by
      rw [Finset.sum_range_succ]
      let S := ∑ r ∈ Finset.range t, if P r then 2 ^ r else 0
      have hS_lt : S < 2 ^ t := sum_two_pow_lt P t
      by_cases htop : off = t
      · subst htop
        cases hPt : P off
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact Nat.testBit_lt_two_pow hS_lt
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.add_div_right S (Nat.two_pow_pos off), Nat.div_eq_of_lt hS_lt, zero_add]; rfl
      · have ih := testBit_sum_two_pow P t off (by omega)
        cases hPt : P t
        · simpa [S, hPt] using ih
        · simp only [↓reduceIte]
          have hdvd : 2 ^ off ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
          have hdiv : (S + 2 ^ t) / 2 ^ off = S / 2 ^ off + 2 ^ (t - off) := by
            rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div (by omega) (by norm_num)]
          have heven : 2 ∣ 2 ^ (t - off) := dvd_pow_self 2 (by omega)
          obtain ⟨m, hm⟩ := heven
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hm, Nat.and_comm, Nat.and_one_is_mod,
            Nat.add_mul_mod_self_left, ← Nat.and_one_is_mod, Nat.and_comm,
            ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
          exact ih

/-- **Unconditional block-grouping reduction (`KSAT k → QCSPB q B`)**: for any $B \ge 2$, $k$,
$t \ge 1$, $p \ge 1$, and $q \ge \max(2, k \cdot p)$ with $2^t \le B^p$, `cnfToQCSP B k t p`
reduces `KSAT k` to `QCSPB q B` in polynomial time with variable bound
`t * (cnfToQCSP B k t p φ).numVars ≤ p * φ.numVars + p * t`. -/
theorem exists_ksat_to_qcspb_reduction {B k t p q : ℕ} (hB : 2 ≤ B) (ht : 0 < t) (hp : 0 < p)
    (hpow : 2 ^ t ≤ B ^ p) (hq : k * p ≤ q) :
    ComputableInPolyTime encCNF encTableCSP (cnfToQCSP B k t p) ∧
      (∀ φ : CNF ℕ, φ ∈ KSAT k ↔ cnfToQCSP B k t p φ ∈ QCSPB q B) ∧
      (∀ φ : CNF ℕ, t * (cnfToQCSP B k t p φ).numVars ≤ p * φ.numVars + p * t) := by
  have hBpos : 0 < B := by omega
  have : NeZero B := ⟨by omega⟩
  refine ⟨computableInPolyTime_cnfToQCSP B k t p, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · by_cases hall : ∀ c ∈ φ, c.length ≤ k
    · have hall_b : (φ.all fun c ↦ decide (c.length ≤ k)) = true := by simpa using hall
      simp only [cnfToQCSP, hall_b, ↓reduceIte, QCSPB, CSP.KCSP, Set.mem_ofPred_eq]
      have hscopes : ∀ c' ∈ φ.map (compileClauseBounded B t p k φ.distinctVars),
          c'.scope.length ≤ q := fun c' hc' ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        rw [compileClauseBounded_eq_at (hall c hc)]
        simp only [compileClauseAt, List.length_flatMap, List.length_map, List.length_range,
          List.map_const', List.sum_replicate, smul_eq_mul]
        exact (Nat.mul_le_mul_right p (hall c hc)).trans hq
      rw [and_iff_right hscopes]
      constructor
      · rintro ⟨_, σ, hσ⟩
        let γ : ℕ → Fin B := fun y ↦
          let N := packBlockBits σ φ.distinctVars t (y / p)
          ⟨(baseBEncode B p N).getD (y % p) 0, by
            have hr : y % p < (baseBEncode B p N).length := by
              rw [length_baseBEncode]; exact Nat.mod_lt y hp
            rw [List.getD_eq_getElem _ _ hr]; exact baseBEncode_lt hBpos (List.getElem_mem hr)⟩
        refine ⟨γ, List.all_eq_true.mpr fun c' hc' ↦ ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        rw [compileClauseBounded_eq_at (hall c hc)]
        simp only [Constraint.eval, finTableSem, compileClauseAt, decide_eq_true_eq,
          List.mem_filter]
        let ds : List ℕ := (((List.range c.length).flatMap fun i ↦
            (List.range p).map fun r ↦ p * ((φ.distinctVars.idxOf (litAt i c).1) / t) + r).map
          γ).map Fin.val
        refine ⟨mem_enumTuples_iff.mpr ⟨by simp [List.length_flatMap, List.sum_replicate],
          fun d hd ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; exact x.isLt⟩, ?_⟩
        have hchunk : ∀ i (hi : i < c.length), ((ds.drop (i * p)).take p) = baseBEncode B p
            (packBlockBits σ φ.distinctVars t ((φ.distinctVars.idxOf (litAt i c).1) / t)) := by
          intro i hi
          have hflat : ds = (List.range c.length).flatMap fun j ↦ (List.range p).map fun r ↦
              (γ (p * ((φ.distinctVars.idxOf (litAt j c).1) / t) + r)).val := by
            simp [ds, List.map_flatMap, List.map_map, Function.comp_def]
          rw [hflat]
          have htake := take_drop_flatMap_eq p (List.range c.length) (fun j ↦ (List.range p).map
            fun r ↦ (γ (p * ((φ.distinctVars.idxOf (litAt j c).1) / t) + r)).val)
            (fun _ _ ↦ by simp) i (by simpa using hi)
          simp only [List.getElem_range] at htake; rw [htake]
          set blk := (φ.distinctVars.idxOf (litAt i c).1) / t
          refine List.ext_getElem (by simp [length_baseBEncode]) fun r hr1 hr2 ↦ ?_
          simp only [List.getElem_map, List.getElem_range]
          have hr_lt : r < p := by simpa using hr1
          have hdiv : (p * blk + r) / p = blk := by
            rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr_lt, add_zero]
          have hmod : (p * blk + r) % p = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          change ((baseBEncode B p (packBlockBits σ φ.distinctVars t ((p * blk + r) / p))).getD
            ((p * blk + r) % p) 0) = _
          rw [hdiv, hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2,
            Option.getD_some]
        unfold tupleSatisfiesAt tupleValidForClause
        rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have hi' : i < c.length := List.mem_range.mp hi
          rw [decide_eq_true_eq, hchunk i hi', baseBDecode_baseBEncode B p _
            ((packBlockBits_lt σ φ.distinctVars t _).trans_le hpow)]
          exact packBlockBits_lt σ φ.distinctVars t _
        · have hc_sat : Clause.eval σ c = true := List.all_eq_true.mp hσ c hc
          obtain ⟨lit, hlit_mem, hlit_eval⟩ := List.any_eq_true.mp hc_sat
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlit_mem
          refine ⟨i, List.mem_range.mpr hi, ?_⟩
          have hv_mem : c[i].1 ∈ φ.distinctVars :=
            CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc, c[i].2, by simp⟩)
          let idx := φ.distinctVars.idxOf c[i].1
          have hidx_lt : idx < φ.distinctVars.length := List.idxOf_lt_length_iff.mpr hv_mem
          have hgetD_idx : φ.distinctVars.getD idx 0 = c[i].1 := by
            simp [idx, List.getD_eq_getElem?_getD, hidx_lt]
          have hoff_lt : idx % t < t := Nat.mod_lt idx ht
          have hblk_off : (idx / t) * t + idx % t = idx := by rw [Nat.mul_comm, Nat.div_add_mod]
          unfold chunkDecodeBits
          rw [hchunk i hi, litAt_eq_getElem hi, baseBDecode_baseBEncode B p _
            ((packBlockBits_lt σ φ.distinctVars t _).trans_le hpow)]
          have hbit :
              (packBlockBits σ φ.distinctVars t (idx / t)).testBit (idx % t) = σ c[i].1 := by
            unfold packBlockBits
            rw [testBit_sum_two_pow _ t (idx % t) hoff_lt, hblk_off, hgetD_idx]
          simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range, hoff_lt,
            List.getElem?_eq_getElem, Option.getD_some, List.getElem_map, List.getElem_range,
            idx, hbit]
          simpa [Literal.eval] using hlit_eval
      · rintro ⟨γ, hγ⟩
        let σ : ℕ → Bool := fun v ↦
          let idx := φ.distinctVars.idxOf v
          (baseBDecode B ((List.range p).map fun r ↦
            (γ (p * (idx / t) + r)).val)).testBit (idx % t)
        refine ⟨hall, σ, List.all_eq_true.mpr fun c hc ↦ ?_⟩
        have hc_eval := List.all_eq_true.mp hγ _ (List.mem_map_of_mem hc)
        rw [compileClauseBounded_eq_at (hall c hc)] at hc_eval
        simp only [Constraint.eval, finTableSem, compileClauseAt, decide_eq_true_eq,
          List.mem_filter] at hc_eval
        obtain ⟨_, hsat⟩ := hc_eval; unfold tupleSatisfiesAt at hsat
        rw [Bool.and_eq_true, List.any_eq_true] at hsat
        obtain ⟨_, i, hi_mem, hi_ok⟩ := hsat
        have hi : i < c.length := List.mem_range.mp hi_mem
        have hchunk_eq : (((((List.range c.length).flatMap fun j ↦ (List.range p).map fun r ↦
            p * ((φ.distinctVars.idxOf (litAt j c).1) / t) + r).map γ).map Fin.val).drop
            (i * p)).take p = (List.range p).map fun r ↦
            (γ (p * ((φ.distinctVars.idxOf (litAt i c).1) / t) + r)).val := by
          have hflat : ((((List.range c.length).flatMap fun j ↦ (List.range p).map fun r ↦
              p * ((φ.distinctVars.idxOf (litAt j c).1) / t) + r).map γ).map Fin.val) =
              (List.range c.length).flatMap fun j ↦ (List.range p).map fun r ↦
                (γ (p * ((φ.distinctVars.idxOf (litAt j c).1) / t) + r)).val := by
            simp [List.map_flatMap, List.map_map, Function.comp_def]
          rw [hflat]
          have htk := take_drop_flatMap_eq p (List.range c.length)
            (fun j ↦ (List.range p).map fun r ↦
              (γ (p * ((φ.distinctVars.idxOf (litAt j c).1) / t) + r)).val)
            (fun _ _ ↦ by simp) i (by simpa using hi)
          simp only [List.getElem_range] at htk; exact htk
        unfold chunkDecodeBits at hi_ok; rw [hchunk_eq, litAt_eq_getElem hi] at hi_ok
        have hoff_lt : (φ.distinctVars.idxOf c[i].1) % t < t := Nat.mod_lt _ ht
        simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range, hoff_lt,
          List.getElem?_eq_getElem, Option.getD_some, List.getElem_map, List.getElem_range,
          beq_iff_eq] at hi_ok
        exact List.any_eq_true.mpr
          ⟨c[i], List.getElem_mem hi, by simpa [Literal.eval, σ] using hi_ok⟩
    · have hall_b : (φ.all fun c ↦ decide (c.length ≤ k)) = false := by
        rw [Bool.eq_false_iff]; simpa using hall
      simp only [cnfToQCSP, hall_b, Bool.false_eq_true, ↓reduceIte, QCSPB, CSP.KCSP,
        Set.mem_ofPred_eq]
      exact ⟨fun hksat ↦ absurd hksat.1 hall, fun ⟨_, _, hγ⟩ ↦ by
        simp [CSP.eval, Constraint.eval, finTableSem] at hγ⟩
  · by_cases hall : (φ.all fun c ↦ decide (c.length ≤ k)) = true
    · simp only [cnfToQCSP, hall, ↓reduceIte]
      have hsub : (CSP.vars (φ.map (compileClauseBounded B t p k φ.distinctVars))).toFinset ⊆
          Finset.range (p * (φ.numVars / t + 1)) := fun y hy ↦ by
        rw [List.mem_toFinset, CSP.vars, List.mem_flatMap] at hy
        obtain ⟨c', hc', hy_sc⟩ := hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have hle : c.length ≤ k := of_decide_eq_true (List.all_eq_true.mp hall c hc)
        rw [compileClauseBounded_eq_at hle] at hy_sc
        simp only [compileClauseAt, List.mem_flatMap, List.mem_range, List.mem_map] at hy_sc
        obtain ⟨i, hi, r, hr, rfl⟩ := hy_sc; rw [litAt_eq_getElem hi, Finset.mem_range]
        have hv_mem : c[i].1 ∈ φ.distinctVars :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc, c[i].2, by simp⟩)
        have hdiv_le : (φ.distinctVars.idxOf c[i].1) / t ≤ φ.numVars / t :=
          Nat.div_le_div_right (List.idxOf_lt_length_iff.mpr hv_mem).le
        nlinarith
      have hcard : CSP.numVars (φ.map (compileClauseBounded B t p k φ.distinctVars)) ≤
          p * (φ.numVars / t + 1) := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hmul : t * (φ.numVars / t) ≤ φ.numVars := Nat.mul_div_le φ.numVars t
      nlinarith
    · rw [Bool.not_eq_true] at hall; simp [cnfToQCSP, hall, CSP.numVars, CSP.vars]

/-- **Lampis's Fine-Grained $q$-CSP-$B$ Hardness Theorem**: assuming `SETH`, for
every integer $B \ge 2$ and every $\varepsilon > 0$, there exists an arity $q \ge 2$ such that
`QCSPB q B` cannot be decided in time $\mathcal{O}^*((B - \varepsilon)^{\mathrm{numVars}})$. -/
theorem SETH.exists_not_decidableInBaseExpTime_qcspb (hSETH : SETH) {B : ℕ} (hB : 2 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 2 ≤ q ∧ ¬ DecidableInBaseExpTime (QCSPB q B) encTableCSP CSP.numVars (B - ε) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num); have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
  let b : ℝ := (B : ℝ) - ε'; have hB_real : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb_gt_one : 1 < b := by dsimp [b]; linarith
  have hb_lt_B : b < B := by dsimp [b]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let log2B : ℝ := Real.log B / Real.log 2; let log2b : ℝ := Real.log b / Real.log 2
  have hlogB_ge_one : 1 ≤ log2B := by
    dsimp [log2B]; rw [le_div_iff₀ hlog2_pos, one_mul]; exact Real.log_le_log (by norm_num) hB_real
  have hlogB_pos : 0 < log2B := zero_lt_one.trans_le hlogB_ge_one
  have hlogb_lt : log2b < log2B :=
    div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hb_lt_B) hlog2_pos
  have hlogb_pos : 0 < log2b := div_pos (Real.log_pos hb_gt_one) hlog2_pos
  let η : ℝ := (1 - log2b / log2B) / 2
  have hη_pos : 0 < η := by
    dsimp [η]; have : log2b / log2B < 1 := (div_lt_one hlogB_pos).mpr hlogb_lt; linarith
  have hη_lt_half : η < 1 / 2 := by
    dsimp [η]; have : 0 < log2b / log2B := div_pos hlogb_pos hlogB_pos; linarith
  obtain ⟨k, hkSETH⟩ := hSETH η hη_pos
  let p : ℕ := ⌈(1 : ℝ) / (η * log2B)⌉₊ + 2; have hp_pos : 0 < p := by positivity
  let t : ℕ := ⌊(p : ℝ) * log2B⌋₊
  have hp_ge_two : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast Nat.le_add_left 2 _
  have ht_pos : 0 < t := by dsimp [t]; rw [Nat.floor_pos]; nlinarith
  have ht_le : (t : ℝ) ≤ p * log2B := Nat.floor_le (by positivity)
  have ht_gt : (p : ℝ) * log2B - 1 < t := Nat.sub_one_lt_floor _
  have hpow : 2 ^ t ≤ B ^ p := by
    have hpow_real : ((2 ^ t : ℕ) : ℝ) ≤ ((B ^ p : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 t, Nat.cast_pow,
        ← Real.rpow_natCast (B : ℝ) p]
      have hB_eq : (B : ℝ) = (2 : ℝ) ^ log2B := by
        dsimp [log2B]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * (Real.log B / Real.log 2) = Real.log B := by field_simp [hlog2_pos.ne']
        rw [this, Real.exp_log (by linarith)]
      calc (2 : ℝ) ^ (t : ℝ) ≤ 2 ^ ((p : ℝ) * log2B) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
        _ = ((2 : ℝ) ^ log2B) ^ (p : ℝ) := by rw [mul_comm, Real.rpow_mul (by norm_num)]
        _ = (B : ℝ) ^ (p : ℝ) := by rw [← hB_eq]
    exact_mod_cast hpow_real
  have hrate : ((p : ℝ) / t) * log2b ≤ 1 - η := by
    have htR_pos : (0 : ℝ) < t := by exact_mod_cast ht_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ htR_pos]
    have hp_bound : 1 / (η * log2B) ≤ (p : ℝ) := by
      dsimp [p]; exact (Nat.le_ceil _).trans (by norm_cast; omega)
    have hpη : 1 ≤ (p : ℝ) * (η * log2B) := by
      rwa [div_le_iff₀ (mul_pos hη_pos hlogB_pos)] at hp_bound
    have hlog_id : log2b = (1 - 2 * η) * log2B := by dsimp [η]; field_simp; ring
    have hmul_gt : (1 - η) * ((p : ℝ) * log2B - 1) < (1 - η) * t :=
      mul_lt_mul_of_pos_left ht_gt (by linarith)
    rw [hlog_id]; nlinarith
  let q : ℕ := max 2 (k * p)
  refine ⟨q, le_max_left 2 (k * p), fun hdec ↦ ?_⟩
  have hdec_b : DecidableInBaseExpTime (QCSPB q B) encTableCSP CSP.numVars b :=
    hdec.mono (by dsimp [b, ε']; linarith [min_le_left ε (1 / 2)])
  obtain ⟨hf_poly, hf_corr, hf_vars⟩ :=
    exists_ksat_to_qcspb_reduction hB ht_pos hp_pos hpow (le_max_right 2 (k * p))
  exact hkSETH ((hdec_b.of_linearReduction hf_poly hf_corr ht_pos hf_vars hb_gt_one.le).mono hrate)

end LampisQCSPB

-- Private non-vacuity check on `baseExpFactor`
example : baseExpFactor 6 3 = 216 := by
  rw [baseExpFactor_eq_pow_of_one_le (by norm_num)]
  norm_num

end PaperLib.Computability.BaseExpTime
