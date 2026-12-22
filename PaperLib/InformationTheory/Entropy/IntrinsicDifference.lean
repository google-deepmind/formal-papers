/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.GroupWithZero.Finset

/-!
# Intrinsic Difference, Binary Substrates, and Affine Fibre Counting

Foundational discrete state-space and information-difference primitives for causal and integrated
information analysis on finite binary networks (Barbosa et al., *Sci. Rep.* 10 (2020), 18803;
Albantakis et al., *PLOS Comput. Biol.* 19(10) (2023), e1011465):

1. **Intrinsic difference**: `InformationTheory.intrinsicDiff` measures the pointwise maximum
   base-$2$ weighted log-ratio $\max_{x \in \alpha} p(x) \log_2(p(x) / q(x))$ (with $0 \log_2(0 / q)
   = 0$ and $0$ on empty types). We establish `intrinsicDiff_def`, `intrinsicDiff_eq_sup'`,
   `le_intrinsicDiff`, `intrinsicDiff_le_iff`, nonnegativity (`intrinsicDiff_nonneg`), diagonal
   vanishing (`intrinsicDiff_self`), strict definiteness (`intrinsicDiff_eq_zero_iff`), exact
   Dirac and power-of-two evaluations (`intrinsicDiff_dirac`, `intrinsicDiff_dirac_two_pow`),
   uniform subset-inclusion closed forms (`intrinsicDiff_uniform_subset`,
   `intrinsicDiff_uniform_two_pow`), and positive homogeneous scaling
   (`intrinsicDiff_mul_const_left`, `intrinsicDiff_mul_const_right`).
2. **Binary substrates and subsystem conditioning**: `InformationTheory.BinarySubstrate` models a
   conditionally independent binary transition probability mechanism on a unit set $V$ via unit
   activation probabilities $\mathrm{tpm}_i(s) \in [0, 1]$, single-unit Bernoulli probabilities
   (`BinarySubstrate.probBit`, `BinarySubstrate.unitProb`), product transition probabilities over
   target subsets (`BinarySubstrate.jointProb`, `BinarySubstrate.sum_jointProb_eq_one`),
   deterministic boolean networks (`BinarySubstrate.ofDeterministic`), state patching and
   subsystem extension (`BinarySubstrate.patchState`, `BinarySubstrate.extendSubState`), and
   background-conditioned subsystems (`BinarySubstrate.condSubstrate`,
   `BinarySubstrate.restrictDet`, `BinarySubstrate.condSubstrate_ofDeterministic`).
3. **$\mathbb{F}_2$ state equivalence and affine fibre counting**: `InformationTheory.boolZModEquiv`
   and `InformationTheory.piBoolZModEquiv` identify binary configurations with $\mathbb{F}_2$-vector
   spaces, and `InformationTheory.card_affine_fiber_zmod_two` (with its Boolean corollary
   `InformationTheory.card_bool_affine_fiber`) proves that every nonempty fibre of an
   $\mathbb{F}_2$-affine map has cardinality $2^{\dim_{\mathbb{F}_2} \ker T}$.
4. **Benchmark witnesses**: `InformationTheory.intrinsicDiff_bool_witness`,
   `InformationTheory.intrinsicDiff_dirac_bool_witness`,
   `InformationTheory.binarySubstrate_copy_two_witness`, and
   `InformationTheory.binarySubstrate_stochastic_bool_witness`.

## Main declarations

- `InformationTheory.intrinsicDiff`, `InformationTheory.intrinsicDiff_def`,
  `InformationTheory.intrinsicDiff_eq_sup'`, `InformationTheory.le_intrinsicDiff`,
  `InformationTheory.intrinsicDiff_le_iff`, `InformationTheory.intrinsicDiff_nonneg`,
  `InformationTheory.intrinsicDiff_self`, `InformationTheory.intrinsicDiff_eq_zero_iff`,
  `InformationTheory.intrinsicDiff_dirac`, `InformationTheory.intrinsicDiff_dirac_two_pow`,
  `InformationTheory.intrinsicDiff_uniform_subset`,
  `InformationTheory.intrinsicDiff_uniform_two_pow`,
  `InformationTheory.intrinsicDiff_mul_const_left`,
  `InformationTheory.intrinsicDiff_mul_const_right`.
- `InformationTheory.BinarySubstrate`, `InformationTheory.BinarySubstrate.mk_tpm`,
  `InformationTheory.BinarySubstrate.probBit`, `InformationTheory.BinarySubstrate.probBit_def`,
  `InformationTheory.BinarySubstrate.unitProb`, `InformationTheory.BinarySubstrate.unitProb_def`,
  `InformationTheory.BinarySubstrate.jointProb`, `InformationTheory.BinarySubstrate.jointProb_def`,
  `InformationTheory.BinarySubstrate.sum_jointProb_eq_one`,
  `InformationTheory.BinarySubstrate.sum_jointProb_univ_eq_one`,
  `InformationTheory.BinarySubstrate.ofDeterministic`,
  `InformationTheory.BinarySubstrate.ofDeterministic_def`,
  `InformationTheory.BinarySubstrate.unitProb_ofDeterministic`,
  `InformationTheory.BinarySubstrate.jointProb_ofDeterministic`,
  `InformationTheory.BinarySubstrate.patchState`,
  `InformationTheory.BinarySubstrate.patchState_def`,
  `InformationTheory.BinarySubstrate.extendSubState`,
  `InformationTheory.BinarySubstrate.extendSubState_def`,
  `InformationTheory.BinarySubstrate.condSubstrate`,
  `InformationTheory.BinarySubstrate.condSubstrate_def`,
  `InformationTheory.BinarySubstrate.restrictDet`,
  `InformationTheory.BinarySubstrate.restrictDet_def`,
  `InformationTheory.BinarySubstrate.condSubstrate_ofDeterministic`.
- `InformationTheory.boolZModEquiv`, `InformationTheory.boolZModEquiv_def`,
  `InformationTheory.piBoolZModEquiv`, `InformationTheory.piBoolZModEquiv_def`,
  `InformationTheory.card_affine_fiber_zmod_two`,
  `InformationTheory.card_affine_fiber_zmod_two_eq_zero`,
  `InformationTheory.card_bool_affine_fiber`.
- `InformationTheory.intrinsicDiff_bool_witness`,
  `InformationTheory.intrinsicDiff_dirac_bool_witness`,
  `InformationTheory.binarySubstrate_copy_two_witness`,
  `InformationTheory.binarySubstrate_stochastic_bool_witness`.

## References

* A. Mayeux, *Existence of an infinite family of substrates satisfying all the postulates of
  integrated information theory, exclusion included, with arbitrarily large integrated
  information*, arXiv:2610.02219 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset

namespace InformationTheory

/-! ### 1. Intrinsic Difference -/

section IntrinsicDifference

variable {α : Type*} [Finite α]

/-- Pointwise base-$2$ intrinsic difference $\mathrm{id}(p, q) = \max_{x \in \alpha} p(x)
\log_2(p(x) / q(x))$ on a finite state space $\alpha$, taking the convention $0 \log_2(0 / q) = 0$
and evaluating to $0$ when $\alpha$ is empty. -/
def intrinsicDiff (p q : α → ℝ) : ℝ :=
  have := Fintype.ofFinite α
  have := Classical.dec (Nonempty α)
  if h : Nonempty α then
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 h) fun x ↦
      if p x = 0 then 0 else p x * Real.logb 2 (p x / q x)
  else 0

/-- Definitional unfolding of `InformationTheory.intrinsicDiff`. -/
lemma intrinsicDiff_def (p q : α → ℝ) :
    intrinsicDiff p q =
      have := Fintype.ofFinite α
      have := Classical.dec (Nonempty α)
      if h : Nonempty α then
        Finset.univ.sup' (Finset.univ_nonempty_iff.2 h) fun x ↦
          if p x = 0 then 0 else p x * Real.logb 2 (p x / q x)
      else 0 := rfl

end IntrinsicDifference

section IntrinsicDifferenceFintype

variable {α : Type*} [Fintype α]

/-- On a nonempty finite type, `intrinsicDiff p q` equals the supremum over `Finset.univ`. -/
@[simp, grind =]
lemma intrinsicDiff_eq_sup' [Nonempty α] (p q : α → ℝ) :
    intrinsicDiff p q =
      Finset.univ.sup' Finset.univ_nonempty fun x ↦
        if p x = 0 then 0 else p x * Real.logb 2 (p x / q x) := by
  rw [intrinsicDiff_def, dite_eq_left ‹Nonempty α›]
  have h1 : Fintype.ofFinite α = ‹Fintype α› := Subsingleton.elim _ _
  rw [h1]

end IntrinsicDifferenceFintype

section IntrinsicDifference

variable {α : Type*} [Finite α]

/-- On an empty finite type, `intrinsicDiff p q` vanishes. -/
lemma intrinsicDiff_of_not_nonempty (h : ¬ Nonempty α) (p q : α → ℝ) :
    intrinsicDiff p q = 0 := by
  rw [intrinsicDiff_def, dite_eq_right h]

/-- Lower bound on `intrinsicDiff p q` from any support point `x` with `p x ≠ 0`. -/
theorem le_intrinsicDiff (p q : α → ℝ) (x : α) (hx : p x ≠ 0) :
    p x * Real.logb 2 (p x / q x) ≤ intrinsicDiff p q := by
  have := Fintype.ofFinite α
  have hne : Nonempty α := ⟨x⟩
  rw [intrinsicDiff_eq_sup']
  refine le_trans ?_ (Finset.le_sup' (f := fun y ↦
    if p y = 0 then 0 else p y * Real.logb 2 (p y / q y)) (Finset.mem_univ x))
  rw [ite_eq_right hx]

/-- Upper-bound characterization of `intrinsicDiff p q ≤ c` for `0 ≤ c` on a nonempty finite
type. -/
theorem intrinsicDiff_le_iff [Nonempty α] (p q : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    intrinsicDiff p q ≤ c ↔ ∀ x : α, p x ≠ 0 → p x * Real.logb 2 (p x / q x) ≤ c := by
  have := Fintype.ofFinite α
  rw [intrinsicDiff_eq_sup', Finset.sup'_le_iff]
  constructor
  · intro h x hx
    have hmem := h x (Finset.mem_univ x)
    rwa [ite_eq_right hx] at hmem
  · intro h x _
    split_ifs with hx
    · exact hc
    · exact h x hx

/-- Intrinsic difference vanishes on identical weight functions. -/
@[simp, grind =]
theorem intrinsicDiff_self (p : α → ℝ) : intrinsicDiff p p = 0 := by
  have := Fintype.ofFinite α
  by_cases hne : Nonempty α
  · rw [intrinsicDiff_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
    · split_ifs with hx
      · exact le_rfl
      · rw [div_self hx, Real.logb_one, mul_zero]
    · obtain ⟨x₀⟩ := hne
      refine le_trans ?_ (Finset.le_sup' (f := fun y ↦
        if p y = 0 then 0 else p y * Real.logb 2 (p y / p y)) (Finset.mem_univ x₀))
      split_ifs with hx₀
      · exact le_rfl
      · rw [div_self hx₀, Real.logb_one, mul_zero]
  · exact intrinsicDiff_of_not_nonempty hne p p

end IntrinsicDifference

section IntrinsicDifferenceDist

variable {α : Type*} [Fintype α]

private lemma eq_of_intrinsicDiff_nonpos {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsum_p : ∑ x, p x = 1) (hsum_q : ∑ x, q x = 1)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) (hle : intrinsicDiff p q ≤ 0) : p = q := by
  have hle_pt : ∀ x ∈ (Finset.univ : Finset α), p x ≤ q x := by
    intro x _
    by_cases hx : p x = 0
    · rw [hx]
      exact hq x
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hqx_pos : 0 < q x := hpq x hx
      have hterm : p x * Real.logb 2 (p x / q x) ≤ 0 :=
        le_trans (le_intrinsicDiff p q x hx) hle
      have hlog : Real.logb 2 (p x / q x) ≤ 0 :=
        nonpos_of_mul_nonpos_right hterm hpx_pos
      have hdiv : p x / q x ≤ 1 :=
        (Real.logb_nonpos_iff (by norm_num : (1 : ℝ) < 2) (div_pos hpx_pos hqx_pos)).1 hlog
      exact (div_le_one hqx_pos).1 hdiv
  have hsum_eq : ∑ x ∈ (Finset.univ : Finset α), p x = ∑ x ∈ Finset.univ, q x :=
    hsum_p.trans hsum_q.symm
  funext x
  exact (Finset.sum_eq_sum_iff_of_le hle_pt).1 hsum_eq x (Finset.mem_univ x)

/-- Gibbs-type nonnegativity of intrinsic difference for normalized probability distributions
satisfying absolute continuity (`p x ≠ 0 → 0 < q x`). -/
theorem intrinsicDiff_nonneg {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsum_p : ∑ x, p x = 1) (hsum_q : ∑ x, q x = 1)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) : 0 ≤ intrinsicDiff p q := by
  rcases lt_or_ge (intrinsicDiff p q) 0 with hlt | hge
  · have heq : p = q := eq_of_intrinsicDiff_nonpos hp hq hsum_p hsum_q hpq hlt.le
    rw [heq, intrinsicDiff_self] at hlt
    exact absurd hlt (lt_irrefl 0)
  · exact hge

/-- Definiteness of intrinsic difference: for probability distributions with `p x ≠ 0 → 0 < q x`,
`intrinsicDiff p q = 0` if and only if `p = q`. -/
theorem intrinsicDiff_eq_zero_iff {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsum_p : ∑ x, p x = 1) (hsum_q : ∑ x, q x = 1)
    (hpq : ∀ x, p x ≠ 0 → 0 < q x) : intrinsicDiff p q = 0 ↔ p = q :=
  ⟨fun h ↦ eq_of_intrinsicDiff_nonpos hp hq hsum_p hsum_q hpq h.le,
   fun h ↦ h ▸ intrinsicDiff_self p⟩

end IntrinsicDifferenceDist

section IntrinsicDifference

variable {α : Type*} [Finite α]

/-- Exact evaluation of `intrinsicDiff` when `p` is a Dirac point mass at `x₀` and
`0 < q x₀ ≤ 1`. -/
theorem intrinsicDiff_dirac (p q : α → ℝ) (x₀ : α)
    (hp₀ : p x₀ = 1) (hp_ne : ∀ x ≠ x₀, p x = 0)
    (hq₀_pos : 0 < q x₀) (hq₀_le : q x₀ ≤ 1) :
    intrinsicDiff p q = -Real.logb 2 (q x₀) := by
  have := Fintype.ofFinite α
  have hne : Nonempty α := ⟨x₀⟩
  have hnonneg : 0 ≤ -Real.logb 2 (q x₀) :=
    neg_nonneg.2 ((Real.logb_nonpos_iff (by norm_num : (1 : ℝ) < 2) hq₀_pos).2 hq₀_le)
  have hp₀_ne : p x₀ ≠ 0 := by rw [hp₀]; exact one_ne_zero
  rw [intrinsicDiff_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
  · by_cases hx : x = x₀
    · subst hx
      rw [ite_eq_right hp₀_ne, hp₀, one_mul, one_div, Real.logb_inv]
    · rw [ite_eq_left (hp_ne x hx)]
      exact hnonneg
  · refine le_trans ?_ (Finset.le_sup' (f := fun y ↦
      if p y = 0 then 0 else p y * Real.logb 2 (p y / q y)) (Finset.mem_univ x₀))
    rw [ite_eq_right hp₀_ne, hp₀, one_mul, one_div, Real.logb_inv]

/-- Power-of-two specialization of `intrinsicDiff_dirac`: if `p` is concentrated at `x₀` and
`q x₀ = (1 / 2) ^ k`, then `intrinsicDiff p q = k`. -/
theorem intrinsicDiff_dirac_two_pow (p q : α → ℝ) (x₀ : α) (k : ℕ)
    (hp₀ : p x₀ = 1) (hp_ne : ∀ x ≠ x₀, p x = 0) (hq₀ : q x₀ = (1 / 2 : ℝ) ^ k) :
    intrinsicDiff p q = (k : ℝ) := by
  have hpos : 0 < q x₀ := hq₀ ▸ pow_pos (by norm_num) k
  have hle : q x₀ ≤ 1 := hq₀ ▸ pow_le_one₀ (by norm_num) (by norm_num)
  rw [intrinsicDiff_dirac p q x₀ hp₀ hp_ne hpos hle, hq₀, Real.logb_pow,
    one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Closed form of `intrinsicDiff` between uniform distributions supported on nested nonempty
finite sets `A ⊆ B`. -/
theorem intrinsicDiff_uniform_subset [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B)
    (hA : A.Nonempty) {p q : α → ℝ}
    (hp : p = fun x ↦ if x ∈ A then (A.card : ℝ)⁻¹ else 0)
    (hq : q = fun x ↦ if x ∈ B then (B.card : ℝ)⁻¹ else 0) :
    intrinsicDiff p q = (A.card : ℝ)⁻¹ * Real.logb 2 ((B.card : ℝ) / (A.card : ℝ)) := by
  have := Fintype.ofFinite α
  obtain ⟨x₀, hx₀⟩ := hA
  have hne : Nonempty α := ⟨x₀⟩
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₀, hx₀⟩)
  have hcard_le : (A.card : ℝ) ≤ B.card := Nat.cast_le.2 (Finset.card_le_card hAB)
  have hdiv_ge : 1 ≤ (B.card : ℝ) / (A.card : ℝ) := (one_le_div hA_pos).2 hcard_le
  have hC_nonneg : 0 ≤ (A.card : ℝ)⁻¹ * Real.logb 2 ((B.card : ℝ) / (A.card : ℝ)) :=
    mul_nonneg (inv_nonneg.2 hA_pos.le)
      (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hdiv_ge)
  have hterm_mem : ∀ x ∈ A,
      (if p x = 0 then 0 else p x * Real.logb 2 (p x / q x)) =
        (A.card : ℝ)⁻¹ * Real.logb 2 ((B.card : ℝ) / (A.card : ℝ)) := by
    intro x hxA
    have hxB : x ∈ B := hAB hxA
    have hpx : p x = (A.card : ℝ)⁻¹ := by simp [hp, hxA]
    have hqx : q x = (B.card : ℝ)⁻¹ := by simp [hq, hxB]
    have hpx_ne : p x ≠ 0 := by rw [hpx]; exact inv_ne_zero hA_pos.ne'
    rw [ite_eq_right hpx_ne, hpx, hqx, inv_div_inv]
  rw [intrinsicDiff_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
  · by_cases hxA : x ∈ A
    · rw [hterm_mem x hxA]
    · have hpx : p x = 0 := by simp [hp, hxA]
      rw [ite_eq_left hpx]
      exact hC_nonneg
  · refine le_trans (hterm_mem x₀ hx₀).ge ?_
    exact Finset.le_sup' (f := fun y ↦
      if p y = 0 then 0 else p y * Real.logb 2 (p y / q y)) (Finset.mem_univ x₀)

/-- Dyadic specialization of `intrinsicDiff_uniform_subset` when `|A| = 2 ^ a` and `|B| = 2 ^ b`. -/
theorem intrinsicDiff_uniform_two_pow [DecidableEq α] {A B : Finset α} {a b : ℕ}
    (hAB : A ⊆ B) (hA : A.Nonempty) (hA_card : A.card = 2 ^ a) (hB_card : B.card = 2 ^ b)
    {p q : α → ℝ}
    (hp : p = fun x ↦ if x ∈ A then (1 / 2 : ℝ) ^ a else 0)
    (hq : q = fun x ↦ if x ∈ B then (1 / 2 : ℝ) ^ b else 0) :
    intrinsicDiff p q = (1 / 2 : ℝ) ^ a * ((b : ℝ) - (a : ℝ)) := by
  have hp' : p = fun x ↦ if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
    rw [hp]
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hA_card]
  have hq' : q = fun x ↦ if x ∈ B then (B.card : ℝ)⁻¹ else 0 := by
    rw [hq]
    ext x
    by_cases hx : x ∈ B <;> simp [hx, hB_card]
  rw [intrinsicDiff_uniform_subset hAB hA hp' hq', hA_card, hB_card]
  push_cast
  rw [← inv_pow, ← one_div, Real.logb_div (pow_ne_zero b two_ne_zero) (pow_ne_zero a two_ne_zero),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Left positive scalar homogeneity of `intrinsicDiff` under simultaneous scaling of `p` and
`q`. -/
theorem intrinsicDiff_mul_const_left (p q : α → ℝ) {c : ℝ} (hc : 0 < c) :
    intrinsicDiff (fun x ↦ c * p x) (fun x ↦ c * q x) = c * intrinsicDiff p q := by
  have := Fintype.ofFinite α
  by_cases hne : Nonempty α
  · rw [intrinsicDiff_eq_sup', intrinsicDiff_eq_sup', Finset.mul₀_sup' hc.le]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦ ?_
    by_cases hx : p x = 0
    · simp [hx]
    · have hcx : c * p x ≠ 0 := mul_ne_zero hc.ne' hx
      rw [ite_eq_right hcx, ite_eq_right hx, mul_div_mul_left _ _ hc.ne',
        mul_assoc]
  · rw [intrinsicDiff_of_not_nonempty hne, intrinsicDiff_of_not_nonempty hne, mul_zero]

/-- Right positive scalar homogeneity of `intrinsicDiff` under simultaneous scaling of `p` and
`q`. -/
theorem intrinsicDiff_mul_const_right (p q : α → ℝ) {c : ℝ} (hc : 0 < c) :
    intrinsicDiff (fun x ↦ p x * c) (fun x ↦ q x * c) = intrinsicDiff p q * c := by
  simpa only [mul_comm _ c] using intrinsicDiff_mul_const_left p q hc

end IntrinsicDifference

/-! ### 2. Binary Substrates and Subsystem Conditioning -/

section BinarySubstrate

/-- A conditionally independent binary substrate on a unit set `V`, specified by unit activation
probabilities `tpm i s ∈ [0, 1]` for each unit `i : V` given network state `s : V → Bool`. -/
@[ext]
structure BinarySubstrate (V : Type*) where
  /-- Probability that unit `i` takes value `true` given current state `s`. -/
  tpm : V → (V → Bool) → ℝ
  /-- Unit activation probabilities are nonnegative. -/
  tpm_nonneg : ∀ i s, 0 ≤ tpm i s
  /-- Unit activation probabilities are at most `1`. -/
  tpm_le_one : ∀ i s, tpm i s ≤ 1

namespace BinarySubstrate

variable {V : Type*}

/-- Projection of the `tpm` field from an explicit `BinarySubstrate.mk` constructor. -/
lemma mk_tpm (tpm : V → (V → Bool) → ℝ) (h0 : ∀ i s, 0 ≤ tpm i s) (h1 : ∀ i s, tpm i s ≤ 1) :
    (⟨tpm, h0, h1⟩ : BinarySubstrate V).tpm = tpm := rfl

/-- Bernoulli probability mass assigned to `b : Bool` by activation parameter `p : ℝ`. -/
def probBit (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Definitional unfolding of `BinarySubstrate.probBit`. -/
lemma probBit_def (p : ℝ) (b : Bool) : probBit p b = if b then p else 1 - p := rfl

/-- Evaluation of `probBit` at `true`. -/
@[simp, grind =]
lemma probBit_true (p : ℝ) : probBit p true = p := rfl

/-- Evaluation of `probBit` at `false`. -/
@[simp, grind =]
lemma probBit_false (p : ℝ) : probBit p false = 1 - p := rfl

/-- Nonnegativity of `probBit p b` when `0 ≤ p ≤ 1`. -/
lemma probBit_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ probBit p b := by
  cases b <;> simp [probBit_def] <;> linarith

/-- Upper bound `probBit p b ≤ 1` when `0 ≤ p ≤ 1`. -/
lemma probBit_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : probBit p b ≤ 1 := by
  cases b <;> simp [probBit_def] <;> linarith

/-- Sum of `probBit p` at `true` and `false` equals `1`. -/
lemma probBit_true_add_false (p : ℝ) : probBit p true + probBit p false = 1 := by
  simp [probBit_def]

/-- Total probability mass of `probBit p` over `Bool` equals `1`. -/
lemma sum_probBit (p : ℝ) : ∑ b : Bool, probBit p b = 1 := by
  simp [probBit_def]

/-- Single-unit transition probability `P(X'_i = b | X = s)` in `sub`. -/
def unitProb (sub : BinarySubstrate V) (i : V) (s : V → Bool) (b : Bool) : ℝ :=
  probBit (sub.tpm i s) b

/-- Definitional unfolding of `BinarySubstrate.unitProb`. -/
lemma unitProb_def (sub : BinarySubstrate V) (i : V) (s : V → Bool) (b : Bool) :
    sub.unitProb i s b = probBit (sub.tpm i s) b := rfl

/-- Evaluation of `unitProb` at `true`. -/
@[simp, grind =]
lemma unitProb_true (sub : BinarySubstrate V) (i : V) (s : V → Bool) :
    sub.unitProb i s true = sub.tpm i s := rfl

/-- Evaluation of `unitProb` at `false`. -/
@[simp, grind =]
lemma unitProb_false (sub : BinarySubstrate V) (i : V) (s : V → Bool) :
    sub.unitProb i s false = 1 - sub.tpm i s := rfl

/-- Single-unit transition probabilities are nonnegative. -/
lemma unitProb_nonneg (sub : BinarySubstrate V) (i : V) (s : V → Bool) (b : Bool) :
    0 ≤ sub.unitProb i s b :=
  probBit_nonneg (sub.tpm_nonneg i s) (sub.tpm_le_one i s) b

/-- Single-unit transition probabilities are at most `1`. -/
lemma unitProb_le_one (sub : BinarySubstrate V) (i : V) (s : V → Bool) (b : Bool) :
    sub.unitProb i s b ≤ 1 :=
  probBit_le_one (sub.tpm_nonneg i s) (sub.tpm_le_one i s) b

/-- Single-unit transition probabilities sum to `1` over `b : Bool`. -/
lemma sum_unitProb (sub : BinarySubstrate V) (i : V) (s : V → Bool) :
    ∑ b : Bool, sub.unitProb i s b = 1 :=
  sum_probBit (sub.tpm i s)

/-- Conditionally independent joint transition probability `∏ j ∈ Y, P(X'_j = y j | X = s)`
over a finite target subset `Y : Finset V`. -/
def jointProb (sub : BinarySubstrate V) (Y : Finset V) (s y : V → Bool) : ℝ :=
  ∏ j ∈ Y, sub.unitProb j s (y j)

/-- Definitional unfolding of `BinarySubstrate.jointProb`. -/
lemma jointProb_def (sub : BinarySubstrate V) (Y : Finset V) (s y : V → Bool) :
    sub.jointProb Y s y = ∏ j ∈ Y, sub.unitProb j s (y j) := rfl

/-- Joint transition probability over the empty target set is `1`. -/
@[simp, grind =]
lemma jointProb_empty (sub : BinarySubstrate V) (s y : V → Bool) :
    sub.jointProb ∅ s y = 1 := by
  simp [jointProb_def]

/-- Joint transition probability over a singleton `{j}` reduces to `unitProb`. -/
@[simp, grind =]
lemma jointProb_singleton (sub : BinarySubstrate V) (j : V) (s y : V → Bool) :
    sub.jointProb {j} s y = sub.unitProb j s (y j) := by
  simp [jointProb_def]

/-- Joint transition probabilities are nonnegative. -/
lemma jointProb_nonneg (sub : BinarySubstrate V) (Y : Finset V) (s y : V → Bool) :
    0 ≤ sub.jointProb Y s y :=
  Finset.prod_nonneg fun j _ ↦ sub.unitProb_nonneg j s (y j)

/-- Joint transition probabilities are at most `1`. -/
lemma jointProb_le_one (sub : BinarySubstrate V) (Y : Finset V) (s y : V → Bool) :
    sub.jointProb Y s y ≤ 1 := by
  classical
  rw [jointProb_def]
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hprod : 0 ≤ ∏ j ∈ S, sub.unitProb j s (y j) :=
      Finset.prod_nonneg fun j _ ↦ sub.unitProb_nonneg j s (y j)
    calc sub.unitProb a s (y a) * ∏ j ∈ S, sub.unitProb j s (y j)
        ≤ 1 * ∏ j ∈ S, sub.unitProb j s (y j) :=
          mul_le_mul_of_nonneg_right (sub.unitProb_le_one a s (y a)) hprod
      _ ≤ 1 := by simpa using ih

/-- Normalization of the product transition distribution over all sub-states `y : Y → Bool`. -/
theorem sum_jointProb_eq_one [DecidableEq V] (sub : BinarySubstrate V) (Y : Finset V)
    (s : V → Bool) :
    ∑ y : Y → Bool, ∏ j : Y, sub.unitProb j.val s (y j) = 1 := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  exact sub.sum_unitProb j.val s

/-- Normalization of `jointProb Finset.univ` over all full states `y : V → Bool`. -/
theorem sum_jointProb_univ_eq_one [Fintype V] [DecidableEq V] (sub : BinarySubstrate V)
    (s : V → Bool) :
    ∑ y : V → Bool, sub.jointProb Finset.univ s y = 1 := by
  simp only [jointProb_def, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ sub.sum_unitProb j s

/-- Deterministic binary substrate induced by a state-transition map `F : (V → Bool) → (V → Bool)`.
-/
def ofDeterministic (F : (V → Bool) → (V → Bool)) : BinarySubstrate V where
  tpm i s := if F s i then 1 else 0
  tpm_nonneg i s := by split_ifs <;> norm_num
  tpm_le_one i s := by split_ifs <;> norm_num

/-- Definitional unfolding of `BinarySubstrate.ofDeterministic`. -/
lemma ofDeterministic_def (F : (V → Bool) → (V → Bool)) :
    ofDeterministic F =
      ⟨fun i s ↦ if F s i then 1 else 0,
       fun _ _ ↦ by split_ifs <;> norm_num,
       fun _ _ ↦ by split_ifs <;> norm_num⟩ := rfl

/-- Evaluation of `tpm` on `ofDeterministic F`. -/
@[simp, grind =]
lemma tpm_ofDeterministic (F : (V → Bool) → (V → Bool)) (i : V) (s : V → Bool) :
    (ofDeterministic F).tpm i s = if F s i then 1 else 0 := rfl

/-- Single-unit transition probability on `ofDeterministic F` is the indicator of `F s i = b`. -/
@[simp, grind =]
lemma unitProb_ofDeterministic (F : (V → Bool) → (V → Bool)) (i : V) (s : V → Bool) (b : Bool) :
    (ofDeterministic F).unitProb i s b = if F s i = b then 1 else 0 := by
  cases h : F s i <;> cases b <;> simp [unitProb_def, probBit_def, h]

/-- Joint transition probability on `ofDeterministic F` over `Y` is the indicator that `F s`
agrees with `y` on `Y`. -/
theorem jointProb_ofDeterministic (F : (V → Bool) → (V → Bool)) (Y : Finset V) (s y : V → Bool) :
    (ofDeterministic F).jointProb Y s y = if ∀ j ∈ Y, F s j = y j then 1 else 0 := by
  classical
  rw [jointProb_def]
  split_ifs with h
  · exact Finset.prod_eq_one fun j hj ↦ by simp [h j hj]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    exact Finset.prod_eq_zero hj (by simp [hne])

/-- Patch a full state `u : V → Bool` on a subsystem `S : Finset V` using values from
`x : V → Bool`. -/
def patchState [DecidableEq V] (S : Finset V) (x u : V → Bool) : V → Bool :=
  fun i ↦ if i ∈ S then x i else u i

/-- Definitional unfolding of `BinarySubstrate.patchState`. -/
lemma patchState_def [DecidableEq V] (S : Finset V) (x u : V → Bool) :
    patchState S x u = fun i ↦ if i ∈ S then x i else u i := rfl

/-- On coordinates `i ∈ S`, `patchState S x u i` agrees with `x i`. -/
@[simp, grind =]
lemma patchState_of_mem [DecidableEq V] (S : Finset V) (x u : V → Bool) {i : V} (hi : i ∈ S) :
    patchState S x u i = x i := by
  simp [patchState_def, hi]

/-- On coordinates `i ∉ S`, `patchState S x u i` agrees with `u i`. -/
@[simp, grind =]
lemma patchState_of_notMem [DecidableEq V] (S : Finset V) (x u : V → Bool) {i : V} (hi : i ∉ S) :
    patchState S x u i = u i := by
  simp [patchState_def, hi]

/-- Patching on `Finset.univ` recovers `x`. -/
@[simp, grind =]
lemma patchState_univ [Fintype V] [DecidableEq V] (x u : V → Bool) :
    patchState Finset.univ x u = x := by
  ext i
  simp

/-- Patching on the empty set recovers `u`. -/
@[simp, grind =]
lemma patchState_empty [DecidableEq V] (x u : V → Bool) :
    patchState ∅ x u = u := by
  ext i
  simp

/-- Patching `x` with itself leaves `x` unchanged. -/
@[simp, grind =]
lemma patchState_self [DecidableEq V] (S : Finset V) (x : V → Bool) :
    patchState S x x = x := by
  ext i
  simp [patchState_def]

/-- Extend a subsystem state `xS : S → Bool` to `V → Bool` by filling coordinates outside `S`
from the background state `u : V → Bool`. -/
def extendSubState [DecidableEq V] (S : Finset V) (xS : S → Bool) (u : V → Bool) : V → Bool :=
  fun i ↦ if h : i ∈ S then xS ⟨i, h⟩ else u i

/-- Definitional unfolding of `BinarySubstrate.extendSubState`. -/
lemma extendSubState_def [DecidableEq V] (S : Finset V) (xS : S → Bool) (u : V → Bool) :
    extendSubState S xS u = fun i ↦ if h : i ∈ S then xS ⟨i, h⟩ else u i := rfl

/-- On coordinates `i ∈ S`, `extendSubState S xS u i` equals `xS ⟨i, hi⟩`. -/
@[simp, grind =]
lemma extendSubState_of_mem [DecidableEq V] (S : Finset V) (xS : S → Bool) (u : V → Bool)
    {i : V} (hi : i ∈ S) :
    extendSubState S xS u i = xS ⟨i, hi⟩ := by
  simp [extendSubState_def, hi]

/-- On coordinates `i ∉ S`, `extendSubState S xS u i` equals `u i`. -/
@[simp, grind =]
lemma extendSubState_of_notMem [DecidableEq V] (S : Finset V) (xS : S → Bool) (u : V → Bool)
    {i : V} (hi : i ∉ S) :
    extendSubState S xS u i = u i := by
  simp [extendSubState_def, hi]

/-- Extending the restriction of `x` to `S` by `u` agrees with `patchState S x u`. -/
lemma extendSubState_restrict [DecidableEq V] (S : Finset V) (x u : V → Bool) :
    extendSubState S (fun j : S ↦ x j.val) u = patchState S x u := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Evaluation of `jointProb Y s` on an extended sub-state `extendSubState Y y u`. -/
lemma jointProb_extendSubState [DecidableEq V] (sub : BinarySubstrate V) (Y : Finset V)
    (s : V → Bool) (y : Y → Bool) (u : V → Bool) :
    sub.jointProb Y s (extendSubState Y y u) = ∏ j : Y, sub.unitProb j.val s (y j) := by
  rw [jointProb_def, ← Finset.prod_coe_sort Y]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Normalization of `jointProb Y s (extendSubState Y y u)` over `y : Y → Bool`. -/
theorem sum_jointProb_extendSubState_eq_one [DecidableEq V] (sub : BinarySubstrate V)
    (Y : Finset V) (s u : V → Bool) :
    ∑ y : Y → Bool, sub.jointProb Y s (extendSubState Y y u) = 1 := by
  simp_rw [jointProb_extendSubState]
  exact sub.sum_jointProb_eq_one Y s

/-- Conditioned subsystem substrate on `S : Finset V` obtained by clamping external units outside
`S` to the background state `u : V → Bool`. -/
def condSubstrate [DecidableEq V] (sub : BinarySubstrate V) (S : Finset V) (u : V → Bool) :
    BinarySubstrate S where
  tpm j xS := sub.tpm j.val (extendSubState S xS u)
  tpm_nonneg j xS := sub.tpm_nonneg j.val (extendSubState S xS u)
  tpm_le_one j xS := sub.tpm_le_one j.val (extendSubState S xS u)

/-- Definitional unfolding of `BinarySubstrate.condSubstrate`. -/
lemma condSubstrate_def [DecidableEq V] (sub : BinarySubstrate V) (S : Finset V) (u : V → Bool) :
    sub.condSubstrate S u =
      ⟨fun j xS ↦ sub.tpm j.val (extendSubState S xS u),
       fun j xS ↦ sub.tpm_nonneg j.val (extendSubState S xS u),
       fun j xS ↦ sub.tpm_le_one j.val (extendSubState S xS u)⟩ := rfl

/-- Evaluation of `tpm` on a conditioned subsystem substrate. -/
@[simp, grind =]
lemma tpm_condSubstrate [DecidableEq V] (sub : BinarySubstrate V) (S : Finset V) (u : V → Bool)
    (j : S) (xS : S → Bool) :
    (sub.condSubstrate S u).tpm j xS = sub.tpm j.val (extendSubState S xS u) := rfl

/-- Evaluation of `unitProb` on a conditioned subsystem substrate. -/
@[simp, grind =]
lemma unitProb_condSubstrate [DecidableEq V] (sub : BinarySubstrate V) (S : Finset V)
    (u : V → Bool) (j : S) (xS : S → Bool) (b : Bool) :
    (sub.condSubstrate S u).unitProb j xS b = sub.unitProb j.val (extendSubState S xS u) b := rfl

/-- Restriction of a deterministic state-transition map `F : (V → Bool) → (V → Bool)` to a
subsystem `S : Finset V` with external background state `u : V → Bool`. -/
def restrictDet [DecidableEq V] (F : (V → Bool) → (V → Bool)) (S : Finset V) (u : V → Bool)
    (xS : S → Bool) : S → Bool :=
  fun j ↦ F (extendSubState S xS u) j.val

/-- Definitional unfolding of `BinarySubstrate.restrictDet`. -/
lemma restrictDet_def [DecidableEq V] (F : (V → Bool) → (V → Bool)) (S : Finset V) (u : V → Bool)
    (xS : S → Bool) :
    restrictDet F S u xS = fun j ↦ F (extendSubState S xS u) j.val := rfl

/-- Coordinatewise evaluation of `BinarySubstrate.restrictDet`. -/
@[simp, grind =]
lemma restrictDet_apply [DecidableEq V] (F : (V → Bool) → (V → Bool)) (S : Finset V)
    (u : V → Bool) (xS : S → Bool) (j : S) :
    restrictDet F S u xS j = F (extendSubState S xS u) j.val := rfl

/-- Conditioning a deterministic substrate commutes with restricting its transition map. -/
theorem condSubstrate_ofDeterministic [DecidableEq V] (F : (V → Bool) → (V → Bool))
    (S : Finset V) (u : V → Bool) :
    (ofDeterministic F).condSubstrate S u = ofDeterministic (restrictDet F S u) := rfl

end BinarySubstrate

end BinarySubstrate

/-! ### 3. $\mathbb{F}_2$ State Equivalence and Affine Fibre Counting -/

section ZModTwoFibers

/-- Canonical bijection between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolZModEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := if x = 0 then false else true
  left_inv b := by cases b <;> simp
  right_inv x := by fin_cases x <;> rfl

/-- Definitional unfolding of `InformationTheory.boolZModEquiv`. -/
lemma boolZModEquiv_def :
    boolZModEquiv =
      ⟨fun b ↦ if b then 1 else 0,
       fun x ↦ if x = 0 then false else true,
       fun b ↦ by cases b <;> simp,
       fun x ↦ by fin_cases x <;> rfl⟩ := rfl

/-- Forward evaluation of `boolZModEquiv`. -/
@[simp, grind =]
lemma boolZModEquiv_apply (b : Bool) : boolZModEquiv b = if b then 1 else 0 := rfl

/-- Inverse evaluation of `boolZModEquiv`. -/
@[simp, grind =]
lemma boolZModEquiv_symm_apply (x : ZMod 2) :
    boolZModEquiv.symm x = if x = 0 then false else true := rfl

/-- `boolZModEquiv` maps `false` to `0`. -/
lemma boolZModEquiv_false : boolZModEquiv false = 0 := rfl

/-- `boolZModEquiv` maps `true` to `1`. -/
lemma boolZModEquiv_true : boolZModEquiv true = 1 := rfl

/-- Coordinatewise bijection between Boolean configurations `ι → Bool` and $\mathbb{F}_2$-vectors
`ι → ZMod 2`. -/
def piBoolZModEquiv (ι : Type*) : (ι → Bool) ≃ (ι → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolZModEquiv

/-- Definitional unfolding of `InformationTheory.piBoolZModEquiv`. -/
lemma piBoolZModEquiv_def (ι : Type*) :
    piBoolZModEquiv ι = Equiv.piCongrRight fun _ ↦ boolZModEquiv := rfl

/-- Coordinatewise evaluation of `piBoolZModEquiv`. -/
@[simp, grind =]
lemma piBoolZModEquiv_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    piBoolZModEquiv ι x i = if x i then 1 else 0 := rfl

/-- Coordinatewise inverse evaluation of `piBoolZModEquiv`. -/
@[simp, grind =]
lemma piBoolZModEquiv_symm_apply {ι : Type*} (v : ι → ZMod 2) (i : ι) :
    (piBoolZModEquiv ι).symm v i = if v i = 0 then false else true := rfl

/-- Every nonempty affine fibre `{x : ι → ZMod 2 | T x + b = y}` of an $\mathbb{F}_2$-linear
map `T` has cardinality `2 ^ Module.finrank (ZMod 2) (LinearMap.ker T)`. -/
theorem card_affine_fiber_zmod_two {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (b y : κ → ZMod 2) (hy : ∃ x, T x + b = y) :
    (Finset.univ.filter (fun x ↦ T x + b = y)).card =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x₀, hx₀⟩ := hy
  have hbij : (Finset.univ.filter (fun x ↦ T x + b = y)).card =
      (Finset.univ : Finset (LinearMap.ker T)).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x - x₀, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rw [Finset.mem_filter] at hx
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact add_right_cancel (hx.2.trans hx₀.symm)
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.1 (congrArg Subtype.val h)
    · intro v _
      refine ⟨v.val + x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Subtype.ext (add_sub_cancel_right v.val x₀)⟩
      rw [map_add, LinearMap.mem_ker.1 v.property, zero_add, hx₀]
  rw [hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker T),
    ZMod.card]

/-- An empty affine fibre `{x : ι → ZMod 2 | T x + b = y}` has cardinality `0`. -/
theorem card_affine_fiber_zmod_two_eq_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (b y : κ → ZMod 2) (hy : ¬ ∃ x, T x + b = y) :
    (Finset.univ.filter (fun x ↦ T x + b = y)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  exact hy ⟨x, hx⟩

/-- Preimage fibre cardinality for a Boolean map `F : (ι → Bool) → (κ → Bool)` represented by an
$\mathbb{F}_2$-affine map `x ↦ T x + b` under `piBoolZModEquiv`. -/
theorem card_bool_affine_fiber {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : (ι → Bool) → (κ → Bool))
    (T : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (b : κ → ZMod 2)
    (hF : ∀ x, piBoolZModEquiv κ (F x) = T (piBoolZModEquiv ι x) + b)
    (y : κ → Bool) (hy : ∃ x, F x = y) :
    (Finset.univ.filter (fun x ↦ F x = y)).card =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hy
  have hy' : ∃ v, T v + b = piBoolZModEquiv κ y :=
    ⟨piBoolZModEquiv ι x₀, (hF x₀).symm.trans (congrArg (piBoolZModEquiv κ) hx₀)⟩
  have hcard : (Finset.univ.filter (fun x ↦ F x = y)).card =
      (Finset.univ.filter (fun v ↦ T v + b = piBoolZModEquiv κ y)).card := by
    refine Finset.card_bij (fun x _ ↦ piBoolZModEquiv ι x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, (hF x).symm.trans (congrArg (piBoolZModEquiv κ) hx.2)⟩
    · intro x₁ _ x₂ _ h
      exact (piBoolZModEquiv ι).injective h
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨(piBoolZModEquiv ι).symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        (piBoolZModEquiv ι).apply_symm_apply v⟩
      apply (piBoolZModEquiv κ).injective
      rw [hF, (piBoolZModEquiv ι).apply_symm_apply, hv.2]
  rw [hcard, card_affine_fiber_zmod_two T b (piBoolZModEquiv κ y) hy']

end ZModTwoFibers

/-! ### 4. Benchmark Witnesses -/

section Witnesses

/-- Non-vacuity benchmark on `Bool`: distinct Bernoulli distributions have strictly positive
intrinsic difference, while identical distributions have zero intrinsic difference. -/
theorem intrinsicDiff_bool_witness :
    let p : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
    let q : Bool → ℝ := fun _ ↦ 1 / 2
    0 < intrinsicDiff p q ∧ intrinsicDiff p p = 0 := by
  refine ⟨?_, intrinsicDiff_self _⟩
  have hle := le_intrinsicDiff (fun b : Bool ↦ if b then (3 / 4 : ℝ) else 1 / 4)
    (fun _ ↦ 1 / 2) true (by norm_num)
  have hpos : 0 < (3 / 4 : ℝ) * Real.logb 2 ((3 / 4 : ℝ) / (1 / 2 : ℝ)) := by
    refine mul_pos (by norm_num) ?_
    exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  exact lt_of_lt_of_le hpos hle

/-- Dirac power-of-two benchmark on `Bool`: a point mass against the uniform binary distribution
has intrinsic difference equal to `1` bit. -/
theorem intrinsicDiff_dirac_bool_witness :
    let p : Bool → ℝ := fun b ↦ if b then 1 else 0
    let q : Bool → ℝ := fun _ ↦ 1 / 2
    intrinsicDiff p q = 1 := by
  dsimp only
  rw [intrinsicDiff_dirac_two_pow
    (fun b : Bool ↦ if b then (1 : ℝ) else 0) (fun _ ↦ 1 / 2) true 1
    rfl (fun b hb ↦ by cases b <;> simp at hb ⊢) (by norm_num)]
  norm_num

/-- Two-unit deterministic copy-gate benchmark: conditioning `F s i = s (i + 1)` on `{0}` with
unit `1` clamped to `true` yields the constant-`true` deterministic substrate on `{0}`. -/
theorem binarySubstrate_copy_two_witness :
    let F : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i ↦ s (i + 1)
    let S : Finset (Fin 2) := {0}
    let u : Fin 2 → Bool := fun _ ↦ true
    let sub := BinarySubstrate.ofDeterministic F
    (sub.condSubstrate S u = BinarySubstrate.ofDeterministic (BinarySubstrate.restrictDet F S u)) ∧
      ∀ xS : S → Bool, (sub.condSubstrate S u).tpm ⟨0, Finset.mem_singleton_self 0⟩ xS = 1 := by
  refine ⟨BinarySubstrate.condSubstrate_ofDeterministic _ _ _, fun xS ↦ ?_⟩
  simp [BinarySubstrate.condSubstrate, BinarySubstrate.ofDeterministic,
    BinarySubstrate.extendSubState]

/-- Stochastic binary substrate benchmark verifying non-degenerate activation probabilities and
subsystem normalization. -/
theorem binarySubstrate_stochastic_bool_witness :
    let sub : BinarySubstrate Bool :=
      { tpm := fun _ s ↦ if s true then 3 / 4 else 1 / 4
        tpm_nonneg := fun _ s ↦ by split_ifs <;> norm_num
        tpm_le_one := fun _ s ↦ by split_ifs <;> norm_num }
    let s : Bool → Bool := fun _ ↦ true
    sub.unitProb true s true = 3 / 4 ∧
      sub.unitProb true s false = 1 / 4 ∧
      ∑ y : ({true} : Finset Bool) → Bool, ∏ j : ({true} : Finset Bool),
        sub.unitProb j.val s (y j) = 1 := by
  refine ⟨by simp [BinarySubstrate.unitProb], by norm_num [BinarySubstrate.unitProb], ?_⟩
  exact BinarySubstrate.sum_jointProb_eq_one _ {true} _

end Witnesses

end InformationTheory
