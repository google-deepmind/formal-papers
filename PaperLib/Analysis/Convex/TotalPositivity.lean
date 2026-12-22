/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ArrangementOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Total Positivity of Order Two, Reverse Regularity, and Discrete Expectation Monotonicity

Building on `PaperLib.Analysis.Convex.ArrangementOrder` (`TauCeti.IsTP2On`,
`TauCeti.isTP2On_exp_mul`), this module develops Karlin's order-two total positivity and reverse
regularity theory together with discrete expectation monotonicity:

1. **Reverse regularity of order two (`IsRR2On`)**: `Convex.IsRR2On`, defining iff lemmas
   (`Convex.isRR2On_def`, `Convex.isRR2On_iff`), basic API (`Convex.IsRR2On.nonneg`,
   `Convex.IsRR2On.mul_le_mul`, `Convex.IsRR2On.mono`, `Convex.IsRR2On.transpose`), monotone and
   antitone left/right reparametrizations bridging `TauCeti.IsTP2On` and `Convex.IsRR2On`, and
   two-row likelihood-ratio characterizations (`Convex.isTP2On_pair_iff_monotoneOn_div`,
   `Convex.isRR2On_pair_iff_antitoneOn_div`).
2. **`2 × 2` Cauchy–Binet identity and Karlin's basic composition theorems**:
   `Convex.det2_sum_mul_eq_sum_lt` and the four finite-sum composition rules for discrete-index
   (`Convex.isTP2On_sum_mul_finset`, `Convex.isTP2On_sum_mul_finset_of_rr2`,
   `Convex.isRR2On_sum_mul_finset_of_tp2_rr2`, `Convex.isRR2On_sum_mul_finset_of_rr2_tp2`)
   and `TauCeti.IsTP2On`/`Convex.IsRR2On` kernels over `Nat.cast '' (s : Set ℕ)`.
3. **Canonical power and log-power kernels**: `Convex.isTP2On_rpow` for `(x, y) ↦ y ^ x` on
   `ℝ × (0, ∞)`, `Convex.nat_pow_tp2` for `(i, u) ↦ u ^ i` on `ℕ × [0, ∞)`, and
   `Convex.neg_log_pow_rr2` for `(i, u) ↦ (-Real.log u) ^ i` on `ℕ × (0, 1]`.
4. **Discrete stochastic dominance and Misra–van der Meulen (2003) Lemma 2.2(i)–(ii)**:
   Abel summation on `Finset.range n` (`Convex.sum_mul_eq_sum_tail`,
   `Convex.sum_le_sum_of_tail_le`, `Convex.sum_le_sum_of_tail_le_antitone`), normalized tail
   dominance (`Convex.tail_sum_div_le_of_tp2`, `Convex.tail_sum_div_le_of_rr2`), and the four
   expectation monotonicity and antitonicity theorems for tail-ordered weights and unnormalized
   discrete `TP_2`/`RR_2` weights.
5. **Non-vacuity and sharpness witnesses**: `Convex.isRR2On_exp_neg_mul`,
   `Convex.not_isRR2On_exp_mul`, and `Convex.exists_not_monotoneOn_sum_mul_without_tail_le`.

## Main declarations

* `Convex.IsRR2On`, `Convex.isRR2On_def`, `Convex.isRR2On_iff`, `Convex.IsRR2On.nonneg`,
  `Convex.IsRR2On.mul_le_mul`, `Convex.IsRR2On.mono`, `Convex.IsRR2On.transpose`
* `Convex.isTP2On_comp_monotoneOn_left`, `Convex.isTP2On_comp_monotoneOn_right`,
  `Convex.isTP2On_comp_antitoneOn_left`, `Convex.isTP2On_comp_antitoneOn_right`,
  `Convex.IsRR2On.comp_monotoneOn_left`, `Convex.IsRR2On.comp_monotoneOn_right`,
  `Convex.IsRR2On.comp_antitoneOn_left`, `Convex.IsRR2On.comp_antitoneOn_right`
* `Convex.isTP2On_pair_iff_monotoneOn_div`, `Convex.isRR2On_pair_iff_antitoneOn_div`
* `Convex.det2_sum_mul_eq_sum_lt`, `Convex.isTP2On_sum_mul_finset`,
  `Convex.isTP2On_sum_mul_finset_of_rr2`, `Convex.isRR2On_sum_mul_finset_of_tp2_rr2`,
  `Convex.isRR2On_sum_mul_finset_of_rr2_tp2`, `Convex.isTP2On_sum_mul_finset_of_isTP2On`,
  `Convex.isTP2On_sum_mul_finset_of_isRR2On`,
  `Convex.isRR2On_sum_mul_finset_of_isTP2On_isRR2On`,
  `Convex.isRR2On_sum_mul_finset_of_isRR2On_isTP2On`
* `Convex.isTP2On_rpow`, `Convex.nat_pow_tp2`, `Convex.neg_log_pow_rr2`
* `Convex.sum_mul_eq_sum_tail`, `Convex.sum_le_sum_of_tail_le`,
  `Convex.sum_le_sum_of_tail_le_antitone`, `Convex.tail_sum_div_le_of_tp2`,
  `Convex.tail_sum_div_le_of_rr2`, `Convex.monotoneOn_sum_mul_of_tail_le_monotone`,
  `Convex.monotoneOn_sum_mul_of_tail_ge_antitone`,
  `Convex.antitoneOn_sum_mul_of_tail_ge_monotone`,
  `Convex.antitoneOn_sum_mul_of_tail_le_antitone`,
  `Convex.monotoneOn_sum_mul_div_of_tp2_monotone`,
  `Convex.monotoneOn_sum_mul_div_of_rr2_antitone`,
  `Convex.antitoneOn_sum_mul_div_of_rr2_monotone`,
  `Convex.antitoneOn_sum_mul_div_of_tp2_antitone`
* `Convex.isRR2On_exp_neg_mul`, `Convex.not_isRR2On_exp_mul`,
  `Convex.exists_not_monotoneOn_sum_mul_without_tail_le`

## References

* Mohamed Kayid, *Stochastic comparisons of record values based on their relative aging*,
  arXiv:2406.15196 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti

namespace Convex

/-! ### 1. Reverse regularity of order 2 (`IsRR2On`) -/

section RR2

variable {K : ℝ → ℝ → ℝ} {I J : Set ℝ}

/-- **Reverse regularity of order two (`RR_2`)** of a kernel `K : ℝ → ℝ → ℝ` on `I × J`:
`K` is nonnegative on `I × J` and every `2 × 2` determinant over ordered pairs in `I × J` is
nonpositive (`K x₁ y₁ * K x₂ y₂ ≤ K x₁ y₂ * K x₂ y₁`). -/
def IsRR2On (K : ℝ → ℝ → ℝ) (I J : Set ℝ) : Prop :=
  (∀ x ∈ I, ∀ y ∈ J, 0 ≤ K x y) ∧
    ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ →
      ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ → K x₁ y₁ * K x₂ y₂ ≤ K x₁ y₂ * K x₂ y₁

theorem isRR2On_def :
    IsRR2On K I J ↔
      (∀ x ∈ I, ∀ y ∈ J, 0 ≤ K x y) ∧
        ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ →
          ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ → K x₁ y₁ * K x₂ y₂ ≤ K x₁ y₂ * K x₂ y₁ := by
  rw [IsRR2On]

@[simp, grind =]
theorem isRR2On_iff :
    IsRR2On K I J ↔
      (∀ x ∈ I, ∀ y ∈ J, 0 ≤ K x y) ∧
        ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ →
          ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ → K x₁ y₁ * K x₂ y₂ ≤ K x₁ y₂ * K x₂ y₁ :=
  isRR2On_def

theorem IsRR2On.nonneg (hK : IsRR2On K I J) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) : 0 ≤ K x y :=
  (isRR2On_def.mp hK).1 x hx y hy

theorem IsRR2On.mul_le_mul (hK : IsRR2On K I J) {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (hx : x₁ ≤ x₂) (hy₁ : y₁ ∈ J) (hy₂ : y₂ ∈ J) (hy : y₁ ≤ y₂) :
    K x₁ y₁ * K x₂ y₂ ≤ K x₁ y₂ * K x₂ y₁ :=
  (isRR2On_def.mp hK).2 hx₁ hx₂ hx hy₁ hy₂ hy

theorem IsRR2On.mono {I' J' : Set ℝ} (hI : I' ⊆ I) (hJ : J' ⊆ J) (hK : IsRR2On K I J) :
    IsRR2On K I' J' :=
  isRR2On_def.mpr ⟨fun _ hx _ hy ↦ hK.nonneg (hI hx) (hJ hy),
    fun _ _ hx₁ hx₂ hx _ _ hy₁ hy₂ hy ↦
      hK.mul_le_mul (hI hx₁) (hI hx₂) hx (hJ hy₁) (hJ hy₂) hy⟩

theorem IsRR2On.transpose (hK : IsRR2On K I J) : IsRR2On (fun y x ↦ K x y) J I :=
  isRR2On_def.mpr ⟨fun _ hy _ hx ↦ hK.nonneg hx hy,
    fun _ _ hy₁ hy₂ hy _ _ hx₁ hx₂ hx ↦ by
      simpa only [mul_comm] using hK.mul_le_mul hx₁ hx₂ hx hy₁ hy₂ hy⟩

/-- Reparametrizing the first argument of a `TP_2` kernel by a monotone map preserves `TP_2`. -/
theorem isTP2On_comp_monotoneOn_left (hK : IsTP2On K I J) {f : ℝ → ℝ} {I' : Set ℝ}
    (hf : MonotoneOn f I') (hI : Set.MapsTo f I' I) :
    IsTP2On (fun x y ↦ K (f x) y) I' J :=
  isTP2On_def.mpr ⟨fun _ hx _ hy ↦ hK.nonneg (hI hx) hy,
    fun _ _ hx₁ hx₂ hx _ _ hy₁ hy₂ hy ↦
      hK.mul_le_mul (hI hx₁) (hI hx₂) (hf hx₁ hx₂ hx) hy₁ hy₂ hy⟩

/-- Reparametrizing the second argument of a `TP_2` kernel by a monotone map preserves `TP_2`. -/
theorem isTP2On_comp_monotoneOn_right (hK : IsTP2On K I J) {g : ℝ → ℝ} {J' : Set ℝ}
    (hg : MonotoneOn g J') (hJ : Set.MapsTo g J' J) :
    IsTP2On (fun x y ↦ K x (g y)) I J' :=
  (isTP2On_comp_monotoneOn_left hK.transpose hg hJ).transpose

/-- Reparametrizing the first argument of a `TP_2` kernel by an antitone map yields `RR_2`. -/
theorem isTP2On_comp_antitoneOn_left (hK : IsTP2On K I J) {f : ℝ → ℝ} {I' : Set ℝ}
    (hf : AntitoneOn f I') (hI : Set.MapsTo f I' I) :
    IsRR2On (fun x y ↦ K (f x) y) I' J :=
  isRR2On_def.mpr ⟨fun _ hx _ hy ↦ hK.nonneg (hI hx) hy,
    fun _ _ hx₁ hx₂ hx _ _ hy₁ hy₂ hy ↦ by
      simpa only [mul_comm] using
        hK.mul_le_mul (hI hx₂) (hI hx₁) (hf hx₁ hx₂ hx) hy₁ hy₂ hy⟩

/-- Reparametrizing the second argument of a `TP_2` kernel by an antitone map yields `RR_2`. -/
theorem isTP2On_comp_antitoneOn_right (hK : IsTP2On K I J) {g : ℝ → ℝ} {J' : Set ℝ}
    (hg : AntitoneOn g J') (hJ : Set.MapsTo g J' J) :
    IsRR2On (fun x y ↦ K x (g y)) I J' :=
  (isTP2On_comp_antitoneOn_left hK.transpose hg hJ).transpose

/-- Reparametrizing the first argument of an `RR_2` kernel by a monotone map preserves `RR_2`. -/
theorem IsRR2On.comp_monotoneOn_left (hK : IsRR2On K I J) {f : ℝ → ℝ} {I' : Set ℝ}
    (hf : MonotoneOn f I') (hI : Set.MapsTo f I' I) :
    IsRR2On (fun x y ↦ K (f x) y) I' J :=
  isRR2On_def.mpr ⟨fun _ hx _ hy ↦ hK.nonneg (hI hx) hy,
    fun _ _ hx₁ hx₂ hx _ _ hy₁ hy₂ hy ↦
      hK.mul_le_mul (hI hx₁) (hI hx₂) (hf hx₁ hx₂ hx) hy₁ hy₂ hy⟩

/-- Reparametrizing the second argument of an `RR_2` kernel by a monotone map preserves `RR_2`. -/
theorem IsRR2On.comp_monotoneOn_right (hK : IsRR2On K I J) {g : ℝ → ℝ} {J' : Set ℝ}
    (hg : MonotoneOn g J') (hJ : Set.MapsTo g J' J) :
    IsRR2On (fun x y ↦ K x (g y)) I J' :=
  (hK.transpose.comp_monotoneOn_left hg hJ).transpose

/-- Reparametrizing the first argument of an `RR_2` kernel by an antitone map yields `TP_2`. -/
theorem IsRR2On.comp_antitoneOn_left (hK : IsRR2On K I J) {f : ℝ → ℝ} {I' : Set ℝ}
    (hf : AntitoneOn f I') (hI : Set.MapsTo f I' I) :
    IsTP2On (fun x y ↦ K (f x) y) I' J :=
  isTP2On_def.mpr ⟨fun _ hx _ hy ↦ hK.nonneg (hI hx) hy,
    fun _ _ hx₁ hx₂ hx _ _ hy₁ hy₂ hy ↦ by
      simpa only [mul_comm] using
        hK.mul_le_mul (hI hx₂) (hI hx₁) (hf hx₁ hx₂ hx) hy₁ hy₂ hy⟩

/-- Reparametrizing the second argument of an `RR_2` kernel by an antitone map yields `TP_2`. -/
theorem IsRR2On.comp_antitoneOn_right (hK : IsRR2On K I J) {g : ℝ → ℝ} {J' : Set ℝ}
    (hg : AntitoneOn g J') (hJ : Set.MapsTo g J' J) :
    IsTP2On (fun x y ↦ K x (g y)) I J' :=
  (hK.transpose.comp_antitoneOn_left hg hJ).transpose

private lemma pair_nonneg {a b : ℝ} (ha : ∀ y ∈ J, 0 < K a y) (hb : ∀ y ∈ J, 0 ≤ K b y) :
    ∀ x ∈ ({a, b} : Set ℝ), ∀ y ∈ J, 0 ≤ K x y := by
  intro x hx y hy
  rcases Set.mem_insert_iff.mp hx with rfl | hxb
  · exact (ha y hy).le
  · rw [Set.mem_singleton_iff.mp hxb]; exact hb y hy

private lemma pair_rel_of_ordered {a b : ℝ} (hab : a < b) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ ({a, b} : Set ℝ)) (hx₂ : x₂ ∈ ({a, b} : Set ℝ)) (hx : x₁ ≤ x₂)
    (P : ℝ → ℝ → Prop) (hdiag : ∀ x, P x x) (hstep : P a b) : P x₁ x₂ := by
  rcases Set.mem_insert_iff.mp hx₁ with h1 | h1 <;>
    rcases Set.mem_insert_iff.mp hx₂ with h2 | h2
  · rw [h1, h2]; exact hdiag a
  · rw [h1, Set.mem_singleton_iff.mp h2]; exact hstep
  · rw [Set.mem_singleton_iff.mp h1, h2] at hx; exact absurd hx hab.not_ge
  · rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]; exact hdiag b

/-- Two-row likelihood-ratio characterization of `TP_2`: on `{a, b} × J` (`a < b`) with
`0 < K a y` and `0 ≤ K b y`, `K` is `TP_2` if and only if `y ↦ K b y / K a y` is monotone on `J`. -/
theorem isTP2On_pair_iff_monotoneOn_div {a b : ℝ} (hab : a < b)
    (ha : ∀ y ∈ J, 0 < K a y) (hb : ∀ y ∈ J, 0 ≤ K b y) :
    IsTP2On K {a, b} J ↔ MonotoneOn (fun y ↦ K b y / K a y) J := by
  refine ⟨fun hTP y₁ hy₁ y₂ hy₂ hy ↦ ?_, fun hmono ↦ isTP2On_def.mpr ⟨pair_nonneg ha hb, ?_⟩⟩
  · dsimp only
    rw [div_le_div_iff₀ (ha y₁ hy₁) (ha y₂ hy₂)]
    have hmul := hTP.mul_le_mul (Set.mem_insert a {b}) (by simp) hab.le hy₁ hy₂ hy
    linarith
  · intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
    refine pair_rel_of_ordered hab hx₁ hx₂ hx
      (fun u v ↦ K u y₂ * K v y₁ ≤ K u y₁ * K v y₂) (fun x ↦ (mul_comm _ _).le) ?_
    have hdiv := hmono hy₁ hy₂ hy
    dsimp only at hdiv
    rw [div_le_div_iff₀ (ha y₁ hy₁) (ha y₂ hy₂)] at hdiv
    linarith

/-- Two-row likelihood-ratio characterization of `RR_2`: on `{a, b} × J` (`a < b`) with
`0 < K a y` and `0 ≤ K b y`, `K` is `RR_2` if and only if `y ↦ K b y / K a y` is antitone on `J`. -/
theorem isRR2On_pair_iff_antitoneOn_div {a b : ℝ} (hab : a < b)
    (ha : ∀ y ∈ J, 0 < K a y) (hb : ∀ y ∈ J, 0 ≤ K b y) :
    IsRR2On K {a, b} J ↔ AntitoneOn (fun y ↦ K b y / K a y) J := by
  refine ⟨fun hRR y₁ hy₁ y₂ hy₂ hy ↦ ?_, fun hanti ↦ isRR2On_def.mpr ⟨pair_nonneg ha hb, ?_⟩⟩
  · dsimp only
    rw [div_le_div_iff₀ (ha y₂ hy₂) (ha y₁ hy₁)]
    have hmul := hRR.mul_le_mul (Set.mem_insert a {b}) (by simp) hab.le hy₁ hy₂ hy
    linarith
  · intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
    refine pair_rel_of_ordered hab hx₁ hx₂ hx
      (fun u v ↦ K u y₁ * K v y₂ ≤ K u y₂ * K v y₁) (fun x ↦ (mul_comm _ _).le) ?_
    have hdiv := hanti hy₁ hy₂ hy
    dsimp only at hdiv
    rw [div_le_div_iff₀ (ha y₂ hy₂) (ha y₁ hy₁)] at hdiv
    linarith

end RR2

/-! ### 2. `2 × 2` Cauchy–Binet identity and Karlin's basic composition theorems -/

section CauchyBinetKarlin

/-- **`2 × 2` Cauchy–Binet determinant identity** for sums over a finite `s : Finset ℕ`. -/
theorem det2_sum_mul_eq_sum_lt (s : Finset ℕ) (A₁ A₂ B₁ B₂ : ℕ → ℝ) :
    (∑ i ∈ s, A₁ i * B₁ i) * (∑ j ∈ s, A₂ j * B₂ j) -
      (∑ i ∈ s, A₁ i * B₂ i) * (∑ j ∈ s, A₂ j * B₁ j) =
        ∑ i ∈ s, ∑ j ∈ s with i < j,
          (A₁ i * A₂ j - A₁ j * A₂ i) * (B₁ i * B₂ j - B₂ i * B₁ j) := by
  let D : ℕ → ℕ → ℝ := fun i j ↦
    (A₁ i * A₂ j - A₁ j * A₂ i) * (B₁ i * B₂ j - B₂ i * B₁ j)
  have hD_symm : ∀ i j, D j i = D i j := fun i j ↦ by dsimp [D]; ring
  have hD_self : ∀ i, D i i = 0 := fun i ↦ by dsimp [D]; ring
  have hD_split : ∀ i j, D i j =
      (A₁ i * B₁ i * (A₂ j * B₂ j) - A₁ i * B₂ i * (A₂ j * B₁ j)) +
        (A₁ j * B₁ j * (A₂ i * B₂ i) - A₁ j * B₂ j * (A₂ i * B₁ i)) := by
    intro i j; dsimp [D]; ring
  have hsum_lhs : ∑ i ∈ s, ∑ j ∈ s, D i j =
      2 * ((∑ i ∈ s, A₁ i * B₁ i) * (∑ j ∈ s, A₂ j * B₂ j) -
        (∑ i ∈ s, A₁ i * B₂ i) * (∑ j ∈ s, A₂ j * B₁ j)) := by
    simp_rw [hD_split, Finset.sum_add_distrib]
    have hswap :
        ∑ i ∈ s, ∑ j ∈ s,
          (A₁ j * B₁ j * (A₂ i * B₂ i) - A₁ j * B₂ j * (A₂ i * B₁ i)) =
        ∑ i ∈ s, ∑ j ∈ s,
          (A₁ i * B₁ i * (A₂ j * B₂ j) - A₁ i * B₂ i * (A₂ j * B₁ j)) :=
      Finset.sum_comm
    rw [hswap]
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
    ring
  have hD_tri : ∀ i j, D i j = (if i < j then D i j else 0) + (if j < i then D j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp [hD_self]
    · simp [hji, hji.not_gt, hD_symm]
  have hsum_rhs : ∑ i ∈ s, ∑ j ∈ s, D i j =
      2 * ∑ i ∈ s, ∑ j ∈ s with i < j, D i j := by
    conv_lhs =>
      arg 2; ext i; arg 2; ext j; rw [hD_tri i j]
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        ∑ i ∈ s, ∑ j ∈ s, (if j < i then D j i else 0) =
          ∑ i ∈ s, ∑ j ∈ s, (if i < j then D i j else 0) :=
      Finset.sum_comm
    rw [hswap]
    simp_rw [Finset.sum_filter]
    ring
  linarith

private lemma sum_mul_finset_nonneg (s : Finset ℕ) (A : ℝ → ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    (I J : Set ℝ) (hA : ∀ x ∈ I, ∀ i ∈ s, 0 ≤ A x i) (hB : ∀ i ∈ s, ∀ y ∈ J, 0 ≤ B i y) :
    ∀ x ∈ I, ∀ y ∈ J, 0 ≤ ∑ i ∈ s, A x i * B i y :=
  fun _ hx _ hy ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hA _ hx i hi) (hB i hi _ hy)

private lemma sum_mul_finset_det_sign (s : Finset ℕ) (A : ℝ → ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    {x₁ x₂ y₁ y₂ : ℝ} (σ₁ σ₂ : ℝ)
    (hA : ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ < i₂ →
      0 ≤ σ₁ * (A x₁ i₁ * A x₂ i₂ - A x₁ i₂ * A x₂ i₁))
    (hB : ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ < i₂ →
      0 ≤ σ₂ * (B i₁ y₁ * B i₂ y₂ - B i₁ y₂ * B i₂ y₁)) :
    0 ≤ (σ₁ * σ₂) *
      ((∑ i ∈ s, A x₁ i * B i y₁) * (∑ j ∈ s, A x₂ j * B j y₂) -
        (∑ i ∈ s, A x₁ i * B i y₂) * (∑ j ∈ s, A x₂ j * B j y₁)) := by
  rw [det2_sum_mul_eq_sum_lt s (A x₁) (A x₂) (fun i ↦ B i y₁) (fun i ↦ B i y₂)]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
  rcases Finset.mem_filter.mp hj with ⟨hj_s, hij⟩
  have hmul : (σ₁ * σ₂) * ((A x₁ i * A x₂ j - A x₁ j * A x₂ i) *
      (B i y₁ * B j y₂ - B i y₂ * B j y₁)) =
      (σ₁ * (A x₁ i * A x₂ j - A x₁ j * A x₂ i)) *
        (σ₂ * (B i y₁ * B j y₂ - B i y₂ * B j y₁)) := by ring
  rw [hmul]
  exact mul_nonneg (hA hi hj_s hij) (hB hi hj_s hij)

/-- **Karlin's basic composition theorem (`TP_2 ∘ TP_2 → TP_2`)** for discrete finite sums. -/
theorem isTP2On_sum_mul_finset (s : Finset ℕ) (A : ℝ → ℕ → ℝ) (B : ℕ → ℝ → ℝ) (I J : Set ℝ)
    (hA_nonneg : ∀ x ∈ I, ∀ i ∈ s, 0 ≤ A x i)
    (hA : ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ → ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ →
      A x₁ i₂ * A x₂ i₁ ≤ A x₁ i₁ * A x₂ i₂)
    (hB_nonneg : ∀ i ∈ s, ∀ y ∈ J, 0 ≤ B i y)
    (hB : ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ → ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ →
      B i₁ y₂ * B i₂ y₁ ≤ B i₁ y₁ * B i₂ y₂) :
    IsTP2On (fun x y ↦ ∑ i ∈ s, A x i * B i y) I J := by
  refine isTP2On_def.mpr ⟨sum_mul_finset_nonneg s A B I J hA_nonneg hB_nonneg, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have h := sum_mul_finset_det_sign s A B (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) 1 1
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by simpa using sub_nonneg.mpr (hA hx₁ hx₂ hx hi₁ hi₂ hij.le))
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by simpa using sub_nonneg.mpr (hB hi₁ hi₂ hij.le hy₁ hy₂ hy))
  linarith

/-- **Karlin's basic composition theorem (`RR_2 ∘ RR_2 → TP_2`)** for discrete finite sums. -/
theorem isTP2On_sum_mul_finset_of_rr2 (s : Finset ℕ) (A : ℝ → ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    (I J : Set ℝ) (hA_nonneg : ∀ x ∈ I, ∀ i ∈ s, 0 ≤ A x i)
    (hA : ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ → ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ →
      A x₁ i₁ * A x₂ i₂ ≤ A x₁ i₂ * A x₂ i₁)
    (hB_nonneg : ∀ i ∈ s, ∀ y ∈ J, 0 ≤ B i y)
    (hB : ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ → ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ →
      B i₁ y₁ * B i₂ y₂ ≤ B i₁ y₂ * B i₂ y₁) :
    IsTP2On (fun x y ↦ ∑ i ∈ s, A x i * B i y) I J := by
  refine isTP2On_def.mpr ⟨sum_mul_finset_nonneg s A B I J hA_nonneg hB_nonneg, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have h := sum_mul_finset_det_sign s A B (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (-1) (-1)
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by
      have hsub := sub_nonneg.mpr (hA hx₁ hx₂ hx hi₁ hi₂ hij.le)
      linarith)
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by
      have hsub := sub_nonneg.mpr (hB hi₁ hi₂ hij.le hy₁ hy₂ hy)
      linarith)
  linarith

/-- **Karlin's basic composition theorem (`TP_2 ∘ RR_2 → RR_2`)** for discrete finite sums. -/
theorem isRR2On_sum_mul_finset_of_tp2_rr2 (s : Finset ℕ) (A : ℝ → ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    (I J : Set ℝ) (hA_nonneg : ∀ x ∈ I, ∀ i ∈ s, 0 ≤ A x i)
    (hA : ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ → ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ →
      A x₁ i₂ * A x₂ i₁ ≤ A x₁ i₁ * A x₂ i₂)
    (hB_nonneg : ∀ i ∈ s, ∀ y ∈ J, 0 ≤ B i y)
    (hB : ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ → ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ →
      B i₁ y₁ * B i₂ y₂ ≤ B i₁ y₂ * B i₂ y₁) :
    IsRR2On (fun x y ↦ ∑ i ∈ s, A x i * B i y) I J := by
  refine isRR2On_def.mpr ⟨sum_mul_finset_nonneg s A B I J hA_nonneg hB_nonneg, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have h := sum_mul_finset_det_sign s A B (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) 1 (-1)
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by simpa using sub_nonneg.mpr (hA hx₁ hx₂ hx hi₁ hi₂ hij.le))
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by
      have hsub := sub_nonneg.mpr (hB hi₁ hi₂ hij.le hy₁ hy₂ hy)
      linarith)
  linarith

/-- **Karlin's basic composition theorem (`RR_2 ∘ TP_2 → RR_2`)** for discrete finite sums. -/
theorem isRR2On_sum_mul_finset_of_rr2_tp2 (s : Finset ℕ) (A : ℝ → ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    (I J : Set ℝ) (hA_nonneg : ∀ x ∈ I, ∀ i ∈ s, 0 ≤ A x i)
    (hA : ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ → ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ →
      A x₁ i₁ * A x₂ i₂ ≤ A x₁ i₂ * A x₂ i₁)
    (hB_nonneg : ∀ i ∈ s, ∀ y ∈ J, 0 ≤ B i y)
    (hB : ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ → ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → y₁ ≤ y₂ →
      B i₁ y₂ * B i₂ y₁ ≤ B i₁ y₁ * B i₂ y₂) :
    IsRR2On (fun x y ↦ ∑ i ∈ s, A x i * B i y) I J := by
  refine isRR2On_def.mpr ⟨sum_mul_finset_nonneg s A B I J hA_nonneg hB_nonneg, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have h := sum_mul_finset_det_sign s A B (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (-1) 1
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by
      have hsub := sub_nonneg.mpr (hA hx₁ hx₂ hx hi₁ hi₂ hij.le)
      linarith)
    (fun i₁ i₂ hi₁ hi₂ hij ↦ by simpa using sub_nonneg.mpr (hB hi₁ hi₂ hij.le hy₁ hy₂ hy))
  linarith

private lemma natCast_tp2_left {s : Finset ℕ} {K : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hK : IsTP2On K I (Nat.cast '' (s : Set ℕ))) :
    (∀ x ∈ I, ∀ i ∈ s, 0 ≤ K x i) ∧
      ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ → ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ →
        K x₁ i₂ * K x₂ i₁ ≤ K x₁ i₁ * K x₂ i₂ :=
  ⟨fun _ hx _ hi ↦ hK.nonneg hx (Set.mem_image_of_mem Nat.cast hi),
    fun _ _ hx₁ hx₂ hx _ _ hi₁ hi₂ hi ↦
      hK.mul_le_mul hx₁ hx₂ hx (Set.mem_image_of_mem Nat.cast hi₁)
        (Set.mem_image_of_mem Nat.cast hi₂) (Nat.cast_le.mpr hi)⟩

private lemma natCast_rr2_left {s : Finset ℕ} {K : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hK : IsRR2On K I (Nat.cast '' (s : Set ℕ))) :
    (∀ x ∈ I, ∀ i ∈ s, 0 ≤ K x i) ∧
      ∀ ⦃x₁ x₂⦄, x₁ ∈ I → x₂ ∈ I → x₁ ≤ x₂ → ∀ ⦃i₁ i₂⦄, i₁ ∈ s → i₂ ∈ s → i₁ ≤ i₂ →
        K x₁ i₁ * K x₂ i₂ ≤ K x₁ i₂ * K x₂ i₁ :=
  ⟨fun _ hx _ hi ↦ hK.nonneg hx (Set.mem_image_of_mem Nat.cast hi),
    fun _ _ hx₁ hx₂ hx _ _ hi₁ hi₂ hi ↦
      hK.mul_le_mul hx₁ hx₂ hx (Set.mem_image_of_mem Nat.cast hi₁)
        (Set.mem_image_of_mem Nat.cast hi₂) (Nat.cast_le.mpr hi)⟩

/-- Kernel version of `isTP2On_sum_mul_finset` over `Nat.cast '' (s : Set ℕ)`. -/
theorem isTP2On_sum_mul_finset_of_isTP2On (s : Finset ℕ) {K L : ℝ → ℝ → ℝ} {I J : Set ℝ}
    (hK : IsTP2On K I (Nat.cast '' (s : Set ℕ)))
    (hL : IsTP2On L (Nat.cast '' (s : Set ℕ)) J) :
    IsTP2On (fun x y ↦ ∑ i ∈ s, K x i * L i y) I J :=
  have hL' := natCast_tp2_left hL.transpose
  isTP2On_sum_mul_finset s (fun x i ↦ K x i) (fun i y ↦ L i y) I J
    (natCast_tp2_left hK).1 (natCast_tp2_left hK).2
    (fun i hi y hy ↦ hL'.1 y hy i hi)
    (fun _ _ hi₁ hi₂ hi _ _ hy₁ hy₂ hy ↦ by
      simpa only [mul_comm] using hL'.2 hy₁ hy₂ hy hi₁ hi₂ hi)

/-- Kernel version of `isTP2On_sum_mul_finset_of_rr2` over `Nat.cast '' (s : Set ℕ)`. -/
theorem isTP2On_sum_mul_finset_of_isRR2On (s : Finset ℕ) {K L : ℝ → ℝ → ℝ} {I J : Set ℝ}
    (hK : IsRR2On K I (Nat.cast '' (s : Set ℕ)))
    (hL : IsRR2On L (Nat.cast '' (s : Set ℕ)) J) :
    IsTP2On (fun x y ↦ ∑ i ∈ s, K x i * L i y) I J :=
  have hL' := natCast_rr2_left hL.transpose
  isTP2On_sum_mul_finset_of_rr2 s (fun x i ↦ K x i) (fun i y ↦ L i y) I J
    (natCast_rr2_left hK).1 (natCast_rr2_left hK).2
    (fun i hi y hy ↦ hL'.1 y hy i hi)
    (fun _ _ hi₁ hi₂ hi _ _ hy₁ hy₂ hy ↦ by
      simpa only [mul_comm] using hL'.2 hy₁ hy₂ hy hi₁ hi₂ hi)

/-- Kernel version of `isRR2On_sum_mul_finset_of_tp2_rr2` over `Nat.cast '' (s : Set ℕ)`. -/
theorem isRR2On_sum_mul_finset_of_isTP2On_isRR2On (s : Finset ℕ) {K L : ℝ → ℝ → ℝ} {I J : Set ℝ}
    (hK : IsTP2On K I (Nat.cast '' (s : Set ℕ)))
    (hL : IsRR2On L (Nat.cast '' (s : Set ℕ)) J) :
    IsRR2On (fun x y ↦ ∑ i ∈ s, K x i * L i y) I J :=
  have hL' := natCast_rr2_left hL.transpose
  isRR2On_sum_mul_finset_of_tp2_rr2 s (fun x i ↦ K x i) (fun i y ↦ L i y) I J
    (natCast_tp2_left hK).1 (natCast_tp2_left hK).2
    (fun i hi y hy ↦ hL'.1 y hy i hi)
    (fun _ _ hi₁ hi₂ hi _ _ hy₁ hy₂ hy ↦ by
      simpa only [mul_comm] using hL'.2 hy₁ hy₂ hy hi₁ hi₂ hi)

/-- Kernel version of `isRR2On_sum_mul_finset_of_rr2_tp2` over `Nat.cast '' (s : Set ℕ)`. -/
theorem isRR2On_sum_mul_finset_of_isRR2On_isTP2On (s : Finset ℕ) {K L : ℝ → ℝ → ℝ} {I J : Set ℝ}
    (hK : IsRR2On K I (Nat.cast '' (s : Set ℕ)))
    (hL : IsTP2On L (Nat.cast '' (s : Set ℕ)) J) :
    IsRR2On (fun x y ↦ ∑ i ∈ s, K x i * L i y) I J :=
  have hL' := natCast_tp2_left hL.transpose
  isRR2On_sum_mul_finset_of_rr2_tp2 s (fun x i ↦ K x i) (fun i y ↦ L i y) I J
    (natCast_rr2_left hK).1 (natCast_rr2_left hK).2
    (fun i hi y hy ↦ hL'.1 y hy i hi)
    (fun _ _ hi₁ hi₂ hi _ _ hy₁ hy₂ hy ↦ by
      simpa only [mul_comm] using hL'.2 hy₁ hy₂ hy hi₁ hi₂ hi)

end CauchyBinetKarlin

/-! ### 3. Canonical power and log-power kernels -/

section CanonicalKernels

/-- The real power kernel `(x, y) ↦ y ^ x` is totally positive of order two on `ℝ × (0, ∞)`. -/
theorem isTP2On_rpow : IsTP2On (fun x y : ℝ ↦ y ^ x) Set.univ (Set.Ioi 0) := by
  have hexp : IsTP2On (fun x y : ℝ ↦ Real.exp (x * Real.log y)) Set.univ (Set.Ioi 0) :=
    isTP2On_comp_monotoneOn_right isTP2On_exp_mul Real.strictMonoOn_log.monotoneOn
      (Set.mapsTo_univ _ _)
  refine isTP2On_def.mpr ⟨fun x _ y hy ↦ (Real.rpow_pos_of_pos hy x).le, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  simpa only [Real.rpow_def_of_pos hy₁, Real.rpow_def_of_pos hy₂, mul_comm] using
    hexp.mul_le_mul hx₁ hx₂ hx hy₁ hy₂ hy

/-- The discrete natural-power kernel `(i, u) ↦ u ^ i` is `TP_2` on `ℕ × [0, ∞)`. -/
theorem nat_pow_tp2 :
    ∀ ⦃i₁ i₂ : ℕ⦄, i₁ ≤ i₂ → ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ →
      u₁ ^ i₂ * u₂ ^ i₁ ≤ u₁ ^ i₁ * u₂ ^ i₂ := by
  intro i₁ i₂ hi u₁ u₂ hu₁ hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, pow_add]
  have hmul : 0 ≤ u₁ ^ i₁ * u₂ ^ i₁ :=
    mul_nonneg (pow_nonneg hu₁ i₁) (pow_nonneg (hu₁.trans hu) i₁)
  calc (u₁ ^ i₁ * u₁ ^ k) * u₂ ^ i₁
      = (u₁ ^ i₁ * u₂ ^ i₁) * u₁ ^ k := by ring
    _ ≤ (u₁ ^ i₁ * u₂ ^ i₁) * u₂ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₁ hu k) hmul
    _ = u₁ ^ i₁ * (u₂ ^ i₁ * u₂ ^ k) := by ring

/-- The discrete negated-log power kernel `(i, u) ↦ (-Real.log u) ^ i` is `RR_2` on
`ℕ × (0, 1]`. -/
theorem neg_log_pow_rr2 :
    ∀ ⦃i₁ i₂ : ℕ⦄, i₁ ≤ i₂ → ∀ ⦃u₁ u₂ : ℝ⦄, 0 < u₁ → u₁ ≤ u₂ → u₂ ≤ 1 →
      (-Real.log u₁) ^ i₁ * (-Real.log u₂) ^ i₂ ≤ (-Real.log u₁) ^ i₂ * (-Real.log u₂) ^ i₁ := by
  intro i₁ i₂ hi u₁ u₂ hu₁ hu hu₂
  have hnonneg : 0 ≤ -Real.log u₂ := neg_nonneg.mpr (Real.log_nonpos (hu₁.trans_le hu).le hu₂)
  have hle : -Real.log u₂ ≤ -Real.log u₁ := neg_le_neg (Real.log_le_log hu₁ hu)
  simpa only [mul_comm] using nat_pow_tp2 hi hnonneg hle

end CanonicalKernels

/-! ### 4. Discrete stochastic dominance and Misra–van der Meulen (2003) Lemma 2.2(i)–(ii) -/

section DiscreteStochasticDominance

private lemma eq_add_sum_Ico_sub (f : ℕ → ℝ) (i : ℕ) :
    f i = f 0 + ∑ k ∈ Finset.Ico 1 (i + 1), (f k - f (k - 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp only [Nat.add_sub_cancel]
    linarith

/-- **Abel summation by tail sums** on `Finset.range n`. -/
theorem sum_mul_eq_sum_tail (n : ℕ) (a f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, a i * f i =
      f 0 * (∑ i ∈ Finset.range n, a i) +
        ∑ k ∈ Finset.Ico 1 n, (f k - f (k - 1)) * (∑ i ∈ Finset.Ico k n, a i) := by
  have hterm : ∀ i ∈ Finset.range n, a i * f i =
      a i * f 0 + ∑ k ∈ Finset.Ico 1 n, (if k ≤ i then a i * (f k - f (k - 1)) else 0) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hfilt : (Finset.Ico 1 n).filter (· ≤ i) = Finset.Ico 1 (i + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    conv_lhs => rw [eq_add_sum_Ico_sub f i, mul_add, Finset.mul_sum]
    rw [← hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (f 0)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt : (Finset.range n).filter (k ≤ ·) = Finset.Ico k n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- **Discrete stochastic-dominance expectation bound (monotone integrand)**: if `p` and `q` have
equal total sum on `Finset.range n` and every tail sum of `p` is bounded above by that of `q`,
then `∑ i ∈ Finset.range n, p i * f i ≤ ∑ i ∈ Finset.range n, q i * f i` for every `f` monotone
on `Set.Iio n`. -/
theorem sum_le_sum_of_tail_le (n : ℕ) (p q f : ℕ → ℝ)
    (hsum : ∑ i ∈ Finset.range n, p i = ∑ i ∈ Finset.range n, q i)
    (htail : ∀ k < n, ∑ i ∈ Finset.Ico k n, p i ≤ ∑ i ∈ Finset.Ico k n, q i)
    (hf : MonotoneOn f (Set.Iio n)) :
    ∑ i ∈ Finset.range n, p i * f i ≤ ∑ i ∈ Finset.range n, q i * f i := by
  have hdiff : ∑ i ∈ Finset.range n, (q i - p i) * f i =
      ∑ i ∈ Finset.range n, q i * f i - ∑ i ∈ Finset.range n, p i * f i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hab := sum_mul_eq_sum_tail n (fun i ↦ q i - p i) f
  have htot : ∑ i ∈ Finset.range n, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  rw [hdiff, htot, mul_zero, zero_add] at hab
  have hnonneg :
      0 ≤ ∑ k ∈ Finset.Ico 1 n, (f k - f (k - 1)) * (∑ i ∈ Finset.Ico k n, (q i - p i)) :=
    Finset.sum_nonneg fun k hk ↦ by
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
      have hf_diff : 0 ≤ f k - f (k - 1) :=
        sub_nonneg.mpr (hf (show k - 1 < n by omega) hkn (Nat.sub_le k 1))
      have ht_diff : 0 ≤ ∑ i ∈ Finset.Ico k n, (q i - p i) := by
        rw [Finset.sum_sub_distrib, sub_nonneg]
        exact htail k hkn
      exact mul_nonneg hf_diff ht_diff
  linarith

/-- **Discrete stochastic-dominance expectation bound (antitone integrand)**: under the same
equal-sum and tail-dominance hypotheses as `sum_le_sum_of_tail_le`, an antitone function `f` on
`Set.Iio n` satisfies the reversed expectation inequality
`∑ i ∈ Finset.range n, q i * f i ≤ ∑ i ∈ Finset.range n, p i * f i`. -/
theorem sum_le_sum_of_tail_le_antitone (n : ℕ) (p q f : ℕ → ℝ)
    (hsum : ∑ i ∈ Finset.range n, p i = ∑ i ∈ Finset.range n, q i)
    (htail : ∀ k < n, ∑ i ∈ Finset.Ico k n, p i ≤ ∑ i ∈ Finset.Ico k n, q i)
    (hf : AntitoneOn f (Set.Iio n)) :
    ∑ i ∈ Finset.range n, q i * f i ≤ ∑ i ∈ Finset.range n, p i * f i := by
  have h := sum_le_sum_of_tail_le n p q (-f) hsum htail
    (fun _ ha _ hb hab ↦ neg_le_neg (hf ha hb hab))
  simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
  linarith

private lemma tail_sum_div_det_sign (n : ℕ) (p : ℕ → ℝ → ℝ) {t₁ t₂ : ℝ} (σ : ℝ)
    (hp_pos₁ : 0 < ∑ i ∈ Finset.range n, p i t₁)
    (hp_pos₂ : 0 < ∑ i ∈ Finset.range n, p i t₂)
    (hdet : ∀ ⦃i j⦄, i < n → j < n → i ≤ j → 0 ≤ σ * (p i t₁ * p j t₂ - p i t₂ * p j t₁))
    (k : ℕ) :
    0 ≤ σ *
      ((∑ i ∈ Finset.Ico k n, p i t₂) / (∑ i ∈ Finset.range n, p i t₂) -
        (∑ i ∈ Finset.Ico k n, p i t₁) / (∑ i ∈ Finset.range n, p i t₁)) := by
  by_cases hkn : k ≤ n
  · have hsplit : ∀ t, ∑ i ∈ Finset.range n, p i t =
        (∑ i ∈ Finset.range k, p i t) + (∑ i ∈ Finset.Ico k n, p i t) := by
      intro t
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive (p · t) (Nat.zero_le k) hkn]
    set A₁ := ∑ i ∈ Finset.range k, p i t₁
    set B₁ := ∑ i ∈ Finset.Ico k n, p i t₁
    set A₂ := ∑ i ∈ Finset.range k, p i t₂
    set B₂ := ∑ i ∈ Finset.Ico k n, p i t₂
    set Z₁ := ∑ i ∈ Finset.range n, p i t₁
    set Z₂ := ∑ i ∈ Finset.range n, p i t₂
    have hZ₁ : Z₁ = A₁ + B₁ := hsplit t₁
    have hZ₂ : Z₂ = A₂ + B₂ := hsplit t₂
    have hnum : B₂ * Z₁ - B₁ * Z₂ = A₁ * B₂ - A₂ * B₁ := by rw [hZ₁, hZ₂]; ring
    have hcross : σ * (A₁ * B₂ - A₂ * B₁) =
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico k n,
          σ * (p i t₁ * p j t₂ - p i t₂ * p j t₁) := by
      dsimp [A₁, B₁, A₂, B₂]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hcross_nonneg : 0 ≤ σ * (A₁ * B₂ - A₂ * B₁) := by
      rw [hcross]
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rcases Finset.mem_Ico.mp hj with ⟨hkj, hjn⟩
      exact hdet (hik.trans_le hkn) hjn (hik.le.trans hkj)
    have hdiv : σ * (B₂ / Z₂ - B₁ / Z₁) = (σ * (B₂ * Z₁ - B₁ * Z₂)) / (Z₁ * Z₂) := by
      field_simp [hp_pos₁.ne', hp_pos₂.ne']
    rw [hdiv, hnum]
    exact div_nonneg hcross_nonneg (mul_pos hp_pos₁ hp_pos₂).le
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hkn), Finset.sum_empty]
    simp

/-- Normalized tail dominance for a discrete `TP_2` weight family on `{0, ..., n - 1} × I`. -/
theorem tail_sum_div_le_of_tp2 (n : ℕ) (p : ℕ → ℝ → ℝ) (I : Set ℝ)
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t)
    (hp_tp2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ →
        p i₁ t₂ * p i₂ t₁ ≤ p i₁ t₁ * p i₂ t₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₁ ≤ t₂) (k : ℕ) :
    (∑ i ∈ Finset.Ico k n, p i t₁) / (∑ i ∈ Finset.range n, p i t₁) ≤
      (∑ i ∈ Finset.Ico k n, p i t₂) / (∑ i ∈ Finset.range n, p i t₂) := by
  have h := tail_sum_div_det_sign n p 1 (hp_pos t₁ ht₁) (hp_pos t₂ ht₂)
    (fun i j hi hj hij ↦ by simpa using sub_nonneg.mpr (hp_tp2 hi hj hij ht₁ ht₂ ht)) k
  linarith

/-- Normalized tail dominance (reversed) for a discrete `RR_2` weight family on
`{0, ..., n - 1} × I`. -/
theorem tail_sum_div_le_of_rr2 (n : ℕ) (p : ℕ → ℝ → ℝ) (I : Set ℝ)
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t)
    (hp_rr2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ →
        p i₁ t₁ * p i₂ t₂ ≤ p i₁ t₂ * p i₂ t₁)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₁ ≤ t₂) (k : ℕ) :
    (∑ i ∈ Finset.Ico k n, p i t₂) / (∑ i ∈ Finset.range n, p i t₂) ≤
      (∑ i ∈ Finset.Ico k n, p i t₁) / (∑ i ∈ Finset.range n, p i t₁) := by
  have h := tail_sum_div_det_sign n p (-1) (hp_pos t₁ ht₁) (hp_pos t₂ ht₂)
    (fun i j hi hj hij ↦ by
      have hsub := sub_nonneg.mpr (hp_rr2 hi hj hij ht₁ ht₂ ht)
      linarith) k
  linarith

/-- Expectation monotonicity for a tail-increasing family of equal-sum weights paired with a
monotone function on `Set.Iio n`. -/
theorem monotoneOn_sum_mul_of_tail_le_monotone (n : ℕ) (w : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hw_sum : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I →
      ∑ i ∈ Finset.range n, w i t₁ = ∑ i ∈ Finset.range n, w i t₂)
    (htail : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ → ∀ k < n,
      ∑ i ∈ Finset.Ico k n, w i t₁ ≤ ∑ i ∈ Finset.Ico k n, w i t₂)
    (hf : MonotoneOn f (Set.Iio n)) :
    MonotoneOn (fun t ↦ ∑ i ∈ Finset.range n, w i t * f i) I :=
  fun t₁ ht₁ t₂ ht₂ ht ↦
    sum_le_sum_of_tail_le n (w · t₁) (w · t₂) f (hw_sum ht₁ ht₂) (htail ht₁ ht₂ ht) hf

/-- Expectation monotonicity for a tail-decreasing family of equal-sum weights paired with an
antitone function on `Set.Iio n`. -/
theorem monotoneOn_sum_mul_of_tail_ge_antitone (n : ℕ) (w : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hw_sum : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I →
      ∑ i ∈ Finset.range n, w i t₁ = ∑ i ∈ Finset.range n, w i t₂)
    (htail : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ → ∀ k < n,
      ∑ i ∈ Finset.Ico k n, w i t₂ ≤ ∑ i ∈ Finset.Ico k n, w i t₁)
    (hf : AntitoneOn f (Set.Iio n)) :
    MonotoneOn (fun t ↦ ∑ i ∈ Finset.range n, w i t * f i) I :=
  fun t₁ ht₁ t₂ ht₂ ht ↦
    sum_le_sum_of_tail_le_antitone n (w · t₂) (w · t₁) f (hw_sum ht₂ ht₁) (htail ht₁ ht₂ ht) hf

/-- Expectation antitonicity for a tail-decreasing family of equal-sum weights paired with a
monotone function on `Set.Iio n`. -/
theorem antitoneOn_sum_mul_of_tail_ge_monotone (n : ℕ) (w : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hw_sum : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I →
      ∑ i ∈ Finset.range n, w i t₁ = ∑ i ∈ Finset.range n, w i t₂)
    (htail : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ → ∀ k < n,
      ∑ i ∈ Finset.Ico k n, w i t₂ ≤ ∑ i ∈ Finset.Ico k n, w i t₁)
    (hf : MonotoneOn f (Set.Iio n)) :
    AntitoneOn (fun t ↦ ∑ i ∈ Finset.range n, w i t * f i) I :=
  fun t₁ ht₁ t₂ ht₂ ht ↦
    sum_le_sum_of_tail_le n (w · t₂) (w · t₁) f (hw_sum ht₂ ht₁) (htail ht₁ ht₂ ht) hf

/-- Expectation antitonicity for a tail-increasing family of equal-sum weights paired with an
antitone function on `Set.Iio n`. -/
theorem antitoneOn_sum_mul_of_tail_le_antitone (n : ℕ) (w : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hw_sum : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I →
      ∑ i ∈ Finset.range n, w i t₁ = ∑ i ∈ Finset.range n, w i t₂)
    (htail : ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ → ∀ k < n,
      ∑ i ∈ Finset.Ico k n, w i t₁ ≤ ∑ i ∈ Finset.Ico k n, w i t₂)
    (hf : AntitoneOn f (Set.Iio n)) :
    AntitoneOn (fun t ↦ ∑ i ∈ Finset.range n, w i t * f i) I :=
  fun t₁ ht₁ t₂ ht₂ ht ↦
    sum_le_sum_of_tail_le_antitone n (w · t₁) (w · t₂) f (hw_sum ht₁ ht₂) (htail ht₁ ht₂ ht) hf

private lemma sum_div_mul_eq (n : ℕ) (p : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range n, (p i t / ∑ j ∈ Finset.range n, p j t) * f i =
      (∑ i ∈ Finset.range n, p i t * f i) / (∑ i ∈ Finset.range n, p i t) := by
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

private lemma sum_div_eq_one_eq (n : ℕ) (p : ℕ → ℝ → ℝ) {I : Set ℝ}
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t) :
    ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I →
      ∑ i ∈ Finset.range n, p i t₁ / (∑ j ∈ Finset.range n, p j t₁) =
        ∑ i ∈ Finset.range n, p i t₂ / (∑ j ∈ Finset.range n, p j t₂) := by
  intro t₁ t₂ ht₁ ht₂
  rw [← Finset.sum_div, ← Finset.sum_div, div_self (hp_pos t₁ ht₁).ne',
    div_self (hp_pos t₂ ht₂).ne']

/-- **Misra–van der Meulen (2003) Lemma 2.2(i)** (monotone integrand, `TP_2` unnormalized
weights): if `p` is `TP_2` on `{0, ..., n - 1} × I` with positive total weight, then the
normalized expectation of any monotone function on `Set.Iio n` is monotone on `I`. -/
theorem monotoneOn_sum_mul_div_of_tp2_monotone (n : ℕ) (p : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t)
    (hp_tp2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ →
        p i₁ t₂ * p i₂ t₁ ≤ p i₁ t₁ * p i₂ t₂)
    (hf : MonotoneOn f (Set.Iio n)) :
    MonotoneOn (fun t ↦ (∑ i ∈ Finset.range n, p i t * f i) / (∑ i ∈ Finset.range n, p i t)) I := by
  have hw := monotoneOn_sum_mul_of_tail_le_monotone n
    (fun i t ↦ p i t / ∑ j ∈ Finset.range n, p j t) f I (sum_div_eq_one_eq n p hp_pos)
    (fun {t₁ t₂} ht₁ ht₂ ht k _ ↦ by
      simp only [← Finset.sum_div]
      exact tail_sum_div_le_of_tp2 n p I hp_pos hp_tp2 ht₁ ht₂ ht k) hf
  intro t₁ ht₁ t₂ ht₂ ht
  simpa only [← sum_div_mul_eq] using hw ht₁ ht₂ ht

/-- **Misra–van der Meulen (2003) Lemma 2.2(ii)** (antitone integrand, `RR_2` unnormalized
weights): if `p` is `RR_2` on `{0, ..., n - 1} × I` with positive total weight, then the
normalized expectation of any antitone function on `Set.Iio n` is monotone on `I`. -/
theorem monotoneOn_sum_mul_div_of_rr2_antitone (n : ℕ) (p : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t)
    (hp_rr2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ →
        p i₁ t₁ * p i₂ t₂ ≤ p i₁ t₂ * p i₂ t₁)
    (hf : AntitoneOn f (Set.Iio n)) :
    MonotoneOn (fun t ↦ (∑ i ∈ Finset.range n, p i t * f i) / (∑ i ∈ Finset.range n, p i t)) I := by
  have hw := monotoneOn_sum_mul_of_tail_ge_antitone n
    (fun i t ↦ p i t / ∑ j ∈ Finset.range n, p j t) f I (sum_div_eq_one_eq n p hp_pos)
    (fun {t₁ t₂} ht₁ ht₂ ht k _ ↦ by
      simp only [← Finset.sum_div]
      exact tail_sum_div_le_of_rr2 n p I hp_pos hp_rr2 ht₁ ht₂ ht k) hf
  intro t₁ ht₁ t₂ ht₂ ht
  simpa only [← sum_div_mul_eq] using hw ht₁ ht₂ ht

/-- **Misra–van der Meulen (2003) Lemma 2.2(ii)** (monotone integrand, `RR_2` unnormalized
weights): if `p` is `RR_2` on `{0, ..., n - 1} × I` with positive total weight, then the
normalized expectation of any monotone function on `Set.Iio n` is antitone on `I`. -/
theorem antitoneOn_sum_mul_div_of_rr2_monotone (n : ℕ) (p : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t)
    (hp_rr2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ →
        p i₁ t₁ * p i₂ t₂ ≤ p i₁ t₂ * p i₂ t₁)
    (hf : MonotoneOn f (Set.Iio n)) :
    AntitoneOn (fun t ↦ (∑ i ∈ Finset.range n, p i t * f i) / (∑ i ∈ Finset.range n, p i t)) I := by
  have hw := antitoneOn_sum_mul_of_tail_ge_monotone n
    (fun i t ↦ p i t / ∑ j ∈ Finset.range n, p j t) f I (sum_div_eq_one_eq n p hp_pos)
    (fun {t₁ t₂} ht₁ ht₂ ht k _ ↦ by
      simp only [← Finset.sum_div]
      exact tail_sum_div_le_of_rr2 n p I hp_pos hp_rr2 ht₁ ht₂ ht k) hf
  intro t₁ ht₁ t₂ ht₂ ht
  simpa only [← sum_div_mul_eq] using hw ht₁ ht₂ ht

/-- **Misra–van der Meulen (2003) Lemma 2.2(i)** (antitone integrand, `TP_2` unnormalized
weights): if `p` is `TP_2` on `{0, ..., n - 1} × I` with positive total weight, then the
normalized expectation of any antitone function on `Set.Iio n` is antitone on `I`. -/
theorem antitoneOn_sum_mul_div_of_tp2_antitone (n : ℕ) (p : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ)
    (hp_pos : ∀ t ∈ I, 0 < ∑ i ∈ Finset.range n, p i t)
    (hp_tp2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I → t₁ ≤ t₂ →
        p i₁ t₂ * p i₂ t₁ ≤ p i₁ t₁ * p i₂ t₂)
    (hf : AntitoneOn f (Set.Iio n)) :
    AntitoneOn (fun t ↦ (∑ i ∈ Finset.range n, p i t * f i) / (∑ i ∈ Finset.range n, p i t)) I := by
  have hw := antitoneOn_sum_mul_of_tail_le_antitone n
    (fun i t ↦ p i t / ∑ j ∈ Finset.range n, p j t) f I (sum_div_eq_one_eq n p hp_pos)
    (fun {t₁ t₂} ht₁ ht₂ ht k _ ↦ by
      simp only [← Finset.sum_div]
      exact tail_sum_div_le_of_tp2 n p I hp_pos hp_tp2 ht₁ ht₂ ht k) hf
  intro t₁ ht₁ t₂ ht₂ ht
  simpa only [← sum_div_mul_eq] using hw ht₁ ht₂ ht

end DiscreteStochasticDominance

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `RR_2` witness: `(x, y) ↦ exp (-(x * y))` is reverse regular of order two on
`ℝ × ℝ`. -/
theorem isRR2On_exp_neg_mul : IsRR2On (fun x y : ℝ ↦ Real.exp (-(x * y))) Set.univ Set.univ := by
  have h := isTP2On_comp_antitoneOn_left isTP2On_exp_mul (I' := Set.univ)
    (f := fun x : ℝ ↦ -x) (fun _ _ _ _ h ↦ neg_le_neg h) (Set.mapsTo_univ _ _)
  simpa only [neg_mul] using h

/-- Negative `RR_2` witness: `(x, y) ↦ exp (x * y)` fails `RR_2` on `ℝ × ℝ`. -/
theorem not_isRR2On_exp_mul : ¬ IsRR2On (fun x y : ℝ ↦ Real.exp (x * y)) Set.univ Set.univ := by
  intro h
  have hdet := h.mul_le_mul (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
  norm_num at hdet

/-- Sharpness of stochastic tail dominance: nonnegative equal-sum weights on `Finset.range 3`
paired with a monotone step function need not yield a monotone expectation when a single tail
dominance inequality fails. -/
theorem exists_not_monotoneOn_sum_mul_without_tail_le :
    ∃ (n : ℕ) (w : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (I : Set ℝ),
      (∀ i < n, ∀ t ∈ I, 0 ≤ w i t) ∧
      (∀ ⦃t₁ t₂⦄, t₁ ∈ I → t₂ ∈ I →
        ∑ i ∈ Finset.range n, w i t₁ = ∑ i ∈ Finset.range n, w i t₂) ∧
      MonotoneOn f (Set.Iio n) ∧
      ¬ MonotoneOn (fun t ↦ ∑ i ∈ Finset.range n, w i t * f i) I := by
  let w : ℕ → ℝ → ℝ := fun i t ↦
    if i = 0 then (1 - t) / 2 else if i = 1 then t else if i = 2 then (1 - t) / 2 else 0
  let f : ℕ → ℝ := fun i ↦ if i < 2 then 0 else 1
  refine ⟨3, w, f, Set.Icc (0 : ℝ) 1, ?_, ?_, ?_, ?_⟩
  · intro i _ t ht
    rcases ht with ⟨ht0, ht1⟩
    dsimp [w]
    split_ifs <;> linarith
  · intro t₁ _ t₂ _
    simp [Finset.sum_range_succ, w]
    ring
  · intro i _ j _ hij
    dsimp [f]
    split_ifs <;> first | exact zero_le_one | exact le_rfl | omega
  · intro hmono
    have hle := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, w, f] at hle
    norm_num at hle

end Witnesses

end Convex
