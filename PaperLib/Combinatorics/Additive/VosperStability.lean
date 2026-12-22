module

public import PaperLib.Combinatorics.Additive.Vosper
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.IntervalGapCovering
import PaperLib.Combinatorics.Additive.PollardDifference
import PaperLib.Combinatorics.Additive.SmallDensityDifference
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vosper Stability and Small-Doubling Progression Structure in `ZMod p`

This module proves unconditionally under standard Lean axioms the asymmetric small-doubling
stability theorem of Hamidoune, Serra, and Zémor (2008), Serra and Zémor (2009), and Grynkiewicz
(2013) in prime cyclic groups `ZMod p`, together with base cases and hypothesis-sharpness
obstructions.

## Main results

* `PaperLib.ZMod.exists_ap_cover_of_card_eq_one`: trivial single-element base case
  (`#A = #B = 1`).
* `PaperLib.ZMod.exists_ap_cover_of_card_add_eq_pred`: unconditional `ε = 0` Cauchy–Davenport
  equality case (`#(A + B) ≤ #A + #B - 1`), derived from `ZMod.vosper`.
* `PaperLib.ZMod.not_exists_ap_cover_card_eq_two`: counterexample (`A = {0, 1}`, `B = {0, 10}`
  in `ZMod 23`) showing `#A = #B = 2` fails common-difference progression covering.
* `PaperLib.ZMod.not_exists_ap_cover_card_eq_three`: counterexample (`A = B = {0, 1, 4}` in
  `ZMod 17`) showing `#A = #B = 3` fails length `#(A + B) - #A + 1` progression covering.
* `PaperLib.ZMod.not_exists_ap_cover_without_upper_bound`: counterexample in `ZMod 11` showing
  the upper density bound `#(A + B) ≤ (1 - β) * p` cannot be omitted.
* `PaperLib.ZMod.exists_ap_cover_of_card_add_le`: the asymmetric Vosper stability theorem in
  `ZMod p`, proved unconditionally under standard Lean axioms by combining Hamidoune isoperimetric
  atoms and Pollard's difference bound (`PollardDifference`), small-density Fourier difference
  stability (`SmallDensityDifference`), and cyclic gap covering with asymmetric Lev–Smeliansky
  lifting (`IntervalGapCovering`).

## References

* Y. O. Hamidoune, O. Serra, and G. Zémor, "On the critical pair theory in
  $\mathbb{Z}/p\mathbb{Z}$", *J. Combin. Theory Ser. A* **115** (2008), no. 7, 1194–1204,
  Theorem 1.2.
* O. Serra and G. Zémor, "Large sets with small doubling modulo $p$ are symmetric progressions",
  *Combinatorica* **29** (2009), no. 6, 709–727, Theorem 1.
* D. J. Grynkiewicz, *Structural Additive Theory*, Dev. Math. **30**, Springer, New York, 2013,
  Chapter 11.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open ZMod
open scoped Finset Pointwise

namespace PaperLib.ZMod

section UnconditionalBaseCasesAndSharpness

/-- Base case `#A = #B = 1`: singletons in `ZMod p` (`p` prime) trivially lie in arithmetic
progressions of common step `1 ≠ 0` and index bound `#(A + B) - #A = 0`. -/
theorem exists_ap_cover_of_card_eq_one {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hA : #A = 1) (hB : #B = 1) :
    ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  rcases Finset.card_eq_one.mp hA with ⟨x₀, rfl⟩
  rcases Finset.card_eq_one.mp hB with ⟨y₀, rfl⟩
  refine ⟨x₀, y₀, 1, one_ne_zero, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_singleton] at ha
    exact ⟨0, Nat.zero_le _, by simp [ha]⟩
  · intro b hb
    rw [Finset.mem_singleton] at hb
    exact ⟨0, Nat.zero_le _, by simp [hb]⟩

/-- Unconditional Cauchy–Davenport equality case (`ε = 0`) via `ZMod.vosper`: if `2 ≤ #A`,
`2 ≤ #B`, `#(A + B) ≤ p - 2`, and `#(A + B) ≤ #A + #B - 1`, then `A` and `B` are contained in
arithmetic progressions with the same nonzero common difference `d` and index bounds `#(A + B) - #B`
and `#(A + B) - #A`. -/
theorem exists_ap_cover_of_card_add_eq_pred {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hAB_top : #(A + B) ≤ p - 2) (hAB : #(A + B) ≤ #A + #B - 1) :
    ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #B ∧ a = x₀ + i • d) ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #A ∧ b = y₀ + j • d) := by
  obtain ⟨d, hd, hA_ap, hB_ap⟩ := ZMod.vosper Fact.out hA hB hAB_top hAB
  obtain ⟨x₀, hA_eq⟩ := (ZMod.isArithProgWith_finset_iff Fact.out hd).mp hA_ap
  obtain ⟨y₀, hB_eq⟩ := (ZMod.isArithProgWith_finset_iff Fact.out hd).mp hB_ap
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hAne hBne
  have hAB_ge : #A + #B - 1 ≤ #(A + B) := by
    rcases le_total p (#A + #B - 1) with hmin | hmin
    · rw [min_eq_left hmin] at hcd; omega
    · rwa [min_eq_right hmin] at hcd
  refine ⟨x₀, y₀, d, hd, ?_, ?_⟩
  · intro a ha
    rw [hA_eq, Finset.mem_addArithProg] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact ⟨i, by omega, rfl⟩
  · intro b hb
    rw [hB_eq, Finset.mem_addArithProg] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact ⟨j, by omega, rfl⟩

/-- Sharpness obstruction for `#A = #B = 2`: in `ZMod 23`, the sets `A = {0, 1}` and `B = {0, 10}`
satisfy `#A = #B = 2`, `#(A + B) = 4 ≤ 2 * #A`, and `#(A + B) ≤ (1 - 1 / 2) * 23`, yet admit no
nonzero common difference covering both `A` and `B` within index bound `2 = #(A + B) - #A`. -/
theorem not_exists_ap_cover_card_eq_two :
    let A : Finset (ZMod 23) := {0, 1}
    let B : Finset (ZMod 23) := {0, 10}
    Fact (Nat.Prime 23) ∧ #A = 2 ∧ #B = 2 ∧ #(A + B) ≤ 2 * #A ∧
      (#(A + B) : ℝ) ≤ (1 - 1 / 2 : ℝ) * (23 : ℝ) ∧
      ¬ ∃ (x₀ y₀ d : ZMod 23), d ≠ 0 ∧
        (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
        (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  have hp : Fact (Nat.Prime 23) := ⟨by decide⟩
  refine ⟨hp, by decide, by decide, by decide, ?_, ?_⟩
  · have hc : #( ({0, 1} : Finset (ZMod 23)) + ({0, 10} : Finset (ZMod 23)) ) = 4 := by decide
    rw [hc]
    norm_num
  · have hno :
        ∀ d : ZMod 23, d ≠ 0 →
          ¬ ((∃ i₀ ∈ Finset.range 3, ∃ i₁ ∈ Finset.range 3,
                (1 : ZMod 23) + i₀ • d = i₁ • d) ∧
              (∃ j₀ ∈ Finset.range 3, ∃ j₁ ∈ Finset.range 3,
                (10 : ZMod 23) + j₀ • d = j₁ • d)) := by
      decide
    rintro ⟨x₀, y₀, d, hd, hA_cov, hB_cov⟩
    have hcA : #({0, 1} : Finset (ZMod 23)) = 2 := by decide
    have hcB : #({0, 10} : Finset (ZMod 23)) = 2 := by decide
    have hcAB : #(({0, 1} : Finset (ZMod 23)) + ({0, 10} : Finset (ZMod 23))) = 4 := by decide
    obtain ⟨i₀, hi₀, hx₀⟩ := hA_cov 0 (by decide)
    obtain ⟨i₁, hi₁, hx₁⟩ := hA_cov 1 (by decide)
    obtain ⟨j₀, hj₀, hy₀⟩ := hB_cov 0 (by decide)
    obtain ⟨j₁, hj₁, hy₁⟩ := hB_cov 10 (by decide)
    rw [hcAB, hcA] at hi₀ hi₁
    rw [hcAB, hcB] at hj₀ hj₁
    refine hno d hd ⟨⟨i₀, Finset.mem_range.mpr (by omega), i₁, Finset.mem_range.mpr (by omega),
      ?_⟩, ⟨j₀, Finset.mem_range.mpr (by omega), j₁, Finset.mem_range.mpr (by omega), ?_⟩⟩
    · calc (1 : ZMod 23) + i₀ • d = (x₀ + i₁ • d) + i₀ • d := by rw [← hx₁]
        _ = (x₀ + i₀ • d) + i₁ • d := by ring
        _ = i₁ • d := by rw [← hx₀, zero_add]
    · calc (10 : ZMod 23) + j₀ • d = (y₀ + j₁ • d) + j₀ • d := by rw [← hy₁]
        _ = (y₀ + j₀ • d) + j₁ • d := by ring
        _ = j₁ • d := by rw [← hy₀, zero_add]

/-- Sharpness obstruction for `#A = #B = 3`: in `ZMod 17`, `A = B = {0, 1, 4}` satisfy
`#A = #B = 3`, `#(A + B) = 6 ≤ 2 * #A`, and `#(A + B) ≤ (1 - 1 / 2) * 17`, yet `A` cannot be
covered by any arithmetic progression of length `4` (`i ≤ 3 = #(A + B) - #A`). -/
theorem not_exists_ap_cover_card_eq_three :
    let A : Finset (ZMod 17) := {0, 1, 4}
    Fact (Nat.Prime 17) ∧ #A = 3 ∧ #(A + A) ≤ 2 * #A ∧
      (#(A + A) : ℝ) ≤ (1 - 1 / 2 : ℝ) * (17 : ℝ) ∧
      ¬ ∃ (x₀ d : ZMod 17), d ≠ 0 ∧
        ∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + A) - #A ∧ a = x₀ + i • d := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨hp, by decide, by decide, ?_, ?_⟩
  · have hc : #(({0, 1, 4} : Finset (ZMod 17)) + ({0, 1, 4} : Finset (ZMod 17))) = 6 := by decide
    rw [hc]
    norm_num
  · have hno :
        ∀ d : ZMod 17, d ≠ 0 →
          ¬ ∃ i₀ ∈ Finset.range 4,
              (∃ i₁ ∈ Finset.range 4, (1 : ZMod 17) + i₀ • d = i₁ • d) ∧
              (∃ i₂ ∈ Finset.range 4, (4 : ZMod 17) + i₀ • d = i₂ • d) := by
      decide
    rintro ⟨x₀, d, hd, hA_cov⟩
    have hcA : #({0, 1, 4} : Finset (ZMod 17)) = 3 := by decide
    have hcAA : #(({0, 1, 4} : Finset (ZMod 17)) + ({0, 1, 4} : Finset (ZMod 17))) = 6 := by
      decide
    obtain ⟨i₀, hi₀, hx₀⟩ := hA_cov 0 (by decide)
    obtain ⟨i₁, hi₁, hx₁⟩ := hA_cov 1 (by decide)
    obtain ⟨i₂, hi₂, hx₂⟩ := hA_cov 4 (by decide)
    rw [hcAA, hcA] at hi₀ hi₁ hi₂
    refine hno d hd ⟨i₀, Finset.mem_range.mpr (by omega),
      ⟨i₁, Finset.mem_range.mpr (by omega), ?_⟩,
      ⟨i₂, Finset.mem_range.mpr (by omega), ?_⟩⟩
    · calc (1 : ZMod 17) + i₀ • d = (x₀ + i₁ • d) + i₀ • d := by rw [← hx₁]
        _ = (x₀ + i₀ • d) + i₁ • d := by ring
        _ = i₁ • d := by rw [← hx₀, zero_add]
    · calc (4 : ZMod 17) + i₀ • d = (x₀ + i₂ • d) + i₀ • d := by rw [← hx₂]
        _ = (x₀ + i₀ • d) + i₂ • d := by ring
        _ = i₂ • d := by rw [← hx₀, zero_add]

/-- Sharpness obstruction for the upper density bound `#(A + B) ≤ (1 - β) * p`: in `ZMod 11`,
`A = {0, 1, 2, 4, 7}` and `B = {1, 2, 3, 5, 8}` satisfy `4 ≤ #A`, `#A = #B = 5`, and
`#(A + B) = 10 ≤ 2 * #A`, yet `B` cannot be covered by any arithmetic progression with index
bound `i ≤ #(A + B) - #B = 5`. -/
theorem not_exists_ap_cover_without_upper_bound :
    let A : Finset (ZMod 11) := {0, 1, 2, 4, 7}
    let B : Finset (ZMod 11) := {1, 2, 3, 5, 8}
    Fact (Nat.Prime 11) ∧ 4 ≤ #A ∧ #A = #B ∧ #(A + B) ≤ 2 * #A ∧
      ¬ ∃ (y₀ d : ZMod 11), d ≠ 0 ∧
        ∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨hp, by decide, by decide, by decide, ?_⟩
  have hno :
      ∀ d : ZMod 11, d ≠ 0 →
        ¬ ∃ j₀ ∈ Finset.range 6,
            (∃ j₁ ∈ Finset.range 6, (1 : ZMod 11) + j₀ • d = j₁ • d) ∧
            (∃ j₂ ∈ Finset.range 6, (2 : ZMod 11) + j₀ • d = j₂ • d) ∧
            (∃ j₃ ∈ Finset.range 6, (4 : ZMod 11) + j₀ • d = j₃ • d) ∧
            (∃ j₄ ∈ Finset.range 6, (7 : ZMod 11) + j₀ • d = j₄ • d) := by
    decide
  rintro ⟨y₀, d, hd, hB_cov⟩
  have hcB : #({1, 2, 3, 5, 8} : Finset (ZMod 11)) = 5 := by decide
  have hcAB : #(({0, 1, 2, 4, 7} : Finset (ZMod 11)) + ({1, 2, 3, 5, 8} : Finset (ZMod 11))) ≤
      10 := by decide
  obtain ⟨j₀, hj₀, hy₀⟩ := hB_cov 1 (by decide)
  obtain ⟨j₁, hj₁, hy₁⟩ := hB_cov 2 (by decide)
  obtain ⟨j₂, hj₂, hy₂⟩ := hB_cov 3 (by decide)
  obtain ⟨j₃, hj₃, hy₃⟩ := hB_cov 5 (by decide)
  obtain ⟨j₄, hj₄, hy₄⟩ := hB_cov 8 (by decide)
  refine hno d hd ⟨j₀, Finset.mem_range.mpr (by omega),
    ⟨j₁, Finset.mem_range.mpr (by omega), ?_⟩,
    ⟨j₂, Finset.mem_range.mpr (by omega), ?_⟩,
    ⟨j₃, Finset.mem_range.mpr (by omega), ?_⟩,
    ⟨j₄, Finset.mem_range.mpr (by omega), ?_⟩⟩
  · calc (1 : ZMod 11) + j₀ • d = (2 - 1 : ZMod 11) + j₀ • d := by norm_num
      _ = ((y₀ + j₁ • d) - (y₀ + j₀ • d)) + j₀ • d := by rw [← hy₁, ← hy₀]
      _ = j₁ • d := by ring
  · calc (2 : ZMod 11) + j₀ • d = (3 - 1 : ZMod 11) + j₀ • d := by norm_num
      _ = ((y₀ + j₂ • d) - (y₀ + j₀ • d)) + j₀ • d := by rw [← hy₂, ← hy₀]
      _ = j₂ • d := by ring
  · calc (4 : ZMod 11) + j₀ • d = (5 - 1 : ZMod 11) + j₀ • d := by norm_num
      _ = ((y₀ + j₃ • d) - (y₀ + j₀ • d)) + j₀ • d := by rw [← hy₃, ← hy₀]
      _ = j₃ • d := by ring
  · calc (7 : ZMod 11) + j₀ • d = (8 - 1 : ZMod 11) + j₀ • d := by norm_num
      _ = ((y₀ + j₄ • d) - (y₀ + j₀ • d)) + j₀ • d := by rw [← hy₄, ← hy₀]
      _ = j₄ • d := by ring

end UnconditionalBaseCasesAndSharpness

section AsymmetricVosperStability

private theorem zmod_mul_inv_of_ne_zero {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) :
    d * d⁻¹ = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval_ne : d.val ≠ 0 := fun h ↦ hd ((ZMod.val_eq_zero d).mp h)
  have hcop : Nat.Coprime d.val p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne)
      (ZMod.val_lt d))).symm
  rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]

private theorem exists_ap_cover_of_add_dense_ap {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hU : U.Nonempty) (hV : V.Nonempty)
    {x₀ d : ZMod p} (hd : d ≠ 0) {L_U : ℕ} (hLU_pos : 1 ≤ L_U) (hLU_lt : L_U < p)
    (hU_sub : ∀ u ∈ U, ∃ i : ℕ, i ≤ L_U ∧ u = x₀ + i • d)
    {R : ℕ} (hadd : #(U + V) ≤ #U + #V + R)
    (hR : R + 3 ≤ #U)
    (hno_full : L_U * #(U + V) + (2 * p + 2 * L_U) * (L_U + 1 - #U) < L_U * p) :
    ∃ (y₀ : ZMod p) (L_V : ℕ), 1 ≤ L_V ∧ L_V + L_U ≤ p ∧
      (∀ v ∈ V, ∃ j : ℕ, j < L_V ∧ v = y₀ + j • d) ∧
      L_U * L_V ≤ L_U * (#V + R + 1) + (2 * L_V + 2 * L_U) * (L_U + 1 - #U) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd_mul_inv : d * d⁻¹ = 1 := zmod_mul_inv_of_ne_zero hd
  have hd_inv_mul : d⁻¹ * d = 1 := by rw [mul_comm, hd_mul_inv]
  have hmul_inv_inj : Function.Injective (d⁻¹ * ·) := fun a b hab ↦ by
    have h := congrArg (d * ·) hab
    simpa only [← mul_assoc, hd_mul_inv, one_mul] using h
  let fU : ZMod p → ZMod p := fun u ↦ d⁻¹ * (u - x₀)
  have hfU_inj : Function.Injective fU := fun a b hab ↦
    sub_left_injective (hmul_inv_inj hab)
  let U₁ : Finset (ZMod p) := U.image fU
  have hU₁_ne : U₁.Nonempty := hU.image fU
  have hU₁_val_le : ∀ u₁ ∈ U₁, u₁.val ≤ L_U := by
    intro u₁ hu₁
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨i, hi, rfl⟩ := hU_sub u hu
    have hf : fU (x₀ + i • d) = (i : ZMod p) := by
      simp only [fU, add_sub_cancel_left, nsmul_eq_mul]
      calc d⁻¹ * ((i : ZMod p) * d) = (i : ZMod p) * (d⁻¹ * d) := by ring
        _ = (i : ZMod p) := by rw [hd_inv_mul, mul_one]
    rw [hf, ZMod.val_natCast_of_lt (lt_of_le_of_lt hi hLU_lt)]
    exact hi
  let m₀ : ℕ := (U₁.image ZMod.val).min' (hU₁_ne.image ZMod.val)
  have hm₀_mem : m₀ ∈ U₁.image ZMod.val := Finset.min'_mem _ _
  have hm₀_le : ∀ u₁ ∈ U₁, m₀ ≤ u₁.val := fun u₁ hu₁ ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem ZMod.val hu₁)
  let U' : Finset (ZMod p) := U₁.image (fun x ↦ x - (m₀ : ZMod p))
  let V' : Finset (ZMod p) := V.image (d⁻¹ * ·)
  have hU'_0 : (0 : ZMod p) ∈ U' := by
    obtain ⟨u₀, hu₀, hu₀_val⟩ := Finset.mem_image.mp hm₀_mem
    refine Finset.mem_image.mpr ⟨u₀, hu₀, ?_⟩
    rw [← hu₀_val, ZMod.natCast_zmod_val, sub_self]
  have hV'_ne : V'.Nonempty := hV.image _
  have hU'_card : #U' = #U := by
    rw [Finset.card_image_of_injective _ (sub_left_injective),
      Finset.card_image_of_injective _ hfU_inj]
  have hV'_card : #V' = #V := Finset.card_image_of_injective _ hmul_inv_inj
  have hUV'_eq : U' + V' = (U + V).image (fun w ↦ d⁻¹ * (w - x₀) - (m₀ : ZMod p)) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, U', U₁, V', fU]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨u + v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
      ring
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      refine ⟨d⁻¹ * (u - x₀) - (m₀ : ZMod p), ⟨d⁻¹ * (u - x₀), ⟨u, hu, rfl⟩, rfl⟩,
        d⁻¹ * v, ⟨v, hv, rfl⟩, ?_⟩
      ring
  have hUV'_card : #(U' + V') = #(U + V) := by
    rw [hUV'_eq]
    refine Finset.card_image_of_injective _ fun a b hab ↦ ?_
    exact sub_left_injective (hmul_inv_inj (sub_left_injective hab))
  have hU'_sub : ∀ u' ∈ U', ∃ i : ℕ, i ≤ L_U ∧ u' = (i : ZMod p) := by
    intro u' hu'
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu'
    have hle₁ : m₀ ≤ u₁.val := hm₀_le u₁ hu₁
    have hle₂ : u₁.val ≤ L_U := hU₁_val_le u₁ hu₁
    refine ⟨u₁.val - m₀, by omega, ?_⟩
    rw [Nat.cast_sub hle₁, ZMod.natCast_zmod_val]
  obtain ⟨y₀', L_V, hLV_pos, hLV_sum, hV'_cov, hbound⟩ :=
    exists_interval_cover_of_add_dense_interval hU'_0 hV'_ne hLU_pos hLU_lt hU'_sub
      (by rwa [hUV'_card, hU'_card, hV'_card])
      (by rwa [hU'_card])
      (by rwa [hUV'_card, hU'_card])
  rw [hU'_card, hV'_card] at hbound
  refine ⟨d * y₀', L_V, hLV_pos, hLV_sum, ?_, hbound⟩
  intro v hv
  obtain ⟨j, hj, hv'⟩ := hV'_cov (d⁻¹ * v) (Finset.mem_image_of_mem _ hv)
  refine ⟨j, hj, ?_⟩
  have hmul := congrArg (d * ·) hv'
  simp only [← mul_assoc, hd_mul_inv, one_mul, mul_add] at hmul
  rw [hmul, nsmul_eq_mul, mul_comm (j : ZMod p) d]

private theorem neg_add_neg_finset {p : ℕ} (A B : Finset (ZMod p)) :
    (-A) + (-B) = -(A + B) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_neg]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by abel⟩

private theorem exists_ap_cover_neg {p : ℕ} {A B : Finset (ZMod p)}
    (h : ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ -A, ∃ i : ℕ, i ≤ #((-A) + (-B)) - #(-A) ∧ a = x₀ + i • d) ∧
      (∀ b ∈ -B, ∃ j : ℕ, j ≤ #((-A) + (-B)) - #(-B) ∧ b = y₀ + j • d)) :
    ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  have hcAB : #((-A) + (-B)) = #(A + B) := by rw [neg_add_neg_finset, Finset.card_neg]
  obtain ⟨x₀, y₀, d, hd, hA_cov, hB_cov⟩ := h
  rw [hcAB, Finset.card_neg] at hA_cov
  rw [hcAB, Finset.card_neg] at hB_cov
  refine ⟨-x₀, -y₀, -d, neg_ne_zero.mpr hd, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, hEq⟩ := hA_cov (-a) (Finset.neg_mem_neg ha)
    refine ⟨i, hi, ?_⟩
    calc a = -(-a) := (neg_neg a).symm
      _ = -(x₀ + i • d) := by rw [hEq]
      _ = -x₀ + i • (-d) := by rw [neg_add, smul_neg]
  · intro b hb
    obtain ⟨j, hj, hEq⟩ := hB_cov (-b) (Finset.neg_mem_neg hb)
    refine ⟨j, hj, ?_⟩
    calc b = -(-b) := (neg_neg b).symm
      _ = -(y₀ + j • d) := by rw [hEq]
      _ = -y₀ + j • (-d) := by rw [neg_add, smul_neg]

private theorem card_le_of_ap_cover_lt {p : ℕ} {V : Finset (ZMod p)} {y₀ d : ZMod p} {L : ℕ}
    (hcov : ∀ v ∈ V, ∃ j : ℕ, j < L ∧ v = y₀ + j • d) : #V ≤ L := by
  have hsub : V ⊆ (Finset.range L).image (fun j ↦ y₀ + j • d) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hcov v hv
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  calc #V ≤ #((Finset.range L).image (fun j ↦ y₀ + j • d)) := Finset.card_le_card hsub
    _ ≤ #(Finset.range L) := Finset.card_image_le
    _ = L := Finset.card_range L

private theorem card_sub_self_ge_two_mul_pred {p : ℕ} [Fact p.Prime] {U : Finset (ZMod p)}
    (hU : U.Nonempty) (hD_lt : #(U - U) < p) : 2 * #U - 1 ≤ #(U - U) := by
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hU hU.neg
  rw [← sub_eq_add_neg, Finset.card_neg] at hcd
  rcases le_total p (#U + #U - 1) with hle | hle
  · rw [min_eq_left hle] at hcd; omega
  · rw [min_eq_right hle] at hcd; omega

private theorem exists_ap_cover_of_one_hundredth {p : ℕ} [Fact p.Prime]
    {H : Finset (ZMod p)} (hH_lo : 100 ≤ #H) (hH_hi : 50 * #H ≤ p)
    (hdiff : (#(H - H) : ℝ) ≤ (2 + 1 / 100 : ℝ) * (#H : ℝ)) :
    ∃ (x₀ d : ZMod p), d ≠ 0 ∧
      ∀ h ∈ H, ∃ i : ℕ, i ≤ #(H - H) - #H ∧ h = x₀ + i • d := by
  have hH_r : (100 : ℝ) ≤ (#H : ℝ) := by exact_mod_cast hH_lo
  have hp_r : 50 * (#H : ℝ) ≤ (p : ℝ) := by exact_mod_cast hH_hi
  exact exists_ap_cover_of_small_density_sub_self (K := 2 + 1 / 100) (γ := 69 / 100)
    (by norm_num) (by norm_num) (by omega) (by omega) hdiff
    (by linarith) (by linarith) (by linarith)

/-- Small-density regime (`50 * #A ≤ p`): apply Pollard's difference bound directly to `(B, A)`,
cover `B` via Fourier small-density difference stability, lift to `A` via greedy gap covering, and
conclude via asymmetric Lev–Smeliansky lifting. -/
private theorem exists_ap_cover_regime_small {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} {β ε : ℝ} {R : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε_def : ε = β ^ 4 / (10 : ℝ) ^ 16)
    (hk_lo : 10000 ≤ #A) (hAB : #A = #B)
    (hεk : (1 : ℝ) ≤ ε * (#A : ℝ))
    (hAB_add : (#(A + B) : ℝ) ≤ (2 + ε) * (#A : ℝ))
    (hAB_top : (#(A + B) : ℝ) ≤ (1 - β) * (p : ℝ))
    (hR_add : #(A + B) ≤ #A + #B + R)
    (hR_le : (R : ℝ) ≤ ε * (#A : ℝ))
    (hsmall : 50 * #A ≤ p) :
    ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  set k : ℕ := #A
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hk_r : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hβ_pow2 : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
  have hβ_pow4_2 : β ^ 4 ≤ β ^ 2 := by nlinarith only [hβ0, hβ1, hβ_pow2]
  have hβ_pow : β ^ 4 ≤ β := le_trans hβ_pow4_2 hβ_pow2
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_lt : ε ≤ β / (10 : ℝ) ^ 16 := by
    rw [hε_def]; exact div_le_div_of_nonneg_right hβ_pow (by positivity)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBA_eq : B + A = A + B := add_comm B A
  have hBA_lt : #(B + A) < p := by
    rw [hBA_eq]
    have hlt : (#(A + B) : ℝ) < (p : ℝ) := by nlinarith only [hAB_top, hβ0, hp_pos]
    exact_mod_cast hlt
  have hR_small : 4 * R ≤ #A := by
    have : (4 * R : ℝ) ≤ (k : ℝ) := by nlinarith only [hR_le, hε_lt, hβ0, hβ1, hk_r]
    exact_mod_cast this
  have hD_le : #(B - B) ≤ 2 * #(B + A) :=
    card_sub_self_le_two_mul_card_add hB_ne hA_ne (by rw [hBA_eq, ← hAB]; omega)
      hBA_lt (le_of_eq hAB.symm) hR_small (by omega)
  have hBA_le_3k : #(B + A) ≤ 3 * k := by
    rw [hBA_eq]
    have : (#(A + B) : ℝ) ≤ 3 * (k : ℝ) := by nlinarith only [hAB_add, hε_lt, hβ1, hk_r]
    exact_mod_cast this
  have hwrap : 2 * #(B + A) + #(B - B) ≤ 2 * p := by omega
  have hD_poll :=
    card_sub_self_le_of_card_add_le (R := R) hB_ne hA_ne
      (by rw [hBA_eq, ← hAB]; omega) hwrap hD_le
  rw [← hAB] at hD_poll
  have hR1 : (R : ℝ) + 1 ≤ 2 * ε * (k : ℝ) := by linarith only [hR_le, hεk]
  have hsqrt : Real.sqrt (((R : ℝ) + 1) * (k : ℝ)) ≤ β / (10 : ℝ) ^ 7 * (k : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : 2 * ε ≤ β ^ 2 / (10 : ℝ) ^ 14 := by
      rw [hε_def]
      linarith only [hβ_pow4_2, sq_nonneg β]
    have h2 : ((R : ℝ) + 1) * (k : ℝ) ≤ (2 * ε) * (k : ℝ) ^ 2 := by
      nlinarith only [hR1, hk_r]
    have hsq : (β / (10 : ℝ) ^ 7 * (k : ℝ)) ^ 2 = (β ^ 2 / (10 : ℝ) ^ 14) * (k : ℝ) ^ 2 := by
      ring
    rw [hsq]
    nlinarith only [h1, h2, sq_nonneg (k : ℝ)]
  have hD_beta : (#(B - B) : ℝ) ≤ (2 + β / 1000) * (k : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * ε * (k : ℝ) := by linarith only [hεk]
    have hεk_le : ε * (k : ℝ) ≤ β / (10 : ℝ) ^ 16 * (k : ℝ) := by
      nlinarith only [hε_lt, hk_r]
    nlinarith only [hD_poll, hsqrt, hR1, h4, hεk_le, hβ0, hk_r]
  have hD_100 : (#(B - B) : ℝ) ≤ (2 + 1 / 100 : ℝ) * (#B : ℝ) := by
    rw [← hAB]; nlinarith only [hD_beta, hβ1, hk_r]
  obtain ⟨y₀, d, hd, hB_cov⟩ :=
    exists_ap_cover_of_one_hundredth (by omega) (by omega) hD_100
  set L_B : ℕ := #(B - B) - #B
  have hD_lt : #(B - B) < p := by
    have hp50 : 50 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsmall
    have : (#(B - B) : ℝ) < (p : ℝ) := by nlinarith only [hD_beta, hβ1, hp50, hk_r]
    exact_mod_cast this
  have hD_ge : 2 * k - 1 ≤ #(B - B) := by
    have := card_sub_self_ge_two_mul_pred hB_ne hD_lt
    omega
  have hLB_ge : k - 1 ≤ L_B := by omega
  have hLB_pos : 1 ≤ L_B := by omega
  have hLB_lt : L_B < p := by omega
  have hLB_r : (L_B : ℝ) ≤ (1 + β / 1000) * (k : ℝ) := by
    have hcast : (L_B : ℝ) = (#(B - B) : ℝ) - (k : ℝ) := by
      have : k ≤ #(B - B) := by omega
      simp only [L_B, ← hAB, Nat.cast_sub this]
    linarith only [hcast, hD_beta]
  have hEB_r : ((L_B + 1 - #B : ℕ) : ℝ) ≤ (β / 500) * (k : ℝ) := by
    have hle : #B ≤ L_B + 1 := by omega
    have hcast : ((L_B + 1 - #B : ℕ) : ℝ) = (L_B : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, ← hAB]
    nlinarith only [hcast, hLB_r, hεk, hε_lt, hβ0, hk_r]
  have hk_le_LB : (k : ℝ) ≤ (5 / 4 : ℝ) * (L_B : ℝ) := by
    have h1 : (k : ℝ) - 1 ≤ (L_B : ℝ) := by
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ (L_B : ℝ) := Nat.cast_le.mpr hLB_ge
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
      exact hcast
    linarith only [h1, hk_r]
  have hEB_LB : ((L_B + 1 - #B : ℕ) : ℝ) ≤ (β / 400) * (L_B : ℝ) := by
    nlinarith only [hEB_r, hk_le_LB, hβ0]
  have hno_full : L_B * #(B + A) + (2 * p + 2 * L_B) * (L_B + 1 - #B) < L_B * p := by
    have hreal :
        (L_B : ℝ) * (#(B + A) : ℝ) +
          (2 * (p : ℝ) + 2 * (L_B : ℝ)) * ((L_B + 1 - #B : ℕ) : ℝ) < (L_B : ℝ) * (p : ℝ) := by
      have hp50 : 50 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsmall
      have hBA_r : (#(B + A) : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hBA_le_3k
      have hLB_p : (L_B : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hLB_lt
      have hLB_pos_r : (0 : ℝ) < (L_B : ℝ) := Nat.cast_pos.mpr hLB_pos
      have hEB_nn : (0 : ℝ) ≤ ((L_B + 1 - #B : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (L_B : ℝ) * (#(B + A) : ℝ) ≤ (3 / 50 : ℝ) * ((L_B : ℝ) * (p : ℝ)) := by
        nlinarith only [hBA_r, hp50, hLB_pos_r]
      have hEB_LB1 : ((L_B + 1 - #B : ℕ) : ℝ) ≤ (1 / 400 : ℝ) * (L_B : ℝ) := by
        nlinarith only [hEB_LB, hβ1, hLB_pos_r]
      have h2 : (2 * (p : ℝ) + 2 * (L_B : ℝ)) * ((L_B + 1 - #B : ℕ) : ℝ) ≤
          (1 / 100 : ℝ) * ((L_B : ℝ) * (p : ℝ)) := by
        nlinarith only [hEB_LB1, hLB_p, hLB_pos_r, hEB_nn, hp_pos]
      nlinarith only [h1, h2, hLB_pos_r, hp_pos]
    exact_mod_cast hreal
  obtain ⟨x₀, L_A, hLA_pos, _hLA_sum, hA_cov, hLA_bound⟩ :=
    exists_ap_cover_of_add_dense_ap (R := R) hB_ne hA_ne hd hLB_pos hLB_lt hB_cov
      (by rw [hBA_eq, ← hAB]; omega) (by omega) hno_full
  have hLA_r : (L_A : ℝ) ≤ (1 + β / 50) * (k : ℝ) := by
    have hbr : (L_B : ℝ) * (L_A : ℝ) ≤
        (L_B : ℝ) * ((k : ℝ) + (R : ℝ) + 1) +
          (2 * (L_A : ℝ) + 2 * (L_B : ℝ)) * ((L_B + 1 - #B : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hLA_bound
      push_cast at this
      linarith only [this]
    have hLB_pos_r : (0 : ℝ) < (L_B : ℝ) := Nat.cast_pos.mpr hLB_pos
    have hLA_nn : (0 : ℝ) ≤ (L_A : ℝ) := Nat.cast_nonneg L_A
    have h1 : 2 * (L_A : ℝ) * ((L_B + 1 - #B : ℕ) : ℝ) ≤
        (L_B : ℝ) * ((β / 200) * (L_A : ℝ)) := by
      nlinarith only [hEB_LB, hLA_nn]
    have h2 : 2 * (L_B : ℝ) * ((L_B + 1 - #B : ℕ) : ℝ) ≤
        (L_B : ℝ) * ((β / 250) * (k : ℝ)) := by
      nlinarith only [hEB_r, hLB_pos_r]
    have h3 : (L_B : ℝ) * ((R : ℝ) + 1) ≤ (L_B : ℝ) * ((β / 500) * (k : ℝ)) := by
      have hR1_β : (R : ℝ) + 1 ≤ (β / 500) * (k : ℝ) := by
        nlinarith only [hR1, hε_lt, hβ0, hk_r]
      nlinarith only [hR1_β, hLB_pos_r]
    have hstep : (L_B : ℝ) * ((1 - β / 200) * (L_A : ℝ)) ≤
        (L_B : ℝ) * ((1 + β / 100) * (k : ℝ)) := by
      nlinarith only [hbr, h1, h2, h3, hLB_pos_r, hβ0, hk_r]
    have hstep' : (1 - β / 200) * (L_A : ℝ) ≤ (1 + β / 100) * (k : ℝ) :=
      le_of_mul_le_mul_left hstep hLB_pos_r
    have hcoef : (1 + β / 100) ≤ (1 - β / 200) * (1 + β / 50) := by nlinarith only [hβ0, hβ1]
    have hmul : (1 - β / 200) * (L_A : ℝ) ≤ (1 - β / 200) * ((1 + β / 50) * (k : ℝ)) := by
      nlinarith only [hstep', hcoef, hk_r]
    exact le_of_mul_le_mul_left hmul (by linarith only [hβ1])
  have hsum_lt : (L_A - 1) + L_B < p := by
    have hreal : ((L_A - 1 : ℕ) : ℝ) + (L_B : ℝ) < (p : ℝ) := by
      have hp50 : 50 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsmall
      have h1 : ((L_A - 1 : ℕ) : ℝ) ≤ (L_A : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith only [h1, hLA_r, hLB_r, hβ1, hk_r, hp50]
    exact_mod_cast hreal
  have hε_small : ε ≤ 1 / 4 := by nlinarith only [hε_lt, hβ1]
  have hA_cov' : ∀ a ∈ A, ∃ i : ℕ, i ≤ L_A - 1 ∧ a = x₀ + i • d := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := hA_cov a ha
    exact ⟨i, by omega, rfl⟩
  exact exists_ap_cover_of_half_circle_cover (by omega) hAB
    (by nlinarith only [hAB_add, hε_small, hk_r]) hd hsum_lt hA_cov' hB_cov

/-- Large-density regime (`p < 50 * #A`) after normalizing the atom sign to `B`: bound `#H` from
translate overlap, apply Pollard's difference bound and Fourier stability to `H`, lift the
progression cover from `H` to `B` and from `B` to `A` via greedy gap covering, and finish by
asymmetric Lev–Smeliansky lifting. -/
private theorem exists_ap_cover_of_atom {p : ℕ} [Fact p.Prime]
    {A B H : Finset (ZMod p)} {β γ ε : ℝ} {m R : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ_def : γ = β ^ 2 / (10 : ℝ) ^ 8)
    (hε_def : ε = γ * β ^ 2 / (10 : ℝ) ^ 8)
    (hk_lo : 10000 ≤ #A) (hAB : #A = #B)
    (hεk : (1 : ℝ) ≤ ε * (#A : ℝ))
    (hAB_add : (#(A + B) : ℝ) ≤ (2 + ε) * (#A : ℝ))
    (hAB_top : (#(A + B) : ℝ) ≤ (1 - β) * (p : ℝ))
    (h2k_le_p : 2 * #A ≤ p)
    (h2k_top : 2 * (#A : ℝ) - 1 ≤ (1 - β) * (p : ℝ))
    (hR_add : #(A + B) ≤ #A + #B + R)
    (hR_le : (R : ℝ) ≤ ε * (#A : ℝ))
    (hlarge : p < 50 * #A)
    (hm_lo : 1000 ≤ m)
    (hm_ge : (γ / 2) * (#A : ℝ) ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ γ * (#A : ℝ))
    (hH_ge : m ≤ #H)
    (hHB_top : #(H + B) ≤ p - m)
    (hHB_add : #(H + B) ≤ #H + #B + R)
    (hH_inter : ∀ x : ZMod p, x ≠ 0 → #(H ∩ (x +ᵥ H)) ≤ m + R) :
    ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  set k : ℕ := #A
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hk_r : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hγ_pos : 0 < γ := by rw [hγ_def]; positivity
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hβ_pow2 : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
  have hβ_pow4 : β ^ 4 ≤ β := by
    have h42 : β ^ 4 ≤ β ^ 2 := by nlinarith only [hβ0, hβ1, hβ_pow2]
    exact le_trans h42 hβ_pow2
  have hε_eq : ε = β ^ 4 / (10 : ℝ) ^ 16 := by rw [hε_def, hγ_def]; ring
  have hε_le_γ : ε ≤ γ := by rw [hε_def]; nlinarith only [hγ_pos, hβ0, hβ1, hβ_pow2]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hH_lo : 1000 ≤ #H := le_trans hm_lo hH_ge
  have hH_r : (1000 : ℝ) ≤ (#H : ℝ) := by exact_mod_cast hH_lo
  -- Step 1: Upper bound `#H ≤ (β / 500) * k` from translate-overlap double counting.
  have hH_upper : (#H : ℝ) ≤ (β / 500) * (k : ℝ) := by
    have hdc := card_mul_pred_le_of_inter_vadd_le hH_ne hH_inter
    have hHH_le_p : #(H - H) ≤ p := by
      calc #(H - H) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
        _ = p := ZMod.card p
    have hmul_nat : #H * (#H - 1) ≤ (m + R) * p :=
      le_trans hdc (Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hHH_le_p))
    have hmul_r : (#H : ℝ) * ((#H : ℝ) - 1) ≤ ((m : ℝ) + (R : ℝ)) * (p : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hmul_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #H), Nat.cast_one,
        Nat.cast_mul, Nat.cast_add] at hcast
      exact hcast
    have hp_lt_r : (p : ℝ) < 50 * (k : ℝ) := by exact_mod_cast hlarge
    have hsq : (#H : ℝ) ^ 2 ≤ ((β / 500) * (k : ℝ)) ^ 2 := by
      have h1 : (1 / 2 : ℝ) * (#H : ℝ) ^ 2 ≤ (#H : ℝ) * ((#H : ℝ) - 1) := by
        nlinarith only [hH_r]
      have hmR : (m : ℝ) + (R : ℝ) ≤ 2 * γ * (k : ℝ) := by
        nlinarith only [hm_le, hR_le, hε_le_γ, hk_r]
      have h2 : ((m : ℝ) + (R : ℝ)) * (p : ℝ) ≤ 100 * γ * (k : ℝ) ^ 2 := by
        nlinarith only [hmR, hp_lt_r, hp_pos, hγ_pos, hk_r]
      have h3 : 200 * γ ≤ (β / 500) ^ 2 := by rw [hγ_def]; linarith
      nlinarith only [h1, hmul_r, h2, h3, sq_nonneg (k : ℝ)]
    have hRHS_nn : (0 : ℝ) ≤ (β / 500) * (k : ℝ) := by positivity
    nlinarith only [hsq, hH_r, hRHS_nn]
  have hH_le_B : #H ≤ #B := by
    have : (#H : ℝ) ≤ (k : ℝ) := by nlinarith only [hH_upper, hβ1, hk_r]
    have : #H ≤ k := by exact_mod_cast this
    omega
  have hH_hi : 50 * #H ≤ p := by
    have h2k_r : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2k_le_p
    have : 50 * (#H : ℝ) ≤ (p : ℝ) := by nlinarith only [hH_upper, hβ1, h2k_r, hk_r]
    exact_mod_cast this
  -- Step 2: Pollard difference bound on `(H, B)`.
  have hHB_lt : #(H + B) < p := by omega
  have hR_small : 4 * R ≤ #B := by
    have : (4 * R : ℝ) ≤ (k : ℝ) := by
      rw [hε_eq] at hR_le; nlinarith only [hR_le, hβ_pow4, hβ1, hk_r]
    have : 4 * R ≤ k := by exact_mod_cast this
    omega
  have hD_le : #(H - H) ≤ 2 * #(H + B) :=
    card_sub_self_le_two_mul_card_add hH_ne hB_ne hHB_add hHB_lt hH_le_B hR_small (by omega)
  have hwrap : 2 * #(H + B) + #(H - H) ≤ 2 * p := by
    have hconv := card_sq_add_card_sub_self_mul_le hB_ne hHB_lt
    have hHB_r : (#(H + B) : ℝ) ≤ (101 / 100 : ℝ) * (k : ℝ) := by
      have hcast : (#(H + B) : ℝ) ≤ (#H : ℝ) + (k : ℝ) + (R : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hHB_add
        push_cast at this
        linarith only [this, show (#B : ℝ) = (k : ℝ) by exact_mod_cast hAB.symm]
      rw [hε_eq] at hR_le
      nlinarith only [hcast, hH_upper, hR_le, hβ_pow4, hβ1, hk_r]
    have hD_r : (#(H - H) : ℝ) ≤ (103 / 100 : ℝ) * (k : ℝ) := by
      have hconv_r : (#(H - H) : ℝ) * ((k : ℝ) - 1) ≤ (#(H + B) : ℝ) ^ 2 := by
        have hnat : #(H - H) * (#B - 1) ≤ #(H + B) ^ 2 := by omega
        have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #B), Nat.cast_one, Nat.cast_pow,
          ← hAB] at hcast
        exact hcast
      have hsq_HB : (#(H + B) : ℝ) ^ 2 ≤ (101 / 100 : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
        nlinarith only [hHB_r, hk_r, Nat.cast_nonneg (α := ℝ) #(H + B)]
      have hkm1 : (9999 / 10000 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hk_r]
      have hmul_D : (#(H - H) : ℝ) * ((9999 / 10000 : ℝ) * (k : ℝ)) ≤
          (101 / 100 : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
        nlinarith only [hconv_r, hsq_HB, hkm1, Nat.cast_nonneg (α := ℝ) #(H - H)]
      nlinarith only [hmul_D, hk_r]
    have h2k_r : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2k_le_p
    have htot : 2 * (#(H + B) : ℝ) + (#(H - H) : ℝ) ≤ 2 * (p : ℝ) := by
      nlinarith only [hHB_r, hD_r, h2k_r, hk_r]
    exact_mod_cast htot
  have hD_poll :=
    card_sub_self_le_of_card_add_le (R := R) hH_ne hB_ne hHB_add hwrap hD_le
  have hR1 : (R : ℝ) + 1 ≤ 2 * ε * (k : ℝ) := by linarith only [hR_le, hεk]
  have hk_le_H : γ * (k : ℝ) ≤ 2 * (#H : ℝ) := by
    have hm_H : (m : ℝ) ≤ (#H : ℝ) := Nat.cast_le.mpr hH_ge
    linarith only [hm_ge, hm_H]
  have hR1_H : (R : ℝ) + 1 ≤ (4 * β ^ 2 / (10 : ℝ) ^ 8) * (#H : ℝ) := by
    have h1 : (R : ℝ) + 1 ≤ 2 * (β ^ 2 / (10 : ℝ) ^ 8) * (γ * (k : ℝ)) := by
      rw [hε_def] at hR1; linarith only [hR1]
    nlinarith only [h1, hk_le_H, sq_nonneg β]
  have h1_H : (1 : ℝ) ≤ (2 * β ^ 2 / (10 : ℝ) ^ 8) * (#H : ℝ) := by
    have h1 : (1 : ℝ) ≤ (β ^ 2 / (10 : ℝ) ^ 8) * (γ * (k : ℝ)) := by
      rw [hε_def] at hεk; linarith only [hεk]
    nlinarith only [h1, hk_le_H, sq_nonneg β]
  have hsqrt : Real.sqrt (((R : ℝ) + 1) * (#H : ℝ)) ≤ (2 * β / (10 : ℝ) ^ 4) * (#H : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq_eq : ((2 * β / (10 : ℝ) ^ 4) * (#H : ℝ)) ^ 2 =
        (4 * β ^ 2 / (10 : ℝ) ^ 8) * (#H : ℝ) ^ 2 := by ring
    rw [hsq_eq]
    nlinarith only [hR1_H, hH_r]
  have hD_beta : (#(H - H) : ℝ) ≤ (2 + β / 1000) * (#H : ℝ) := by
    nlinarith only [hD_poll, hsqrt, hR1_H, h1_H, hβ0, hβ1, hβ_pow2, hH_r]
  have hD_100 : (#(H - H) : ℝ) ≤ (2 + 1 / 100 : ℝ) * (#H : ℝ) := by
    nlinarith only [hD_beta, hβ1, hH_r]
  -- Step 3: Cover `H` by a short progression via small-density Fourier stability.
  obtain ⟨z₀, d, hd, hH_cov⟩ :=
    exists_ap_cover_of_one_hundredth (by omega) hH_hi hD_100
  set L_H : ℕ := #(H - H) - #H
  have hHH_lt : #(H - H) < p := by
    have h50 : 50 * (#H : ℝ) ≤ (p : ℝ) := by exact_mod_cast hH_hi
    have : (#(H - H) : ℝ) < (p : ℝ) := by nlinarith only [hD_100, h50, hH_r]
    exact_mod_cast this
  have hHH_ge : 2 * #H - 1 ≤ #(H - H) := card_sub_self_ge_two_mul_pred hH_ne hHH_lt
  have hLH_ge : #H - 1 ≤ L_H := by omega
  have hLH_pos : 1 ≤ L_H := by omega
  have hLH_lt : L_H < p := by omega
  have hLH_r : (L_H : ℝ) ≤ (1 + β / 1000) * (#H : ℝ) := by
    have hle : #H ≤ #(H - H) := by omega
    have hcast : (L_H : ℝ) = (#(H - H) : ℝ) - (#H : ℝ) := Nat.cast_sub hle
    linarith only [hcast, hD_beta]
  have hEH_r : ((L_H + 1 - #H : ℕ) : ℝ) ≤ (β / 500) * (#H : ℝ) := by
    have hle : #H ≤ L_H + 1 := by omega
    have hcast : ((L_H + 1 - #H : ℕ) : ℝ) = (L_H : ℝ) + 1 - (#H : ℝ) := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    nlinarith only [hcast, hLH_r, h1_H, hβ_pow2, hβ0, hH_r]
  have hH_le_LH : (#H : ℝ) ≤ (5 / 4 : ℝ) * (L_H : ℝ) := by
    have h1 : (#H : ℝ) - 1 ≤ (L_H : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hLH_ge
      rw [Nat.cast_sub (by omega : 1 ≤ #H), Nat.cast_one] at hcast
      exact hcast
    linarith only [h1, hH_r]
  have hEH_LH : ((L_H + 1 - #H : ℕ) : ℝ) ≤ (β / 400) * (L_H : ℝ) := by
    nlinarith only [hEH_r, hH_le_LH, hβ0]
  -- Step 4: Lift the progression cover from `H` to `B`.
  have hR3_H : R + 3 ≤ #H := by
    have : (R : ℝ) + 3 ≤ (#H : ℝ) := by nlinarith only [hR1_H, h1_H, hβ_pow2, hβ1, hH_r]
    exact_mod_cast this
  have hno_full_HB : L_H * #(H + B) + (2 * p + 2 * L_H) * (L_H + 1 - #H) < L_H * p := by
    have hreal : (L_H : ℝ) * (#(H + B) : ℝ) +
        (2 * (p : ℝ) + 2 * (L_H : ℝ)) * ((L_H + 1 - #H : ℕ) : ℝ) < (L_H : ℝ) * (p : ℝ) := by
      have hHB_r : (#(H + B) : ℝ) ≤ (101 / 100 : ℝ) * (k : ℝ) := by
        have hcast : (#(H + B) : ℝ) ≤ (#H : ℝ) + (k : ℝ) + (R : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hHB_add
          push_cast at this
          linarith only [this, show (#B : ℝ) = (k : ℝ) by exact_mod_cast hAB.symm]
        rw [hε_eq] at hR_le
        nlinarith only [hcast, hH_upper, hR_le, hβ_pow4, hβ1, hk_r]
      have h2k_r : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2k_le_p
      have hLH_p : (L_H : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hLH_lt
      have hLH_pos_r : (0 : ℝ) < (L_H : ℝ) := Nat.cast_pos.mpr hLH_pos
      have hEH_nn : (0 : ℝ) ≤ ((L_H + 1 - #H : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (L_H : ℝ) * (#(H + B) : ℝ) ≤ (101 / 200 : ℝ) * ((L_H : ℝ) * (p : ℝ)) := by
        nlinarith only [hHB_r, h2k_r, hLH_pos_r]
      have hEH_LH1 : ((L_H + 1 - #H : ℕ) : ℝ) ≤ (1 / 400 : ℝ) * (L_H : ℝ) := by
        nlinarith only [hEH_LH, hβ1, hLH_pos_r]
      have h2 : (2 * (p : ℝ) + 2 * (L_H : ℝ)) * ((L_H + 1 - #H : ℕ) : ℝ) ≤
          (1 / 100 : ℝ) * ((L_H : ℝ) * (p : ℝ)) := by
        nlinarith only [hEH_LH1, hLH_p, hLH_pos_r, hEH_nn, hp_pos]
      nlinarith only [h1, h2, hLH_pos_r, hp_pos]
    exact_mod_cast hreal
  obtain ⟨y₀, L_B, hLB_pos, hLB_sum, hB_cov_lt, hLB_bound⟩ :=
    exists_ap_cover_of_add_dense_ap (R := R) hH_ne hB_ne hd hLH_pos hLH_lt hH_cov
      hHB_add hR3_H hno_full_HB
  have hLB_r : (L_B : ℝ) ≤ (1 + β / 50) * (k : ℝ) := by
    have hbr : (L_H : ℝ) * (L_B : ℝ) ≤
        (L_H : ℝ) * ((k : ℝ) + (R : ℝ) + 1) +
          (2 * (L_B : ℝ) + 2 * (L_H : ℝ)) * ((L_H + 1 - #H : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hLB_bound
      push_cast at this
      rw [← hAB] at this
      linarith only [this]
    have hLH_pos_r : (0 : ℝ) < (L_H : ℝ) := Nat.cast_pos.mpr hLH_pos
    have hLB_nn : (0 : ℝ) ≤ (L_B : ℝ) := Nat.cast_nonneg L_B
    have hH_le_k_r : (#H : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show #H ≤ k by omega)
    have hε_tiny : ε ≤ β / 1000 := by rw [hε_eq]; nlinarith only [hβ_pow4, hβ0]
    have h1 : 2 * (L_B : ℝ) * ((L_H + 1 - #H : ℕ) : ℝ) ≤
        (L_H : ℝ) * ((β / 200) * (L_B : ℝ)) := by
      nlinarith only [hEH_LH, hLB_nn]
    have h2 : 2 * (L_H : ℝ) * ((L_H + 1 - #H : ℕ) : ℝ) ≤
        (L_H : ℝ) * ((β / 250) * (k : ℝ)) := by
      have hEH_k : ((L_H + 1 - #H : ℕ) : ℝ) ≤ (β / 500) * (k : ℝ) := by
        nlinarith only [hEH_r, hH_le_k_r, hβ0]
      nlinarith only [hEH_k, hLH_pos_r]
    have h3 : (L_H : ℝ) * ((R : ℝ) + 1) ≤ (L_H : ℝ) * ((β / 500) * (k : ℝ)) := by
      have hR1_β : (R : ℝ) + 1 ≤ (β / 500) * (k : ℝ) := by
        nlinarith only [hR1, hε_tiny, hk_r]
      nlinarith only [hR1_β, hLH_pos_r]
    have hstep : (L_H : ℝ) * ((1 - β / 200) * (L_B : ℝ)) ≤
        (L_H : ℝ) * ((1 + β / 100) * (k : ℝ)) := by
      nlinarith only [hbr, h1, h2, h3, hLH_pos_r, hβ0, hk_r]
    have hstep' : (1 - β / 200) * (L_B : ℝ) ≤ (1 + β / 100) * (k : ℝ) :=
      le_of_mul_le_mul_left hstep hLH_pos_r
    have hcoef : (1 + β / 100) ≤ (1 - β / 200) * (1 + β / 50) := by nlinarith only [hβ0, hβ1]
    have hmul : (1 - β / 200) * (L_B : ℝ) ≤ (1 - β / 200) * ((1 + β / 50) * (k : ℝ)) := by
      nlinarith only [hstep', hcoef, hk_r]
    exact le_of_mul_le_mul_left hmul (by linarith only [hβ1])
  -- Step 5: Lift the progression cover from `B` to `A`.
  have hk_le_LB : k ≤ L_B := by
    have := card_le_of_ap_cover_lt hB_cov_lt
    omega
  set L_B' : ℕ := L_B - 1
  have hLB'_pos : 1 ≤ L_B' := by omega
  have hLB'_lt : L_B' < p := by omega
  have hB_cov : ∀ b ∈ B, ∃ j : ℕ, j ≤ L_B' ∧ b = y₀ + j • d := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := hB_cov_lt b hb
    exact ⟨j, by omega, rfl⟩
  have hEB_eq : L_B' + 1 - #B = L_B - k := by omega
  have hEB_r : ((L_B' + 1 - #B : ℕ) : ℝ) ≤ (β / 50) * (k : ℝ) := by
    rw [hEB_eq, Nat.cast_sub hk_le_LB]
    linarith only [hLB_r]
  have hk_le_LB' : (k : ℝ) ≤ (5 / 4 : ℝ) * (L_B' : ℝ) := by
    have h1 : (k : ℝ) - 1 ≤ (L_B' : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr (show k - 1 ≤ L_B' by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
      exact hcast
    linarith only [h1, hk_r]
  have hEB_LB' : ((L_B' + 1 - #B : ℕ) : ℝ) ≤ (β / 40) * (L_B' : ℝ) := by
    nlinarith only [hEB_r, hk_le_LB', hβ0]
  have hBA_eq : B + A = A + B := add_comm B A
  have hno_full_BA : L_B' * #(B + A) + (2 * p + 2 * L_B') * (L_B' + 1 - #B) < L_B' * p := by
    have hreal : (L_B' : ℝ) * (#(B + A) : ℝ) +
        (2 * (p : ℝ) + 2 * (L_B' : ℝ)) * ((L_B' + 1 - #B : ℕ) : ℝ) < (L_B' : ℝ) * (p : ℝ) := by
      rw [hBA_eq]
      have hLB'_p : (L_B' : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hLB'_lt
      have hLB'_pos_r : (0 : ℝ) < (L_B' : ℝ) := Nat.cast_pos.mpr hLB'_pos
      have hEB_nn : (0 : ℝ) ≤ ((L_B' + 1 - #B : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (L_B' : ℝ) * (#(A + B) : ℝ) ≤ (1 - β) * ((L_B' : ℝ) * (p : ℝ)) := by
        nlinarith only [hAB_top, hLB'_pos_r]
      have h2 : (2 * (p : ℝ) + 2 * (L_B' : ℝ)) * ((L_B' + 1 - #B : ℕ) : ℝ) ≤
          (β / 10) * ((L_B' : ℝ) * (p : ℝ)) := by
        nlinarith only [hEB_LB', hLB'_p, hLB'_pos_r, hEB_nn, hp_pos, hβ0]
      have hpos : (0 : ℝ) < β * ((L_B' : ℝ) * (p : ℝ)) := by positivity
      linarith only [h1, h2, hpos]
    exact_mod_cast hreal
  have hR3_B : R + 3 ≤ #B := by
    have : (R : ℝ) + 3 ≤ (k : ℝ) := by
      rw [hε_eq] at hR_le; nlinarith only [hR_le, hβ_pow4, hβ1, hk_r]
    have : R + 3 ≤ k := by exact_mod_cast this
    omega
  obtain ⟨x₀, L_A, hLA_pos, _hLA_sum, hA_cov_lt, hLA_bound⟩ :=
    exists_ap_cover_of_add_dense_ap (R := R) hB_ne hA_ne hd hLB'_pos hLB'_lt hB_cov
      (by rw [hBA_eq, ← hAB]; omega) hR3_B hno_full_BA
  have hLA_r : (L_A : ℝ) ≤ (1 + β / 6) * (k : ℝ) := by
    have hbr : (L_B' : ℝ) * (L_A : ℝ) ≤
        (L_B' : ℝ) * ((k : ℝ) + (R : ℝ) + 1) +
          (2 * (L_A : ℝ) + 2 * (L_B' : ℝ)) * ((L_B' + 1 - #B : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hLA_bound
      push_cast at this
      linarith only [this]
    have hLB'_pos_r : (0 : ℝ) < (L_B' : ℝ) := Nat.cast_pos.mpr hLB'_pos
    have hLA_nn : (0 : ℝ) ≤ (L_A : ℝ) := Nat.cast_nonneg L_A
    have hε_tiny : ε ≤ β / 1000 := by rw [hε_eq]; nlinarith only [hβ_pow4, hβ0]
    have h1 : 2 * (L_A : ℝ) * ((L_B' + 1 - #B : ℕ) : ℝ) ≤
        (L_B' : ℝ) * ((β / 20) * (L_A : ℝ)) := by
      nlinarith only [hEB_LB', hLA_nn]
    have h2 : 2 * (L_B' : ℝ) * ((L_B' + 1 - #B : ℕ) : ℝ) ≤
        (L_B' : ℝ) * ((β / 25) * (k : ℝ)) := by
      nlinarith only [hEB_r, hLB'_pos_r]
    have h3 : (L_B' : ℝ) * ((R : ℝ) + 1) ≤ (L_B' : ℝ) * ((β / 500) * (k : ℝ)) := by
      have hR1_β : (R : ℝ) + 1 ≤ (β / 500) * (k : ℝ) := by
        nlinarith only [hR1, hε_tiny, hk_r]
      nlinarith only [hR1_β, hLB'_pos_r]
    have hstep : (L_B' : ℝ) * ((1 - β / 20) * (L_A : ℝ)) ≤
        (L_B' : ℝ) * ((1 + 6 / 100 * β) * (k : ℝ)) := by
      nlinarith only [hbr, h1, h2, h3, hLB'_pos_r, hβ0, hk_r]
    have hstep' : (1 - β / 20) * (L_A : ℝ) ≤ (1 + 6 / 100 * β) * (k : ℝ) :=
      le_of_mul_le_mul_left hstep hLB'_pos_r
    have hcoef : (1 + 6 / 100 * β) ≤ (1 - β / 20) * (1 + β / 6) := by nlinarith only [hβ0, hβ1]
    have hmul : (1 - β / 20) * (L_A : ℝ) ≤ (1 - β / 20) * ((1 + β / 6) * (k : ℝ)) := by
      nlinarith only [hstep', hcoef, hk_r]
    exact le_of_mul_le_mul_left hmul (by linarith only [hβ1])
  -- Step 6: Verify `(L_A - 1) + L_B' < p` and lift via asymmetric Lev–Smeliansky.
  have hsum_lt : (L_A - 1) + L_B' < p := by
    have hreal : ((L_A - 1 : ℕ) : ℝ) + (L_B' : ℝ) < (p : ℝ) := by
      have h1 : ((L_A - 1 : ℕ) : ℝ) ≤ (L_A : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have h2 : (L_B' : ℝ) ≤ (L_B : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have h2k_r : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2k_le_p
      have hβk : (10 : ℝ) ^ 16 ≤ β * (k : ℝ) := by
        rw [hε_eq] at hεk
        nlinarith only [hεk, hβ_pow4, hβ0, hk_r]
      have hβp : (10 : ℝ) ≤ β * (p : ℝ) := by nlinarith only [hβk, h2k_r, hβ0]
      have hβk_p : β * (k : ℝ) ≤ (1 / 2 : ℝ) * (β * (p : ℝ)) := by
        nlinarith only [h2k_r, hβ0]
      linarith only [h1, h2, hLA_r, hLB_r, h2k_top, hβp, hβk_p]
    exact_mod_cast hreal
  have hε_small : ε ≤ 1 / 4 := by rw [hε_eq]; nlinarith only [hβ_pow4, hβ1]
  have hA_cov' : ∀ a ∈ A, ∃ i : ℕ, i ≤ L_A - 1 ∧ a = x₀ + i • d := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := hA_cov_lt a ha
    exact ⟨i, by omega, rfl⟩
  exact exists_ap_cover_of_half_circle_cover (by omega) hAB
    (by nlinarith only [hAB_add, hε_small, hk_r]) hd hsum_lt hA_cov' hB_cov

/-- Large-density regime (`p < 50 * #A`): extract a Hamidoune isoperimetric atom and dispatch on
its sign via negation symmetry. -/
private theorem exists_ap_cover_regime_large {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} {β γ ε : ℝ} {R : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ_def : γ = β ^ 2 / (10 : ℝ) ^ 8)
    (hε_def : ε = γ * β ^ 2 / (10 : ℝ) ^ 8)
    (hk_lo : 10000 ≤ #A) (hAB : #A = #B)
    (hεk : (1 : ℝ) ≤ ε * (#A : ℝ))
    (hAB_add : (#(A + B) : ℝ) ≤ (2 + ε) * (#A : ℝ))
    (hAB_top : (#(A + B) : ℝ) ≤ (1 - β) * (p : ℝ))
    (h2k_le_p : 2 * #A ≤ p)
    (h2k_top : 2 * (#A : ℝ) - 1 ≤ (1 - β) * (p : ℝ))
    (hR_add : #(A + B) ≤ #A + #B + R)
    (hR_le : (R : ℝ) ≤ ε * (#A : ℝ))
    (hlarge : p < 50 * #A) :
    ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  set k : ℕ := #A
  have hγ_pos : 0 < γ := by rw [hγ_def]; positivity
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hγk_ge : (10 : ℝ) ^ 8 ≤ γ * (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (β ^ 2 / (10 : ℝ) ^ 8) * (γ * (k : ℝ)) := by
      rw [hε_def] at hεk; linarith only [hεk]
    have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
    have hγk_nn : (0 : ℝ) ≤ γ * (k : ℝ) := by positivity
    nlinarith only [h1, hβ2, hγk_nn]
  set m : ℕ := ⌊γ * (k : ℝ)⌋₊
  have hm_le : (m : ℝ) ≤ γ * (k : ℝ) := Nat.floor_le (by positivity)
  have hm_gt : γ * (k : ℝ) - 1 < (m : ℝ) := by
    linarith only [Nat.lt_floor_add_one (γ * (k : ℝ))]
  have hm_lo : 1000 ≤ m := by
    have : (1000 : ℝ) ≤ (m : ℝ) := by linarith only [hγk_ge, hm_gt]
    exact_mod_cast this
  have hm_ge : (γ / 2) * (k : ℝ) ≤ (m : ℝ) := by linarith only [hγk_ge, hm_gt]
  have hm_le_k : m ≤ k := by
    have : (m : ℝ) ≤ (k : ℝ) := by
      have hγ1 : γ ≤ 1 := by rw [hγ_def]; nlinarith only [hβ0, hβ1]
      nlinarith only [hm_le, hγ1, hk_nn]
    exact_mod_cast this
  have hAB_le_pm : #(A + B) ≤ p - m := by
    have h2k_r : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2k_le_p
    have hγ_le_β : γ ≤ β := by rw [hγ_def]; nlinarith only [hβ0, hβ1]
    have hsum : (#(A + B) : ℝ) + (m : ℝ) ≤ (p : ℝ) := by
      nlinarith only [hAB_top, hm_le, hγ_le_β, h2k_r, hβ0, hk_nn]
    have hsum_nat : #(A + B) + m ≤ p := by exact_mod_cast hsum
    omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨σ, H, hH_ge, hHB_top, _hsum_le, hHB_add, hH_inter⟩ :=
    exists_isoperimetric_atom (by omega : 1 ≤ m) hB_ne ⟨A, hm_le_k, hAB_le_pm, hR_add⟩
  cases σ
  · change #(H + -B) ≤ p - m at hHB_top
    change #(H + -B) ≤ #H + #(-B) + R at hHB_add
    refine exists_ap_cover_neg ?_
    have hcA : #(-A) = #A := Finset.card_neg A
    have hcB : #(-B) = #B := Finset.card_neg B
    have hcAB : #((-A) + (-B)) = #(A + B) := by rw [neg_add_neg_finset, Finset.card_neg]
    exact exists_ap_cover_of_atom hβ0 hβ1 hγ_def hε_def
      (by rwa [hcA]) (by rw [hcA, hcB]; exact hAB)
      (by rwa [hcA]) (by rwa [hcAB, hcA]) (by rwa [hcAB])
      (by rwa [hcA]) (by rwa [hcA])
      (by rwa [hcAB, hcA, hcB]) (by rwa [hcA]) (by rwa [hcA])
      hm_lo (by rwa [hcA]) (by rwa [hcA]) hH_ge hHB_top hHB_add hH_inter
  · change #(H + B) ≤ p - m at hHB_top
    change #(H + B) ≤ #H + #B + R at hHB_add
    exact exists_ap_cover_of_atom hβ0 hβ1 hγ_def hε_def
      hk_lo hAB hεk hAB_add hAB_top h2k_le_p h2k_top hR_add hR_le hlarge
      hm_lo hm_ge hm_le hH_ge hHB_top hHB_add hH_inter

/-- **Asymmetric Vosper Stability in `ZMod p`** (Y. O. Hamidoune, O. Serra, and G. Zémor, "On
the critical pair theory in $\mathbb{Z}/p\mathbb{Z}$", *J. Combin. Theory Ser. A* **115** (2008),
no. 7, 1194–1204, Theorem 1.2; O. Serra and G. Zémor, "Large sets with small doubling modulo $p$
are symmetric progressions", *Combinatorica* **29** (2009), no. 6, 709–727, Theorem 1; D.
Grynkiewicz, *Structural Additive Theory*, Dev. Math. **30**, Springer, New York, 2013, Chapter
11): for every `β > 0`, there exist `ε > 0` and `M₀ ≥ 4` such that for every prime `p` and
subsets `A, B ⊆ ZMod p` with `M₀ ≤ #A = #B`, `#(A + B) ≤ (2 + ε) * #A`, and
`#(A + B) ≤ (1 - β) * p`, both `A` and `B` are contained in arithmetic progressions sharing a
nonzero common difference `d : ZMod p` with index bounds `#(A + B) - #A` and `#(A + B) - #B`. -/
theorem exists_ap_cover_of_card_add_le {β : ℝ} (hβ : 0 < β) :
    ∃ (ε : ℝ) (M₀ : ℕ), 0 < ε ∧ 4 ≤ M₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        M₀ ≤ #A → M₀ ≤ #B → #A = #B →
        (#(A + B) : ℝ) ≤ (2 + ε) * (#A : ℝ) →
        (#(A + B) : ℝ) ≤ (1 - β) * (p : ℝ) →
        ∃ (x₀ y₀ d : ZMod p), d ≠ 0 ∧
          (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀ + i • d) ∧
          (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀ + j • d) := by
  by_cases hβ1 : 1 ≤ β
  · refine ⟨1, 4, zero_lt_one, le_rfl, ?_⟩
    intro p _ A B hA hB _ _ hAB_top
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hAB_pos : (1 : ℝ) ≤ (#(A + B) : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos (hA_ne.add hB_ne)
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith only [hβ1, hAB_top, hAB_pos, hp_nn]
  · push Not at hβ1
    let γ : ℝ := β ^ 2 / (10 : ℝ) ^ 8
    let ε : ℝ := γ * β ^ 2 / (10 : ℝ) ^ 8
    let M₀ : ℕ := max 10000 ⌈(10 : ℝ) ^ 16 / β ^ 4⌉₊
    have hγ_def : γ = β ^ 2 / (10 : ℝ) ^ 8 := rfl
    have hε_def : ε = γ * β ^ 2 / (10 : ℝ) ^ 8 := rfl
    have hε_eq : ε = β ^ 4 / (10 : ℝ) ^ 16 := by rw [hε_def, hγ_def]; ring
    have hε_pos : 0 < ε := by rw [hε_eq]; positivity
    refine ⟨ε, M₀, hε_pos, le_trans (by norm_num : 4 ≤ 10000) (le_max_left _ _), ?_⟩
    intro p _ A B hA _hB hAB hAB_add hAB_top
    have hk_lo : 10000 ≤ #A := le_trans (le_max_left _ _) hA
    have hεk : (1 : ℝ) ≤ ε * (#A : ℝ) := by
      have hceil : (10 : ℝ) ^ 16 / β ^ 4 ≤ (#A : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hA))
      have hβ4_pos : 0 < β ^ 4 := by positivity
      have hmul : (10 : ℝ) ^ 16 ≤ (#A : ℝ) * β ^ 4 := (div_le_iff₀ hβ4_pos).mp hceil
      rw [hε_eq]
      linarith only [hmul]
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hAB_lt : #(A + B) < p := by
      have : (#(A + B) : ℝ) < (p : ℝ) := by nlinarith only [hAB_top, hβ, hp_pos]
      exact_mod_cast this
    have h2k_le_AB : 2 * #A - 1 ≤ #(A + B) := by
      have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hA_ne hB_ne
      rw [← hAB] at hcd
      rcases le_total p (#A + #A - 1) with hle | hle
      · rw [min_eq_left hle] at hcd; omega
      · rw [min_eq_right hle] at hcd; omega
    have h2k_le_p : 2 * #A ≤ p := by omega
    have h2k_top : 2 * (#A : ℝ) - 1 ≤ (1 - β) * (p : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr h2k_le_AB
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * #A), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
      linarith only [hcast, hAB_top]
    set R : ℕ := #(A + B) - 2 * #A
    have hR_add : #(A + B) ≤ #A + #B + R := by omega
    have hR_le : (R : ℝ) ≤ ε * (#A : ℝ) := by
      by_cases hle : 2 * #A ≤ #(A + B)
      · have hcast : (R : ℝ) = (#(A + B) : ℝ) - 2 * (#A : ℝ) := by
          simp only [R, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
        linarith only [hcast, hAB_add]
      · have hR0 : R = 0 := by omega
        rw [hR0, Nat.cast_zero]
        positivity
    by_cases hsmall : 50 * #A ≤ p
    · exact exists_ap_cover_regime_small hβ hβ1 hε_eq hk_lo hAB hεk
        hAB_add hAB_top hR_add hR_le hsmall
    · push Not at hsmall
      exact exists_ap_cover_regime_large hβ hβ1 hγ_def hε_def hk_lo hAB hεk
        hAB_add hAB_top h2k_le_p h2k_top hR_add hR_le hsmall

end AsymmetricVosperStability

end PaperLib.ZMod
