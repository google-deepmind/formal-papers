/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Disjoint Congruence Moduli Sets and Extremal GCD Bounds

This module develops foundational definitions, bounds, small-argument evaluations, witnesses, and
open problems around pairwise disjoint integer congruence classes with distinct bounded moduli or
bounded pairwise greatest common divisors, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **The Erdős–Stein subexponential scale (`Int.CongruenceClass.erdosSteinScale`)**: the
   subexponential scale function $L(x) = \exp(\sqrt{\log x \cdot \log(\log x)})$ together with
   positivity, threshold strict inequality $L(x) > 1$ for $x > e$, and logarithmic identities.
2. **Disjoint moduli sets (`Int.CongruenceClass.IsDisjointModuliSet`)**: finite sets of positive
   moduli $Q \subseteq \mathbb{N}$ admitting residues $a(q) \in \mathbb{Z}$ such that the
   congruence classes $a(q) \pmod q$ ($q \in Q$) are pairwise disjoint, together with subset
   closure, pairwise $\gcd(q_1, q_2) > 1$, the lower bound $q \ge 2$ when $|Q| \ge 2$, and
   explicit witnesses $\{2, 4\}$ and $\{2, 3\}$.
3. **Extremal count (`Int.CongruenceClass.erdosSteinMaxCount`)**: the maximal cardinality $f(x)$ of
   a disjoint moduli set contained in $[2, \lfloor x \rfloor] \cap \mathbb{N}$, together with
   attainment, monotonicity, the upper bound $f(x) \le \lfloor x \rfloor - 1$, and exact small
   evaluations $f(1) = 0$, $f(2) = 1$, $f(3) = 1$, and $f(4) = 2$.
4. **Open problems and sharpness (`Int.CongruenceClass.ErdosSteinAsymptoticConjecture`,
   `Int.CongruenceClass.SunDisjointCongruenceConjecture`)**: the Erdős–Stein /
   de la Bretèche–Ford–Vandehey asymptotic formula $f(x) = x L(x)^{-1 + o(1)}$, Z.-W. Sun's
   conjecture $\max_{i < j} \gcd(m_i, m_j) \ge k$ for $k \ge 2$ pairwise disjoint congruence
   classes, its unconditional base case $k = 2$, and sharpness witnesses.

## Main definitions

- `Int.CongruenceClass.erdosSteinScale`: the subexponential scale $L(x)$ on `ℝ`.
- `Int.CongruenceClass.IsDisjointModuliSet`: finite sets of positive moduli admitting pairwise
  disjoint congruence classes.
- `Int.CongruenceClass.erdosSteinMaxCount`: extremal cardinality $f(x)$ of a disjoint moduli set
  in $[2, \lfloor x \rfloor] \cap \mathbb{N}$.
- `Int.CongruenceClass.ErdosSteinAsymptoticConjecture`: the Erdős–Stein /
  de la Bretèche–Ford–Vandehey asymptotic conjecture $f(x) = x L(x)^{-1 + o(1)}$.
- `Int.CongruenceClass.SunDisjointCongruenceConjecture`: Z.-W. Sun's greatest-common-divisor lower
  bound conjecture for $k \ge 2$ pairwise disjoint congruence classes.

## Main results

- `Int.CongruenceClass.erdosSteinScale_pos`, `Int.CongruenceClass.one_le_erdosSteinScale`,
  `Int.CongruenceClass.one_lt_erdosSteinScale`, `Int.CongruenceClass.log_erdosSteinScale`,
  `Int.CongruenceClass.sq_log_erdosSteinScale`: positivity, threshold growth, and log identities.
- `Int.CongruenceClass.isDisjointModuliSet_empty`,
  `Int.CongruenceClass.isDisjointModuliSet_singleton`,
  `Int.CongruenceClass.IsDisjointModuliSet.pos`,
  `Int.CongruenceClass.IsDisjointModuliSet.one_lt_gcd`,
  `Int.CongruenceClass.IsDisjointModuliSet.two_le_of_two_le_card`,
  `Int.CongruenceClass.IsDisjointModuliSet.subset`,
  `Int.CongruenceClass.isDisjointModuliSet_two_four`,
  `Int.CongruenceClass.not_isDisjointModuliSet_two_three`: structural criteria and concrete pair
  witnesses.
- `Int.CongruenceClass.card_le_erdosSteinMaxCount`,
  `Int.CongruenceClass.exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount`,
  `Int.CongruenceClass.erdosSteinMaxCount_le_floor_sub_one`,
  `Int.CongruenceClass.erdosSteinMaxCount_mono`, `Int.CongruenceClass.erdosSteinMaxCount_one`,
  `Int.CongruenceClass.erdosSteinMaxCount_two`, `Int.CongruenceClass.erdosSteinMaxCount_three`,
  `Int.CongruenceClass.erdosSteinMaxCount_four`: attainment, monotonicity, and small evaluations.
- `Int.CongruenceClass.sunDisjointCongruence_two`,
  `Int.CongruenceClass.exists_not_pairwise_disjoint_gcd_lt`,
  `Int.CongruenceClass.exists_pairwise_disjoint_gcd_eq`: unconditional $k = 2$ base case of Sun's
  conjecture and sharpness witnesses.

## References

* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the Theory
  of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press, Ch. V and Ch. VIII,
  ISBN 978-0-19-921986-5.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, Ch. 3,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* P. Erdős and E. Szemerédi, *On a problem of P. Erdős and S. Stein*, *Acta Arithmetica* **15**
  (1968), 85–90.
* Z.-W. Sun, *Finite covers of groups by cosets or subgroups*, *International Journal of
  Mathematics* **17** (2006), no. 9, 1047–1064.
* Jan Fornal, Yu-Chen Sun, *On the problem of large gcd for disjoint residue classes*,
  arXiv:2607.24655 (2026) (source licensed under CC BY 4.0).

## Tags

disjoint congruence classes, covering systems, Erdős–Stein problem, Sun conjecture, greatest common
divisor
-/

public section

namespace Int.CongruenceClass

/-! ### 1. The Erdős–Stein subexponential scale -/

section ErdosSteinScale

/-- The Erdős–Stein / de la Bretèche–Ford–Vandehey subexponential scale function
$L(x) = \exp(\sqrt{\log x \cdot \log(\log x)})$ on `ℝ`. -/
noncomputable def erdosSteinScale (x : ℝ) : ℝ :=
  Real.exp (Real.sqrt (Real.log x * Real.log (Real.log x)))

/-- Definitional equality for `Int.CongruenceClass.erdosSteinScale`. -/
theorem erdosSteinScale_def :
    erdosSteinScale =
      fun x : ℝ ↦ Real.exp (Real.sqrt (Real.log x * Real.log (Real.log x))) := by
  rfl

/-- Evaluation formula for `Int.CongruenceClass.erdosSteinScale`. -/
@[simp, grind =]
theorem erdosSteinScale_apply (x : ℝ) :
    erdosSteinScale x = Real.exp (Real.sqrt (Real.log x * Real.log (Real.log x))) := by
  rfl

/-- `erdosSteinScale x` is strictly positive for every `x : ℝ`. -/
theorem erdosSteinScale_pos (x : ℝ) : 0 < erdosSteinScale x := by
  rw [erdosSteinScale_apply]
  exact Real.exp_pos _

/-- `erdosSteinScale x` is at least `1` for every `x : ℝ`. -/
theorem one_le_erdosSteinScale (x : ℝ) : 1 ≤ erdosSteinScale x := by
  rw [erdosSteinScale_apply]
  exact Real.one_le_exp (Real.sqrt_nonneg _)

/-- For `exp 1 < x`, the scale satisfies `1 < erdosSteinScale x`. -/
theorem one_lt_erdosSteinScale {x : ℝ} (hx : Real.exp 1 < x) : 1 < erdosSteinScale x := by
  have h1 : 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
  have h2 : 0 < Real.log (Real.log x) := Real.log_pos h1
  rw [erdosSteinScale_apply, Real.one_lt_exp_iff, Real.sqrt_pos]
  exact mul_pos (zero_lt_one.trans h1) h2

/-- Logarithm of `erdosSteinScale x` for every `x : ℝ`. -/
theorem log_erdosSteinScale (x : ℝ) :
    Real.log (erdosSteinScale x) = Real.sqrt (Real.log x * Real.log (Real.log x)) := by
  rw [erdosSteinScale_apply, Real.log_exp]

/-- For `exp 1 ≤ x`, `(log (erdosSteinScale x)) ^ 2 = log x * log (log x)`. -/
theorem sq_log_erdosSteinScale {x : ℝ} (hx : Real.exp 1 ≤ x) :
    (Real.log (erdosSteinScale x)) ^ 2 = Real.log x * Real.log (Real.log x) := by
  have h1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have h2 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg h1
  rw [log_erdosSteinScale]
  exact Real.sq_sqrt (mul_nonneg (zero_le_one.trans h1) h2)

end ErdosSteinScale

/-! ### 2. Disjoint moduli sets -/

section DisjointModuliSets

/-- A finite set of natural moduli `Q : Finset ℕ` is a *disjoint moduli set* if every modulus in
`Q` is positive and there exists a choice of integer residues `a : ℕ → ℤ` such that the congruence
classes `a q (mod q)` for `q ∈ Q` are pairwise disjoint on `ℤ`. -/
def IsDisjointModuliSet (Q : Finset ℕ) : Prop :=
  (∀ q ∈ Q, 0 < q) ∧
    ∃ a : ℕ → ℤ, (Q : Set ℕ).Pairwise fun q₁ q₂ ↦ CongruenceClass.Disjoint ⟨a q₁, q₁⟩ ⟨a q₂, q₂⟩

/-- Definitional equality for `Int.CongruenceClass.IsDisjointModuliSet`. -/
theorem isDisjointModuliSet_def :
    IsDisjointModuliSet = fun Q : Finset ℕ ↦
      (∀ q ∈ Q, 0 < q) ∧
        ∃ a : ℕ → ℤ,
          (Q : Set ℕ).Pairwise fun q₁ q₂ ↦ CongruenceClass.Disjoint ⟨a q₁, q₁⟩ ⟨a q₂, q₂⟩ := by
  rfl

/-- Characterization of `Int.CongruenceClass.IsDisjointModuliSet`. -/
@[simp, grind =]
theorem isDisjointModuliSet_iff (Q : Finset ℕ) :
    IsDisjointModuliSet Q ↔
      (∀ q ∈ Q, 0 < q) ∧
        ∃ a : ℕ → ℤ,
          (Q : Set ℕ).Pairwise fun q₁ q₂ ↦ CongruenceClass.Disjoint ⟨a q₁, q₁⟩ ⟨a q₂, q₂⟩ := by
  exact Iff.rfl

/-- The empty set of moduli is a disjoint moduli set. -/
theorem isDisjointModuliSet_empty : IsDisjointModuliSet ∅ := by
  rw [isDisjointModuliSet_iff]
  exact ⟨fun _ hq ↦ absurd hq (Finset.notMem_empty _), fun _ ↦ 0,
    by simp only [Finset.coe_empty, Set.pairwise_empty]⟩

/-- Every singleton `{q}` with `0 < q` is a disjoint moduli set. -/
theorem isDisjointModuliSet_singleton {q : ℕ} (hq : 0 < q) : IsDisjointModuliSet {q} := by
  rw [isDisjointModuliSet_iff]
  refine ⟨fun r hr ↦ ?_, fun _ ↦ 0, ?_⟩
  · rw [Finset.mem_singleton] at hr
    exact hr ▸ hq
  · rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _

/-- Every modulus in a disjoint moduli set is strictly positive. -/
theorem IsDisjointModuliSet.pos {Q : Finset ℕ} (hQ : IsDisjointModuliSet Q) {q : ℕ} (hq : q ∈ Q) :
    0 < q :=
  ((isDisjointModuliSet_iff Q).mp hQ).1 q hq

/-- Any two distinct moduli in a disjoint moduli set satisfy `1 < Nat.gcd q₁ q₂`. -/
theorem IsDisjointModuliSet.one_lt_gcd {Q : Finset ℕ} (hQ : IsDisjointModuliSet Q)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hne : q₁ ≠ q₂) : 1 < Nat.gcd q₁ q₂ := by
  obtain ⟨hpos, a, ha⟩ := (isDisjointModuliSet_iff Q).mp hQ
  exact (ha hq₁ hq₂ hne).one_lt_gcd (hpos q₁ hq₁)

/-- If a disjoint moduli set has cardinality at least `2`, then every modulus in it is at least
`2`. -/
theorem IsDisjointModuliSet.two_le_of_two_le_card {Q : Finset ℕ} (hQ : IsDisjointModuliSet Q)
    (hcard : 2 ≤ Q.card) {q : ℕ} (hq : q ∈ Q) : 2 ≤ q := by
  have hpos : 0 < q := hQ.pos hq
  by_contra hlt
  have hq1 : q = 1 := by omega
  have hne : (Q.erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq]; omega
  obtain ⟨q', hq'⟩ := hne
  have hgcd := hQ.one_lt_gcd hq (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq').symm
  rw [hq1, Nat.gcd_one_left] at hgcd
  omega

/-- Any subset of a disjoint moduli set is a disjoint moduli set. -/
theorem IsDisjointModuliSet.subset {Q₁ Q₂ : Finset ℕ} (hsub : Q₁ ⊆ Q₂)
    (hQ₂ : IsDisjointModuliSet Q₂) : IsDisjointModuliSet Q₁ := by
  obtain ⟨hpos, a, ha⟩ := (isDisjointModuliSet_iff Q₂).mp hQ₂
  rw [isDisjointModuliSet_iff]
  exact ⟨fun q hq ↦ hpos q (hsub hq), a, ha.mono (Finset.coe_subset.mpr hsub)⟩

/-- Concrete witness: `{2, 4}` is a disjoint moduli set via `0 (mod 2)` and `1 (mod 4)`. -/
theorem isDisjointModuliSet_two_four : IsDisjointModuliSet {2, 4} := by
  rw [isDisjointModuliSet_iff]
  refine ⟨by decide, fun q ↦ if q = 4 then 1 else 0, ?_⟩
  intro q₁ hq₁ q₂ hq₂ hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hq₁ hq₂
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

/-- Concrete negative witness: `{2, 3}` is not a disjoint moduli set since `Nat.gcd 2 3 = 1`. -/
theorem not_isDisjointModuliSet_two_three : ¬ IsDisjointModuliSet {2, 3} := by
  intro hQ
  have hgcd := hQ.one_lt_gcd (q₁ := 2) (q₂ := 3) (by decide) (by decide) (by decide)
  norm_num at hgcd

end DisjointModuliSets

/-! ### 3. Extremal count of disjoint moduli sets -/

section ErdosSteinMaxCount

/-- The extremal cardinality `f(x)` of a disjoint moduli set `Q ⊆ [2, ⌊x⌋₊]`. -/
noncomputable def erdosSteinMaxCount (x : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  ((Finset.Icc 2 ⌊x⌋₊).powerset.filter IsDisjointModuliSet).sup Finset.card

/-- Definitional equality for `Int.CongruenceClass.erdosSteinMaxCount`. -/
theorem erdosSteinMaxCount_def :
    erdosSteinMaxCount = fun x : ℝ ↦
      let _ := Classical.propDecidable
      ((Finset.Icc 2 ⌊x⌋₊).powerset.filter IsDisjointModuliSet).sup Finset.card := by
  rfl

/-- Any disjoint moduli set `Q ⊆ Finset.Icc 2 ⌊x⌋₊` satisfies `Q.card ≤ erdosSteinMaxCount x`. -/
theorem card_le_erdosSteinMaxCount {x : ℝ} {Q : Finset ℕ}
    (hsub : Q ⊆ Finset.Icc 2 ⌊x⌋₊) (hQ : IsDisjointModuliSet Q) :
    Q.card ≤ erdosSteinMaxCount x := by
  rw [erdosSteinMaxCount_def]
  dsimp only
  let _ := Classical.propDecidable
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hQ⟩)

/-- Attainment of `erdosSteinMaxCount x`: there exists a disjoint moduli set
`Q ⊆ Finset.Icc 2 ⌊x⌋₊` of cardinality `erdosSteinMaxCount x`. -/
theorem exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount (x : ℝ) :
    ∃ Q ⊆ Finset.Icc 2 ⌊x⌋₊, IsDisjointModuliSet Q ∧ Q.card = erdosSteinMaxCount x := by
  let _ := Classical.propDecidable
  let S := (Finset.Icc 2 ⌊x⌋₊).powerset.filter IsDisjointModuliSet
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isDisjointModuliSet_empty⟩⟩
  obtain ⟨Q, hQS, hsup⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hQS
  refine ⟨Q, hQS.1, hQS.2, ?_⟩
  rw [erdosSteinMaxCount_def]
  exact hsup.symm

/-- Trivial upper bound: `erdosSteinMaxCount x ≤ ⌊x⌋₊ - 1`. -/
theorem erdosSteinMaxCount_le_floor_sub_one (x : ℝ) : erdosSteinMaxCount x ≤ ⌊x⌋₊ - 1 := by
  obtain ⟨Q, hsub, -, hcard⟩ := exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount x
  calc erdosSteinMaxCount x = Q.card := hcard.symm
    _ ≤ (Finset.Icc 2 ⌊x⌋₊).card := Finset.card_le_card hsub
    _ = ⌊x⌋₊ - 1 := by rw [Nat.card_Icc]; omega

/-- `erdosSteinMaxCount` is monotone on `ℝ`. -/
theorem erdosSteinMaxCount_mono : Monotone erdosSteinMaxCount := by
  intro x y hxy
  obtain ⟨Q, hsub, hQ, hcard⟩ := exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount x
  have hsuby : Q ⊆ Finset.Icc 2 ⌊y⌋₊ :=
    hsub.trans (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
  simpa only [hcard] using card_le_erdosSteinMaxCount hsuby hQ

/-- Concrete evaluation: `erdosSteinMaxCount 1 = 0`. -/
theorem erdosSteinMaxCount_one : erdosSteinMaxCount 1 = 0 := by
  have hle := erdosSteinMaxCount_le_floor_sub_one 1
  rw [Nat.floor_one] at hle
  omega

/-- Concrete evaluation: `erdosSteinMaxCount 2 = 1`. -/
theorem erdosSteinMaxCount_two : erdosSteinMaxCount 2 = 1 := by
  have hle := erdosSteinMaxCount_le_floor_sub_one 2
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl] at hle
  have hge : 1 ≤ erdosSteinMaxCount 2 := by
    have hcard := card_le_erdosSteinMaxCount (x := (2 : ℝ)) (Q := {2})
      (by rw [hfl]; decide) (isDisjointModuliSet_singleton (by decide))
    simpa only [Finset.card_singleton] using hcard
  omega

/-- Concrete evaluation: `erdosSteinMaxCount 3 = 1`. -/
theorem erdosSteinMaxCount_three : erdosSteinMaxCount 3 = 1 := by
  have hge : 1 ≤ erdosSteinMaxCount 3 := calc
    1 = erdosSteinMaxCount 2 := erdosSteinMaxCount_two.symm
    _ ≤ erdosSteinMaxCount 3 := erdosSteinMaxCount_mono (by norm_num)
  obtain ⟨Q, hsub, hQ, hcard⟩ := exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount 3
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [hfl] at hsub
  have hle : Q.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ Q.card := by omega
    have hmem : ∀ q ∈ Q, q = 2 ∨ q = 3 := fun q hq ↦ by
      have hq' := Finset.mem_Icc.mp (hsub hq); omega
    have hsub23 : Q ⊆ ({2, 3} : Finset ℕ) := by
      intro q hq
      rcases hmem q hq with rfl | rfl <;> decide
    have heq23 : Q = {2, 3} :=
      Finset.eq_of_subset_of_card_le hsub23 (by
        simpa only [Finset.card_pair (by decide : 2 ≠ 3)] using h2)
    exact not_isDisjointModuliSet_two_three (heq23 ▸ hQ)
  omega

/-- Concrete evaluation: `erdosSteinMaxCount 4 = 2`. -/
theorem erdosSteinMaxCount_four : erdosSteinMaxCount 4 = 2 := by
  have hfl : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hge : 2 ≤ erdosSteinMaxCount 4 := by
    have hcard := card_le_erdosSteinMaxCount (x := (4 : ℝ)) (Q := {2, 4})
      (by rw [hfl]; decide) isDisjointModuliSet_two_four
    simpa only [Finset.card_pair (by decide : 2 ≠ 4)] using hcard
  obtain ⟨Q, hsub, hQ, hcard⟩ := exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount 4
  rw [hfl] at hsub
  have hle : Q.card ≤ 2 := by
    by_cases h3 : 3 ∈ Q
    · have h2 : 2 ∉ Q := fun h2mem ↦ by
        have hgcd := hQ.one_lt_gcd h2mem h3 (by decide)
        norm_num at hgcd
      have h4 : 4 ∉ Q := fun h4mem ↦ by
        have hgcd := hQ.one_lt_gcd h3 h4mem (by decide)
        norm_num at hgcd
      have hsub3 : Q ⊆ ({3} : Finset ℕ) := fun q hq ↦ by
        have hq' := Finset.mem_Icc.mp (hsub hq)
        have hne2 : q ≠ 2 := fun h ↦ h2 (h ▸ hq)
        have hne4 : q ≠ 4 := fun h ↦ h4 (h ▸ hq)
        rw [Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub3).trans (by decide)
    · have hsub24 : Q ⊆ ({2, 4} : Finset ℕ) := fun q hq ↦ by
        have hq' := Finset.mem_Icc.mp (hsub hq)
        have hne3 : q ≠ 3 := fun h ↦ h3 (h ▸ hq)
        have h24 : q = 2 ∨ q = 4 := by omega
        rcases h24 with rfl | rfl <;> decide
      exact (Finset.card_le_card hsub24).trans (by decide)
  omega

end ErdosSteinMaxCount

/-! ### 4. Open conjectures and sharpness witnesses -/

section OpenConjectures

/-- The **Erdős–Stein / de la Bretèche–Ford–Vandehey asymptotic conjecture** for the maximum size
`erdosSteinMaxCount x` of a disjoint moduli set contained in `[2, x]`:
`erdosSteinMaxCount x = x * L(x) ^ (-1 + o(1))` as `x → ∞`, where
`L(x) = erdosSteinScale x = exp(√(log x * log (log x)))`.

Erdős and Stein conjectured `erdosSteinMaxCount x = o(x)`, proved by Erdős and Szemerédi (*Acta
Arith.* 15 (1968), 85–90). The sharp asymptotic `x * L(x) ^ (-1 + o(1))` was conjectured by
de la Bretèche, Ford, and Vandehey (*Acta Arith.* 157 (2013), 381–392) and addressed in a recent
preprint by Ho (2026). -/
def ErdosSteinAsymptoticConjecture : Prop :=
  ∃ ε : ℝ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ᶠ x : ℝ in Filter.atTop,
      (erdosSteinMaxCount x : ℝ) = x * (erdosSteinScale x) ^ (-1 + ε x)

/-- Definitional equality for `Int.CongruenceClass.ErdosSteinAsymptoticConjecture`. -/
theorem erdosSteinAsymptoticConjecture_def :
    ErdosSteinAsymptoticConjecture =
      (∃ ε : ℝ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          (erdosSteinMaxCount x : ℝ) = x * (erdosSteinScale x) ^ (-1 + ε x)) := by
  rfl

/-- Characterization of `Int.CongruenceClass.ErdosSteinAsymptoticConjecture`. -/
@[simp, grind =]
theorem erdosSteinAsymptoticConjecture_iff :
    ErdosSteinAsymptoticConjecture ↔
      ∃ ε : ℝ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          (erdosSteinMaxCount x : ℝ) = x * (erdosSteinScale x) ^ (-1 + ε x) := by
  exact Iff.rfl

/-- **Z.-W. Sun's disjoint congruence classes conjecture**: for every `k ≥ 2` and every family
`f : Fin k → CongruenceClass` of `k` pairwise disjoint congruence classes with positive moduli,
there exist distinct indices `i < j` such that `k ≤ Nat.gcd (f i).modulus (f j).modulus`.

See Z.-W. Sun, *Finite covers of groups by cosets or subgroups*, *Internat. J. Math.* 17 (2006),
no. 9, 1047–1064. -/
def SunDisjointCongruenceConjecture : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ f : Fin k → CongruenceClass,
    (∀ i, 0 < (f i).modulus) →
    Pairwise (fun i j ↦ (f i).Disjoint (f j)) →
    ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (f i).modulus (f j).modulus

/-- Definitional equality for `Int.CongruenceClass.SunDisjointCongruenceConjecture`. -/
theorem sunDisjointCongruenceConjecture_def :
    SunDisjointCongruenceConjecture =
      (∀ {k : ℕ}, 2 ≤ k → ∀ f : Fin k → CongruenceClass,
        (∀ i, 0 < (f i).modulus) →
        Pairwise (fun i j ↦ (f i).Disjoint (f j)) →
        ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (f i).modulus (f j).modulus) := by
  rfl

/-- Characterization of `Int.CongruenceClass.SunDisjointCongruenceConjecture`. -/
@[simp, grind =]
theorem sunDisjointCongruenceConjecture_iff :
    SunDisjointCongruenceConjecture ↔
      ∀ {k : ℕ}, 2 ≤ k → ∀ f : Fin k → CongruenceClass,
        (∀ i, 0 < (f i).modulus) →
        Pairwise (fun i j ↦ (f i).Disjoint (f j)) →
        ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (f i).modulus (f j).modulus := by
  exact Iff.rfl

/-- Unconditional base case (`k = 2`) of Z.-W. Sun's conjecture: any two disjoint congruence
classes with positive moduli satisfy `2 ≤ Nat.gcd (f 0).modulus (f 1).modulus`. -/
theorem sunDisjointCongruence_two (f : Fin 2 → CongruenceClass)
    (hpos : ∀ i, 0 < (f i).modulus)
    (hdisj : Pairwise (fun i j ↦ (f i).Disjoint (f j))) :
    ∃ i j : Fin 2, i < j ∧ 2 ≤ Nat.gcd (f i).modulus (f j).modulus := by
  have hgcd := (hdisj (by decide : (0 : Fin 2) ≠ 1)).one_lt_gcd (hpos 0)
  exact ⟨0, 1, by decide, hgcd⟩

/-- Sharpness counterexample: dropping pairwise disjointness breaks the inequality of
`SunDisjointCongruenceConjecture` even at `k = 2`, witnessed by `[0 (mod 2), 0 (mod 3)]` where
`Nat.gcd 2 3 = 1 < 2`. -/
theorem exists_not_pairwise_disjoint_gcd_lt :
    ∃ f : Fin 2 → CongruenceClass,
      (∀ i, 0 < (f i).modulus) ∧
      ¬ Pairwise (fun i j ↦ (f i).Disjoint (f j)) ∧
      ∀ i j : Fin 2, i < j → Nat.gcd (f i).modulus (f j).modulus < 2 := by
  refine ⟨fun i ↦ if i = 0 then ⟨0, 2⟩ else ⟨0, 3⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro hpair
    exact not_disjoint_zero_two_zero_three (hpair (by decide : (0 : Fin 2) ≠ 1))
  · intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- Sharpness equality witness for `SunDisjointCongruenceConjecture`: for every `k ≥ 2`, the `k`
distinct residue classes `i (mod k)` (`0 ≤ i < k`) are pairwise disjoint and achieve
`Nat.gcd m_i m_j = k` for all `i < j`. -/
theorem exists_pairwise_disjoint_gcd_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : Fin k → CongruenceClass,
      (∀ i, 0 < (f i).modulus) ∧
      Pairwise (fun i j ↦ (f i).Disjoint (f j)) ∧
      ∀ i j : Fin k, i < j → Nat.gcd (f i).modulus (f j).modulus = k := by
  refine ⟨fun i ↦ ⟨(i.val : ℤ), k⟩, fun _ ↦ by dsimp only; omega, ?_,
    fun _ _ _ ↦ Nat.gcd_self k⟩
  intro i j hij
  rw [disjoint_iff_emod_gcd_ne]
  dsimp only
  rw [Nat.gcd_self, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt),
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)]
  exact fun h ↦ hij (Fin.ext (Nat.cast_injective h))

end OpenConjectures

end Int.CongruenceClass
