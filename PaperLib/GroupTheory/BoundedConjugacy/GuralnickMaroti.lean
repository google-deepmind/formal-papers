module

public import PaperLib.GroupTheory.BoundedConjugacy.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.BoundedConjugacy.Neumann
import PaperLib.GroupTheory.Commutator.CommutingProbability

/-!
# The Guralnick–Maróti and Neumann–Vaughan-Lee Derived-Subgroup Bounds

This module states the quantitative derived-subgroup bound of Guralnick and Maróti (2011) for
groups with bounded finite conjugacy classes ($n$-BFC groups with $n > 1$) as an isolated missing
pillar megatheorem, provides its specializations to the BFC-number of BFC groups, deduces the
uniform Neumann–Vaughan-Lee bound (1977) across all $n \in \mathbb{N}$, and proves in Lean with
standard axioms both the $n = 2$ base case (via Wiegold's theorem, witnessed by `DihedralGroup 4`)
and the $n = 1$ sharpness witness (`Multiplicative (ZMod 3)`).

## Main declarations

- **Guralnick–Maróti derived-subgroup bound**:
  `Group.guralnick_maroti_commutator_bound`,
  `Group.guralnick_maroti_natCard_commutator_lt`,
  `Group.bfcNumber_guralnick_maroti_lt`,
  `Group.bfcNumber_guralnick_maroti_lt_of_not_isMulCommutative`.
- **Neumann–Vaughan-Lee derived-subgroup bound**:
  `Group.neumann_vaughanLee_commutator_bound`,
  `Group.neumann_vaughanLee_natCard_commutator_le`,
  `Group.bfcNumber_neumann_vaughanLee_le`.
- **Unconditional base case ($n = 2$) and sharpness ($n = 1$) under standard Lean axioms**:
  `Group.guralnick_maroti_base_two`,
  `Group.guralnick_maroti_base_two_witness`,
  `Group.guralnick_maroti_sharpness_at_one`,
  `Group.guralnick_maroti_sharpness_at_one_witness`.

## References

* Ilya Gorshkov, *On the order of a finite group with trivial centre and bounded conjugacy
  classes*, arXiv:2609.31387 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Group

/-! ### 1. Guralnick–Maróti Derived-Subgroup Bound -/

/-- **Guralnick–Maróti Derived-Subgroup Bound** (R. M. Guralnick and A. Maróti,
*Adv. Math.* 226 (2011), 298–308, Theorem 1.8): for every group $G$ and every natural number
$n > 1$ such that every conjugacy class of $G$ is finite of cardinality at most $n$, the derived
subgroup $[G, G]$ is finite and satisfies $|[G, G]| < n^{(7 + \log_2 n) / 2}$. -/
megatheorem guralnick_maroti_commutator_bound (G : Type u) [Group G] {n : ℕ} (hn : 1 < n)
    [Group.IsNBFC G n] :
    Finite ↥(_root_.commutator G) ∧
      (Nat.card ↥(_root_.commutator G) : ℝ) <
        (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2)

/-- Cardinality projection of the Guralnick–Maróti bound: in an $n$-BFC group $G$ with $1 < n$,
the derived subgroup $[G, G]$ satisfies $|[G, G]| < n^{(7 + \log_2 n) / 2}$. -/
@[megatheorem_corollary]
theorem guralnick_maroti_natCard_commutator_lt (G : Type u) [Group G] {n : ℕ} (hn : 1 < n)
    [Group.IsNBFC G n] :
    (Nat.card ↥(_root_.commutator G) : ℝ) <
      (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2) :=
  (guralnick_maroti_commutator_bound G hn).2

/-- For every BFC group $G$ with $\mathrm{bfc}(G) > 1$, the derived subgroup $[G, G]$ satisfies
$|[G, G]| < \mathrm{bfc}(G)^{(7 + \log_2 \mathrm{bfc}(G)) / 2}$. -/
@[megatheorem_corollary]
theorem bfcNumber_guralnick_maroti_lt (G : Type u) [Group G] [Group.IsBFC G]
    (hn : 1 < Group.bfcNumber G) :
    (Nat.card ↥(_root_.commutator G) : ℝ) <
      (Group.bfcNumber G : ℝ) ^ ((7 + Real.logb 2 (Group.bfcNumber G : ℝ)) / 2) :=
  guralnick_maroti_natCard_commutator_lt G hn

/-- For every non-abelian BFC group $G$, the derived subgroup $[G, G]$ satisfies
$|[G, G]| < \mathrm{bfc}(G)^{(7 + \log_2 \mathrm{bfc}(G)) / 2}$. -/
@[megatheorem_corollary]
theorem bfcNumber_guralnick_maroti_lt_of_not_isMulCommutative (G : Type u) [Group G]
    [Group.IsBFC G] (hnc : ¬ IsMulCommutative G) :
    (Nat.card ↥(_root_.commutator G) : ℝ) <
      (Group.bfcNumber G : ℝ) ^ ((7 + Real.logb 2 (Group.bfcNumber G : ℝ)) / 2) :=
  bfcNumber_guralnick_maroti_lt G (Group.two_le_bfcNumber_of_not_isMulCommutative hnc)

/-! ### 2. Neumann–Vaughan-Lee Derived-Subgroup Bound -/

private lemma rpow_guralnick_maroti_le_neumann_vaughanLee {n : ℕ} (hn : 1 < n) :
    (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2) ≤
      (n : ℝ) ^ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := one_le_two.trans hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_two.trans_le hn2
  have hlog : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn0, Real.rpow_one]
    exact hn2
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  linarith

/-- **Neumann–Vaughan-Lee Derived-Subgroup Bound** (P. M. Neumann and M. R. Vaughan-Lee,
*Proc. London Math. Soc.* (3) 35 (1977), 213–237): for every $n \in \mathbb{N}$ and every
$n$-BFC group $G$, the derived subgroup $[G, G]$ is finite and satisfies
$|[G, G]| \le n^{(3 + 5 \log_2 n) / 2}$. -/
@[megatheorem_corollary]
theorem neumann_vaughanLee_commutator_bound (G : Type u) [Group G] (n : ℕ) [Group.IsNBFC G n] :
    Finite ↥(_root_.commutator G) ∧
      (Nat.card ↥(_root_.commutator G) : ℝ) ≤
        (n : ℝ) ^ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2) := by
  rcases n with _ | _ | m
  · exact absurd ‹Group.IsNBFC G 0› (Group.not_isNBFC_zero G)
  · have : IsMulCommutative G := Group.isNBFC_one_iff_isMulCommutative.mp ‹_›
    have hbot : _root_.commutator G = ⊥ := commutator_eq_bot G
    rw [hbot]
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_unique, Nat.zero_add, Nat.cast_one, Real.one_rpow]
  · have hn : 1 < m + 2 := by omega
    obtain ⟨hfin, hlt⟩ := guralnick_maroti_commutator_bound G hn
    exact ⟨hfin, le_of_lt (hlt.trans_le (rpow_guralnick_maroti_le_neumann_vaughanLee hn))⟩

/-- Cardinality projection of the Neumann–Vaughan-Lee bound: for every $n \in \mathbb{N}$ and
every $n$-BFC group $G$, $|[G, G]| \le n^{(3 + 5 \log_2 n) / 2}$. -/
@[megatheorem_corollary]
theorem neumann_vaughanLee_natCard_commutator_le (G : Type u) [Group G] (n : ℕ)
    [Group.IsNBFC G n] :
    (Nat.card ↥(_root_.commutator G) : ℝ) ≤
      (n : ℝ) ^ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2) :=
  (neumann_vaughanLee_commutator_bound G n).2

/-- For every BFC group $G$, the derived subgroup $[G, G]$ satisfies
$|[G, G]| \le \mathrm{bfc}(G)^{(3 + 5 \log_2 \mathrm{bfc}(G)) / 2}$. -/
@[megatheorem_corollary]
theorem bfcNumber_neumann_vaughanLee_le (G : Type u) [Group G] [Group.IsBFC G] :
    (Nat.card ↥(_root_.commutator G) : ℝ) ≤
      (Group.bfcNumber G : ℝ) ^ ((3 + 5 * Real.logb 2 (Group.bfcNumber G : ℝ)) / 2) :=
  neumann_vaughanLee_natCard_commutator_le G (Group.bfcNumber G)

/-! ### 3. Unconditional Base Case ($n = 2$) and Sharpness ($n = 1$) Under Standard Lean Axioms -/

/-- **Unconditional $n = 2$ base case**: by Wiegold's $2$-BFC theorem, every $2$-BFC group $G$
satisfies the Guralnick–Maróti bound $|[G, G]| \le 2 < 2^{(7 + \log_2 2) / 2} = 16$ strictly under
standard Lean axioms. -/
theorem guralnick_maroti_base_two (G : Type u) [Group G] [Group.IsNBFC G 2] :
    Finite ↥(_root_.commutator G) ∧
      (Nat.card ↥(_root_.commutator G) : ℝ) <
        ((2 : ℕ) : ℝ) ^ ((7 + Real.logb 2 ((2 : ℕ) : ℝ)) / 2) := by
  refine ⟨Group.IsNBFC.finite_commutator (n := 2), ?_⟩
  have hle : (Nat.card ↥(_root_.commutator G) : ℝ) ≤ 2 := by
    exact_mod_cast Group.IsNBFC.ncard_commutator_le_two_of_two (G := G)
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by norm_num
  have hrhs : ((2 : ℕ) : ℝ) ^ ((7 + Real.logb 2 ((2 : ℕ) : ℝ)) / 2) = 16 := by
    rw [hlog]
    norm_num
  linarith

/-- Concrete non-abelian $n = 2$ base-case witness: `DihedralGroup 4` is non-abelian and $2$-BFC
with `|[D_8, D_8]| = 2 < 2^{(7 + \log_2 2) / 2}`, proved under standard Lean axioms. -/
theorem guralnick_maroti_base_two_witness :
    ¬ IsMulCommutative (DihedralGroup 4) ∧
      Group.IsNBFC (DihedralGroup 4) 2 ∧
      Nat.card ↥(_root_.commutator (DihedralGroup 4)) = 2 ∧
      (Nat.card ↥(_root_.commutator (DihedralGroup 4)) : ℝ) <
        ((2 : ℕ) : ℝ) ^ ((7 + Real.logb 2 ((2 : ℕ) : ℝ)) / 2) := by
  have hnc : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hb2 : Group.IsNBFC (DihedralGroup 4) 2 :=
    Group.bfcNumber_le_iff.mp DihedralGroup.bfcNumber_four.le
  exact ⟨hnc, hb2, DihedralGroup.card_commutator_four,
    (guralnick_maroti_base_two (DihedralGroup 4)).2⟩

/-- At $n = 1$, every $1$-BFC group satisfies
`Nat.card ↥(_root_.commutator G) = 1` and `((1 : ℕ) : ℝ) ^ ((7 + Real.logb 2 (1 : ℕ)) / 2) = 1`,
showing that the strict inequality `|[G, G]| < n^{(7 + \log_2 n)/2}` fails at $n = 1$. -/
theorem guralnick_maroti_sharpness_at_one (G : Type u) [Group G] [Group.IsNBFC G 1] :
    Nat.card ↥(_root_.commutator G) = 1 ∧
      ((1 : ℕ) : ℝ) ^ ((7 + Real.logb 2 (1 : ℕ)) / 2) = 1 := by
  have hcomm : IsMulCommutative G := isNBFC_one_iff_isMulCommutative.mp ‹_›
  rw [_root_.commutator_eq_bot G, Nat.card_unique]
  simp

/-- Nontrivial finite witness for the $n = 1$ boundary equality: `Multiplicative (ZMod 3)` is
nontrivial and $1$-BFC with
`Nat.card ↥(_root_.commutator (Multiplicative (ZMod 3))) = 1 = 1^{(7 + \log_2 1)/2}`. -/
theorem guralnick_maroti_sharpness_at_one_witness :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      Group.IsNBFC (Multiplicative (ZMod 3)) 1 ∧
      Nat.card ↥(_root_.commutator (Multiplicative (ZMod 3))) = 1 ∧
      ((1 : ℕ) : ℝ) ^ ((7 + Real.logb 2 (1 : ℕ)) / 2) = 1 :=
  ⟨inferInstance, inferInstance, guralnick_maroti_sharpness_at_one (Multiplicative (ZMod 3))⟩

end Group

end
