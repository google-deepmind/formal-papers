/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HolomorphicHyperplaneRestriction
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Macaulay Staircase Parameters and Iterated Holomorphic Hyperplane Restriction

This module develops Macaulay staircase combinatorics and the `GL`-frame parametrization of
projective subspaces needed to iterate holomorphic hyperplane restriction from ambient projective
space $\mathbb{P}^n(\mathbb{C})$ down to general $m$-dimensional projective subspaces:

1. **Macaulay staircase combinatorics (`Nat`)**:
   `Nat.macaulayLowerDual_eq_self_of_lt` ($A^{-\langle n \rangle} = A$ for $A < n$), the staircase
   parameter `Nat.macaulayStaircase` $S(n; a, b) = \sum_{j = 0}^a \binom{n - j + 1}{n - j} + b$
   with closed-form identities, explicit cascade `Nat.macaulayStaircaseCascade`, exact dual-lower
   evaluations, descending induction `Nat.macaulayStaircase_descent`, and combinatorial witness.
2. **`GL`-frame subspaces, hyperplane non-containment, and openness (`Projectivization`)**:
   `Projectivization.glSubspace` ($m$-planes parametrized by $\mathrm{GL}_{n+1}(\mathbb{C})$),
   dimension, monotonicity, action multiplicativity, coordinate membership, point coverage,
   openness of the meeting and span-rank loci, and the hyperplane non-containment criterion
   `Projectivization.spanFinrank_gt_of_not_subset_hyperplane`.
3. **Iterated holomorphic hyperplane restriction (`Projectivization`)**:
   `Projectivization.glSubspace_spanProjDim_ge_isOpen_and_dense`, producing open dense loci in
   $\mathrm{GL}_{n+1}(\mathbb{C})$ of $m$-planes achieving the descending Macaulay staircase
   projective-span lower bounds across both regimes $a + b + 1 \le m \le n - 1$ and
   $a + 1 \le m \le a + b$, together with a nonlinear holomorphic witness.

## Main declarations

* `Nat.macaulayLowerDual_eq_self_of_lt`, `Nat.macaulayStaircase`, `Nat.macaulayStaircase_def`,
  `Nat.macaulayStaircase_zero_b`, `Nat.macaulayStaircase_zero_a`,
  `Nat.macaulayStaircase_eq_zero_b_add`, `Nat.one_le_macaulayStaircase`,
  `Nat.two_mul_macaulayStaircase`, `Nat.two_mul_macaulayStaircase_sub`,
  `Nat.macaulayStaircaseCascade`, `Nat.macaulayStaircaseCascade_def`,
  `Nat.strictMono_macaulayStaircaseCascade`, `Nat.macaulayBinomVal_macaulayStaircaseCascade`,
  `Nat.macaulayCascade_macaulayStaircase`, `Nat.macaulayLowerDual_macaulayStaircase_of_le`,
  `Nat.macaulayLowerDual_macaulayStaircase_of_eq`, `Nat.macaulayStaircase_descent`,
  `Nat.macaulayStaircase_witness`.
* `Projectivization.glSubspace`, `Projectivization.glSubspace_def`,
  `Projectivization.submodule_glSubspace`, `Projectivization.finrank_submodule_glSubspace`,
  `Projectivization.glSubspace_mono`, `Projectivization.glSubspace_mul`,
  `Projectivization.mk_mulVec_mem_glSubspace_iff`, `Projectivization.glSubspace_self`,
  `Projectivization.exists_glSubspace_mem`, `Projectivization.isOpen_glSubspace_inter_nonempty`,
  `Projectivization.isOpen_glSubspace_spanFinrank_ge`,
  `Projectivization.spanFinrank_gt_of_not_subset_hyperplane`,
  `Projectivization.glSubspace_spanProjDim_ge_isOpen_and_dense`,
  `Projectivization.glSubspace_spanProjDim_ge_witness`.

## References

* Yun Gao, Sui-Chung Ng, *On the rank of Hermitian polynomials and the SOS Conjecture*,
  arXiv:2112.11655 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Macaulay staircase parameters and dual-lower descent -/

section MacaulayStaircase

private lemma card_filter_Ico_fin {n l u : ℕ} (hu : u ≤ n) :
    ({i : Fin n | l ≤ i.val ∧ i.val < u} : Finset (Fin n)).card = u - l := by
  have hbij : ({i : Fin n | l ≤ i.val ∧ i.val < u} : Finset (Fin n)).card =
      (Finset.Ico l u).card :=
    Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_Ico.mpr
        (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi))
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_Ico] at hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

private lemma sum_fin_staircase_split (n a b : ℕ) (F : Fin n → ℕ) :
    ∑ i : Fin n, F i =
      (∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)), F i) +
      (∑ i ∈ ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} : Finset (Fin n)), F i) +
      (∑ i ∈ ({i : Fin n | i.val < n - a - b - 1} : Finset (Fin n)), F i) := by
  let S₁ : Finset (Fin n) := {i | n - a - 1 ≤ i.val}
  let S₂ : Finset (Fin n) := {i | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1}
  let S₃ : Finset (Fin n) := {i | i.val < n - a - b - 1}
  have hdisj₁₂ : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp [S₁, S₂] at h1 h2; omega
  have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ :=
    Finset.disjoint_left.mpr fun i h1 h3 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        S₁, S₂, S₃] at h1 h3; omega
  have hunion : (S₁ ∪ S₂) ∪ S₃ = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S₁, S₂, S₃]
    rcases lt_or_ge i.val (n - a - 1) with h1 | h1
    · rcases lt_or_ge i.val (n - a - b - 1) with h2 | h2
      · exact Or.inr h2
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inl (Or.inl h1)
  conv_lhs => rw [← hunion, Finset.sum_union hdisj₁₂₃, Finset.sum_union hdisj₁₂]

private lemma sum_filter_ge_sub_eq_range {n a : ℕ} (ha : a + 1 ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)), f i.val =
      ∑ j ∈ Finset.range (a + 1), f (n - 1 - j) :=
  Finset.sum_bij (fun i _ ↦ n - 1 - i.val)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [Finset.mem_range]; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂; ext; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨⟨n - 1 - j, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      congr 1; omega)

/-- When `A < n`, the dual-lower Macaulay operator fixes `A`:
`PaperLib.Nat.macaulayLowerDual n A = A`. -/
theorem macaulayLowerDual_eq_self_of_lt {n A : ℕ} (h : A < n) :
    PaperLib.Nat.macaulayLowerDual n A = A := by
  let f : Fin n → ℕ := fun i ↦ if i.val < n - A then i.val else i.val + 1
  have hf_mono : StrictMono f := fun i j hij ↦ by
    have hlt : i.val < j.val := hij; dsimp [f]; split_ifs <;> omega
  have hcard : ({i : Fin n | n - A ≤ i.val} : Finset (Fin n)).card = A := by
    have heq : ({i : Fin n | n - A ≤ i.val} : Finset (Fin n)) =
        ({i : Fin n | n - A ≤ i.val ∧ i.val < n} : Finset (Fin n)) := by ext i; simp
    rw [heq, card_filter_Ico_fin le_rfl]; omega
  have hf_val : macaulayBinomVal n f = A := by
    rw [macaulayBinomVal_def]
    have hcongr : ∑ i : Fin n, (f i).choose (i.val + 1) =
        ∑ i : Fin n, if n - A ≤ i.val then 1 else 0 := Finset.sum_congr rfl fun i _ ↦ by
      dsimp [f]; split_ifs with h1 h2
      · omega
      · exact Nat.choose_eq_zero_of_lt (by omega)
      · exact Nat.choose_self _
      · omega
    rw [hcongr, Finset.sum_boole, Nat.cast_id]; exact hcard
  have hdual := PaperLib.Nat.macaulayLowerDual_macaulayBinomVal hf_mono
  rw [hf_val] at hdual
  rw [hdual]
  have hcongr : ∑ i : Fin n, (if i.val = 0 then 0 else (f i - 1).choose i.val) =
      ∑ i : Fin n, if n - A ≤ i.val then 1 else 0 := Finset.sum_congr rfl fun i _ ↦ by
    dsimp [f]; split_ifs with h0 h1 h2
    · omega
    · rfl
    · omega
    · exact Nat.choose_eq_zero_of_lt (by omega)
    · exact Nat.choose_self _
    · omega
  rw [hcongr, Finset.sum_boole, Nat.cast_id]; exact hcard

/-- The Macaulay staircase parameter
$S(n; a, b) = \sum_{j = 0}^{a} \binom{n - j + 1}{n - j} + b$. -/
def macaulayStaircase (n a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (a + 1), (n - j + 1).choose (n - j) + b

/-- Definitional expansion of `Nat.macaulayStaircase`. -/
theorem macaulayStaircase_def (n a b : ℕ) :
    macaulayStaircase n a b = ∑ j ∈ Finset.range (a + 1), (n - j + 1).choose (n - j) + b := rfl

/-- Simplification of `Nat.macaulayStaircase n a 0`. -/
@[simp, grind =] theorem macaulayStaircase_zero_b (n a : ℕ) :
    macaulayStaircase n a 0 = ∑ j ∈ Finset.range (a + 1), (n - j + 1) := by
  simp [macaulayStaircase]

/-- Simplification of `Nat.macaulayStaircase n 0 b`. -/
@[simp, grind =] theorem macaulayStaircase_zero_a (n b : ℕ) :
    macaulayStaircase n 0 b = n + 1 + b := by
  simp [macaulayStaircase]

/-- Splitting off the tail parameter `b` from `Nat.macaulayStaircase n a b`. -/
theorem macaulayStaircase_eq_zero_b_add (n a b : ℕ) :
    macaulayStaircase n a b = macaulayStaircase n a 0 + b := by
  simp [macaulayStaircase]

/-- `Nat.macaulayStaircase n a b` is always at least `1`. -/
theorem one_le_macaulayStaircase (n a b : ℕ) : 1 ≤ macaulayStaircase n a b := by
  rw [macaulayStaircase, Finset.sum_range_succ']
  simp only [tsub_zero, Nat.choose_succ_self_right]; omega

/-- Closed-form identity
`2 * macaulayStaircase n a b = (a + 1) * (2 * n + 2 - a) + 2 * b` for `a ≤ n`. -/
theorem two_mul_macaulayStaircase {n a : ℕ} (han : a ≤ n) (b : ℕ) :
    2 * macaulayStaircase n a b = (a + 1) * (2 * n + 2 - a) + 2 * b := by
  rw [macaulayStaircase_eq_zero_b_add, mul_add]; congr 1
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [macaulayStaircase_zero_b, Finset.sum_range_succ, mul_add,
      show 2 * ∑ j ∈ Finset.range (a + 1), (n - j + 1) = (a + 1) * (2 * n + 2 - a) by
        simpa [macaulayStaircase_zero_b] using ih (by omega)]
    zify [show a ≤ 2 * n + 2 by omega, show a + 1 ≤ 2 * n + 2 by omega, show a + 1 ≤ n by omega]
    ring

/-- Closed-form identity at the boundary tail `b = m - a - 1` when `a + 1 ≤ m`:
`2 * macaulayStaircase m a (m - a - 1) = 2 * (a + 2) * m - (a ^ 2 + a)`. -/
theorem two_mul_macaulayStaircase_sub {m a : ℕ} (hma : a + 1 ≤ m) :
    2 * macaulayStaircase m a (m - a - 1) = 2 * (a + 2) * m - (a ^ 2 + a) := by
  rw [two_mul_macaulayStaircase (by omega) (m - a - 1), show m - a - 1 = m - (a + 1) by omega]
  have h4 : a ^ 2 + a ≤ 2 * (a + 2) * m := by nlinarith
  zify [show a ≤ 2 * m + 2 by omega, hma, h4]; ring

/-- Explicit $n$-th Macaulay cascade tuple for `macaulayStaircase n a b` when `a + b + 1 ≤ n`. -/
def macaulayStaircaseCascade (n a b : ℕ) (i : Fin n) : ℕ :=
  if n - a - 1 ≤ i.val then i.val + 2
  else if n - a - b - 1 ≤ i.val then i.val + 1
  else i.val

/-- Definitional expansion of `Nat.macaulayStaircaseCascade`. -/
theorem macaulayStaircaseCascade_def (n a b : ℕ) (i : Fin n) :
    macaulayStaircaseCascade n a b i =
      if n - a - 1 ≤ i.val then i.val + 2
      else if n - a - b - 1 ≤ i.val then i.val + 1
      else i.val := rfl

/-- `Nat.macaulayStaircaseCascade n a b` is strictly increasing for all `n, a, b`. -/
theorem strictMono_macaulayStaircaseCascade (n a b : ℕ) :
    StrictMono (macaulayStaircaseCascade n a b) := by
  intro i₁ i₂ hi; have hlt : i₁.val < i₂.val := hi; simp only [macaulayStaircaseCascade]
  split_ifs <;> omega

/-- For `a + b + 1 ≤ n`, `Nat.macaulayStaircaseCascade n a b` has $n$-binomial value
`macaulayStaircase n a b`. -/
theorem macaulayBinomVal_macaulayStaircaseCascade {n a b : ℕ} (h : a + b + 1 ≤ n) :
    macaulayBinomVal n (macaulayStaircaseCascade n a b) = macaulayStaircase n a b := by
  rw [macaulayBinomVal_def, sum_fin_staircase_split n a b]
  have hs₁ : ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)),
      (macaulayStaircaseCascade n a b i).choose (i.val + 1) =
      ∑ j ∈ Finset.range (a + 1), (n - j + 1) := by
    have hcongr : ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)),
        (macaulayStaircaseCascade n a b i).choose (i.val + 1) =
        ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)), (i.val + 2) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' : n - a - 1 ≤ i.val := by simpa using hi
        simp [macaulayStaircaseCascade, hi']
    rw [hcongr, sum_filter_ge_sub_eq_range (by omega) (· + 2)]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; omega
  have hs₂ : ∑ i ∈ ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} : Finset (Fin n)),
      (macaulayStaircaseCascade n a b i).choose (i.val + 1) = b := by
    have hcongr : ∑ i ∈ ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} :
        Finset (Fin n)), (macaulayStaircaseCascade n a b i).choose (i.val + 1) =
        ∑ _i ∈ ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} : Finset (Fin n)), 1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' : n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1 := by simpa using hi
        simp [macaulayStaircaseCascade, show ¬ (n - a - 1 ≤ i.val) by omega, hi'.1]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, card_filter_Ico_fin (by omega)]; omega
  have hs₃ : ∑ i ∈ ({i : Fin n | i.val < n - a - b - 1} : Finset (Fin n)),
      (macaulayStaircaseCascade n a b i).choose (i.val + 1) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' : i.val < n - a - b - 1 := by simpa using hi
      simp [macaulayStaircaseCascade, show ¬ (n - a - 1 ≤ i.val) by omega,
        show ¬ (n - a - b - 1 ≤ i.val) by omega]
  rw [hs₁, hs₂, hs₃, add_zero, macaulayStaircase_eq_zero_b_add, macaulayStaircase_zero_b]

/-- Exact $n$-th Macaulay cascade of `macaulayStaircase n a b` when `a + b + 1 ≤ n`. -/
theorem macaulayCascade_macaulayStaircase {n a b : ℕ} (h : a + b + 1 ≤ n) :
    macaulayCascade n (macaulayStaircase n a b) = macaulayStaircaseCascade n a b := by
  rw [← macaulayBinomVal_macaulayStaircaseCascade h]
  exact eq_macaulayCascade_of_strictMono (strictMono_macaulayStaircaseCascade n a b)

private lemma macaulayLowerDual_macaulayStaircase_split {n a b : ℕ} (h : a + b + 1 ≤ n)
    (htop : a + 2 ≤ n) :
    PaperLib.Nat.macaulayLowerDual n (macaulayStaircase n a b) =
      macaulayStaircase (n - 1) a 0 +
        ({i : Fin n | 1 ≤ i.val ∧ n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} :
          Finset (Fin n)).card := by
  rw [← macaulayBinomVal_macaulayStaircaseCascade h,
    PaperLib.Nat.macaulayLowerDual_macaulayBinomVal (strictMono_macaulayStaircaseCascade n a b),
    sum_fin_staircase_split n a b]
  have hs₁ : ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)),
      (if i.val = 0 then 0 else (macaulayStaircaseCascade n a b i - 1).choose i.val) =
      macaulayStaircase (n - 1) a 0 := by
    have hcongr : ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)),
        (if i.val = 0 then 0 else (macaulayStaircaseCascade n a b i - 1).choose i.val) =
        ∑ i ∈ ({i : Fin n | n - a - 1 ≤ i.val} : Finset (Fin n)), (i.val + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' : n - a - 1 ≤ i.val := by simpa using hi
        simp [macaulayStaircaseCascade, hi', show i.val ≠ 0 by omega]
    rw [hcongr, macaulayStaircase_zero_b, sum_filter_ge_sub_eq_range (by omega) (· + 1)]
  have hs₂ : ∑ i ∈ ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} : Finset (Fin n)),
      (if i.val = 0 then 0 else (macaulayStaircaseCascade n a b i - 1).choose i.val) =
      ({i : Fin n | 1 ≤ i.val ∧ n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} :
        Finset (Fin n)).card := by
    let S₂ : Finset (Fin n) := {i | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1}
    let S₂' : Finset (Fin n) := {i | 1 ≤ i.val ∧ n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1}
    have hcongr : ∑ i ∈ S₂,
        (if i.val = 0 then 0 else (macaulayStaircaseCascade n a b i - 1).choose i.val) =
        ∑ i ∈ S₂, if i ∈ S₂' then 1 else 0 := Finset.sum_congr rfl fun i hi ↦ by
      have hi' : n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1 := by simpa [S₂] using hi
      by_cases h0 : i.val = 0
      · simp [S₂', h0]
      · have hin : i ∈ S₂' := by simp [S₂', hi'.2]; omega
        simp [macaulayStaircaseCascade, show ¬ (n - a - 1 ≤ i.val) by omega, hi'.1, h0, hin]
    have hsub : S₂' ⊆ S₂ := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂, S₂'] at hi ⊢; exact hi.2
    rw [show ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} : Finset (Fin n)) = S₂
      from rfl, hcongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hs₃ : ∑ i ∈ ({i : Fin n | i.val < n - a - b - 1} : Finset (Fin n)),
      (if i.val = 0 then 0 else (macaulayStaircaseCascade n a b i - 1).choose i.val) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' : i.val < n - a - b - 1 := by simpa using hi
      by_cases h0 : i.val = 0
      · simp [h0]
      · simp [macaulayStaircaseCascade, show ¬ (n - a - 1 ≤ i.val) by omega,
          show ¬ (n - a - b - 1 ≤ i.val) by omega, h0,
          Nat.choose_eq_zero_of_lt (show i.val - 1 < i.val by omega)]
  rw [hs₁, hs₂, hs₃, add_zero]

/-- When `a + b + 2 ≤ n`, applying the dual-lower Macaulay operator to `macaulayStaircase n a b`
yields `macaulayStaircase (n - 1) a b`. -/
theorem macaulayLowerDual_macaulayStaircase_of_le {n a b : ℕ} (h : a + b + 2 ≤ n) :
    PaperLib.Nat.macaulayLowerDual n (macaulayStaircase n a b) = macaulayStaircase (n - 1) a b := by
  rw [macaulayLowerDual_macaulayStaircase_split (by omega) (by omega),
    macaulayStaircase_eq_zero_b_add]
  congr 1
  have heq : ({i : Fin n | 1 ≤ i.val ∧ n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} :
      Finset (Fin n)) =
      ({i : Fin n | n - a - b - 1 ≤ i.val ∧ i.val < n - a - 1} : Finset (Fin n)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [heq, card_filter_Ico_fin (by omega)]; omega

/-- When `n = a + b + 1` and `1 ≤ b`, applying the dual-lower Macaulay operator to
`macaulayStaircase n a b` yields `macaulayStaircase (n - 1) a (b - 1)`. -/
theorem macaulayLowerDual_macaulayStaircase_of_eq {n a b : ℕ} (hb : 1 ≤ b) (h : n = a + b + 1) :
    PaperLib.Nat.macaulayLowerDual n (macaulayStaircase n a b) =
      macaulayStaircase (n - 1) a (b - 1) := by
  subst h
  rw [macaulayLowerDual_macaulayStaircase_split (by omega) (by omega),
    macaulayStaircase_eq_zero_b_add]
  congr 1
  have heq : ({i : Fin (a + b + 1) |
      1 ≤ i.val ∧ a + b + 1 - a - b - 1 ≤ i.val ∧ i.val < a + b + 1 - a - 1} :
      Finset (Fin (a + b + 1))) =
      ({i : Fin (a + b + 1) | 1 ≤ i.val ∧ i.val < b} : Finset (Fin (a + b + 1))) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [heq, card_filter_Ico_fin (by omega)]

/-- **Descending Macaulay staircase induction**: given any sequence `D : ℕ → ℕ` with
`macaulayStaircase n a b ≤ D n` (`a + b + 1 ≤ n`) satisfying the dual-lower Macaulay step
`PaperLib.Nat.macaulayLowerDual m A ≤ D (m - 1)` for `2 ≤ m ≤ n` and `1 ≤ A ≤ D m`, one obtains
`macaulayStaircase m a b ≤ D m` for `a + b + 1 ≤ m ≤ n - 1` and
`macaulayStaircase m a (m - a - 1) ≤ D m` for `a + 1 ≤ m ≤ a + b`. -/
theorem macaulayStaircase_descent {n a b : ℕ} (hab : a + b + 1 ≤ n) {D : ℕ → ℕ}
    (hDn : macaulayStaircase n a b ≤ D n)
    (hstep : ∀ m, 2 ≤ m → m ≤ n → ∀ A, 1 ≤ A → A ≤ D m →
      PaperLib.Nat.macaulayLowerDual m A ≤ D (m - 1)) :
    (∀ m, a + b + 1 ≤ m → m ≤ n - 1 → macaulayStaircase m a b ≤ D m) ∧
      (∀ m, a + 1 ≤ m → m ≤ a + b → macaulayStaircase m a (m - a - 1) ≤ D m) := by
  have htop : ∀ m, a + b + 1 ≤ m → m ≤ n → macaulayStaircase m a b ≤ D m := by
    intro m hmlo hmhi; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmhi
    induction k generalizing m with
    | zero => simpa [hk] using hDn
    | succ k ih =>
      have hres := hstep (m + 1) (by omega) (by omega) (macaulayStaircase (m + 1) a b)
        (one_le_macaulayStaircase _ _ _) (ih (m + 1) (by omega) (by omega) (by omega))
      rw [macaulayLowerDual_macaulayStaircase_of_le (by omega)] at hres; simpa using hres
  refine ⟨fun m hlo hhi ↦ htop m hlo (by omega), fun m hlo hhi ↦ ?_⟩
  have hbase : macaulayStaircase (a + b + 1) a b ≤ D (a + b + 1) := htop (a + b + 1) le_rfl hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m ≤ a + b + 1 by omega)
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases htop_step : m = a + b
    · subst htop_step
      have hres := hstep (a + b + 1) (by omega) hab (macaulayStaircase (a + b + 1) a b)
        (one_le_macaulayStaircase _ _ _) hbase
      rw [macaulayLowerDual_macaulayStaircase_of_eq (by omega) rfl] at hres
      simpa [show a + b - a - 1 = b - 1 by omega] using hres
    · have hres := hstep (m + 1) (by omega) (by omega)
        (macaulayStaircase (m + 1) a ((m + 1) - a - 1)) (one_le_macaulayStaircase _ _ _)
        (ih (m + 1) (by omega) (by omega) (by omega))
      rw [macaulayLowerDual_macaulayStaircase_of_eq (b := (m + 1) - a - 1)
        (by omega) (by omega)] at hres
      simpa [show (m + 1) - a - 1 - 1 = m - a - 1 by omega] using hres

/-- Explicit combinatorial witness verifying `macaulayLowerDual_eq_self_of_lt`, exact values of
`macaulayStaircase`, and both the interior (`a + b + 2 ≤ n`) and boundary (`n = a + b + 1`)
dual-lower steps. -/
theorem macaulayStaircase_witness :
    PaperLib.Nat.macaulayLowerDual 5 3 = 3 ∧
      macaulayStaircase 7 1 1 = 16 ∧
      PaperLib.Nat.macaulayLowerDual 7 (macaulayStaircase 7 1 1) = macaulayStaircase 6 1 1 ∧
      macaulayStaircase 3 1 1 = 8 ∧
      PaperLib.Nat.macaulayLowerDual 3 (macaulayStaircase 3 1 1) = macaulayStaircase 2 1 0 ∧
      macaulayStaircase 2 1 0 = 5 :=
  ⟨macaulayLowerDual_eq_self_of_lt (by omega),
    by simp [macaulayStaircase, Finset.sum_range_succ],
    macaulayLowerDual_macaulayStaircase_of_le (by omega),
    by simp [macaulayStaircase, Finset.sum_range_succ],
    macaulayLowerDual_macaulayStaircase_of_eq (by omega) rfl,
    by simp [macaulayStaircase, Finset.sum_range_succ]⟩

end MacaulayStaircase

end Nat

namespace Projectivization

open Filter Metric Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold MatrixGroups

/-! ### 2. `GL`-frame subspaces, hyperplane non-containment, and openness -/

section GLSubspace

private lemma gl_mulVec_injective {n : ℕ} (g : GL (Fin (n + 1)) ℂ) :
    Function.Injective g.val.mulVec := fun u v h ↦ by
  have h1 := congrArg g⁻¹.val.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

private lemma continuous_gl_mulVec {n : ℕ} (v : Fin (n + 1) → ℂ) :
    Continuous (fun g : GL (Fin (n + 1)) ℂ ↦ g.val.mulVec v) := by
  refine continuous_pi fun i ↦ ?_
  have hrow := Matrix.GeneralLinearGroup.continuous_apply
    (fun g : GL (Fin (n + 1)) ℂ ↦ g) continuous_id i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp hrow).mul continuous_const

/-- The `m`-dimensional projective subspace spanned by the first `m + 1` columns of
`g : GL (Fin (n + 1)) ℂ`, i.e., the image under `g` of the coordinate subspace
`{v | ∀ j : Fin (n + 1), m < j.val → v j = 0}`. When `m ≤ n`, its underlying vector subspace
has `ℂ`-dimension `m + 1`. -/
noncomputable def glSubspace (n m : ℕ) (g : GL (Fin (n + 1)) ℂ) :
    Subspace ℂ (Fin (n + 1) → ℂ) :=
  ((_root_.Submodule.span ℂ
      {v : Fin (n + 1) → ℂ | ∃ i : Fin (n + 1), i.val ≤ m ∧ v = Pi.single i 1}).map
    g.val.mulVecLin).projectivization

/-- Definitional unfolding of `Projectivization.glSubspace`. -/
theorem glSubspace_def (n m : ℕ) (g : GL (Fin (n + 1)) ℂ) :
    glSubspace n m g =
      ((_root_.Submodule.span ℂ
          {v : Fin (n + 1) → ℂ | ∃ i : Fin (n + 1), i.val ≤ m ∧ v = Pi.single i 1}).map
        g.val.mulVecLin).projectivization := rfl

private noncomputable def glBasisVec (n m : ℕ) (g : GL (Fin (n + 1)) ℂ)
    (j : Fin (m + 1)) (hm : m ≤ n) : Fin (n + 1) → ℂ :=
  g.val.mulVec (Pi.single ⟨j.val, by omega⟩ 1)

private lemma glBasisVec_linearIndependent {n m : ℕ} (g : GL (Fin (n + 1)) ℂ) (hm : m ≤ n) :
    LinearIndependent ℂ (fun j : Fin (m + 1) ↦ glBasisVec n m g j hm) := by
  have hsingle : LinearIndependent ℂ
      (fun j : Fin (m + 1) ↦ (Pi.single ⟨j.val, by omega⟩ (1 : ℂ) : Fin (n + 1) → ℂ)) :=
    Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have h := congrFun hc ⟨j.val, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff,
        mul_ite, mul_one, mul_zero, Pi.zero_apply] at h
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by
        simp [show (j : ℕ) ≠ (k : ℕ) from fun heq ↦ hk (Fin.ext heq.symm)]) (by simp)] at h
      simpa using h
  exact hsingle.map' g.val.mulVecLin (LinearMap.ker_eq_bot.mpr (gl_mulVec_injective g))

/-- Underlying linear submodule of `Projectivization.glSubspace`. -/
@[simp, grind =] theorem submodule_glSubspace (n m : ℕ) (g : GL (Fin (n + 1)) ℂ) :
    (glSubspace n m g).submodule =
      (_root_.Submodule.span ℂ
        {v : Fin (n + 1) → ℂ | ∃ i : Fin (n + 1), i.val ≤ m ∧ v = Pi.single i 1}).map
        g.val.mulVecLin :=
  Subspace.submodule.apply_symm_apply _

private lemma submodule_glSubspace_eq_span_glBasisVec {n m : ℕ} (g : GL (Fin (n + 1)) ℂ)
    (hm : m ≤ n) :
    (glSubspace n m g).submodule =
      _root_.Submodule.span ℂ (Set.range fun j : Fin (m + 1) ↦ glBasisVec n m g j hm) := by
  rw [submodule_glSubspace, _root_.Submodule.map_span]; congr 1; ext w; constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Pi.single ⟨j.val, by omega⟩ 1, ⟨⟨j.val, by omega⟩, by dsimp; omega, rfl⟩, rfl⟩

/-- When `m ≤ n`, `(glSubspace n m g).submodule` has `ℂ`-dimension `m + 1`. -/
theorem finrank_submodule_glSubspace {n m : ℕ} (g : GL (Fin (n + 1)) ℂ) (hm : m ≤ n) :
    Module.finrank ℂ (glSubspace n m g).submodule = m + 1 := by
  rw [submodule_glSubspace_eq_span_glBasisVec g hm,
    finrank_span_eq_card (glBasisVec_linearIndependent g hm), Fintype.card_fin]

/-- Monotonicity of `glSubspace n m g` with respect to `m`. -/
theorem glSubspace_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (g : GL (Fin (n + 1)) ℂ) :
    glSubspace n m₁ g ≤ glSubspace n m₂ g := by
  rw [← Subspace.submodule.map_rel_iff, submodule_glSubspace, submodule_glSubspace]
  exact _root_.Submodule.map_mono
    (_root_.Submodule.span_mono fun v ⟨i, hi, h⟩ ↦ ⟨i, hi.trans hm, h⟩)

/-- Multiplicativity of the `GL`-action: `glSubspace n m (g₁ * g₂)` is the pushforward of
`glSubspace n m g₂` by `g₁`. -/
theorem glSubspace_mul {n m : ℕ} (g₁ g₂ : GL (Fin (n + 1)) ℂ) :
    glSubspace n m (g₁ * g₂) =
      Subspace.map g₁.val.mulVecLin
        (show Function.Injective g₁.val.mulVecLin from Matrix.mulVec_injective_of_isUnit g₁.isUnit)
        (glSubspace n m g₂) := by
  apply Subspace.submodule.injective
  rw [submodule_glSubspace, Subspace.submodule_map, submodule_glSubspace,
    ← _root_.Submodule.map_comp]
  congr 1; ext v; simp

/-- Membership of `[g *ᵥ v]` in `glSubspace n m g` holds iff all coordinates of `v` above `m`
vanish. -/
theorem mk_mulVec_mem_glSubspace_iff {n m : ℕ} (g : GL (Fin (n + 1)) ℂ)
    {v : Fin (n + 1) → ℂ} (hv : g.val.mulVec v ≠ 0) :
    mk ℂ (g.val.mulVec v) hv ∈ glSubspace n m g ↔ ∀ j : Fin (n + 1), m < j.val → v j = 0 := by
  rw [← Subspace.mem_submodule_iff _ hv, submodule_glSubspace, _root_.Submodule.mem_map]
  have hmem_span (w : Fin (n + 1) → ℂ) :
      w ∈ _root_.Submodule.span ℂ
          {u : Fin (n + 1) → ℂ | ∃ i : Fin (n + 1), i.val ≤ m ∧ u = Pi.single i 1} ↔
        ∀ j : Fin (n + 1), m < j.val → w j = 0 := by
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · refine _root_.Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy j hj ↦ by simp [hx j hj, hy j hj])
        (fun c x _ hx j hj ↦ by simp [hx j hj]) hw
      rintro _ ⟨i, hi, rfl⟩ j hj; simp [show i ≠ j from fun heq ↦ by subst heq; omega]
    · have hw_sum : w = ∑ i : Fin (n + 1),
          if i.val ≤ m then w i • (Pi.single i (1 : ℂ) : Fin (n + 1) → ℂ) else 0 := by
        ext j; rw [Finset.sum_apply]
        by_cases hj : j.val ≤ m
        · rw [Finset.sum_eq_single j (fun i _ hij ↦ by split_ifs <;> simp [hij.symm]) (by simp)]
          simp [hj]
        · rw [hw j (by omega), Finset.sum_eq_zero]
          intro i _; split_ifs with hi; exacts [by simp [show j ≠ i from fun h ↦ hj (h ▸ hi)], rfl]
      rw [hw_sum]; refine _root_.Submodule.sum_mem _ fun i _ ↦ ?_
      split_ifs with hi
      · exact _root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span ⟨i, hi, rfl⟩)
      · exact _root_.Submodule.zero_mem _
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hv0 ↦ ⟨v, (hmem_span v).mpr hv0, rfl⟩⟩
  rw [show u = v from gl_mulVec_injective g (by simpa using heq)] at hu
  exact (hmem_span v).mp hu

/-- At full dimension `m = n`, `glSubspace n n g` is the entire projective space `⊤`. -/
@[simp, grind =] theorem glSubspace_self (n : ℕ) (g : GL (Fin (n + 1)) ℂ) :
    glSubspace n n g = ⊤ := by
  apply Subspace.submodule.injective; rw [Subspace.submodule.map_top]
  exact _root_.Submodule.eq_top_of_finrank_eq
    ((finrank_submodule_glSubspace g le_rfl).trans (Module.finrank_fin_fun ℂ).symm)

/-- Every point `p : ℙ ℂ (Fin (n + 1) → ℂ)` belongs to `glSubspace n m g` for some
`g : GL (Fin (n + 1)) ℂ`. -/
theorem exists_glSubspace_mem {n : ℕ} (m : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    ∃ g : GL (Fin (n + 1)) ℂ, p ∈ glSubspace n m g := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp p.rep_ne_zero
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let w : Fin (n + 1) → ℂ := p.rep ∘ σ
  have hw0 : w 0 ≠ 0 := by simpa [w, σ] using hk
  let S : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun x i ↦ if i = 0 then x 0 * w 0 else x i + x 0 * w i
      invFun := fun y i ↦ if i = 0 then y 0 / w 0 else y i - (y 0 / w 0) * w i
      left_inv := fun x ↦ by ext i; dsimp; by_cases hi : i = 0 <;> simp [hi, hw0]
      right_inv := fun y ↦ by ext i; dsimp; by_cases hi : i = 0 <;> simp [hi, hw0]
      map_add' := fun x y ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring }
  let e : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) := S.trans (LinearEquiv.funCongrLeft ℂ ℂ σ)
  let g : GL (Fin (n + 1)) ℂ :=
    ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e.symm_trans_self]
         exact LinearMap.toMatrix'_id,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e.self_trans_symm]
         exact LinearMap.toMatrix'_id⟩
  have hcol0 : g.val.mulVec (Pi.single 0 1) = p.rep := by
    rw [show g.val.mulVec (Pi.single 0 1) = e (Pi.single 0 1) from LinearMap.toMatrix'_mulVec _ _]
    ext i; dsimp only [e, S, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
      LinearEquiv.coe_mk, Equiv.Perm.inv_def, w, σ]
    change (if σ.symm i = 0 then Pi.single (M := fun _ ↦ ℂ) 0 1 0 * p.rep (σ 0)
      else Pi.single (M := fun _ ↦ ℂ) 0 1 (σ.symm i) +
        Pi.single (M := fun _ ↦ ℂ) 0 1 0 * p.rep (σ (σ.symm i))) = p.rep i
    split_ifs with h <;> [simp [← h]; simp [Pi.single_eq_of_ne h]]
  have hne : g.val.mulVec (Pi.single 0 1) ≠ 0 := hcol0 ▸ p.rep_ne_zero
  refine ⟨g, ?_⟩
  rw [← (show mk ℂ (g.val.mulVec (Pi.single 0 1)) hne = p by rw [← p.mk_rep]; congr 1),
    mk_mulVec_mem_glSubspace_iff g hne]
  intro j hj; simp [show j ≠ 0 from fun h0 ↦ by rw [h0] at hj; simp at hj]

private lemma isOpen_lift_open {n : ℕ} {W : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hW : IsOpen W) :
    IsOpen {v : Fin (n + 1) → ℂ | ∃ hv : v ≠ 0, mk ℂ v hv ∈ W} := by
  have h1 : IsOpen (Subtype.val ''
      ((mk' ℂ : {v : Fin (n + 1) → ℂ // v ≠ 0} → _) ⁻¹' W)) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _
      (hW.preimage (continuous_mk' (K := ℂ)))
  convert h1 using 1; ext v; simp [mk'_eq_mk]

/-- For an open set `U ⊆ ℙ ℂ (Fin (n + 1) → ℂ)`, the locus of frames `g : GL (Fin (n + 1)) ℂ`
whose subspace `glSubspace n m g` meets `U` is open in `GL (Fin (n + 1)) ℂ`. -/
theorem isOpen_glSubspace_inter_nonempty {n m : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) :
    IsOpen {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ U).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  rintro g₀ ⟨p₀, hp₀F, hp₀U⟩
  induction p₀ using Projectivization.ind with | h w₀ hw₀ =>
  have hw₀_sub : w₀ ∈ (glSubspace n m g₀).submodule := (Subspace.mem_submodule_iff _ hw₀).mpr hp₀F
  rw [submodule_glSubspace, _root_.Submodule.mem_map] at hw₀_sub
  obtain ⟨v₀, _, hv₀⟩ := hw₀_sub
  have hv₀_ne : g₀.val.mulVec v₀ ≠ 0 := fun h0 ↦ hw₀ (hv₀ ▸ h0)
  have hmk_eq : mk ℂ (g₀.val.mulVec v₀) hv₀_ne = mk ℂ w₀ hw₀ := by congr 1
  filter_upwards [((isOpen_lift_open hU).preimage (continuous_gl_mulVec v₀)).mem_nhds
    ⟨hv₀_ne, hmk_eq.symm ▸ hp₀U⟩] with g ⟨hg_ne, hgU⟩
  refine ⟨mk ℂ (g.val.mulVec v₀) hg_ne, ?_, hgU⟩
  change mk ℂ (g.val.mulVec v₀) hg_ne ∈ glSubspace n m g
  rw [mk_mulVec_mem_glSubspace_iff g hg_ne]
  exact (mk_mulVec_mem_glSubspace_iff g₀ hv₀_ne).mp (hmk_eq.symm ▸ hp₀F)

/-- **Openness of frame-subspace span rank**: for open `U ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` and continuous
`f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)` on `U`, the locus of frames
`g : GL (Fin (n + 1)) ℂ` whose `m`-plane `glSubspace n m g` meets `U` and satisfies
`k ≤ spanFinrank (f '' ((glSubspace n m g : Set _) ∩ U))` is open in `GL (Fin (n + 1)) ℂ`. -/
theorem isOpen_glSubspace_spanFinrank_ge {n m M : ℕ}
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)} (hf : ContinuousOn f U) (k : ℕ) :
    IsOpen {g : GL (Fin (n + 1)) ℂ |
      ((glSubspace n m g : Set _) ∩ U).Nonempty ∧
      k ≤ spanFinrank (f '' ((glSubspace n m g : Set _) ∩ U))} := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro g₀ ⟨hg₀_ne, hg₀_k⟩
  have hopen_ne := (isOpen_glSubspace_inter_nonempty hU).mem_nhds hg₀_ne
  let S₀ : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := (glSubspace n m g₀ : Set _) ∩ U
  let lift : S₀ → Fin (M + 1) → ℂ := fun x ↦ (f x.val).rep
  obtain ⟨s, hs_li⟩ := (le_spanFinrank_image_iff f S₀ lift (fun x ↦ by
    simp [lift, Projectivization.submodule_eq]) k).mp hg₀_k
  choose jdx hsj using fun r : Fin k ↦ exists_mem_affineOpen (f (s r).val)
  have hv_mem (r : Fin k) : ∃ v : Fin (n + 1) → ℂ,
      (∀ j : Fin (n + 1), m < j.val → v j = 0) ∧
      ∃ hv : g₀.val.mulVec v ≠ 0, mk ℂ (g₀.val.mulVec v) hv = (s r).val := by
    have hw_sub : (s r).val.rep ∈ (glSubspace n m g₀).submodule := by
      rw [Subspace.mem_submodule_iff _ (s r).val.rep_ne_zero, (s r).val.mk_rep]
      exact (s r).property.1
    rw [submodule_glSubspace, _root_.Submodule.mem_map] at hw_sub
    obtain ⟨v, _, hv⟩ := hw_sub
    have hv' : g₀.val.mulVec v ≠ 0 := fun h0 ↦ (s r).val.rep_ne_zero (hv ▸ h0)
    have hmk' : mk ℂ (g₀.val.mulVec v) hv' = (s r).val := by
      conv_rhs => rw [← (s r).val.mk_rep]
      congr 1
    exact ⟨v, (mk_mulVec_mem_glSubspace_iff g₀ hv').mp (hmk'.symm ▸ (s r).property.1), hv', hmk'⟩
  choose v hv0 hgv0 hv_eq using hv_mem
  let ins1 : Fin (M + 1) → (Fin M → ℂ) → Fin (M + 1) → ℂ :=
    fun j z ↦ Fin.insertNth (α := fun _ ↦ ℂ) j 1 z
  have hmk_ins1 (y : ℙ ℂ (Fin (M + 1) → ℂ)) (j : Fin (M + 1)) (hj : y ∈ affineOpen j) :
      mk ℂ (ins1 j (affineChart j y)) (Fin.insertNth_one_ne_zero j _) = y := by
    dsimp only [ins1]; rw [← affineChart_symm_apply]
    exact (affineChart j).left_inv (by simpa using hj)
  have hli_ins1 : LinearIndependent ℂ (fun r : Fin k ↦
      ins1 (jdx r) (affineChart (jdx r) (f (s r).val))) := by
    have hcr (r : Fin k) : ∃ c : ℂˣ,
        c • (f (s r).val).rep = ins1 (jdx r) (affineChart (jdx r) (f (s r).val)) := by
      have h1 := hmk_ins1 (f (s r).val) (jdx r) (hsj r)
      conv_rhs at h1 => rw [← (f (s r).val).mk_rep]
      exact (mk_eq_mk_iff ℂ _ _ _ _).mp h1
    choose cr hcr using hcr
    rw [show (fun r : Fin k ↦ ins1 (jdx r) (affineChart (jdx r) (f (s r).val))) =
      fun r ↦ cr r • lift (s r) from funext fun r ↦ (hcr r).symm]
    exact hs_li.units_smul cr
  have hcont_mul (r : Fin k) := continuous_gl_mulVec (v r)
  have hmem_all : ∀ᶠ g in 𝓝 g₀, ∀ r : Fin k,
      ∃ hw : g.val.mulVec (v r) ≠ 0,
        mk ℂ (g.val.mulVec (v r)) hw ∈ U ∧ f (mk ℂ (g.val.mulVec (v r)) hw) ∈ affineOpen (jdx r) :=
    eventually_all.mpr fun r ↦
      ((isOpen_lift_open (hf.isOpen_inter_preimage hU (isOpen_affineOpen (jdx r)))).preimage
        (hcont_mul r)).mem_nhds ⟨hgv0 r, by rw [hv_eq r]; exact ⟨(s r).property.2, hsj r⟩⟩
  let ψ : GL (Fin (n + 1)) ℂ → Fin k → Fin (M + 1) → ℂ := fun g r ↦
    if h : g.val.mulVec (v r) ≠ 0 then
      ins1 (jdx r) (affineChart (jdx r) (f (mk ℂ (g.val.mulVec (v r)) h)))
    else 0
  have hψ_cont : ContinuousAt ψ g₀ := continuousAt_pi.mpr fun r ↦ by
    have hne_ev : ∀ᶠ g in 𝓝 g₀, g.val.mulVec (v r) ≠ 0 :=
      (isOpen_ne.preimage (hcont_mul r)).mem_nhds (hgv0 r)
    let liftPhi : GL (Fin (n + 1)) ℂ → {w : Fin (n + 1) → ℂ // w ≠ 0} := fun g ↦
      if h : g.val.mulVec (v r) ≠ 0 then ⟨g.val.mulVec (v r), h⟩ else ⟨g₀.val.mulVec (v r), hgv0 r⟩
    have hliftPhi_at : liftPhi g₀ = ⟨g₀.val.mulVec (v r), hgv0 r⟩ := by simp [liftPhi, hgv0 r]
    have hliftPhi_cont : ContinuousAt liftPhi g₀ := by
      rw [ContinuousAt, tendsto_subtype_rng, hliftPhi_at]
      exact (hcont_mul r).continuousAt.congr'
        (by filter_upwards [hne_ev] with g hg; simp [liftPhi, hg])
    have hcont_vec : ContinuousAt (fun w : {w : Fin (n + 1) → ℂ // w ≠ 0} ↦
        ins1 (jdx r) (affineChart (jdx r) (f (mk' ℂ w)))) ⟨g₀.val.mulVec (v r), hgv0 r⟩ := by
      have hsr : mk' ℂ ⟨g₀.val.mulVec (v r), hgv0 r⟩ = (s r).val := by
        simpa [mk'_eq_mk] using hv_eq r
      exact ((((continuous_const (y := (1 : ℂ))).finInsertNth (A := fun _ ↦ ℂ) (jdx r)
        continuous_id).continuousAt.comp (((continuousOn_affineChart (jdx r)) _
          (hsr ▸ hsj r)).continuousAt ((isOpen_affineOpen (jdx r)).mem_nhds (hsr ▸ hsj r)))).comp
        ((hf _ (hsr ▸ (s r).property.2)).continuousAt (hU.mem_nhds (hsr ▸ (s r).property.2)))).comp
        (continuous_mk' (K := ℂ)).continuousAt
    rw [hliftPhi_at.symm] at hcont_vec
    exact (hcont_vec.comp hliftPhi_cont).congr (by
      filter_upwards [hne_ev] with g hg; simp [ψ, liftPhi, hg, mk'_eq_mk])
  have hψ_at : ψ g₀ = fun r ↦ ins1 (jdx r) (affineChart (jdx r) (f (s r).val)) := by
    ext r l; simp [ψ, hgv0 r, hv_eq r]
  have hli_ev : ∀ᶠ g in 𝓝 g₀, LinearIndependent ℂ (ψ g) :=
    hψ_cont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds (hψ_at ▸ hli_ins1))
  filter_upwards [hopen_ne, hmem_all, hli_ev] with g hg_ne hg_mem hg_li
  refine ⟨hg_ne, ?_⟩
  have hli_g : LinearIndependent ℂ (fun r : Fin k ↦
      ins1 (jdx r) (affineChart (jdx r) (f (mk ℂ (g.val.mulVec (v r)) (hg_mem r).1)))) := by
    convert hg_li using 1; ext r l; simp [ψ, (hg_mem r).1]
  have hsub_le : _root_.Submodule.span ℂ (Set.range fun r : Fin k ↦
      ins1 (jdx r) (affineChart (jdx r) (f (mk ℂ (g.val.mulVec (v r)) (hg_mem r).1)))) ≤
      (Subspace.span (f '' ((glSubspace n m g : Set _) ∩ U))).submodule := by
    refine _root_.Submodule.span_le.mpr ?_; rintro _ ⟨r, rfl⟩
    have hfpt : f (mk ℂ (g.val.mulVec (v r)) (hg_mem r).1) ∈
        Subspace.span (f '' ((glSubspace n m g : Set _) ∩ U)) :=
      Subspace.subset_span _ ⟨_, ⟨(mk_mulVec_mem_glSubspace_iff g (hg_mem r).1).mpr (hv0 r),
        (hg_mem r).2.1⟩, rfl⟩
    rw [← hmk_ins1 _ (jdx r) (hg_mem r).2.2] at hfpt
    exact (Subspace.mem_submodule_iff _ (Fin.insertNth_one_ne_zero (jdx r) _)).mpr hfpt
  rw [spanFinrank_def, ← Fintype.card_fin k, ← finrank_span_eq_card hli_g]
  exact _root_.Submodule.finrank_mono hsub_le

/-- If `S : Set (ℙ K (Fin (M + 1) → K))` is not contained in any projective hyperplane `H`
(`Module.finrank K H.submodule = M`), then `M + 1 ≤ spanFinrank S`. -/
theorem spanFinrank_gt_of_not_subset_hyperplane {K : Type*} [Field K] {M : ℕ}
    {S : Set (ℙ K (Fin (M + 1) → K))}
    (hno : ¬ ∃ H : Subspace K (Fin (M + 1) → K),
      Module.finrank K H.submodule = M ∧ S ⊆ (H : Set _)) :
    M + 1 ≤ spanFinrank S := by
  have hle := spanFinrank_le_finrank S; rw [Module.finrank_fin_fun] at hle
  by_contra hlt
  have hspan_le : spanFinrank S ≤ M := by omega
  let L : Subspace K (Fin (M + 1) → K) := Subspace.span S
  have hsum := Subspace.finrank_submodule_add_finrank_dualAnnihilator L
  rw [Module.finrank_fin_fun] at hsum
  have hpos : 0 < Module.finrank K L.dualAnnihilator.submodule := by
    rw [spanFinrank_def] at hspan_le; dsimp only [L] at hsum ⊢; omega
  obtain ⟨φ, hφL, hφ0⟩ := _root_.Submodule.exists_mem_ne_zero_of_ne_bot
    (show L.dualAnnihilator.submodule ≠ ⊥ from fun hb ↦ by rw [hb, finrank_bot] at hpos; omega)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, φ v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hφ0 (LinearMap.ext h)
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr (fun y ↦ ⟨(y / φ v₀) • v₀, by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩),
    finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  refine hno ⟨(LinearMap.ker φ).projectivization, ?_, fun y hyS ↦ ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]; omega
  · have hy_rep : y.rep ∈ L.submodule :=
      (Subspace.mem_submodule_iff L y.rep_ne_zero).mpr (y.mk_rep.symm ▸ Subspace.subset_span S hyS)
    rw [Subspace.submodule_dualAnnihilator] at hφL
    rw [← y.mk_rep]
    exact (_root_.Submodule.mk_mem_projectivization_iff _ y.rep_ne_zero).mpr
      (LinearMap.mem_ker.mp ((_root_.Submodule.mem_dualAnnihilator φ).mp hφL y.rep hy_rep))

end GLSubspace

/-! ### 3. Iterated holomorphic hyperplane restriction on projective subspaces -/

section IteratedRestriction

private lemma exists_convex_affineBall_subset {n : ℕ} {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hU : IsOpen U) {p₀ : ℙ ℂ (Fin (n + 1) → ℂ)} (hp₀ : p₀ ∈ U) :
    ∃ (i₀ : Fin (n + 1)) (x₀ : Fin n → ℂ) (r₀ : ℝ), 0 < r₀ ∧
      let B := ((affineChart i₀).symm '' Metric.ball x₀ r₀ : Set (ℙ ℂ (Fin (n + 1) → ℂ)))
      p₀ ∈ B ∧ IsOpen B ∧ B ⊆ U ∧
        ∀ L : Subspace ℂ (Fin (n + 1) → ℂ), IsPreconnected ((L : Set _) ∩ B) := by
  obtain ⟨i₀, hi₀⟩ := exists_mem_affineOpen p₀
  let x₀ : Fin n → ℂ := affineChart i₀ p₀
  have hpre : IsOpen ((affineChart i₀).symm ⁻¹' (U ∩ affineOpen i₀)) :=
    (hU.inter (isOpen_affineOpen i₀)).preimage (continuous_affineChart_symm i₀)
  have hx₀ : x₀ ∈ (affineChart i₀).symm ⁻¹' (U ∩ affineOpen i₀) := by
    change (affineChart i₀).symm (affineChart i₀ p₀) ∈ U ∩ affineOpen i₀
    rw [(affineChart i₀).left_inv (by simpa using hi₀)]; exact ⟨hp₀, hi₀⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre x₀ hx₀
  let B : Set (ℙ ℂ (Fin (n + 1) → ℂ)) := (affineChart i₀).symm '' Metric.ball x₀ r₀
  have hB_open : IsOpen B := by
    rw [show B = affineOpen i₀ ∩ affineChart i₀ ⁻¹' Metric.ball x₀ r₀ by
      ext y; simp only [B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨hzy ▸ by simp, hzy ▸ by simpa using hz⟩,
        fun ⟨hy0, hyb⟩ ↦ ⟨affineChart i₀ y, hyb, (affineChart i₀).left_inv (by simpa using hy0)⟩⟩]
    exact (continuousOn_affineChart i₀).isOpen_inter_preimage (isOpen_affineOpen i₀) isOpen_ball
  refine ⟨i₀, x₀, r₀, hr₀,
    ⟨x₀, mem_ball_self hr₀, (affineChart i₀).left_inv (by simpa using hi₀)⟩, hB_open,
    fun _ ⟨z, hz, h⟩ ↦ h ▸ (hr₀_sub hz).1, fun L ↦ ?_⟩
  let A : Set (Fin n → ℂ) := {z | (affineChart i₀).symm z ∈ L}
  have hA_conv : Convex ℝ A := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change (affineChart i₀).symm (a • z₁ + b • z₂) ∈ L
    change (affineChart i₀).symm z₁ ∈ L at hz₁; change (affineChart i₀).symm z₂ ∈ L at hz₂
    rw [affineChart_symm_apply] at hz₁ hz₂ ⊢
    rw [← Subspace.mem_submodule_iff L (Fin.insertNth_one_ne_zero i₀ _)] at hz₁ hz₂ ⊢
    have hlin : Fin.insertNth (α := fun _ ↦ ℂ) i₀ 1 (a • z₁ + b • z₂) =
        (a : ℂ) • Fin.insertNth (α := fun _ ↦ ℂ) i₀ 1 z₁ +
          (b : ℂ) • Fin.insertNth (α := fun _ ↦ ℂ) i₀ 1 z₂ := by
      ext j; refine Fin.succAboveCases i₀ ?_ (fun k ↦ ?_) j
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same, mul_one]
        exact_mod_cast hab.symm
      · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Fin.insertNth_apply_succAbove]
    rw [hlin]; exact L.submodule.add_mem (L.submodule.smul_mem _ hz₁) (L.submodule.smul_mem _ hz₂)
  rw [show (L : Set _) ∩ B = (affineChart i₀).symm '' (A ∩ Metric.ball x₀ r₀) by
    ext y; simp only [Set.mem_inter_iff, Set.mem_image, B, A, SetLike.mem_coe]
    constructor
    · rintro ⟨hyL, z, hz, rfl⟩; exact ⟨z, ⟨hyL, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hzL, hzB⟩, rfl⟩; exact ⟨hzL, z, hzB, rfl⟩]
  exact (hA_conv.inter (convex_ball x₀ r₀)).isPreconnected.image _
    (continuous_affineChart_symm i₀).continuousOn

private noncomputable def glEmbedLin {n m : ℕ} (g : GL (Fin (n + 1)) ℂ) :
    (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun u := g.val.mulVec (fun j ↦ if h : j.val ≤ m then u ⟨j.val, by omega⟩ else 0)
  map_add' u v := by
    rw [show (fun j : Fin (n + 1) ↦ if h : j.val ≤ m then (u + v) ⟨j.val, by omega⟩ else 0) =
      (fun j ↦ if h : j.val ≤ m then u ⟨j.val, by omega⟩ else 0) +
        (fun j ↦ if h : j.val ≤ m then v ⟨j.val, by omega⟩ else 0) by
      ext j; dsimp; split_ifs <;> simp, Matrix.mulVec_add]
  map_smul' c u := by
    rw [show (fun j : Fin (n + 1) ↦ if h : j.val ≤ m then (c • u) ⟨j.val, by omega⟩ else 0) =
      c • (fun j ↦ if h : j.val ≤ m then u ⟨j.val, by omega⟩ else 0) by
      ext j; dsimp; split_ifs <;> simp, Matrix.mulVec_smul, RingHom.id_apply]

private lemma glEmbedLin_injective {n m : ℕ} (g : GL (Fin (n + 1)) ℂ) (hm : m ≤ n) :
    Function.Injective (glEmbedLin (m := m) g) := fun u v huv ↦ by
  have h1 := gl_mulVec_injective g huv
  ext i; simpa [show i.val ≤ m by omega] using congrFun h1 ⟨i.val, by omega⟩

private lemma range_map_glEmbedLin {n m : ℕ} (g : GL (Fin (n + 1)) ℂ) (hm : m ≤ n) :
    Set.range (map (glEmbedLin (m := m) g) (glEmbedLin_injective g hm)) =
      (glSubspace n m g : Set (ℙ ℂ (Fin (n + 1) → ℂ))) := by
  ext p; constructor
  · rintro ⟨q, rfl⟩
    induction q using Projectivization.ind with | h u hu =>
    rw [map_mk, SetLike.mem_coe, ← Subspace.mem_submodule_iff _
      ((map_ne_zero_iff _ (glEmbedLin_injective g hm)).mpr hu)]
    change g.val.mulVec (fun j ↦ if h : j.val ≤ m then u ⟨j.val, by omega⟩ else 0) ∈
      (glSubspace n m g).submodule
    rw [submodule_glSubspace]; refine _root_.Submodule.mem_map_of_mem ?_
    have hw : (fun j : Fin (n + 1) ↦ if h : j.val ≤ m then u ⟨j.val, by omega⟩ else 0) =
        ∑ i : Fin (m + 1), u i • Pi.single (⟨i.val, by omega⟩ : Fin (n + 1)) (1 : ℂ) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j.val, Nat.lt_succ_of_le hj⟩ (fun i _ hi ↦ by
          simp [show j ≠ (⟨i.val, by omega⟩ : Fin (n + 1)) from fun heq ↦
            hi (Fin.ext (by simpa using (congrArg Fin.val heq).symm))]) (by simp)]; simp
      · exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [show j ≠ (⟨i.val, by omega⟩ : Fin (n + 1)) from fun heq ↦
            hj (heq ▸ Nat.lt_succ_iff.mp i.isLt)]).symm
    rw [hw]; exact _root_.Submodule.sum_mem _ fun i _ ↦ _root_.Submodule.smul_mem _ _
      (_root_.Submodule.subset_span ⟨⟨i.val, by omega⟩, by dsimp; omega, rfl⟩)
  · intro hp
    induction p using Projectivization.ind with | h w hw =>
    have hw_sub : w ∈ (glSubspace n m g).submodule := (Subspace.mem_submodule_iff _ hw).mpr hp
    rw [submodule_glSubspace, _root_.Submodule.mem_map] at hw_sub
    obtain ⟨v, _, hv⟩ := hw_sub
    have hv' : g.val.mulVec v ≠ 0 := fun h0 ↦ hw (hv ▸ h0)
    have hv_zero : ∀ j : Fin (n + 1), m < j.val → v j = 0 :=
      (mk_mulVec_mem_glSubspace_iff g hv').mp
        ((show mk ℂ (g.val.mulVec v) hv' = mk ℂ w hw by congr 1) ▸ hp)
    let u : Fin (m + 1) → ℂ := fun i ↦ v ⟨i.val, by omega⟩
    have hu : u ≠ 0 := fun h0 ↦ hw <| by
      rw [← hv]; simp [show v = 0 from funext fun j ↦
        if hj : j.val ≤ m then congrFun h0 ⟨j.val, by omega⟩ else hv_zero j (by omega)]
    refine ⟨mk ℂ u hu, ?_⟩
    rw [map_mk]; congr 1; change g.val.mulVec _ = w; rw [← hv]; congr 1; ext j
    split_ifs with hj; exacts [rfl, (hv_zero j (by omega)).symm]

private noncomputable def embedShearMat {n m : ℕ} (c : ℂ) (a : Fin (m + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if h : i.val = m ∧ j.val < m then c * (a ⟨j.val, by omega⟩ / a (Fin.last m)) else 0

private lemma embedShearMat_mul_neg {n m : ℕ} (c : ℂ) (a : Fin (m + 1) → ℂ) :
    embedShearMat (n := n) c a * embedShearMat (n := n) (-c) a = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, embedShearMat, Matrix.of_apply]
  by_cases hi : i.val = m
  · by_cases hj : j.val < m
    · have hij : i ≠ j := fun h ↦ by subst h; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hterm_i : (if i = i then (1 : ℂ) else if h : i.val = m ∧ i.val < m then
            c * (a ⟨i.val, by omega⟩ / a (Fin.last m)) else 0) *
          (if i = j then 1 else if h : i.val = m ∧ j.val < m then
            -c * (a ⟨j.val, by omega⟩ / a (Fin.last m)) else 0) =
          -(c * (a ⟨j.val, by omega⟩ / a (Fin.last m))) := by simp [hij, hi, hj]
      rw [hterm_i, Finset.sum_eq_single j]
      · simp [hij, hi, hj]
      · intro k hk hkj
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkm : k.val ≠ m := fun h ↦ hki (Fin.ext (h.trans hi.symm))
        simp [hki.symm, hkj, hkm]
      · intro hj_not; exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj_not
    · rw [Finset.sum_eq_single i]
      · simp [hi, hj]
      · intro k _ hki
        have hkm : k.val ≠ m := fun h ↦ hki (Fin.ext (h.trans hi.symm))
        by_cases hkj : k = j
        · subst hkj; simp [hki.symm, hj]
        · simp [hkj, hkm]
      · simp
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki; simp [hki.symm, hi]
    · simp

private noncomputable def embedShearGL {n m : ℕ} (a : Fin (m + 1) → ℂ) : GL (Fin (n + 1)) ℂ :=
  ⟨embedShearMat (-1) a, embedShearMat 1 a,
    by simpa using embedShearMat_mul_neg (-1) a, embedShearMat_mul_neg 1 a⟩

private lemma embedShearGL_at_last {n m : ℕ} :
    embedShearGL (n := n) (Pi.single (Fin.last m) (1 : ℂ)) = 1 := by
  ext i j
  simp only [embedShearGL, embedShearMat, Units.val_one, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hij h
  · rfl
  · have hjne : (⟨j.val, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [Pi.single_eq_of_ne hjne]
  · rfl

private lemma continuousOn_embedShearGL {n m : ℕ} :
    ContinuousOn (embedShearGL (n := n) (m := m)) {a | a (Fin.last m) ≠ 0} := by
  let S : Set (Fin (m + 1) → ℂ) := {a | a (Fin.last m) ≠ 0}
  change ContinuousOn (embedShearGL (n := n) (m := m)) S
  rw [continuousOn_iff_continuous_domRestrict, Units.continuous_iff]
  have hentry (c : ℂ) (i j : Fin (n + 1)) : Continuous fun a : S ↦
      if i = j then (1 : ℂ)
      else if h : i.val = m ∧ j.val < m then
        c * (a.val ⟨j.val, by omega⟩ / a.val (Fin.last m)) else 0 := by
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (((continuous_apply _).comp continuous_subtypeVal).div
        ((continuous_apply (Fin.last m)).comp continuous_subtypeVal) (fun a ↦ a.property))
    · exact continuous_const
  exact ⟨continuous_matrix fun i j ↦ by
      simpa [embedShearGL, embedShearMat] using hentry (-1) i j,
    continuous_matrix fun i j ↦ by
      simpa [embedShearGL, embedShearMat] using hentry 1 i j⟩

private lemma glSubspace_pred_embedShearGL {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (g : GL (Fin (n + 1)) ℂ) (a : Fin (m + 1) → ℂ) (ha : a (Fin.last m) ≠ 0) :
    glSubspace n (m - 1) (g * embedShearGL a) =
      Subspace.map (glEmbedLin (m := m) g) (glEmbedLin_injective g hm) (hyperplane a) := by
  have ha_ne : a ≠ 0 := fun h ↦ ha (by simp [h])
  apply Subspace.submodule.injective
  refine _root_.Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [submodule_glSubspace_eq_span_glBasisVec _ (by omega : m - 1 ≤ n),
      Subspace.submodule_map, _root_.Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let j' : Fin (m + 1) := ⟨j.val, by omega⟩
    have hj'_ne : j' ≠ Fin.last m := fun h ↦ by
      have := congrArg Fin.val h; simp [j'] at this; omega
    let u : Fin (m + 1) → ℂ := fun i ↦
      if i = j' then 1 else if i = Fin.last m then -(a j' / a (Fin.last m)) else 0
    have hu_mem : u ∈ (hyperplane a).submodule := by
      rw [submodule_hyperplane, LinearMap.mem_ker]
      simp only [Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
      have hrest : ∑ i ∈ Finset.univ.erase (Fin.last m), a i * u i = a j' := by
        rw [Finset.sum_eq_single j' (fun i hi hij ↦ by
          simp [u, hij, (Finset.mem_erase.mp hi).1]) (by simp [hj'_ne])]
        simp [u]
      have h0 : a (Fin.last m) * u (Fin.last m) = -(a (Fin.last m) * (a j' / a (Fin.last m))) := by
        simp [u, hj'_ne.symm, mul_neg]
      rw [hrest, h0, mul_div_cancel₀ _ ha, neg_add_cancel]
    refine ⟨u, hu_mem, ?_⟩
    dsimp only [glBasisVec, glEmbedLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]; congr 1; ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (n + 1))
      (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp only [mul_one, ↓reduceIte, embedShearGL, embedShearMat, Matrix.of_apply]
    by_cases hij : i.val = j.val
    · have hi_eq : i = ⟨j.val, by omega⟩ := Fin.ext hij
      have hj_le : j.val ≤ m := by omega
      simp [hi_eq, hj_le, u, j', Fin.ext_iff]
    · have hi_ne : i ≠ ⟨j.val, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
      by_cases him : i.val = m
      · have hlt : j.val < m := by omega
        have hmj : m ≠ j.val := by omega
        simp [hi_ne, him, hlt, u, j', hmj, Fin.ext_iff]
      · by_cases hle : i.val ≤ m
        · have hne_j' : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ j' := fun h ↦ hij (congrArg Fin.val h)
          have hne_last : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun h ↦
            him (congrArg Fin.val h)
          simp [hi_ne, him, hle, u, hne_j', hne_last]
        · simp [hi_ne, him, hle]
  · rw [finrank_submodule_glSubspace _ (by omega : m - 1 ≤ n), Subspace.submodule_map,
      (_root_.Submodule.equivMapOfInjective (glEmbedLin (m := m) g)
        (glEmbedLin_injective g hm) _).symm.finrank_eq, finrank_submodule_hyperplane ha_ne]
    omega

private lemma convex_ball_macaulay_descent {n M : ℕ}
    {B : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hB_open : IsOpen B) (hB_ne : B.Nonempty)
    (hB_sub : ∀ L : Subspace ℂ (Fin (n + 1) → ℂ), IsPreconnected ((L : Set _) ∩ B))
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f B) :
    let D : ℕ → ℕ := fun m ↦ sSup {d : ℕ |
      Dense {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} |
        d + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))}}
    (∀ m ≤ n, Dense {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} |
      D m + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))}) ∧
    (∀ N, N + 1 ≤ spanFinrank (f '' B) → N ≤ D n) ∧
    (∀ m, 2 ≤ m → m ≤ n → ∀ A, 1 ≤ A → A ≤ D m →
      PaperLib.Nat.macaulayLowerDual m A ≤ D (m - 1)) := by
  intro D
  have hnonempty (m : ℕ) :
      Nonempty {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} :=
    let ⟨p, hp⟩ := hB_ne; let ⟨g, hgp⟩ := exists_glSubspace_mem m p; ⟨⟨g, p, hgp, hp⟩⟩
  have hbdd (m : ℕ) : BddAbove {d : ℕ |
      Dense {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} |
        d + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))}} := by
    refine ⟨M + 1, fun d hd ↦ ?_⟩
    have := hnonempty m; obtain ⟨g, hg⟩ := hd.nonempty; dsimp at hg
    have hle := spanFinrank_le_finrank (f '' ((glSubspace n m g.val : Set _) ∩ B))
    rw [Module.finrank_fin_fun] at hle; omega
  have hzero (m : ℕ) : 0 ∈ {d : ℕ |
      Dense {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} |
        d + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))}} := by
    change Dense _
    rw [show {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} |
        0 + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))} = Set.univ from
      Set.eq_univ_iff_forall.mpr fun g ↦ by
        simpa using one_le_spanFinrank_of_nonempty (g.property.image f)]
    exact dense_univ
  have hD_dense : ∀ m ≤ n, Dense {g : {g : GL (Fin (n + 1)) ℂ |
      ((glSubspace n m g : Set _) ∩ B).Nonempty} |
      D m + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))} :=
    fun m _ ↦ Nat.sSup_mem ⟨0, hzero m⟩ (hbdd m)
  refine ⟨hD_dense, fun N hN ↦ le_csSup (hbdd n) ?_, fun m hm2 hmn A hA1 hAD ↦ ?_⟩
  · change Dense _
    rw [show {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n n g : Set _) ∩ B).Nonempty} |
        N + 1 ≤ spanFinrank (f '' ((glSubspace n n g.val : Set _) ∩ B))} = Set.univ from
      Set.eq_univ_iff_forall.mpr fun g ↦ by simpa [glSubspace_self] using hN]
    exact dense_univ
  · refine le_csSup (hbdd (m - 1)) ?_
    change Dense _; rw [dense_iff_inter_open]; intro V hV hVne
    rw [isOpen_induced_iff] at hV; obtain ⟨W_g, hWg_open, rfl⟩ := hV
    obtain ⟨⟨g₀, hg₀_ne⟩, hg₀_W⟩ := hVne
    let U_m := {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty}
    let W_sub : Set U_m := Subtype.val ⁻¹'
      (W_g ∩ {g : GL (Fin (n + 1)) ℂ | ((glSubspace n (m - 1) g : Set _) ∩ B).Nonempty})
    have hg₀_m : g₀ ∈ U_m :=
      let ⟨p, hp1, hpB⟩ := hg₀_ne; ⟨p, glSubspace_mono (by omega : m - 1 ≤ m) g₀ hp1, hpB⟩
    obtain ⟨⟨g₁, hg₁_m⟩, ⟨⟨hg₁_W, hg₁_pred⟩, hg₁_D⟩⟩ :=
      (hD_dense m hmn).inter_open_nonempty W_sub
        ((hWg_open.inter (isOpen_glSubspace_inter_nonempty hB_open)).preimage
          continuous_subtypeVal) ⟨⟨g₀, hg₀_m⟩, hg₀_W, hg₀_ne⟩
    have hg₁_A : A + 1 ≤ spanFinrank (f '' ((glSubspace n m g₁ : Set _) ∩ B)) := by
      dsimp at hg₁_D; omega
    let ι : ℙ ℂ (Fin (m + 1) → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) :=
      map (glEmbedLin (m := m) g₁) (glEmbedLin_injective g₁ hmn)
    have hι_mdiff : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ι :=
      (contMDiff_map (glEmbedLin (m := m) g₁) (glEmbedLin_injective g₁ hmn) ⊤).mdifferentiable
        (by simp)
    have hι_inj : Function.Injective ι := fun p q h ↦ by
      induction p using Projectivization.ind with | h u hu =>
      induction q using Projectivization.ind with | h v hv =>
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp h
      exact (mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨c, glEmbedLin_injective g₁ hmn (by
        simpa [Units.smul_def, map_smul] using hc)⟩
    have himg_B : ι '' (ι ⁻¹' B) = (glSubspace n m g₁ : Set _) ∩ B := by
      rw [Set.image_preimage_eq_inter_range, range_map_glEmbedLin g₁ hmn, Set.inter_comm]
    let F_gl : (Fin (m + 1) → ℂ) → GL (Fin (n + 1)) ℂ := fun a ↦ g₁ * embedShearGL a
    have hF_cont : ContinuousOn F_gl {a | a (Fin.last m) ≠ 0} :=
      continuous_const.continuousOn.mul continuousOn_embedShearGL
    let W_a : Set (Fin (m + 1) → ℂ) := {a | a (Fin.last m) ≠ 0} ∩ F_gl ⁻¹' W_g
    let a₀ : Fin (m + 1) → ℂ := Pi.single (Fin.last m) 1
    have ha₀_ne : a₀ ≠ 0 := fun h ↦ by simpa [a₀] using congrFun h (Fin.last m)
    have ha₀_W : a₀ ∈ W_a := ⟨by simp [a₀], by
      change g₁ * embedShearGL a₀ ∈ W_g
      rwa [show a₀ = Pi.single (Fin.last m) 1 from rfl, embedShearGL_at_last, mul_one]⟩
    have hhyp₀ : ((hyperplane a₀ : Set _) ∩ ι ⁻¹' B).Nonempty := by
      have hsub₀ : glSubspace n (m - 1) g₁ =
          Subspace.map (glEmbedLin (m := m) g₁) (glEmbedLin_injective g₁ hmn) (hyperplane a₀) := by
        simpa [a₀, embedShearGL_at_last] using
          glSubspace_pred_embedShearGL (by omega) hmn g₁ a₀ (by simp [a₀])
      obtain ⟨p, hp1, hpB⟩ := hg₁_pred
      rw [hsub₀, SetLike.mem_coe, Subspace.mem_map_iff] at hp1
      obtain ⟨q, hqH, rfl⟩ := hp1; exact ⟨q, hqH, hpB⟩
    have hι_ind : Topology.IsInducing ι :=
      (hι_mdiff.continuous.isClosedEmbedding hι_inj).isEmbedding.isInducing
    obtain ⟨a, haW, _, ha_inter, ha_rank⟩ :=
      exists_hyperplane_restriction_holomorphic_homogeneous (by omega : 1 ≤ m)
        (hB_open.preimage hι_mdiff.continuous)
        (hι_ind.isPreconnected_image.mp (himg_B ▸ hB_sub (glSubspace n m g₁)))
        (hf.comp hι_mdiff.mdifferentiableOn (Set.mapsTo_preimage ι B))
        (by rwa [Set.image_comp, himg_B])
        (hF_cont.isOpen_inter_preimage
          (isOpen_ne_fun (continuous_apply (Fin.last m)) continuous_const) hWg_open)
        ⟨a₀, ha₀_W, ha₀_ne, hhyp₀⟩
    have himg_a : (glSubspace n (m - 1) (F_gl a) : Set _) ∩ B =
        ι '' ((hyperplane a : Set _) ∩ ι ⁻¹' B) := by
      rw [glSubspace_pred_embedShearGL (by omega) hmn g₁ a haW.1, Subspace.coe_map]
      change (ι '' (hyperplane a : Set _) ∩ B) = ι '' ((hyperplane a : Set _) ∩ ι ⁻¹' B)
      rw [Set.inter_comm, Set.image_inter_preimage, Set.inter_comm]
    have hg'_ne : ((glSubspace n (m - 1) (F_gl a) : Set _) ∩ B).Nonempty := by
      rw [himg_a]; exact ha_inter.image ι
    refine ⟨⟨F_gl a, hg'_ne⟩, haW.2, ?_⟩
    dsimp only [Set.mem_ofPred_eq]; rwa [himg_a, ← Set.image_comp]

/-- **Iterated holomorphic hyperplane restriction on projective subspaces**: for a holomorphic map
`f : U ⊂ ℙ^n(ℂ) → ℙ^M(ℂ)` on a connected open set `U` whose image spans projective dimension at
least `Nat.macaulayStaircase n a b` (`a + b + 1 ≤ n`), for every `m` in `[a + b + 1, n - 1]` or
`[a + 1, a + b]`, the locus of frames `g : GL (Fin (n + 1)) ℂ` whose `m`-plane `glSubspace n m g`
meets `U` and achieves the descending Macaulay staircase span-dimension bound is open in
`GL (Fin (n + 1)) ℂ` and dense among `m`-planes meeting `U`. -/
theorem glSubspace_spanProjDim_ge_isOpen_and_dense {n M a b : ℕ} (hab : a + b + 1 ≤ n)
    {U : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ)}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin M → ℂ) f U)
    (hspan : Nat.macaulayStaircase n a b ≤ spanProjDim (f '' U)) :
    let bound : ℕ → ℕ := fun m ↦
      if a + b + 1 ≤ m then Nat.macaulayStaircase m a b
      else Nat.macaulayStaircase m a (m - a - 1)
    ∀ m, ((a + b + 1 ≤ m ∧ m ≤ n - 1) ∨ (a + 1 ≤ m ∧ m ≤ a + b)) →
      IsOpen {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ U).Nonempty ∧
        bound m ≤ spanProjDim (f '' ((glSubspace n m g : Set _) ∩ U))} ∧
      Dense {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ U).Nonempty} |
        bound m ≤ spanProjDim (f '' ((glSubspace n m g.val : Set _) ∩ U))} := by
  intro bound m hm
  have h1_span : 1 ≤ spanProjDim (f '' U) := (Nat.one_le_macaulayStaircase n a b).trans hspan
  have hU_ne : (f '' U).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, spanProjDim_empty] at h1_span; omega
  have hspan_fin : Nat.macaulayStaircase n a b + 1 ≤ spanFinrank (f '' U) :=
    (le_spanProjDim_iff hU_ne _).mp hspan
  have hopen : IsOpen {g : GL (Fin (n + 1)) ℂ |
      ((glSubspace n m g : Set _) ∩ U).Nonempty ∧
      bound m ≤ spanProjDim (f '' ((glSubspace n m g : Set _) ∩ U))} := by
    rw [show {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ U).Nonempty ∧
        bound m ≤ spanProjDim (f '' ((glSubspace n m g : Set _) ∩ U))} =
        {g : GL (Fin (n + 1)) ℂ |
          ((glSubspace n m g : Set _) ∩ U).Nonempty ∧
          bound m + 1 ≤ spanFinrank (f '' ((glSubspace n m g : Set _) ∩ U))} by
      ext g; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hg; exact le_spanProjDim_iff (hg.image f) _]
    exact isOpen_glSubspace_spanFinrank_ge hU hf.continuousOn (bound m + 1)
  refine ⟨hopen, dense_iff_inter_open.mpr fun V hV hVne ↦ ?_⟩
  rw [isOpen_induced_iff] at hV; obtain ⟨W_g, hWg_open, rfl⟩ := hV
  obtain ⟨⟨g₀, p₀, hp₀F, hp₀U⟩, hg₀W⟩ := hVne
  obtain ⟨i₀, x₀, r₀, _, hp₀B, hB_open, hBU, hB_sub⟩ := exists_convex_affineBall_subset hU hp₀U
  let B := ((affineChart i₀).symm '' Metric.ball x₀ r₀ : Set (ℙ ℂ (Fin (n + 1) → ℂ)))
  have hfin_eq : spanFinrank (f '' B) = spanFinrank (f '' U) :=
    spanFinrank_image_eq_of_isOpen_of_isPreconnected hU hUc hB_open ⟨p₀, hp₀B⟩ hBU hf
  obtain ⟨hD_dense, hDn, hstep⟩ :=
    convex_ball_macaulay_descent hB_open ⟨p₀, hp₀B⟩ hB_sub (hf.mono hBU)
  obtain ⟨htop, hbot⟩ := Nat.macaulayStaircase_descent hab (hDn _ (hfin_eq ▸ hspan_fin)) hstep
  have hm_le : m ≤ n := by rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hbound_le : bound m ≤ sSup {d : ℕ | Dense {g : {g : GL (Fin (n + 1)) ℂ |
      ((glSubspace n m g : Set _) ∩ B).Nonempty} |
      d + 1 ≤ spanFinrank (f '' ((glSubspace n m g.val : Set _) ∩ B))}} := by
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show bound m = Nat.macaulayStaircase m a b from ite_eq_left_iff.mpr (absurd h1)]
      exact htop m h1 h2
    · rw [show bound m = Nat.macaulayStaircase m a (m - a - 1) from
        ite_eq_right_iff.mpr fun _ ↦ by omega]
      exact hbot m h1 h2
  let W_B : Set {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ B).Nonempty} :=
    Subtype.val ⁻¹' W_g
  obtain ⟨⟨g', p', hp'F, hp'B⟩, hg'W, hg'_rank⟩ :=
    (hD_dense m hm_le).inter_open_nonempty W_B
      (hWg_open.preimage continuous_subtypeVal) ⟨⟨g₀, p₀, hp₀F, hp₀B⟩, hg₀W⟩
  have hg'_ne : ((glSubspace n m g' : Set _) ∩ U).Nonempty := ⟨p', hp'F, hBU hp'B⟩
  refine ⟨⟨g', hg'_ne⟩, hg'W, ?_⟩
  rw [Set.mem_ofPred_eq, le_spanProjDim_iff (hg'_ne.image f)]
  have hmono : spanFinrank (f '' ((glSubspace n m g' : Set _) ∩ B)) ≤
      spanFinrank (f '' ((glSubspace n m g' : Set _) ∩ U)) :=
    spanFinrank_mono (Set.image_mono (Set.inter_subset_inter_right _ hBU))
  dsimp only [Set.mem_ofPred_eq, B] at hg'_rank; dsimp only [B] at hbound_le hmono; omega

/-- **Holomorphic non-vacuity witness**: the globally holomorphic degree-2 Veronese-type map
`[v₀ : v₁ : v₂ : v₃] ↦ [v₀² : v₁² : v₂² : v₃² : v₀ v₁ : v₂ v₃]` from `ℙ³(ℂ)` to `ℙ⁵(ℂ)` satisfies
`Nat.macaulayStaircase 3 0 1 = 5 ≤ spanProjDim (f '' Set.univ)`, so
`glSubspace_spanProjDim_ge_isOpen_and_dense` yields open dense loci of `2`-planes spanning
projective dimension at least `4` (`Nat.macaulayStaircase 2 0 1`) and of projective lines spanning
projective dimension at least `2` (`Nat.macaulayStaircase 1 0 0`). -/
theorem glSubspace_spanProjDim_ge_witness :
    ∃ f : ℙ ℂ (Fin 4 → ℂ) → ℙ ℂ (Fin 6 → ℂ),
      MDifferentiableOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) f Set.univ ∧
      Nat.macaulayStaircase 3 0 1 = 5 ∧
      Nat.macaulayStaircase 3 0 1 ≤ spanProjDim (f '' Set.univ) ∧
      (IsOpen {g : GL (Fin 4) ℂ |
          ((glSubspace 3 2 g : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ).Nonempty ∧
          4 ≤ spanProjDim (f '' ((glSubspace 3 2 g : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ))} ∧
        Dense {g : {g : GL (Fin 4) ℂ |
            ((glSubspace 3 2 g : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ).Nonempty} |
          4 ≤ spanProjDim (f '' ((glSubspace 3 2 g.val : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ))}) ∧
      (IsOpen {g : GL (Fin 4) ℂ |
          ((glSubspace 3 1 g : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ).Nonempty ∧
          2 ≤ spanProjDim (f '' ((glSubspace 3 1 g : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ))} ∧
        Dense {g : {g : GL (Fin 4) ℂ |
            ((glSubspace 3 1 g : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ).Nonempty} |
          2 ≤ spanProjDim (f '' ((glSubspace 3 1 g.val : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ Set.univ))}) := by
  let F : (Fin 4 → ℂ) → (Fin 6 → ℂ) :=
    fun v ↦ ![v 0 ^ 2, v 1 ^ 2, v 2 ^ 2, v 3 ^ 2, v 0 * v 1, v 2 * v 3]
  have hF0 (v : Fin 4 → ℂ) (hv : v ≠ 0) : F v ≠ 0 := fun h0 ↦ hv <| by
    ext i; fin_cases i
    · exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 0)
    · exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 1)
    · exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 2)
    · exact sq_eq_zero_iff.mp (by simpa [F] using congrFun h0 3)
  let f : ℙ ℂ (Fin 4 → ℂ) → ℙ ℂ (Fin 6 → ℂ) := fun x ↦ mk ℂ (F x.rep) (hF0 x.rep x.rep_ne_zero)
  have hf_mk (v : Fin 4 → ℂ) (hv : v ≠ 0) : f (mk ℂ v hv) = mk ℂ (F v) (hF0 v hv) := by
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ v hv
    refine (mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨c ^ 2, ?_⟩
    ext i; fin_cases i <;> simp [F, ← hc, Units.smul_def, smul_eq_mul] <;> ring
  have hcoord (i : Fin 4) : ContDiff ℂ ω fun v : Fin 4 → ℂ ↦ v i :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).contDiff
  have hf_diff : MDifferentiableOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) f Set.univ :=
    ((contMDiff_of_contDiffOn ((contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hcoord 0).pow 2
      · exact (hcoord 1).pow 2
      · exact (hcoord 2).pow 2
      · exact (hcoord 3).pow 2
      · exact (hcoord 0).mul (hcoord 1)
      · exact (hcoord 2).mul (hcoord 3)).contDiffOn)
      hF0 hf_mk).mdifferentiable (by simp)).mdifferentiableOn
  have hf_span_fin : 6 ≤ spanFinrank (f '' Set.univ) := by
    let v : Fin 6 → Fin 6 → ℂ :=
      ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 1]]
    have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc4 : c 4 = 0 := by simpa [v, Fin.sum_univ_six] using congrFun hc 4
      have hc5 : c 5 = 0 := by simpa [v, Fin.sum_univ_six] using congrFun hc 5
      have hc0 : c 0 = 0 := by simpa [v, Fin.sum_univ_six, hc4] using congrFun hc 0
      have hc1 : c 1 = 0 := by simpa [v, Fin.sum_univ_six, hc4] using congrFun hc 1
      have hc2 : c 2 = 0 := by simpa [v, Fin.sum_univ_six, hc5] using congrFun hc 2
      have hc3 : c 3 = 0 := by simpa [v, Fin.sum_univ_six, hc5] using congrFun hc 3
      fin_cases i <;> assumption
    have hle : _root_.Submodule.span ℂ (Set.range v) ≤ (Subspace.span (f '' Set.univ)).submodule :=
      _root_.Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        have hmk {u : Fin 4 → ℂ} (hu : u ≠ 0) :
            F u ∈ (Subspace.span (f '' Set.univ)).submodule :=
          (Subspace.mem_submodule_iff _ (hF0 u hu)).mpr
            (hf_mk u hu ▸ Subspace.subset_span _ ⟨mk ℂ u hu, Set.mem_univ _, rfl⟩)
        fin_cases i
        · simpa [v, F] using hmk (u := ![1, 0, 0, 0]) (fun h ↦ by simpa using congrFun h 0)
        · simpa [v, F] using hmk (u := ![0, 1, 0, 0]) (fun h ↦ by simpa using congrFun h 1)
        · simpa [v, F] using hmk (u := ![0, 0, 1, 0]) (fun h ↦ by simpa using congrFun h 2)
        · simpa [v, F] using hmk (u := ![0, 0, 0, 1]) (fun h ↦ by simpa using congrFun h 3)
        · simpa [v, F] using hmk (u := ![1, 1, 0, 0]) (fun h ↦ by simpa using congrFun h 0)
        · simpa [v, F] using hmk (u := ![0, 0, 1, 1]) (fun h ↦ by simpa using congrFun h 2)
    calc (6 : ℕ) = Module.finrank ℂ (_root_.Submodule.span ℂ (Set.range v)) := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ spanFinrank (f '' Set.univ) := by
            rw [spanFinrank_def]; exact _root_.Submodule.finrank_mono hle
  have hne_univ : (f '' Set.univ).Nonempty :=
    ⟨f (mk ℂ ![1, 0, 0, 0] (fun h ↦ by simpa using congrFun h 0)), ⟨_, Set.mem_univ _, rfl⟩⟩
  have hspan : Nat.macaulayStaircase 3 0 1 ≤ spanProjDim (f '' Set.univ) := by
    rw [le_spanProjDim_iff hne_univ]; simpa [Nat.macaulayStaircase_zero_a] using hf_span_fin
  have hdesc := glSubspace_spanProjDim_ge_isOpen_and_dense (a := 0) (b := 1) (by omega)
    isOpen_univ isPreconnected_univ hf_diff hspan
  refine ⟨f, hf_diff, by simp, hspan, ?_, ?_⟩
  · simpa using hdesc 2 (Or.inl ⟨by omega, by omega⟩)
  · simpa using hdesc 1 (Or.inr ⟨by omega, by omega⟩)

end IteratedRestriction

end Projectivization
