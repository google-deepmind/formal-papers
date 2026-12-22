module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Combinatorics.BooleanFunction.Symmetric
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.Nat.Choose.Central

/-!
# Odd Majority Function, Exact Influences, and Asymptotic Total Influence

This module formalizes the odd majority Boolean function $\mathrm{Maj}_{2k+1}$ on the hypercube
`Fin (2 * k + 1) → Bool` in both $\{0, 1\}$-valued (`BooleanFunction.majorityBool`) and
$\{\pm 1\}$-valued (`BooleanFunction.majorityFun`) encodings, following Ryan O'Donnell,
*Analysis of Boolean Functions* (Cambridge University Press, 2014, Section 2.3, Proposition 2.22).
We establish its equivalence with the sign of the Rademacher sum $\sum_{i=1}^{2k+1} \sigma(x_i)$,
its permutation symmetry and oddness under bitwise negation, its zero mean and unit variance,
its exact coordinate and total influences in terms of the central binomial coefficient
$\binom{2k}{k}$, explicit two-sided central binomial bounds, and the asymptotic scaling
$\mathbf{I}[\mathrm{Maj}_{2k+1}] = \Theta(\sqrt{2k + 1})$.

## Main declarations

- `BooleanFunction.majorityBool`, `BooleanFunction.majorityFun`: Boolean and $\{\pm 1\}$-valued
  odd majority functions on `Fin (2 * k + 1) → Bool`, with characterization lemmas
  `BooleanFunction.majorityBool_eq_true_iff`, `BooleanFunction.majorityBool_eq_false_iff`,
  `BooleanFunction.majorityFun_eq_one_iff`, and `BooleanFunction.majorityFun_eq_neg_one_iff`.
- `BooleanFunction.sum_boolSign_fin_odd`, `BooleanFunction.sum_boolSign_fin_odd_ne_zero`,
  `BooleanFunction.majorityFun_eq_one_iff_sum_boolSign_pos`,
  `BooleanFunction.majorityFun_eq_neg_one_iff_sum_boolSign_neg`: representation of the Rademacher
  sum $(2k + 1) - 2|S(x)|$, parity non-vanishing on odd-dimensional cubes, and sign equivalence.
- `BooleanFunction.isBoolValued_majorityFun`, `BooleanFunction.isSymmetric_majorityBool`,
  `BooleanFunction.isSymmetric_majorityFun`, `BooleanFunction.majorityBool_not`,
  `BooleanFunction.majorityFun_not`, `BooleanFunction.cubeExpect_majorityFun`,
  `BooleanFunction.cubeVar_majorityFun`: structural symmetry, anti-symmetry under bitwise
  negation, balance ($\mathbb{E}[\mathrm{Maj}_{2k+1}] = 0$), and unit variance
  ($\mathrm{Var}[\mathrm{Maj}_{2k+1}] = 1$).
- `BooleanFunction.majorityBool_ne_flipCoord_iff`, `BooleanFunction.majorityFun_ne_flipCoord_iff`,
  `BooleanFunction.coordInf_majorityFun`, `BooleanFunction.totalInf_majorityFun`: coordinate
  pivotal-configuration characterization, exact coordinate influence $\binom{2k}{k} / 2^{2k}$, and
  exact total influence $(2k + 1)\binom{2k}{k} / 2^{2k}$.
- `BooleanFunction.choose_two_mul_le`, `BooleanFunction.le_choose_two_mul`,
  `BooleanFunction.sqrt_div_two_le_totalInf_majorityFun`,
  `BooleanFunction.totalInf_majorityFun_le_sqrt_two_mul`,
  `BooleanFunction.isTheta_totalInf_majorityFun`, `BooleanFunction.totalInf_majorityFun_zero`,
  `BooleanFunction.totalInf_majorityFun_one`: elementary inductive central binomial bounds,
  explicit $\bigl[\frac{1}{2}\sqrt{2k+1},\, \sqrt{2}\sqrt{2k+1}\bigr]$ sandwich for all
  $k \in \mathbb{N}$, $\Theta(\sqrt{2k+1})$ asymptotics, and small-parameter evaluations.

## References

* Gorgi Pavlov, *The Banach-Butterfly Invariant: Influence-Adaptive Walsh Geometry for Ternary
  Polynomial Threshold Functions*, arXiv:2605.01637 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)

/-! ### Odd Majority Definitions and Rademacher Sign Representation -/

/-- The Boolean odd majority function $\mathrm{Maj}_{2k+1} : \{0, 1\}^{2k+1} \to \{0, 1\}$,
returning `true` if and only if at least $k + 1$ coordinates of $x$ equal `true`. -/
def majorityBool (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Bool :=
  decide (k + 1 ≤ (boolSupport x).card)

/-- Definitional unfolding of `BooleanFunction.majorityBool`. -/
lemma majorityBool_def (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    majorityBool k x = decide (k + 1 ≤ (boolSupport x).card) := by rfl

/-- `BooleanFunction.majorityBool` evaluates to `true` iff at least $k + 1$ coordinates are
`true`. -/
@[simp, grind =]
lemma majorityBool_eq_true_iff {k : ℕ} {x : Fin (2 * k + 1) → Bool} :
    majorityBool k x = true ↔ k + 1 ≤ (boolSupport x).card := by
  exact decide_eq_true_iff

/-- `BooleanFunction.majorityBool` evaluates to `false` iff at most $k$ coordinates are `true`. -/
@[simp, grind =]
lemma majorityBool_eq_false_iff {k : ℕ} {x : Fin (2 * k + 1) → Bool} :
    majorityBool k x = false ↔ (boolSupport x).card ≤ k := by
  rw [majorityBool_def, decide_eq_false_iff_not]
  omega

/-- The $\{\pm 1\}$-valued odd majority function $\mathrm{Maj}_{2k+1} : \{0, 1\}^{2k+1} \to
\mathbb{R}$, evaluating to $+1$ when at most $k$ coordinates are `true` and to $-1$ when at least
$k + 1$ coordinates are `true`. -/
def majorityFun (k : ℕ) (x : Fin (2 * k + 1) → Bool) : ℝ :=
  CommunicationComplexity.boolSign (majorityBool k x)

/-- Definitional unfolding of `BooleanFunction.majorityFun`. -/
lemma majorityFun_def (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    majorityFun k x = CommunicationComplexity.boolSign (majorityBool k x) := by rfl

/-- `BooleanFunction.majorityFun` evaluates to $1$ iff at most $k$ coordinates are `true`. -/
@[simp]
lemma majorityFun_eq_one_iff {k : ℕ} {x : Fin (2 * k + 1) → Bool} :
    majorityFun k x = 1 ↔ (boolSupport x).card ≤ k := by
  have h : majorityFun k x = 1 ↔ majorityBool k x = false := by
    rw [majorityFun_def]
    cases majorityBool k x <;> norm_num
  exact h.trans majorityBool_eq_false_iff

/-- `BooleanFunction.majorityFun` evaluates to $-1$ iff at least $k + 1$ coordinates are
`true`. -/
@[simp]
lemma majorityFun_eq_neg_one_iff {k : ℕ} {x : Fin (2 * k + 1) → Bool} :
    majorityFun k x = -1 ↔ k + 1 ≤ (boolSupport x).card := by
  have h : majorityFun k x = -1 ↔ majorityBool k x = true := by
    rw [majorityFun_def]
    cases majorityBool k x <;> norm_num
  exact h.trans majorityBool_eq_true_iff

/-- Exact identity relating the Rademacher coordinate sum $\sum_i \sigma(x_i)$ on
`Fin (2 * k + 1)` to the Hamming weight $|S(x)|$. -/
theorem sum_boolSign_fin_odd (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    (∑ i : Fin (2 * k + 1), CommunicationComplexity.boolSign (x i)) =
      ((2 * k + 1 : ℕ) : ℝ) - 2 * ((boolSupport x).card : ℝ) := by
  have hpt : ∀ b : Bool,
      CommunicationComplexity.boolSign b = 1 - 2 * (if b = true then (1 : ℝ) else 0) := by
    intro b; cases b <;> norm_num
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, ← boolSupport_def]

/-- On an odd-dimensional cube `Fin (2 * k + 1) → Bool`, the Rademacher sum $\sum_i \sigma(x_i)$
never vanishes. -/
theorem sum_boolSign_fin_odd_ne_zero (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    (∑ i : Fin (2 * k + 1), CommunicationComplexity.boolSign (x i)) ≠ 0 := by
  rw [sum_boolSign_fin_odd]
  intro h
  have hnat : 2 * k + 1 = 2 * (boolSupport x).card := by
    exact_mod_cast (by push_cast at h ⊢; linarith :
      ((2 * k + 1 : ℕ) : ℝ) = ((2 * (boolSupport x).card : ℕ) : ℝ))
  omega

/-- `BooleanFunction.majorityFun` equals $+1$ if and only if the Rademacher sum
$\sum_i \sigma(x_i)$ is strictly positive. -/
theorem majorityFun_eq_one_iff_sum_boolSign_pos (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    majorityFun k x = 1 ↔
      0 < ∑ i : Fin (2 * k + 1), CommunicationComplexity.boolSign (x i) := by
  rw [majorityFun_eq_one_iff, sum_boolSign_fin_odd]
  refine ⟨fun hc ↦ ?_, fun hpos ↦ ?_⟩
  · have hcr : ((boolSupport x).card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hc
    push_cast
    linarith
  · have hlt : 2 * (boolSupport x).card < 2 * k + 1 := by
      exact_mod_cast (by push_cast at hpos ⊢; linarith :
        ((2 * (boolSupport x).card : ℕ) : ℝ) < ((2 * k + 1 : ℕ) : ℝ))
    omega

/-- `BooleanFunction.majorityFun` equals $-1$ if and only if the Rademacher sum
$\sum_i \sigma(x_i)$ is strictly negative. -/
theorem majorityFun_eq_neg_one_iff_sum_boolSign_neg (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    majorityFun k x = -1 ↔
      (∑ i : Fin (2 * k + 1), CommunicationComplexity.boolSign (x i)) < 0 := by
  rw [majorityFun_eq_neg_one_iff, sum_boolSign_fin_odd]
  refine ⟨fun hc ↦ ?_, fun hneg ↦ ?_⟩
  · have hcr : (k : ℝ) + 1 ≤ ((boolSupport x).card : ℝ) := by exact_mod_cast hc
    push_cast
    linarith
  · have hlt : 2 * k + 1 < 2 * (boolSupport x).card := by
      exact_mod_cast (by push_cast at hneg ⊢; linarith :
        ((2 * k + 1 : ℕ) : ℝ) < ((2 * (boolSupport x).card : ℕ) : ℝ))
    omega

/-! ### Symmetry, Bitwise-Negation Oddness, Balance, and Unit Variance -/

/-- `BooleanFunction.majorityFun` takes values in $\{1, -1\}$. -/
theorem isBoolValued_majorityFun (k : ℕ) : IsBoolValued (majorityFun k) := by
  exact isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (majorityBool k x)

/-- `BooleanFunction.majorityBool` is invariant under all coordinate permutations. -/
theorem isSymmetric_majorityBool (k : ℕ) : IsSymmetric (majorityBool k) := by
  exact isSymmetric_iff_card_boolSupport_eq.mpr fun _ _ hxy ↦ by simp only [majorityBool_def, hxy]

/-- `BooleanFunction.majorityFun` is invariant under all coordinate permutations. -/
theorem isSymmetric_majorityFun (k : ℕ) : IsSymmetric (majorityFun k) := by
  exact isSymmetric_iff_card_boolSupport_eq.mpr fun _ _ hxy ↦ by
    simp only [majorityFun_def, majorityBool_def, hxy]

private lemma boolSupport_not_fin {n : ℕ} (x : Fin n → Bool) :
    boolSupport (fun i ↦ !x i) = (boolSupport x)ᶜ := by
  ext i
  simp [mem_boolSupport_iff]

/-- Bitwise negation flips the output of `BooleanFunction.majorityBool`. -/
theorem majorityBool_not (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    majorityBool k (fun i ↦ !x i) = !majorityBool k x := by
  have hle : (boolSupport x).card ≤ 2 * k + 1 := by
    simpa using Finset.card_le_univ (boolSupport x)
  have hcard : (boolSupport (fun i ↦ !x i)).card = 2 * k + 1 - (boolSupport x).card := by
    rw [boolSupport_not_fin, Finset.card_compl, Fintype.card_fin]
  cases h : majorityBool k x
  · have hc := majorityBool_eq_false_iff.mp h
    exact majorityBool_eq_true_iff.mpr (by omega)
  · have hc := majorityBool_eq_true_iff.mp h
    exact majorityBool_eq_false_iff.mpr (by omega)

/-- `BooleanFunction.majorityFun` is odd under bitwise negation $x \mapsto \neg x$. -/
theorem majorityFun_not (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    majorityFun k (fun i ↦ !x i) = -majorityFun k x := by
  rw [majorityFun_def, majorityBool_not, boolSign_not, ← majorityFun_def]

/-- `BooleanFunction.majorityFun` is balanced: $\mathbb{E}[\mathrm{Maj}_{2k+1}] = 0$. -/
@[simp]
theorem cubeExpect_majorityFun (k : ℕ) : cubeExpect (majorityFun k) = 0 := by
  let negEquiv : (Fin (2 * k + 1) → Bool) ≃ (Fin (2 * k + 1) → Bool) :=
    { toFun := fun x i ↦ !x i
      invFun := fun x i ↦ !x i
      left_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i)
      right_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i) }
  have heq : cubeExpect (majorityFun k) = -cubeExpect (majorityFun k) := by
    conv_lhs => rw [← cubeExpect_comp_equiv negEquiv (majorityFun k)]
    simp_rw [negEquiv, Equiv.coe_fn_mk, majorityFun_not, cubeExpect_neg]
  linarith

/-- `BooleanFunction.majorityFun` has unit variance: $\mathrm{Var}[\mathrm{Maj}_{2k+1}] = 1$. -/
@[simp]
theorem cubeVar_majorityFun (k : ℕ) : cubeVar (majorityFun k) = 1 := by
  rw [(isBoolValued_majorityFun k).cubeVar_eq, cubeExpect_majorityFun]
  norm_num

/-! ### Exact Coordinate and Total Influences -/

private lemma card_boolSupport_eq_erase_filter {n : ℕ} (i : Fin n) (y : Fin n → Bool) :
    (boolSupport y).card =
      ((Finset.univ.erase i).filter (fun j ↦ y j = true)).card +
        if y i = true then 1 else 0 := by
  have herase : (boolSupport y).erase i = (Finset.univ.erase i).filter (fun j ↦ y j = true) := by
    ext j
    simp [mem_boolSupport_iff, and_comm]
  rw [← herase]
  split_ifs with hyi
  · exact (Finset.card_erase_add_one (mem_boolSupport_iff.mpr hyi)).symm
  · have hnot : i ∉ boolSupport y := by simpa [mem_boolSupport_iff] using hyi
    rw [Finset.erase_eq_of_notMem hnot, add_zero]

/-- Coordinate $i$ is pivotal for `BooleanFunction.majorityBool` at $x$ if and only if exactly $k$
of the remaining $2k$ coordinates in `Finset.univ.erase i` equal `true`. -/
theorem majorityBool_ne_flipCoord_iff (k : ℕ) (i : Fin (2 * k + 1))
    (x : Fin (2 * k + 1) → Bool) :
    majorityBool k x ≠ majorityBool k (flipCoord i x) ↔
      ((Finset.univ.erase i).filter (fun j ↦ x j = true)).card = k := by
  have hsame : (Finset.univ.erase i).filter (fun j ↦ flipCoord i x j = true) =
      (Finset.univ.erase i).filter (fun j ↦ x j = true) :=
    Finset.filter_congr fun j hj ↦ by rw [flipCoord_of_ne x (Finset.ne_of_mem_erase hj)]
  have hx := card_boolSupport_eq_erase_filter i x
  have hfx := card_boolSupport_eq_erase_filter i (flipCoord i x)
  rw [hsame, flipCoord_same] at hfx
  rw [majorityBool_def, majorityBool_def, hx, hfx]
  cases hxi : x i <;> simp <;> omega

/-- Coordinate $i$ is pivotal for `BooleanFunction.majorityFun` at $x$ if and only if exactly $k$
of the remaining $2k$ coordinates in `Finset.univ.erase i` equal `true`. -/
theorem majorityFun_ne_flipCoord_iff (k : ℕ) (i : Fin (2 * k + 1))
    (x : Fin (2 * k + 1) → Bool) :
    majorityFun k x ≠ majorityFun k (flipCoord i x) ↔
      ((Finset.univ.erase i).filter (fun j ↦ x j = true)).card = k := by
  have hsign : majorityFun k x ≠ majorityFun k (flipCoord i x) ↔
      majorityBool k x ≠ majorityBool k (flipCoord i x) := by
    rw [majorityFun_def, majorityFun_def]
    cases majorityBool k x <;> cases majorityBool k (flipCoord i x) <;> norm_num
  exact hsign.trans (majorityBool_ne_flipCoord_iff k i x)

private lemma card_pivotal_majorityFun (k : ℕ) (i : Fin (2 * k + 1)) :
    (Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool ↦
      majorityFun k x ≠ majorityFun k (flipCoord i x))).card =
      2 * Nat.choose (2 * k) k := by
  have hfilter : Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool ↦
        majorityFun k x ≠ majorityFun k (flipCoord i x)) =
      Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool ↦
        ((Finset.univ.erase i).filter (fun j ↦ x j = true)).card = k) :=
    Finset.filter_congr fun x _ ↦ majorityFun_ne_flipCoord_iff k i x
  rw [hfilter]
  let P : Finset (Bool × Finset (Fin (2 * k + 1))) :=
    (Finset.univ : Finset Bool) ×ˢ Finset.powersetCard k (Finset.univ.erase i)
  have hbij : (Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool ↦
        ((Finset.univ.erase i).filter (fun j ↦ x j = true)).card = k)).card = P.card := by
    refine Finset.card_bij
      (fun x _ ↦ (x i, (Finset.univ.erase i).filter (fun j ↦ x j = true))) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hx.2⟩⟩
    · intro x₁ _ x₂ _ hpair
      injection hpair with hxi hset
      funext j
      by_cases hji : j = i
      · exact hji ▸ hxi
      · have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hiff : x₁ j = true ↔ x₂ j = true := by
          simpa [Finset.mem_filter, hjmem] using Finset.ext_iff.mp hset j
        exact Bool.eq_iff_iff.mpr hiff
    · intro ⟨b, T⟩ hbT
      rcases Finset.mem_product.mp hbT with ⟨_, hT⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hfilt : (Finset.univ.erase i).filter
          (fun j ↦ (if j = i then b else decide (j ∈ T)) = true) = T := by
        ext j
        constructor
        · intro hj
          rcases Finset.mem_filter.mp hj with ⟨hjer, hjtrue⟩
          simpa [Finset.ne_of_mem_erase hjer] using hjtrue
        · intro hjT
          have hjer : j ∈ Finset.univ.erase i := hTsub hjT
          exact Finset.mem_filter.mpr ⟨hjer, by simp [Finset.ne_of_mem_erase hjer, hjT]⟩
      exact ⟨fun j ↦ if j = i then b else decide (j ∈ T),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilt, hTcard]⟩,
        Prod.ext (by simp) hfilt⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rfl

/-- Exact coordinate influence of odd majority (O'Donnell, Proposition 2.22):
$\mathrm{Inf}_i[\mathrm{Maj}_{2k+1}] = \binom{2k}{k} / 2^{2k}$. -/
theorem coordInf_majorityFun (k : ℕ) (i : Fin (2 * k + 1)) :
    coordInf i (majorityFun k) = (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  rw [(isBoolValued_majorityFun k).coordInf_eq_prob_ne_flipCoord i, card_pivotal_majorityFun,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

/-- Exact total influence of odd majority (O'Donnell, Proposition 2.22):
$\mathbf{I}[\mathrm{Maj}_{2k+1}] = (2k + 1)\binom{2k}{k} / 2^{2k}$. -/
theorem totalInf_majorityFun (k : ℕ) :
    totalInf (majorityFun k) =
      ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  rw [totalInf_def]
  simp_rw [coordInf_majorityFun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_assoc]

/-- Concrete evaluation at $k = 0$: on `Fin 1`, the dictator $\mathrm{Maj}_1$ has total influence
$1$. -/
@[simp]
theorem totalInf_majorityFun_zero : totalInf (majorityFun 0) = 1 := by
  rw [totalInf_majorityFun]
  norm_num

/-- Concrete evaluation at $k = 1$: on `Fin 3`, $\mathrm{Maj}_3$ has total influence $3 / 2$. -/
theorem totalInf_majorityFun_one : totalInf (majorityFun 1) = 3 / 2 := by
  rw [totalInf_majorityFun]
  norm_num

/-! ### Central Binomial Bounds and $\Theta(\sqrt{2k + 1})$ Asymptotics -/

private lemma succ_mul_choose_two_mul_succ (k : ℕ) :
    ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
  have hnat := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hnat
  exact_mod_cast hnat

/-- Upper central binomial bound: $\binom{2k}{k} \le 4^k / \sqrt{k + 1}$ for all
$k \in \mathbb{N}$. -/
theorem choose_two_mul_le (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k / Real.sqrt ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hrad : (2 * (k : ℝ) + 1) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤
        2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [mul_pow, Real.sq_sqrt hk2.le, Real.sq_sqrt hk1.le]
      push_cast
      nlinarith
    refine le_of_mul_le_mul_left ?_ hk1
    rw [succ_mul_choose_two_mul_succ]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hk1) (Real.sqrt_pos.mpr hk2)]
    calc
      2 * (2 * (k : ℝ) + 1) * (4 : ℝ) ^ k * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
          = 2 * (4 : ℝ) ^ k * ((2 * (k : ℝ) + 1) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by ring
      _ ≤ 2 * (4 : ℝ) ^ k * (2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = ((k : ℝ) + 1) * (4 : ℝ) ^ (k + 1) * Real.sqrt ((k : ℝ) + 1) := by rw [pow_succ]; ring

private lemma four_pow_div_two_sqrt_le_choose_succ (m : ℕ) :
    (4 : ℝ) ^ (m + 1) / (2 * Real.sqrt ((m : ℝ) + 1)) ≤
      (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    set x : ℝ := (m : ℝ) + 1
    have hx : 0 < x := by positivity
    have hx1 : 0 < x + 1 := by positivity
    have hrec : (x + 1) * (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) =
        2 * (2 * x + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
      simpa [x, Nat.cast_add, Nat.cast_one, add_assoc] using succ_mul_choose_two_mul_succ (m + 1)
    have hrad : 2 * (x + 1) * Real.sqrt x ≤ (2 * x + 1) * Real.sqrt (x + 1) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hx1.le]
      nlinarith
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = x + 1 := by simp [x, add_assoc]
    rw [hcast]
    refine le_of_mul_le_mul_left ?_ hx1
    rw [hrec]
    refine (?_ : (x + 1) * ((4 : ℝ) ^ (m + 2) / (2 * Real.sqrt (x + 1))) ≤
      2 * (2 * x + 1) * ((4 : ℝ) ^ (m + 1) / (2 * Real.sqrt x))).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (x + 1) * (4 : ℝ) ^ (m + 2) * (2 * Real.sqrt x)
          = 4 * (4 : ℝ) ^ (m + 1) * (2 * (x + 1) * Real.sqrt x) := by rw [pow_succ]; ring
      _ ≤ 4 * (4 : ℝ) ^ (m + 1) * ((2 * x + 1) * Real.sqrt (x + 1)) :=
          mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = 2 * (2 * x + 1) * (4 : ℝ) ^ (m + 1) * (2 * Real.sqrt (x + 1)) := by ring

/-- Lower central binomial bound: $4^k / (2\sqrt{k + 1}) \le \binom{2k}{k}$ for all
$k \in \mathbb{N}$. -/
theorem le_choose_two_mul (k : ℕ) :
    (4 : ℝ) ^ k / (2 * Real.sqrt ((k : ℝ) + 1)) ≤ (Nat.choose (2 * k) k : ℝ) := by
  cases k with
  | zero => norm_num
  | succ m =>
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans
      (four_pow_div_two_sqrt_le_choose_succ m)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) zero_le_two

private lemma two_pow_two_mul_eq_four_pow (k : ℕ) : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
  rw [pow_mul]
  norm_num

/-- Explicit lower bound $\frac{1}{2}\sqrt{2k + 1} \le \mathbf{I}[\mathrm{Maj}_{2k+1}]$ for all
$k \in \mathbb{N}$. -/
theorem sqrt_div_two_le_totalInf_majorityFun (k : ℕ) :
    Real.sqrt ((2 * k + 1 : ℕ) : ℝ) / 2 ≤ totalInf (majorityFun k) := by
  rw [totalInf_majorityFun, two_pow_two_mul_eq_four_pow]
  have hn_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((2 * k + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  calc
    Real.sqrt ((2 * k + 1 : ℕ) : ℝ) / 2
        = ((2 * k + 1 : ℕ) : ℝ) / (2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [div_eq_div_iff (by norm_num) (by positivity)]
          nlinarith [Real.sq_sqrt hn_pos.le]
    _ ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 * Real.sqrt ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two)
    _ = ((2 * k + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ k / (2 * Real.sqrt ((k : ℝ) + 1))) / (4 : ℝ) ^ k := by
        have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h4]
    _ ≤ ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_choose_two_mul k) hn_pos.le) (by positivity)

/-- Explicit upper bound $\mathbf{I}[\mathrm{Maj}_{2k+1}] \le \sqrt{2}\,\sqrt{2k + 1}$ for all
$k \in \mathbb{N}$. -/
theorem totalInf_majorityFun_le_sqrt_two_mul (k : ℕ) :
    totalInf (majorityFun k) ≤ Real.sqrt 2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := by
  rw [totalInf_majorityFun, two_pow_two_mul_eq_four_pow]
  have hn_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrad : ((2 * k + 1 : ℕ) : ℝ) ≤
      Real.sqrt 2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hn_pos.le,
      Real.sq_sqrt hk_pos.le]
    push_cast
    nlinarith
  calc
    ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
        ≤ ((2 * k + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ k / Real.sqrt ((k : ℝ) + 1)) / (4 : ℝ) ^ k :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (choose_two_mul_le k) hn_pos.le) (by positivity)
    _ = ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt ((k : ℝ) + 1) := by
          have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h4]
    _ ≤ Real.sqrt 2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ (Real.sqrt_pos.mpr hk_pos)).mpr hrad

/-- The total influence of odd majority satisfies $\mathbf{I}[\mathrm{Maj}_{2k+1}] =
\Theta(\sqrt{2k + 1})$ as $k \to \infty$ (O'Donnell, Proposition 2.22). -/
theorem isTheta_totalInf_majorityFun :
    Asymptotics.IsTheta Filter.atTop
      (fun k : ℕ ↦ totalInf (majorityFun k))
      (fun k : ℕ ↦ Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound (Real.sqrt 2) ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
  · exact Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (totalInf_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact totalInf_majorityFun_le_sqrt_two_mul k
  · exact Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (totalInf_nonneg _)]
      linarith [sqrt_div_two_le_totalInf_majorityFun k]

end BooleanFunction
