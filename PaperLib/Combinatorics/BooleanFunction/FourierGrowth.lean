module

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Combinatorics.BooleanFunction.MajoritySpectrum
public import PaperLib.Combinatorics.BooleanFunction.NormalizedInfluence
public import PaperLib.Combinatorics.BooleanFunction.ParitySpace

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Coin Expectations, Fourier Growth, Restrictions, and Majority Level-3 Bounds

This module develops reusable Boolean Fourier analysis for $\varepsilon$-biased product
distributions, level-$k$ Fourier $\ell_1$ growth, coordinatewise sign monotonicity, input
translations, partial-assignment restrictions, the Chattopadhyay–Hatami–Hosseini–Lovett / Tal
(CHHL/Tal) restriction decomposition, and sharp level-$3$ Fourier $\ell_1$ bounds for odd
majority on canonical `PaperLib.BooleanFunction` hypercube carriers under standard Lean
axioms.

## Main definitions

* `PaperLib.BooleanFunction.IsSignMonotone`: monotonicity of $f : (\iota \to \mathrm{Bool}) \to
  \mathbb{R}$ with respect to the $\pm 1$ coordinatewise sign order
  (`PaperLib.BooleanFunction.signVal`).
* `PaperLib.BooleanFunction.biasedCoinWeight`, `PaperLib.BooleanFunction.biasedExpect`:
  $\varepsilon$-biased product coin weights and expectations on finite Boolean cubes.
* `PaperLib.BooleanFunction.levelL1Norm`, `PaperLib.BooleanFunction.classLevelL1Norm`,
  `PaperLib.BooleanFunction.HasFourierGrowth`: level-$k$ Fourier $\ell_1$ norms and class Fourier
  growth predicates.
* `PaperLib.BooleanFunction.compAssignment`: priority composition of partial assignments
  (`PaperLib.BooleanFunction.PartialAssignment`).
* `PaperLib.BooleanFunction.chhlCoordWeight`, `PaperLib.BooleanFunction.chhlRestrictionWeight`:
  single-coordinate and product CHHL/Tal random-restriction weights.

## Main results

* `PaperLib.BooleanFunction.biasedExpect_chi`,
  `PaperLib.BooleanFunction.biasedExpect_eq_sum_fourierCoeff`,
  `PaperLib.BooleanFunction.biasedExpect_sub_expect`,
  `PaperLib.BooleanFunction.biasedExpect_neg_eq_comp_not`:
  character expectations, Fourier polynomial expansion, and sign-reversal symmetry of
  $\varepsilon$-biased expectations.
* `PaperLib.BooleanFunction.expect_sub_expect_sq_le_of_abs_le`,
  `expect_sub_expect_sq_le_one_of_abs_le_one`: uniform variance bounds for bounded functions.
* `PaperLib.BooleanFunction.levelL1Norm_le_sqrt_choose_mul_sqrt_levelWeight`,
  `PaperLib.BooleanFunction.levelOneNorm_le_sqrt_mul_sqrt_var`,
  `PaperLib.BooleanFunction.levelOneNorm_le_totalInfluence_of_abs_eq_one`,
  `PaperLib.BooleanFunction.totalInfluence_eq_levelOneNorm_of_isSignMonotone`: Cauchy–Schwarz
  variance bounds and level-$1$-to-total-influence relations.
* `PaperLib.BooleanFunction.exists_add_fourierCoeff_singleton_eq_abs`,
  `PaperLib.BooleanFunction.levelOneNorm_comp_fill_le_mul_sqrt`,
  `PaperLib.BooleanFunction.biasedExpect_add_eq_sum_chhlRestriction`: sign alignment under XOR,
  alive-coordinate shrinkage under partial assignments, and the CHHL/Tal restriction identity.
* `PaperLib.BooleanFunction.inv_sqrt_le_centralBinom_div_four_pow`,
  `PaperLib.BooleanFunction.centralBinom_div_four_pow_le_inv_sqrt`,
  `PaperLib.BooleanFunction.majority_levelThreeNorm_lower`,
  `PaperLib.BooleanFunction.majority_levelThreeNorm_upper`:
  elementary Wallis central-binomial bounds and $\Theta(n^{3/2})$ bounds on the level-$3$ Fourier
  $\ell_1$ norm of `PaperLib.BooleanFunction.majority (2 * m + 1)`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapters 1–5
  (doi:10.1017/CBO9781139814782).
* A. Tal, *Tight Bounds on the Fourier Spectrum of $\mathsf{AC}^0$*, 32nd Computational Complexity
  Conference (CCC 2017), LIPIcs 79, Art. 15 (doi:10.4230/LIPIcs.CCC.2017.15).
* E. Chattopadhyay, P. Hatami, K. Hosseini, and S. Lovett, *Pseudorandom Generators from Polarizing
  Random Walks*, 33rd Computational Complexity Conference (CCC 2018), LIPIcs 102, Art. 1
  (doi:10.4230/LIPIcs.CCC.2018.1).
-/

public section

namespace PaperLib.BooleanFunction

open Finset
open scoped BigOperators

section DetachedFoundations

/-- A partial assignment on coordinate type `ι`, fixing coordinates to `some b` or leaving them
free (`none`). -/
abbrev PartialAssignment (ι : Type*) : Type _ := ι → Option Bool

/-- Fill the free coordinates of a partial assignment `ρ` from a full input `x`. -/
@[expose]
def PartialAssignment.fill {ι : Type*} (ρ : PartialAssignment ι) (x : ι → Bool) : ι → Bool :=
  fun i ↦ (ρ i).getD (x i)

/-- The finite set of coordinates left free (`none`) by `ρ`. -/
@[expose]
def PartialAssignment.free {ι : Type*} [Fintype ι] (ρ : PartialAssignment ι) : Finset ι :=
  univ.filter fun i ↦ ρ i = none

private lemma PartialAssignment.mem_free {ι : Type*} [Fintype ι] {ρ : PartialAssignment ι}
    {i : ι} : i ∈ ρ.free ↔ ρ i = none := by
  simp [PartialAssignment.free]

private lemma PartialAssignment.fill_update_of_ne_none {ι : Type*} [DecidableEq ι]
    {ρ : PartialAssignment ι} {i : ι} (h : ρ i ≠ none) (x : ι → Bool) (b : Bool) :
    ρ.fill (Function.update x i b) = ρ.fill x := by
  funext j
  by_cases hji : j = i
  · subst hji
    rcases Option.ne_none_iff_exists'.mp h with ⟨c, hc⟩
    simp [PartialAssignment.fill, hc]
  · simp [PartialAssignment.fill, hji]

/-- Level-`k` Fourier weight `W^k[f] = ∑_{|S| = k} f̂(S)²`. -/
@[expose]
noncomputable def levelWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with #S = k, fourierCoeff f S ^ 2

/-- Discrete coordinate derivative `D_i f(x) = (f(x^{i ← false}) - f(x^{i ← true})) / 2`. -/
@[expose]
noncomputable def derivative {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

/-- Total influence `I[f] = ∑_i Inf_i(f)`. -/
@[expose]
noncomputable def totalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, influence i f

private lemma chi_eq_prod_signVal {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    chi ℝ S x = ∏ i ∈ S, signVal (x i) :=
  prod_congr rfl fun i _ ↦ by cases x i <;> simp [signVal]

private lemma chi_singleton {ι : Type*} (i : ι) (x : ι → Bool) :
    chi ℝ ({i} : Finset ι) x = signVal (x i) := by
  rw [chi_eq_prod_signVal, prod_singleton]

private lemma sum_fourierCoeff_singleton_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    ∑ i : ι, fourierCoeff f {i} ^ 2 ≤ 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  have hvar : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 = ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 := by
    have hpt : (fun x ↦ (f x - 𝔼 y, f y) ^ 2) =
        fun x ↦ f x ^ 2 - 2 * (𝔼 y, f y) * f x + (𝔼 y, f y) ^ 2 := funext fun x ↦ by ring
    rw [hpt, expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty,
      expect_sq_eq_sum_fourierCoeff_sq, ← fourierCoeff_empty f]
    have hsplit := (add_sum_erase univ (fun S : Finset ι ↦ fourierCoeff f S ^ 2) (mem_univ ∅)).symm
    have herase : univ.erase (∅ : Finset ι) = univ.filter fun S : Finset ι ↦ S ≠ ∅ := by
      ext S; simp
    rw [herase] at hsplit
    linarith
  rw [hvar]
  have hinj : ∀ i : ι, ({i} : Finset ι) ∈ univ.filter (fun S : Finset ι ↦ S ≠ ∅) := by simp
  have hsum : ∑ i : ι, fourierCoeff f {i} ^ 2 =
      ∑ S ∈ (univ : Finset ι).image (fun i ↦ ({i} : Finset ι)), fourierCoeff f S ^ 2 := by
    rw [sum_image fun _ _ _ _ h ↦ singleton_injective h]
  rw [hsum]
  exact sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
    rcases mem_image.mp hS with ⟨i, _, rfl⟩; exact hinj i) (fun _ _ _ ↦ sq_nonneg _)

private lemma sq_sum_abs_fourierCoeff_singleton_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    (∑ i : ι, |fourierCoeff f {i}|) ^ 2 ≤
      (Fintype.card ι : ℝ) * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset ι) (fun _ ↦ (1 : ℝ))
    (fun i ↦ |fourierCoeff f {i}|)
  have hsq : (∑ i : ι, |fourierCoeff f {i}|) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, fourierCoeff f {i} ^ 2 := by
    have h1 : (∑ i : ι, |fourierCoeff f {i}|) ≤
        Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i : ι, fourierCoeff f {i} ^ 2) := by
      simpa [sq_abs] using hcs
    have h2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
    exact h2
  exact hsq.trans (mul_le_mul_of_nonneg_left (sum_fourierCoeff_singleton_sq_le f)
    (Nat.cast_nonneg _))

private lemma totalInfluence_eq_sum_card_mul_fourierCoeff_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    totalInfluence f = ∑ S : Finset ι, (#S : ℝ) * fourierCoeff f S ^ 2 := by
  simp only [totalInfluence, influence, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

private lemma totalInfluence_chi {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    totalInfluence (chi ℝ S) = #S := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sum_eq_single S]
  · simp [fourierCoeff_chi]
  · intro T _ hTS; simp [fourierCoeff_chi, hTS.symm]
  · intro h; exact absurd (mem_univ S) h

private lemma expect_update_split {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (g : (ι → Bool) → ℝ) :
    𝔼 x, g x = 𝔼 x, (g (Function.update x i false) + g (Function.update x i true)) / 2 := by
  have hflip : 𝔼 x, g (Function.update x i (!x i)) = 𝔼 x, g x := by
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun x ↦ Function.update x i (!x i)
        invFun := fun x ↦ Function.update x i (!x i)
        left_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h]
        right_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h] }
    exact Fintype.expect_equiv e (fun x ↦ g (e x)) g fun _ ↦ rfl
  have hpt : ∀ x : ι → Bool,
      g x + g (Function.update x i (!x i)) =
        g (Function.update x i false) + g (Function.update x i true) := fun x ↦ by
    cases hx : x i with
    | false =>
      have hu : Function.update x i false = x := by
        ext j; by_cases h : j = i <;> simp [h, hx]
      simp [hu]
    | true =>
      have hu : Function.update x i true = x := by
        ext j; by_cases h : j = i <;> simp [h, hx]
      simp [hu, add_comm]
  have h2 : 2 * 𝔼 x, g x = 𝔼 x, (g (Function.update x i false) + g (Function.update x i true)) := by
    calc 2 * 𝔼 x, g x = 𝔼 x, g x + 𝔼 x, g (Function.update x i (!x i)) := by rw [hflip]; ring
      _ = 𝔼 x, (g x + g (Function.update x i (!x i))) := (expect_add_distrib _ _ _).symm
      _ = _ := expect_congr rfl fun x _ ↦ hpt x
  have hdiv : 𝔼 x, (g (Function.update x i false) + g (Function.update x i true)) / 2 =
      (𝔼 x, (g (Function.update x i false) + g (Function.update x i true))) / 2 := by
    simp_rw [div_eq_mul_inv, ← expect_mul]
  linarith

private lemma fourierCoeff_derivative {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (derivative i f) S = if i ∈ S then 0 else fourierCoeff f (insert i S) := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [fourierCoeff, expect_update_split i]
    refine expect_eq_zero fun x _ ↦ ?_
    have hdu : ∀ b, derivative i f (Function.update x i b) = derivative i f x := fun b ↦ by
      simp [derivative]
    have hchi_f : chi ℝ S (Function.update x i false) =
        -chi ℝ S (Function.update x i true) := by
      rw [← insert_erase hi, chi_eq_prod_signVal, chi_eq_prod_signVal,
        prod_insert (notMem_erase i S), prod_insert (notMem_erase i S),
        Function.update_self, Function.update_self, signVal_false, signVal_true]
      have heq : ∏ j ∈ S.erase i, signVal (Function.update x i false j) =
          ∏ j ∈ S.erase i, signVal (Function.update x i true j) :=
        prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [heq]; ring
    rw [hdu, hdu, hchi_f]; ring
  · simp only [hi, ↓reduceIte]
    rw [fourierCoeff, fourierCoeff, expect_update_split i (fun x ↦ f x * chi ℝ (insert i S) x)]
    refine expect_congr rfl fun x _ ↦ ?_
    have hchif : chi ℝ (insert i S) (Function.update x i false) = chi ℝ S x := by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_insert hi, Function.update_self,
        signVal_false, one_mul]
      exact prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj))]
    have hchit : chi ℝ (insert i S) (Function.update x i true) = -chi ℝ S x := by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_insert hi, Function.update_self,
        signVal_true, neg_one_mul]
      congr 1
      exact prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj))]
    rw [hchif, hchit, derivative]; ring

private lemma influence_eq_expect_derivative_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : (ι → Bool) → ℝ) :
    influence i f = 𝔼 x, derivative i f x ^ 2 := by
  rw [expect_sq_eq_sum_fourierCoeff_sq, influence]
  simp_rw [fourierCoeff_derivative]
  have h1 : ∑ S : Finset ι, (if i ∈ S then (0 : ℝ) else fourierCoeff f (insert i S)) ^ 2 =
      ∑ S with i ∉ S, fourierCoeff f (insert i S) ^ 2 := by
    rw [sum_filter]; refine sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [h1]
  symm
  refine sum_nbij (fun S ↦ insert i S) (fun S _ ↦ by simp)
    (fun S₁ h₁ S₂ h₂ heq ↦ ?_) (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
  · have h1' : i ∉ S₁ := (mem_filter.mp h₁).2
    have h2' : i ∉ S₂ := (mem_filter.mp h₂).2
    have := congrArg (fun U ↦ U.erase i) heq
    simpa [erase_insert h1', erase_insert h2'] using this
  · exact ⟨T.erase i, mem_filter.mpr ⟨mem_univ _, notMem_erase i T⟩,
      insert_erase (mem_filter.mp hT).2⟩

private lemma abs_fourierCoeff_singleton_le_influence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (i : ι) :
    |fourierCoeff (fun x ↦ signVal (g x)) {i}| ≤ influence i (fun x ↦ signVal (g x)) := by
  have hfc : fourierCoeff (fun x ↦ signVal (g x)) {i} =
    𝔼 x, derivative i (fun x ↦ signVal (g x)) x := by
    have h := fourierCoeff_derivative i (fun x ↦ signVal (g x)) ∅
    simpa [fourierCoeff_empty] using h.symm
  rw [hfc, influence_eq_expect_derivative_sq]
  have hpt : ∀ x, |derivative i (fun x ↦ signVal (g x)) x| =
      derivative i (fun x ↦ signVal (g x)) x ^ 2 := fun x ↦ by
    dsimp only [derivative]
    cases g (Function.update x i false) <;> cases g (Function.update x i true) <;> norm_num
  have habs : |𝔼 x, derivative i (fun x ↦ signVal (g x)) x| ≤
      𝔼 x, |derivative i (fun x ↦ signVal (g x)) x| := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
      abs_of_nonneg (a := (Fintype.card (ι → Bool) : ℝ)) (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  exact habs.trans_eq (expect_congr rfl fun x _ ↦ hpt x)

private lemma influence_eq_fourierCoeff_singleton_of_monotone {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : (ι → Bool) → Bool} (hg : Monotone g) (i : ι) :
    influence i (fun x ↦ signVal (g x)) = fourierCoeff (fun x ↦ signVal (g x)) {i} := by
  have hfc : fourierCoeff (fun x ↦ signVal (g x)) {i} =
    𝔼 x, derivative i (fun x ↦ signVal (g x)) x := by
    have h := fourierCoeff_derivative i (fun x ↦ signVal (g x)) ∅
    simpa [fourierCoeff_empty] using h.symm
  rw [hfc, influence_eq_expect_derivative_sq]
  refine expect_congr rfl fun x _ ↦ ?_
  have hle : g (Function.update x i false) ≤ g (Function.update x i true) :=
    hg fun j ↦ by by_cases h : j = i <;> simp [h]
  dsimp only [derivative]
  cases hf : g (Function.update x i false) <;> cases ht : g (Function.update x i true) <;>
    simp only [hf, ht, signVal_true, signVal_false] at hle ⊢
  all_goals first | (norm_num; done) | exact absurd hle (by decide)

private lemma monotone_majority (n : ℕ) : Monotone (majority n) := by
  intro x y hxy
  simp only [majority, strictMajorityOn, Bool.le_iff_imp, decide_eq_true_eq]
  intro h
  refine h.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun i hi ↦ ?_))
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  have := hxy i; rw [hi] at this; exact Bool.eq_true_of_true_le this

private lemma oddMajorityLevelOne_eq (m : ℕ) :
    oddMajorityLevelOne m = ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  have h1 := (fourierCoeff_oddMajoritySign_singleton (ι := Fin (2 * m + 1))
    (Fintype.card_fin (2 * m + 1)) 0).symm
  rw [h1]
  have hfc : fourierCoeff (oddMajoritySign (ι := Fin (2 * m + 1))) {0} =
      𝔼 x : Fin (2 * m + 1) → Bool, derivative 0 oddMajoritySign x := by
    have h := fourierCoeff_derivative 0 (oddMajoritySign (ι := Fin (2 * m + 1))) ∅
    simpa [fourierCoeff_empty] using h.symm
  rw [hfc, Fintype.expect_eq_sum_div_card]
  have hder : ∀ x : Fin (2 * m + 1) → Bool,
      derivative 0 oddMajoritySign x =
        if #{j ∈ (univ.erase (0 : Fin (2 * m + 1))) | x j = true} = m then 1 else 0 := fun x ↦ by
    let c := #{j ∈ (univ.erase (0 : Fin (2 * m + 1))) | x j = true}
    have hcnt : ∀ b : Bool, #{j : Fin (2 * m + 1) | Function.update x 0 b j = true} =
        c + if b = true then 1 else 0 := fun b ↦ by
      have hsplit := Finset.filter_insert (p := fun j : Fin (2 * m + 1) ↦
        Function.update x 0 b j = true) 0 (univ.erase 0)
      rw [insert_erase (mem_univ 0)] at hsplit
      have heq : (univ.erase (0 : Fin (2 * m + 1))).filter
          (fun j ↦ Function.update x 0 b j = true) =
          (univ.erase (0 : Fin (2 * m + 1))).filter (fun j ↦ x j = true) :=
        filter_congr fun j hj ↦ by simp [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [hsplit, heq]
      by_cases hb : b = true
      · simp [hb, card_insert_of_notMem, c]
      · simp [hb, c]
    have hf : oddMajoritySign (Function.update x 0 false) = if m < c then -1 else 1 := by
      rw [oddMajoritySign_eq_signVal_majority]
      simp only [majority, strictMajorityOn, card_univ, Fintype.card_fin, hcnt false,
        Bool.false_eq_true, ↓reduceIte, add_zero, signVal]
      by_cases h : m < c <;> simp [show 2 * m + 1 < 2 * c ↔ m < c by omega, h]
    have ht : oddMajoritySign (Function.update x 0 true) = if m ≤ c then -1 else 1 := by
      rw [oddMajoritySign_eq_signVal_majority]
      simp only [majority, strictMajorityOn, card_univ, Fintype.card_fin, hcnt true,
        ↓reduceIte, signVal]
      by_cases h : m ≤ c <;> simp [show 2 * m + 1 < 2 * (c + 1) ↔ m ≤ c by omega, h]
    dsimp only [derivative]
    rw [hf, ht]
    change ((if m < c then (-1 : ℝ) else 1) - if m ≤ c then (-1 : ℝ) else 1) / 2 =
      if c = m then 1 else 0
    by_cases h1 : c = m
    · rw [h1]; simp
    · by_cases h2 : m < c
      · have h3 : m ≤ c := h2.le; simp [h1, h2, h3]
      · have h3 : ¬m ≤ c := by omega
        simp [h1, h2, h3]
  simp_rw [hder, sum_boole]
  let S₀ : Finset (Fin (2 * m + 1)) := univ.erase 0
  have hS₀ : #S₀ = 2 * m := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]; omega
  have hcard : #{x : Fin (2 * m + 1) → Bool | #{j ∈ S₀ | x j = true} = m} =
      2 * (2 * m).choose m := by
    have hrhs : 2 * (2 * m).choose m = #((univ : Finset Bool) ×ˢ S₀.powersetCard m) := by
      rw [card_product, card_univ, Fintype.card_bool, card_powersetCard, hS₀]
    rw [hrhs]
    refine card_bij (fun x _ ↦ (x 0, S₀.filter fun j ↦ x j = true))
      (fun x hx ↦ mem_product.mpr ⟨mem_univ _,
        mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hx).2⟩⟩)
      (fun x₁ _ x₂ _ h ↦ funext fun j ↦ ?_)
      (fun ⟨b, A⟩ hAB ↦ ?_)
    · rcases Prod.mk.inj h with ⟨h0, hA⟩
      by_cases hj : j = 0
      · exact hj ▸ h0
      · have hmem : j ∈ S₀ := mem_erase.mpr ⟨hj, mem_univ j⟩
        have hiff := Finset.ext_iff.mp hA j
        simp only [mem_filter, hmem, true_and] at hiff
        exact Bool.eq_iff_iff.mpr hiff
    · rcases mem_powersetCard.mp (mem_product.mp hAB).2 with ⟨hAS₀, hAcard⟩
      have h0A : (0 : Fin (2 * m + 1)) ∉ A := fun h0 ↦ (mem_erase.mp (hAS₀ h0)).1 rfl
      have hfilt : S₀.filter (fun j ↦ (if j = 0 then b else decide (j ∈ A)) = true) = A := by
        ext j; simp only [mem_filter, S₀, mem_erase, mem_univ, and_true]
        by_cases hj : j = 0
        · subst hj; simp [h0A]
        · simp [hj]
      exact ⟨fun j ↦ if j = 0 then b else decide (j ∈ A),
        mem_filter.mpr ⟨mem_univ _, by rw [hfilt, hAcard]⟩, Prod.ext (by simp) hfilt⟩
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ', show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by
      rw [pow_mul]; norm_num, mul_div_mul_left _ _ two_ne_zero]

private lemma fourierCoeff_signVal_majority_of_card_eq (m j : ℕ)
    {S : Finset (Fin (2 * m + 1))} (hS : #S = 2 * j + 1) :
    fourierCoeff (fun x ↦ signVal (majority (2 * m + 1) x)) S =
      (-1 : ℝ) ^ j * (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) *
        (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
  have hodd : (fun x : BitString (2 * m + 1) ↦ signVal (majority (2 * m + 1) x)) =
      oddMajoritySign := funext fun x ↦ (oddMajoritySign_eq_signVal_majority m x).symm
  rw [hodd]
  have hid := choose_mul_fourierCoeff_oddMajoritySign_odd (Fintype.card_fin (2 * m + 1)) hS
  have hj : 2 * j ≤ 2 * m := by have := card_le_univ S; rw [Fintype.card_fin] at this; omega
  have hpos : (0 : ℝ) < ((2 * m).choose (2 * j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [oddMajorityLevelOne_eq] at hid
  apply mul_left_cancel₀ hpos.ne'
  rw [hid]
  field_simp [hpos.ne']

end DetachedFoundations

/-! ### Coordinatewise Sign Monotonicity -/

section SignMonotonicity

variable {ι : Type*}

/-- A real-valued function `f : (ι → Bool) → ℝ` is sign-monotone if it is monotone with respect to
the coordinatewise `±1` ordering induced by `PaperLib.BooleanFunction.signVal` (`signVal false = 1`,
`signVal true = -1`). -/
@[expose]
def IsSignMonotone (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i, signVal (x i) ≤ signVal (y i)) → f x ≤ f y

/-- `PaperLib.BooleanFunction.signVal` reverses the standard `Bool` order (`false ≤ true`). -/
theorem signVal_le_signVal_iff {a b : Bool} : signVal a ≤ signVal b ↔ b ≤ a := by
  cases a <;> cases b <;> norm_num

/-- Sign monotonicity on `(ι → Bool) → ℝ` is equivalent to `Antitone` for the pointwise `Bool`
order. -/
theorem isSignMonotone_iff_antitone {f : (ι → Bool) → ℝ} :
    IsSignMonotone f ↔ Antitone f := by
  refine ⟨fun hf x y hxy ↦ hf y x fun i ↦ signVal_le_signVal_iff.mpr (hxy i),
    fun hf x y hxy ↦ hf fun i ↦ signVal_le_signVal_iff.mp (hxy i)⟩

/-- For a Boolean function `g : (ι → Bool) → Bool`, `signVal ∘ g` is sign-monotone iff `g` is
monotone in the standard `Bool` order. -/
theorem isSignMonotone_signVal_iff_monotone {g : (ι → Bool) → Bool} :
    IsSignMonotone (fun x ↦ signVal (g x)) ↔ Monotone g := by
  rw [isSignMonotone_iff_antitone]
  refine ⟨fun h x y hxy ↦ signVal_le_signVal_iff.mp (h hxy),
    fun h x y hxy ↦ signVal_le_signVal_iff.mpr (h hxy)⟩

/-- Every constant function on `ι → Bool` is sign-monotone. -/
theorem isSignMonotone_const (c : ℝ) : IsSignMonotone (fun _ : ι → Bool ↦ c) :=
  fun _ _ _ ↦ le_rfl

/-- Sums of sign-monotone functions are sign-monotone. -/
theorem IsSignMonotone.add {f g : (ι → Bool) → ℝ} (hf : IsSignMonotone f)
    (hg : IsSignMonotone g) : IsSignMonotone (fun x ↦ f x + g x) :=
  fun x y hxy ↦ add_le_add (hf x y hxy) (hg x y hxy)

/-- Nonnegative scalar multiples of sign-monotone functions are sign-monotone. -/
theorem IsSignMonotone.smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {f : (ι → Bool) → ℝ}
    (hf : IsSignMonotone f) : IsSignMonotone (fun x ↦ c * f x) :=
  fun x y hxy ↦ mul_le_mul_of_nonneg_left (hf x y hxy) hc

/-- Every coordinate sign projection `x ↦ signVal (x i)` is sign-monotone. -/
theorem isSignMonotone_signVal_coord (i : ι) :
    IsSignMonotone (fun x : ι → Bool ↦ signVal (x i)) :=
  fun _ _ hxy ↦ hxy i

/-- Restricting inputs by a partial assignment preserves sign monotonicity. -/
theorem IsSignMonotone.comp_fill {f : (ι → Bool) → ℝ} (hf : IsSignMonotone f)
    (ρ : PartialAssignment ι) : IsSignMonotone (f ∘ ρ.fill) := by
  intro x y hxy
  refine hf _ _ fun i ↦ ?_
  cases hρ : ρ i with
  | none => simpa [PartialAssignment.fill, hρ] using hxy i
  | some b => simp [PartialAssignment.fill, hρ]

end SignMonotonicity

/-! ### Biased Coin Weights and Expectations -/

section BiasedExpect

variable {ι : Type*} [Fintype ι]

/-- The `ε`-biased product coin weight on `ι → Bool`, placing probability `(1 + ε) / 2` on `false`
(sign `+1`) and `(1 - ε) / 2` on `true` (sign `-1`) independently at each coordinate. -/
noncomputable def biasedCoinWeight (ε : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, (1 + ε * signVal (x i)) / 2

/-- Product formula for `biasedCoinWeight` in terms of `signVal`. -/
theorem biasedCoinWeight_eq_prod (ε : ℝ) (x : ι → Bool) :
    biasedCoinWeight ε x = ∏ i : ι, (1 + ε * signVal (x i)) / 2 := by
  unfold biasedCoinWeight; rfl

/-- At bias `0`, `biasedCoinWeight` is the uniform weight `2 ^ (-|ι|)`. -/
@[simp]
theorem biasedCoinWeight_zero (x : ι → Bool) :
    biasedCoinWeight 0 x = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp [biasedCoinWeight, one_div]

/-- `biasedCoinWeight ε x` is nonnegative whenever `|ε| ≤ 1`. -/
theorem biasedCoinWeight_nonneg {ε : ℝ} (hε : |ε| ≤ 1) (x : ι → Bool) :
    0 ≤ biasedCoinWeight ε x := by
  rw [biasedCoinWeight_eq_prod]
  refine prod_nonneg fun i _ ↦ div_nonneg ?_ zero_le_two
  have hmul : |ε * signVal (x i)| ≤ 1 := by rw [abs_mul, abs_signVal, mul_one]; exact hε
  linarith [(abs_le.mp hmul).1]

variable [DecidableEq ι]

/-- The expectation of `f : (ι → Bool) → ℝ` under the `ε`-biased product coin distribution, defined
against `biasedCoinWeight ε`. -/
noncomputable def biasedExpect (ε : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, biasedCoinWeight ε x * f x

/-- Explicit sum expansion of `biasedExpect` against `biasedCoinWeight`. -/
theorem biasedExpect_eq_sum (ε : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect ε f = ∑ x : ι → Bool, biasedCoinWeight ε x * f x := by
  unfold biasedExpect; rfl

/-- At bias `0`, `biasedExpect` coincides with the uniform expectation `𝔼 x, f x`. -/
@[simp]
theorem biasedExpect_zero (f : (ι → Bool) → ℝ) :
    biasedExpect 0 f = 𝔼 x, f x := by
  rw [biasedExpect, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, mul_sum]
  exact sum_congr rfl fun x _ ↦ by rw [biasedCoinWeight_zero]

/-- Product expectation formula under `biasedExpect` for independent coordinate factors. -/
theorem biasedExpect_prod (ε : ℝ) (g : ι → Bool → ℝ) :
    biasedExpect ε (fun x ↦ ∏ i : ι, g i (x i)) =
      ∏ i : ι, (((1 + ε) / 2) * g i false + ((1 - ε) / 2) * g i true) := by
  rw [biasedExpect]
  simp_rw [biasedCoinWeight, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i b ↦ (1 + ε * signVal b) / 2 * g i b]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]; simp only [signVal_false, signVal_true]; ring

/-- The `ε`-biased coin weights sum to `1` over the hypercube for every `ε : ℝ`. -/
theorem sum_biasedCoinWeight_eq_one (ε : ℝ) :
    ∑ x : ι → Bool, biasedCoinWeight ε x = 1 := by
  have h := biasedExpect_prod ε (fun (_ : ι) (_ : Bool) ↦ (1 : ℝ))
  simp only [prod_const_one, mul_one, biasedExpect] at h
  rw [h]; exact prod_eq_one fun _ _ ↦ by ring

@[simp]
theorem biasedExpect_const (ε c : ℝ) : biasedExpect ε (fun _ : ι → Bool ↦ c) = c := by
  rw [biasedExpect, ← sum_mul, sum_biasedCoinWeight_eq_one, one_mul]

@[simp]
theorem biasedExpect_zero_fun (ε : ℝ) : biasedExpect ε (fun _ : ι → Bool ↦ (0 : ℝ)) = 0 :=
  biasedExpect_const ε 0

/-- Additivity of `biasedExpect`. -/
theorem biasedExpect_add (ε : ℝ) (f g : (ι → Bool) → ℝ) :
    biasedExpect ε (fun x ↦ f x + g x) = biasedExpect ε f + biasedExpect ε g := by
  simp only [biasedExpect, mul_add, sum_add_distrib]

/-- Subtractivity of `biasedExpect`. -/
theorem biasedExpect_sub (ε : ℝ) (f g : (ι → Bool) → ℝ) :
    biasedExpect ε (fun x ↦ f x - g x) = biasedExpect ε f - biasedExpect ε g := by
  simp only [biasedExpect, mul_sub, sum_sub_distrib]

/-- Scalar homogeneity of `biasedExpect`. -/
theorem biasedExpect_mul_left (ε c : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect ε (fun x ↦ c * f x) = c * biasedExpect ε f := by
  simp only [biasedExpect, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `biasedExpect` over finite sums. -/
theorem biasedExpect_sum {α : Type*} (s : Finset α) (ε : ℝ) (f : α → (ι → Bool) → ℝ) :
    biasedExpect ε (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, biasedExpect ε (f a) := by
  simp only [biasedExpect, mul_sum]; exact sum_comm

/-- Pointwise congruence for `biasedExpect`. -/
theorem biasedExpect_congr {ε : ℝ} {f g : (ι → Bool) → ℝ} (hfg : ∀ x, f x = g x) :
    biasedExpect ε f = biasedExpect ε g :=
  congrArg (biasedExpect ε) (funext hfg)

/-- Monotonicity of `biasedExpect` for `|ε| ≤ 1`. -/
theorem biasedExpect_mono {ε : ℝ} (hε : |ε| ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) : biasedExpect ε f ≤ biasedExpect ε g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (biasedCoinWeight_nonneg hε x)

/-- Nonnegativity of `biasedExpect` for `|ε| ≤ 1`. -/
theorem biasedExpect_nonneg {ε : ℝ} (hε : |ε| ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ biasedExpect ε f := by
  simpa using biasedExpect_mono hε (f := fun _ ↦ 0) hf

/-- Absolute-value bound `|biasedExpect ε f| ≤ M` when `|ε| ≤ 1` and `|f x| ≤ M` everywhere. -/
theorem abs_biasedExpect_le {ε M : ℝ} (hε : |ε| ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ M) : |biasedExpect ε f| ≤ M := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · simpa using biasedExpect_mono hε (f := fun _ ↦ -M) fun x ↦ (abs_le.mp (hf x)).1
  · simpa using biasedExpect_mono hε (g := fun _ ↦ M) fun x ↦ (abs_le.mp (hf x)).2

/-- Under the `ε`-biased product distribution, the character `chi ℝ S` has expectation `ε ^ #S`. -/
@[simp]
theorem biasedExpect_chi (ε : ℝ) (S : Finset ι) :
    biasedExpect ε (chi ℝ S) = ε ^ #S := by
  have hchi : chi ℝ S = fun x ↦ ∏ i : ι, if i ∈ S then signVal (x i) else 1 := funext fun x ↦ by
    rw [chi_eq_prod_signVal, ← prod_filter, filter_mem_eq_inter, univ_inter]
  rw [hchi, biasedExpect_prod ε (fun i b ↦ if i ∈ S then signVal b else 1)]
  calc ∏ i : ι, (((1 + ε) / 2) * (if i ∈ S then signVal false else 1) +
          ((1 - ε) / 2) * (if i ∈ S then signVal true else 1))
      = ∏ i : ι, if i ∈ S then ε else 1 := prod_congr rfl fun i _ ↦ by
          by_cases hi : i ∈ S <;> simp [hi] <;> ring
    _ = ε ^ #S := by rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

/-- Fourier polynomial expansion of the `ε`-biased expectation:
`biasedExpect ε f = ∑ S, fourierCoeff f S * ε ^ #S`. -/
theorem biasedExpect_eq_sum_fourierCoeff (ε : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect ε f = ∑ S : Finset ι, fourierCoeff f S * ε ^ #S := by
  conv_lhs => rw [funext fun x ↦ (sum_fourierCoeff_mul_chi f x).symm]
  rw [biasedExpect_sum]
  exact sum_congr rfl fun S _ ↦ by rw [biasedExpect_mul_left, biasedExpect_chi]

/-- Difference between the `ε`-biased expectation and uniform expectation over nonempty sets. -/
theorem biasedExpect_sub_expect (ε : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect ε f - 𝔼 x, f x = ∑ S with S ≠ ∅, fourierCoeff f S * ε ^ #S := by
  rw [biasedExpect_eq_sum_fourierCoeff,
    ← add_sum_erase univ (fun S ↦ fourierCoeff f S * ε ^ #S) (mem_univ ∅)]
  simp only [card_empty, pow_zero, mul_one, fourierCoeff_empty, add_sub_cancel_left]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp

/-- Level-grouped Fourier expansion of `biasedExpect ε f - 𝔼 x, f x`. -/
theorem biasedExpect_sub_expect_eq_sum_Icc (ε : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect ε f - 𝔼 x, f x =
      ∑ k ∈ Icc 1 (Fintype.card ι), ε ^ k * ∑ S with #S = k, fourierCoeff f S := by
  rw [biasedExpect_sub_expect]
  have hmap : ∀ S ∈ univ.filter (fun S : Finset ι ↦ S ≠ ∅), #S ∈ Icc 1 (Fintype.card ι) :=
    fun S hS ↦ mem_Icc.mpr
      ⟨card_pos.mpr (ne_empty_iff_nonempty.mp (mem_filter.mp hS).2), card_le_univ S⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hfilt : (univ.filter (fun S : Finset ι ↦ S ≠ ∅)).filter (fun S ↦ #S = k) =
      univ.filter (fun S : Finset ι ↦ #S = k) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl rfl
    simp at hk1
  rw [mul_sum, hfilt]
  exact sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2, mul_comm]

/-- Reversing the coin bias `ε ↦ -ε` coincides with complementing every input coordinate via
`x + (fun _ ↦ true)`. -/
theorem biasedExpect_neg_eq_comp_not (ε : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect (-ε) f = biasedExpect ε (fun x ↦ f (x + fun _ ↦ true)) := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x ↦ x + fun _ ↦ true
      invFun := fun x ↦ x + fun _ ↦ true
      left_inv := fun x ↦ by ext i; simp only [Pi.add_apply, Bool.add_eq_xor]; cases x i <;> rfl
      right_inv := fun x ↦ by ext i; simp only [Pi.add_apply, Bool.add_eq_xor]; cases x i <;> rfl }
  rw [biasedExpect, biasedExpect]
  refine (e.sum_comp fun x ↦ biasedCoinWeight (-ε) x * f x).symm.trans ?_
  refine sum_congr rfl fun x _ ↦ congrArg (· * f (e x)) ?_
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Pi.add_apply, Bool.add_eq_xor]
  cases x i <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_true,
    signVal_false, signVal_true] <;> ring

/-- Uniform variance is bounded by `M ^ 2` when `|f x| ≤ M` everywhere. -/
theorem expect_sub_expect_sq_le_of_abs_le {M : ℝ} {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ M) : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ M ^ 2 := by
  have hexp : 𝔼 x, f x ^ 2 ≤ M ^ 2 := by
    calc 𝔼 x, f x ^ 2 ≤ 𝔼 _x : ι → Bool, M ^ 2 :=
          expect_le_expect fun x _ ↦ by
            rw [← sq_abs (f x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      _ = M ^ 2 := expect_const univ_nonempty (M ^ 2)
  have hdecomp : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 = (𝔼 x, f x ^ 2) - (𝔼 x, f x) ^ 2 := by
    have hpt : (fun x ↦ (f x - 𝔼 y, f y) ^ 2) =
        fun x ↦ f x ^ 2 - 2 * (𝔼 y, f y) * f x + (𝔼 y, f y) ^ 2 := by
      funext x
      ring
    rw [hpt, expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty]
    ring
  linarith [sq_nonneg (𝔼 x, f x)]

/-- Uniform variance is at most `1` when `|f x| ≤ 1` everywhere. -/
theorem expect_sub_expect_sq_le_one_of_abs_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 := by
  simpa using expect_sub_expect_sq_le_of_abs_le hf

end BiasedExpect

/-! ### Level-`k` Fourier `ℓ₁` Norms, Fourier Growth, and Influence Relations -/

section FourierGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma sum_singleton_eq_sum_card_one (g : Finset ι → ℝ) :
    (∑ i : ι, g {i}) = ∑ S with #S = 1, g S := by
  classical
  refine sum_nbij (fun i ↦ ({i} : Finset ι)) (fun i _ ↦ by simp)
    (fun _ _ _ _ hij ↦ singleton_injective hij) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp hS).2
  exact ⟨i, mem_univ i, hi.symm⟩

/-- The level-`k` Fourier `ℓ₁` norm `L_{1,k}(f) = ∑_{|S| = k} |f̂(S)|`. -/
@[expose]
noncomputable def levelL1Norm (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with #S = k, |fourierCoeff f S|

/-- The level-`1` Fourier `ℓ₁` norm equals the sum of absolute singleton Fourier coefficients. -/
theorem levelOneNorm_eq_sum_singleton (f : (ι → Bool) → ℝ) :
    levelL1Norm 1 f = ∑ i : ι, |fourierCoeff f {i}| := by
  exact (sum_singleton_eq_sum_card_one fun S ↦ |fourierCoeff f S|).symm

/-- Nonnegativity of `levelL1Norm`. -/
theorem levelL1Norm_nonneg (k : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ levelL1Norm k f := by
  exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality bounding the signed level-`k` Fourier sum by `levelL1Norm k f`. -/
theorem abs_sum_fourierCoeff_le_levelL1Norm (k : ℕ) (f : (ι → Bool) → ℝ) :
    |∑ S with #S = k, fourierCoeff f S| ≤ levelL1Norm k f :=
  abs_sum_le_sum_abs _ _

/-- Negating a function negates its Fourier coefficients. -/
theorem fourierCoeff_neg (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (-f) S = -fourierCoeff f S := by
  have h : (-f) = fun x ↦ (-1 : ℝ) * f x := funext fun x ↦ by simp
  rw [h, fourierCoeff_const_mul]
  ring

@[simp]
theorem levelL1Norm_neg (k : ℕ) (f : (ι → Bool) → ℝ) :
    levelL1Norm k (-f) = levelL1Norm k f := by
  simp only [levelL1Norm, fourierCoeff_neg, abs_neg]

/-- Absolute scalar homogeneity of `levelL1Norm`. -/
theorem levelL1Norm_smul (k : ℕ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    levelL1Norm k (c • f) = |c| * levelL1Norm k f := by
  change (∑ S with #S = k, |fourierCoeff (fun x ↦ c * f x) S|) = |c| * levelL1Norm k f
  simp only [levelL1Norm, fourierCoeff_const_mul, abs_mul, ← mul_sum]

/-- Subadditivity of `levelL1Norm`. -/
theorem levelL1Norm_add_le (k : ℕ) (f g : (ι → Bool) → ℝ) :
    levelL1Norm k (f + g) ≤ levelL1Norm k f + levelL1Norm k g := by
  rw [levelL1Norm, levelL1Norm, levelL1Norm, ← sum_add_distrib]
  refine sum_le_sum fun S _ ↦ ?_
  change |fourierCoeff (fun x ↦ f x + g x) S| ≤ _
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- The level-`k` Fourier `ℓ₁` norm of a character `chi ℝ S` is `1` when `#S = k` and `0`
otherwise. -/
@[simp]
theorem levelL1Norm_chi (k : ℕ) (S : Finset ι) :
    levelL1Norm k (chi ℝ S) = if #S = k then 1 else 0 := by
  rw [levelL1Norm]
  split_ifs with hk
  · rw [sum_eq_single S]
    · simp
    · intro T _ hTS
      simp [fourierCoeff_chi, hTS.symm]
    · intro hS
      exact absurd (mem_filter.mpr ⟨mem_univ S, hk⟩) hS
  · refine sum_eq_zero fun T hT ↦ ?_
    have hne : S ≠ T := fun h ↦ hk (h ▸ (mem_filter.mp hT).2)
    simp [fourierCoeff_chi, hne]

/-- Cauchy–Schwarz bound relating `levelL1Norm k f` to
`PaperLib.BooleanFunction.levelWeight k f`. -/
theorem levelL1Norm_le_sqrt_choose_mul_sqrt_levelWeight (k : ℕ) (f : (ι → Bool) → ℝ) :
    levelL1Norm k f ≤
      Real.sqrt ((Fintype.card ι).choose k) * Real.sqrt (levelWeight k f) := by
  let s : Finset (Finset ι) := univ.filter (fun S ↦ #S = k)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) (fun S ↦ |fourierCoeff f S|)
  have hcard : (#s : ℝ) = (Fintype.card ι).choose k := by
    have hs : s = univ.powersetCard k := by
      ext S
      simp [s]
    rw [hs, card_powersetCard, card_univ]
  simpa [s, levelL1Norm, levelWeight, hcard, sq_abs] using hcs

/-- Level-`1` Fourier `ℓ₁` bound in terms of uniform variance:
`levelL1Norm 1 f ≤ √|ι| * √Var[f]`. -/
theorem levelOneNorm_le_sqrt_mul_sqrt_var (f : (ι → Bool) → ℝ) :
    levelL1Norm 1 f ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) := by
  rw [levelOneNorm_eq_sum_singleton, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sq_sum_abs_fourierCoeff_singleton_le f)

/-- Level-`1` Fourier `ℓ₁` bound for functions bounded in absolute value by `M ≥ 0`. -/
theorem levelOneNorm_le_mul_sqrt_of_abs_le {M : ℝ} (hM : 0 ≤ M) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ M) : levelL1Norm 1 f ≤ M * Real.sqrt (Fintype.card ι) := by
  have hvar : Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt (expect_sub_expect_sq_le_of_abs_le hf)).trans_eq (Real.sqrt_sq hM)
  calc levelL1Norm 1 f
      ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) :=
        levelOneNorm_le_sqrt_mul_sqrt_var f
    _ ≤ Real.sqrt (Fintype.card ι) * M :=
        mul_le_mul_of_nonneg_left hvar (Real.sqrt_nonneg _)
    _ = M * Real.sqrt (Fintype.card ι) := mul_comm _ _

/-- Level-`1` Fourier `ℓ₁` bound for `[-1, 1]`-valued functions: `levelL1Norm 1 f ≤ √|ι|`. -/
theorem levelOneNorm_le_sqrt_of_abs_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    levelL1Norm 1 f ≤ Real.sqrt (Fintype.card ι) := by
  simpa using levelOneNorm_le_mul_sqrt_of_abs_le zero_le_one hf

/-- Worst-case level-`k` Fourier `ℓ₁` norm `sup_{f ∈ ℱ} L_{1,k}(f)` over a function class `ℱ`. -/
@[expose]
noncomputable def classLevelL1Norm (k : ℕ) (ℱ : Set ((ι → Bool) → ℝ)) : ℝ :=
  sSup (levelL1Norm k '' ℱ)

@[simp]
theorem classLevelL1Norm_empty (k : ℕ) :
    classLevelL1Norm k (∅ : Set ((ι → Bool) → ℝ)) = 0 := by
  simp [classLevelL1Norm]

/-- Nonnegativity of `classLevelL1Norm`. -/
theorem classLevelL1Norm_nonneg (k : ℕ) (ℱ : Set ((ι → Bool) → ℝ)) :
    0 ≤ classLevelL1Norm k ℱ :=
  Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ levelL1Norm_nonneg k f

/-- Member bound `levelL1Norm k f ≤ classLevelL1Norm k ℱ` when the level image is bounded above. -/
theorem levelL1Norm_le_classLevelL1Norm {k : ℕ} {ℱ : Set ((ι → Bool) → ℝ)}
    (hbdd : BddAbove (levelL1Norm k '' ℱ)) {f : (ι → Bool) → ℝ} (hf : f ∈ ℱ) :
    levelL1Norm k f ≤ classLevelL1Norm k ℱ :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- Upper bound `classLevelL1Norm k ℱ ≤ M` for a nonempty class `ℱ`. -/
theorem classLevelL1Norm_le {k : ℕ} {ℱ : Set ((ι → Bool) → ℝ)} (hne : ℱ.Nonempty) {M : ℝ}
    (hM : ∀ f ∈ ℱ, levelL1Norm k f ≤ M) : classLevelL1Norm k ℱ ≤ M :=
  csSup_le (hne.image _) fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ hM f hf

/-- Pointwise boundedness of `ℱ` implies `BddAbove (levelL1Norm k '' ℱ)`. -/
theorem bddAbove_levelL1Norm_image_of_abs_le {M : ℝ} {ℱ : Set ((ι → Bool) → ℝ)}
    (hM : ∀ f ∈ ℱ, ∀ x : ι → Bool, |f x| ≤ M) (k : ℕ) :
    BddAbove (levelL1Norm k '' ℱ) := by
  refine ⟨((Fintype.card ι).choose k : ℝ) * max M 0, fun _ ⟨f, hf, hfeq⟩ ↦ ?_⟩
  rw [← hfeq, levelL1Norm]
  have hcoeff : ∀ S : Finset ι, |fourierCoeff f S| ≤ max M 0 := fun S ↦
    (abs_fourierCoeff_le_expect_abs f S).trans <|
      (expect_le univ_nonempty fun x _ ↦ (hM f hf x).trans (le_max_left M 0))
  have hs : univ.filter (fun S : Finset ι ↦ #S = k) = univ.powersetCard k := by
    ext S
    simp
  exact (sum_le_sum fun S _ ↦ hcoeff S).trans_eq <| by
    rw [sum_const, hs, card_powersetCard, card_univ, nsmul_eq_mul]

/-- A function class `ℱ` has Fourier growth at most `t` if `levelL1Norm k f ≤ t ^ k` for all
`k : ℕ` and `f ∈ ℱ`. -/
@[expose]
def HasFourierGrowth (ℱ : Set ((ι → Bool) → ℝ)) (t : ℝ) : Prop :=
  ∀ k : ℕ, ∀ f ∈ ℱ, levelL1Norm k f ≤ t ^ k

/-- Equivalence between `HasFourierGrowth` and `classLevelL1Norm` bounds on nonempty bounded
classes. -/
theorem hasFourierGrowth_iff_classLevelL1Norm_le {ℱ : Set ((ι → Bool) → ℝ)} (hne : ℱ.Nonempty)
    (hbdd : ∀ k : ℕ, BddAbove (levelL1Norm k '' ℱ)) (t : ℝ) :
    HasFourierGrowth ℱ t ↔ ∀ k : ℕ, classLevelL1Norm k ℱ ≤ t ^ k :=
  ⟨fun h k ↦ classLevelL1Norm_le hne (h k),
    fun h k _ hf ↦ (levelL1Norm_le_classLevelL1Norm (hbdd k) hf).trans (h k)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A `±1`-valued real function `f : (ι → Bool) → ℝ` coincides with `signVal ∘ (decide (f · = -1))`.
-/
private lemma eq_signVal_decide_of_eq_one_or_neg_one {f : (ι → Bool) → ℝ}
    (hsign : ∀ x, f x = 1 ∨ f x = -1) :
    f = fun x ↦ signVal (decide (f x = -1)) := by
  funext x
  rcases hsign x with hx | hx <;> norm_num [hx, signVal]

/-- Every constant function on `ι → Bool` has zero total influence. -/
@[simp]
theorem totalInfluence_const (c : ℝ) : totalInfluence (fun _ : ι → Bool ↦ c) = 0 := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  refine sum_eq_zero fun S _ ↦ ?_
  rw [fourierCoeff_const]
  split_ifs with hS <;> simp [hS]

/-- Output negation preserves `totalInfluence`. -/
@[simp]
theorem totalInfluence_neg (f : (ι → Bool) → ℝ) :
    totalInfluence (-f) = totalInfluence f := by
  simp only [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, fourierCoeff_neg, neg_sq]

/-- Singleton Fourier coefficient as the uniform expectation of the coordinate derivative. -/
theorem fourierCoeff_singleton_eq_expect_derivative' (f : (ι → Bool) → ℝ) (i : ι) :
    fourierCoeff f {i} = 𝔼 x, derivative i f x := by
  have h := fourierCoeff_derivative i f ∅
  simpa [fourierCoeff_empty] using h.symm

/-- Every sign-monotone function `f : (ι → Bool) → ℝ` has nonnegative singleton Fourier
coefficients. -/
theorem fourierCoeff_singleton_nonneg_of_isSignMonotone {f : (ι → Bool) → ℝ}
    (hf : IsSignMonotone f) (i : ι) : 0 ≤ fourierCoeff f {i} := by
  rw [fourierCoeff_singleton_eq_expect_derivative']
  refine expect_nonneg fun x _ ↦ div_nonneg (sub_nonneg.mpr ?_) zero_le_two
  refine hf _ _ fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- For any `±1`-valued function `f : (ι → Bool) → ℝ`, `|fourierCoeff f {i}| ≤ influence i f`. -/
theorem abs_fourierCoeff_singleton_le_influence_of_eq_one_or_neg_one {f : (ι → Bool) → ℝ}
    (hsign : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    |fourierCoeff f {i}| ≤ influence i f := by
  rw [eq_signVal_decide_of_eq_one_or_neg_one hsign]
  exact abs_fourierCoeff_singleton_le_influence _ i

/-- For any `±1`-valued function `f : (ι → Bool) → ℝ`, `levelL1Norm 1 f ≤ totalInfluence f`. -/
theorem levelOneNorm_le_totalInfluence_of_eq_one_or_neg_one {f : (ι → Bool) → ℝ}
    (hsign : ∀ x, f x = 1 ∨ f x = -1) :
    levelL1Norm 1 f ≤ totalInfluence f := by
  rw [levelOneNorm_eq_sum_singleton, totalInfluence]
  exact sum_le_sum fun i _ ↦ abs_fourierCoeff_singleton_le_influence_of_eq_one_or_neg_one hsign i

/-- Unit-modulus formulation: if `|f x| = 1` everywhere, then `levelL1Norm 1 f ≤ totalInfluence f`.
-/
theorem levelOneNorm_le_totalInfluence_of_abs_eq_one {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| = 1) : levelL1Norm 1 f ≤ totalInfluence f :=
  levelOneNorm_le_totalInfluence_of_eq_one_or_neg_one fun x ↦ abs_eq zero_le_one |>.mp (hf x)

/-- For a sign-monotone `±1`-valued function `f : (ι → Bool) → ℝ`, `influence i f = fourierCoeff f
{i}`. -/
theorem influence_eq_fourierCoeff_singleton_of_isSignMonotone {f : (ι → Bool) → ℝ}
    (hf : IsSignMonotone f) (hsign : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    influence i f = fourierCoeff f {i} := by
  have heq := eq_signVal_decide_of_eq_one_or_neg_one hsign
  have hmono : Monotone (fun x ↦ decide (f x = -1)) :=
    isSignMonotone_signVal_iff_monotone.mp (heq ▸ hf)
  rw [heq]
  exact influence_eq_fourierCoeff_singleton_of_monotone hmono i

/-- For a sign-monotone `±1`-valued function `f : (ι → Bool) → ℝ`, total influence equals the
level-`1` Fourier `ℓ₁` norm: `totalInfluence f = levelL1Norm 1 f`. -/
theorem totalInfluence_eq_levelOneNorm_of_isSignMonotone {f : (ι → Bool) → ℝ}
    (hf : IsSignMonotone f) (hsign : ∀ x, f x = 1 ∨ f x = -1) :
    totalInfluence f = levelL1Norm 1 f := by
  rw [totalInfluence, levelOneNorm_eq_sum_singleton]
  exact sum_congr rfl fun i _ ↦
    (influence_eq_fourierCoeff_singleton_of_isSignMonotone hf hsign i).trans
      (abs_of_nonneg (fourierCoeff_singleton_nonneg_of_isSignMonotone hf i)).symm

end FourierGrowth

/-! ### Input Translation (XOR), Partial Assignments, and CHHL/Tal Restrictions -/

section RestrictionsAndCHHL

variable {ι : Type*}

/-- Priority composition of two partial assignments: `compAssignment ρ₁ ρ₂` keeps every coordinate
fixed by `ρ₁` and falls back to `ρ₂` on coordinates left free by `ρ₁`. -/
def compAssignment (ρ₁ ρ₂ : PartialAssignment ι) : PartialAssignment ι :=
  fun i ↦ (ρ₁ i).or (ρ₂ i)

/-- Restricting `f ∘ ρ₂.fill` further by `ρ₁.fill` coincides with `(compAssignment ρ₂ ρ₁).fill`. -/
theorem fill_comp_fill (ρ₁ ρ₂ : PartialAssignment ι) (x : ι → Bool) :
    ρ₂.fill (ρ₁.fill x) = (compAssignment ρ₂ ρ₁).fill x := by
  funext i
  cases h₂ : ρ₂ i <;> simp [PartialAssignment.fill, compAssignment, h₂]

/-- Composition law `(f ∘ ρ₂.fill) ∘ ρ₁.fill = f ∘ (compAssignment ρ₂ ρ₁).fill`. -/
theorem comp_fill_comp_fill (ρ₁ ρ₂ : PartialAssignment ι) (f : (ι → Bool) → ℝ) :
    (f ∘ ρ₂.fill) ∘ ρ₁.fill = f ∘ (compAssignment ρ₂ ρ₁).fill := by
  funext x
  exact congrArg f (fill_comp_fill ρ₁ ρ₂ x)

/-- Commutation between XOR input translation `x + σ` and `PartialAssignment.fill`. -/
theorem fill_add (ρ : PartialAssignment ι) (σ x : ι → Bool) :
    ρ.fill (x + σ) = (fun i ↦ (ρ i).map (· ^^ σ i) |>.getD (x i)) + σ := by
  funext i
  cases hρ : ρ i with
  | none => simp [PartialAssignment.fill, hρ, Pi.add_apply, Bool.add_eq_xor]
  | some b =>
    simp only [PartialAssignment.fill, hρ, Option.map_some, Option.getD_some, Pi.add_apply,
      Bool.add_eq_xor]
    cases b <;> cases σ i <;> rfl

variable [Fintype ι] [DecidableEq ι]

/-- Sign-alignment lemma: for every `f : (ι → Bool) → ℝ` there exists a shift `σ : ι → Bool` such
that `fourierCoeff (fun x ↦ f (x + σ)) {i} = |fourierCoeff f {i}|` for every coordinate `i`. -/
theorem exists_add_fourierCoeff_singleton_eq_abs (f : (ι → Bool) → ℝ) :
    ∃ σ : ι → Bool, ∀ i : ι, fourierCoeff (fun x ↦ f (x + σ)) {i} = |fourierCoeff f {i}| := by
  refine ⟨fun i ↦ decide (fourierCoeff f {i} < 0), fun i ↦ ?_⟩
  rw [fourierCoeff_comp_add, chi_singleton]
  by_cases hneg : fourierCoeff f {i} < 0
  · simp [hneg, abs_of_neg hneg]
  · simp [hneg, abs_of_nonneg (le_of_not_gt hneg)]

/-- Input translation by `σ` preserves `levelL1Norm k`. -/
@[simp]
theorem levelL1Norm_comp_add (k : ℕ) (σ : ι → Bool) (f : (ι → Bool) → ℝ) :
    levelL1Norm k (fun x ↦ f (x + σ)) = levelL1Norm k f := by
  simp only [levelL1Norm, fourierCoeff_comp_add, abs_mul, abs_chi, one_mul]

/-- Input translation by `σ` preserves `totalInfluence`. -/
@[simp]
theorem totalInfluence_comp_add (σ : ι → Bool) (f : (ι → Bool) → ℝ) :
    totalInfluence (fun x ↦ f (x + σ)) = totalInfluence f := by
  simp only [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, fourierCoeff_comp_add, mul_pow,
    ← sq_abs (chi ℝ _ σ), abs_chi, one_pow, one_mul]

/-- Input translation by `σ` preserves the uniform expectation. -/
@[simp]
theorem expect_comp_add (σ : ι → Bool) (f : (ι → Bool) → ℝ) :
    (𝔼 x, f (x + σ)) = 𝔼 x, f x := by
  rw [← fourierCoeff_empty (fun x ↦ f (x + σ)), fourierCoeff_comp_add, chi_empty, one_mul,
    fourierCoeff_empty]

/-- Any Fourier coefficient `(f ∘ ρ.fill)^(S)` vanishes whenever `S` contains a coordinate fixed by
`ρ`. -/
theorem fourierCoeff_comp_fill_of_eq_some {ρ : PartialAssignment ι} {f : (ι → Bool) → ℝ}
    {S : Finset ι} {i : ι} {b : Bool} (hi : i ∈ S) (hρ : ρ i = some b) :
    fourierCoeff (f ∘ ρ.fill) S = 0 := by
  have hnot : ρ i ≠ none := by simp [hρ]
  have hder : derivative i (f ∘ ρ.fill) = fun _ ↦ 0 := by
    funext x
    simp [derivative, PartialAssignment.fill_update_of_ne_none hnot]
  have h := fourierCoeff_derivative i (f ∘ ρ.fill) (S.erase i)
  rw [hder, fourierCoeff_const, ite_eq_right_iff.mpr (fun _ ↦ rfl), ite_eq_right (notMem_erase i S),
    insert_erase hi] at h
  exact h.symm

/-- Singleton Fourier coefficients vanish on coordinates fixed by `ρ`. -/
theorem fourierCoeff_comp_fill_singleton_of_eq_some {ρ : PartialAssignment ι} {f : (ι → Bool) → ℝ}
    {i : ι} {b : Bool} (hρ : ρ i = some b) :
    fourierCoeff (f ∘ ρ.fill) {i} = 0 :=
  fourierCoeff_comp_fill_of_eq_some (mem_singleton_self i) hρ

/-- Alive-coordinate level-`1` Fourier shrinkage: if `0 ≤ M` and `|f x| ≤ M` everywhere, then
`levelL1Norm 1 (f ∘ ρ.fill) ≤ M * √(#ρ.free)`. -/
theorem levelOneNorm_comp_fill_le_mul_sqrt {M : ℝ} (hM : 0 ≤ M) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ M) (ρ : PartialAssignment ι) :
    levelL1Norm 1 (f ∘ ρ.fill) ≤ M * Real.sqrt (#ρ.free) := by
  have hsum : levelL1Norm 1 (f ∘ ρ.fill) =
      ∑ i ∈ ρ.free, |fourierCoeff (f ∘ ρ.fill) {i}| := by
    rw [levelOneNorm_eq_sum_singleton]
    symm
    refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (by simpa [PartialAssignment.mem_free] using hi)
    rw [fourierCoeff_comp_fill_singleton_of_eq_some hb, abs_zero]
  have hL2 : ∑ i ∈ ρ.free, |fourierCoeff (f ∘ ρ.fill) {i}| ^ 2 ≤ M ^ 2 := by
    calc ∑ i ∈ ρ.free, |fourierCoeff (f ∘ ρ.fill) {i}| ^ 2
        ≤ ∑ i : ι, fourierCoeff (f ∘ ρ.fill) {i} ^ 2 := by
          simp_rw [sq_abs]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ 𝔼 x, ((f ∘ ρ.fill) x - 𝔼 y, (f ∘ ρ.fill) y) ^ 2 :=
          sum_fourierCoeff_singleton_sq_le (f ∘ ρ.fill)
      _ ≤ M ^ 2 := expect_sub_expect_sq_le_of_abs_le fun x ↦ hf (ρ.fill x)
  calc levelL1Norm 1 (f ∘ ρ.fill)
      = ∑ i ∈ ρ.free, 1 * |fourierCoeff (f ∘ ρ.fill) {i}| := by rw [hsum]; simp
    _ ≤ Real.sqrt (∑ _i ∈ ρ.free, (1 : ℝ) ^ 2) *
          Real.sqrt (∑ i ∈ ρ.free, |fourierCoeff (f ∘ ρ.fill) {i}| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (#ρ.free) * M := by
        have hcard : ∑ _i ∈ ρ.free, (1 : ℝ) ^ 2 = #ρ.free := by simp
        rw [hcard]
        exact mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hL2).trans_eq (Real.sqrt_sq hM)) (Real.sqrt_nonneg _)
    _ = M * Real.sqrt (#ρ.free) := mul_comm _ _

/-- Alive-coordinate level-`1` Fourier shrinkage for `[-1, 1]`-valued functions. -/
theorem levelOneNorm_comp_fill_le_sqrt {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (ρ : PartialAssignment ι) :
    levelL1Norm 1 (f ∘ ρ.fill) ≤ Real.sqrt (#ρ.free) := by
  simpa using levelOneNorm_comp_fill_le_mul_sqrt zero_le_one hf ρ

/-- Single-coordinate CHHL/Tal restriction weight at bias `ε₀`. -/
noncomputable def chhlCoordWeight (ε₀ : ℝ) (o : Option Bool) : ℝ :=
  if 0 ≤ ε₀ then
    match o with
    | some false => ε₀
    | none => 1 - ε₀
    | some true => 0
  else
    match o with
    | some true => -ε₀
    | none => 1 + ε₀
    | some false => 0

/-- Nonnegativity of `chhlCoordWeight` for `|ε₀| ≤ 1`. -/
theorem chhlCoordWeight_nonneg {ε₀ : ℝ} (hε₀ : |ε₀| ≤ 1) (o : Option Bool) :
    0 ≤ chhlCoordWeight ε₀ o := by
  have hbd := abs_le.mp hε₀
  rw [chhlCoordWeight.eq_def]
  split_ifs with h0 <;> cases o with
  | none => linarith
  | some b => cases b <;> linarith

/-- The single-coordinate CHHL/Tal weights sum to `1` over `Option Bool`. -/
theorem sum_chhlCoordWeight_eq_one (ε₀ : ℝ) :
    ∑ o : Option Bool, chhlCoordWeight ε₀ o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  by_cases h0 : 0 ≤ ε₀ <;> simp [chhlCoordWeight.eq_def, h0]

omit [DecidableEq ι] in
/-- Product CHHL/Tal restriction distribution weight on `PartialAssignment ι`. -/
noncomputable def chhlRestrictionWeight (ε₀ : ℝ) (ρ : PartialAssignment ι) : ℝ :=
  ∏ i : ι, chhlCoordWeight ε₀ (ρ i)

omit [DecidableEq ι] in
/-- Nonnegativity of `chhlRestrictionWeight` for `|ε₀| ≤ 1`. -/
theorem chhlRestrictionWeight_nonneg {ε₀ : ℝ} (hε₀ : |ε₀| ≤ 1) (ρ : PartialAssignment ι) :
    0 ≤ chhlRestrictionWeight ε₀ ρ := by
  exact prod_nonneg fun i _ ↦ chhlCoordWeight_nonneg hε₀ (ρ i)

/-- The CHHL/Tal restriction weights sum to `1` over `PartialAssignment ι`. -/
theorem sum_chhlRestrictionWeight_eq_one (ε₀ : ℝ) :
    ∑ ρ : PartialAssignment ι, chhlRestrictionWeight ε₀ ρ = 1 := by
  simp_rw [chhlRestrictionWeight]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ ↦ sum_chhlCoordWeight_eq_one ε₀

private lemma chhl_coord_sum_eq {ε₀ : ℝ} (hε₀ : |ε₀| < 1) (ε : ℝ) (c : Bool) :
    (∑ o : Option Bool, ∑ b : Bool, chhlCoordWeight ε₀ o *
        ((1 + (ε / (1 - |ε₀|)) * signVal b) / 2) * (if o.getD b = c then 1 else 0)) =
      (1 + (ε₀ + ε) * signVal c) / 2 := by
  have hne : 1 - |ε₀| ≠ 0 := sub_ne_zero.mpr hε₀.ne'
  rw [Fintype.sum_option]
  simp_rw [Fintype.sum_bool]
  by_cases h0 : 0 ≤ ε₀
  · have hne' : 1 - ε₀ ≠ 0 := by rwa [abs_of_nonneg h0] at hne
    cases c <;> simp [chhlCoordWeight.eq_def, h0, abs_of_nonneg h0] <;> field_simp [hne'] <;> ring
  · have hne' : 1 + ε₀ ≠ 0 := by
      intro h
      apply hne
      rw [abs_of_neg (lt_of_not_ge h0)]
      linarith
    cases c <;> simp [chhlCoordWeight.eq_def, h0, abs_of_neg (lt_of_not_ge h0)] <;>
      field_simp [hne'] <;> ring

private lemma sum_chhl_coin_eq {ε₀ : ℝ} (hε₀ : |ε₀| < 1) (ε : ℝ) (z : ι → Bool) :
    (∑ ρ : PartialAssignment ι, ∑ x : ι → Bool,
      if ρ.fill x = z then
        chhlRestrictionWeight ε₀ ρ * biasedCoinWeight (ε / (1 - |ε₀|)) x
      else 0) = biasedCoinWeight (ε₀ + ε) z := by
  set ε' : ℝ := ε / (1 - |ε₀|)
  let F : ι → Option Bool → Bool → ℝ := fun i o b ↦
    chhlCoordWeight ε₀ o * ((1 + ε' * signVal b) / 2) * (if o.getD b = z i then 1 else 0)
  have hind : ∀ (ρ : PartialAssignment ι) (x : ι → Bool),
      (if ρ.fill x = z then
        chhlRestrictionWeight ε₀ ρ * biasedCoinWeight ε' x else 0) =
      ∏ i : ι, F i (ρ i) (x i) := fun ρ x ↦ by
    have hprod_ind : (if ρ.fill x = z then (1 : ℝ) else 0) =
        ∏ i : ι, if (ρ i).getD (x i) = z i then 1 else 0 := by
      by_cases hz : ρ.fill x = z
      · simp only [hz, ↓reduceIte]
        exact (prod_eq_one fun i _ ↦ by simp [← hz, PartialAssignment.fill]).symm
      · have hex : ∃ i : ι, (ρ i).getD (x i) ≠ z i := by
          by_contra! hall
          exact hz (funext hall)
        obtain ⟨i, hi⟩ := hex
        simp only [hz, ↓reduceIte]
        exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
    have hmul : chhlRestrictionWeight ε₀ ρ * biasedCoinWeight ε' x *
        (if ρ.fill x = z then (1 : ℝ) else 0) = ∏ i : ι, F i (ρ i) (x i) := by
      rw [hprod_ind, chhlRestrictionWeight, biasedCoinWeight_eq_prod,
        ← prod_mul_distrib, ← prod_mul_distrib]
    by_cases hz : ρ.fill x = z <;> simp only [hz, ↓reduceIte, mul_one, mul_zero] at hmul ⊢ <;>
      exact hmul
  simp_rw [hind]
  let e : (ι → Option Bool × Bool) ≃ PartialAssignment ι × (ι → Bool) :=
    ⟨fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2), fun p i ↦ (p.1 i, p.2 i),
      fun _ ↦ funext fun _ ↦ Prod.ext rfl rfl, fun _ ↦ Prod.ext rfl rfl⟩
  have hreidx : (∑ ρ : PartialAssignment ι, ∑ x : ι → Bool, ∏ i : ι, F i (ρ i) (x i)) =
      ∑ g : (ι → Option Bool × Bool), ∏ i : ι, F i (g i).1 (g i).2 := by
    rw [(Fintype.sum_prod_type fun p : PartialAssignment ι × (ι → Bool) ↦
      ∏ i : ι, F i (p.1 i) (p.2 i)).symm]
    exact (e.sum_comp fun p ↦ ∏ i : ι, F i (p.1 i) (p.2 i)).symm
  rw [hreidx, (Fintype.prod_sum fun i (p : Option Bool × Bool) ↦ F i p.1 p.2).symm,
    biasedCoinWeight_eq_prod]
  exact prod_congr rfl fun i _ ↦ by
    rw [Fintype.sum_prod_type]
    exact chhl_coord_sum_eq hε₀ ε (z i)

/-- **CHHL/Tal restriction decomposition**: for `|ε₀| < 1` and any `ε : ℝ`,
`biasedExpect (ε₀ + ε) f` equals
`∑ ρ, chhlRestrictionWeight ε₀ ρ * biasedExpect (ε / (1 - |ε₀|)) (f ∘ ρ.fill)`.
-/
theorem biasedExpect_add_eq_sum_chhlRestriction {ε₀ : ℝ} (hε₀ : |ε₀| < 1) (ε : ℝ)
    (f : (ι → Bool) → ℝ) :
    biasedExpect (ε₀ + ε) f =
      ∑ ρ : PartialAssignment ι,
        chhlRestrictionWeight ε₀ ρ * biasedExpect (ε / (1 - |ε₀|)) (f ∘ ρ.fill) := by
  have hpoint : ∀ (ρ : PartialAssignment ι) (x : ι → Bool),
      chhlRestrictionWeight ε₀ ρ * (biasedCoinWeight (ε / (1 - |ε₀|)) x * f (ρ.fill x)) =
      ∑ z : ι → Bool, (if ρ.fill x = z then
        chhlRestrictionWeight ε₀ ρ * biasedCoinWeight (ε / (1 - |ε₀|)) x else 0) * f z := by
    intro ρ x
    symm
    rw [sum_eq_single (ρ.fill x)]
    · simp [mul_assoc]
    · intro z _ hne
      simp [hne.symm]
    · exact fun h ↦ absurd (mem_univ _) h
  symm
  simp_rw [biasedExpect_eq_sum, Function.comp_apply, mul_sum, hpoint]
  rw [sum_comm]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext z; rw [sum_comm]
  simp_rw [← sum_mul, sum_chhl_coin_eq hε₀ ε]

end RestrictionsAndCHHL

/-! ### Wallis Central Binomial Bounds and Odd Majority Level-3 `ℓ₁` Spectrum -/

section MajorityLevelThree

/-- `signVal ∘ majority n` is sign-monotone on `Fin n → Bool`. -/
theorem isSignMonotone_signVal_majority (n : ℕ) :
    IsSignMonotone (fun x : Fin n → Bool ↦ signVal (majority n x)) :=
  isSignMonotone_signVal_iff_monotone.mpr (monotone_majority n)

private lemma two_mul_choose_two (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    push_cast
    linarith

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ k 2]
    push_cast
    nlinarith [ih, two_mul_choose_two k]

/-- Exact level-`3` Fourier coefficient of odd majority `signVal ∘ majority (2 * m + 1)` (`m ≥ 1`):
`fourierCoeff (signVal ∘ majority (2 * m + 1)) S = -C(2m, m) / ((2m - 1) * 4 ^ m)`. -/
theorem fourierCoeff_signVal_majority_card_three {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m + 1))} (hS : #S = 3) :
    fourierCoeff (fun x ↦ signVal (majority (2 * m + 1) x)) S =
      -(((2 * m).choose m : ℝ) / ((2 * (m : ℝ) - 1) * (4 : ℝ) ^ m)) := by
  rw [fourierCoeff_signVal_majority_of_card_eq m 1 hS]
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hden_ne : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hc2 : ((2 * m).choose 2 : ℝ) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
    have h := two_mul_choose_two (2 * m)
    push_cast at h
    linarith
  have hc2_ne : ((2 * m).choose 2 : ℝ) ≠ 0 := by
    rw [hc2]
    exact mul_ne_zero hm_ne hden_ne
  rw [Nat.choose_one_right, hc2]
  field_simp [hm_ne, hden_ne]

/-- Signed sum of all level-`3` Fourier coefficients of `signVal ∘ majority (2 * m + 1)` (`m ≥ 1`).
-/
theorem sum_fourierCoeff_card_three_signVal_majority {m : ℕ} (hm : 1 ≤ m) :
    (∑ S : Finset (Fin (2 * m + 1)) with #S = 3,
      fourierCoeff (fun x ↦ signVal (majority (2 * m + 1) x)) S) =
      -(((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m)) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hchoose := six_mul_choose_three (2 * m + 1)
  push_cast at hchoose
  have hfilt : univ.filter (fun S : Finset (Fin (2 * m + 1)) ↦ #S = 3) = univ.powersetCard 3 := by
    ext S
    simp
  calc
    (∑ S : Finset (Fin (2 * m + 1)) with #S = 3,
        fourierCoeff (fun x ↦ signVal (majority (2 * m + 1) x)) S)
      = ∑ _ ∈ univ.filter (fun S : Finset (Fin (2 * m + 1)) ↦ #S = 3),
          -(((2 * m).choose m : ℝ) / ((2 * (m : ℝ) - 1) * (4 : ℝ) ^ m)) :=
        sum_congr rfl fun S hS ↦ fourierCoeff_signVal_majority_card_three hm (mem_filter.mp hS).2
    _ = (((2 * m + 1).choose 3 : ℕ) : ℝ) *
          -(((2 * m).choose m : ℝ) / ((2 * (m : ℝ) - 1) * (4 : ℝ) ^ m)) := by
        rw [hfilt, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = -(((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m)) := by
        field_simp [hden]
        nlinarith [hchoose]

/-- Exact level-`3` Fourier `ℓ₁` norm of `signVal ∘ majority (2 * m + 1)` (`m ≥ 1`). -/
theorem levelThreeNorm_signVal_majority_eq {m : ℕ} (hm : 1 ≤ m) :
    levelL1Norm 3 (fun x ↦ signVal (majority (2 * m + 1) x)) =
      ((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h := congrArg Neg.neg (sum_fourierCoeff_card_three_signVal_majority hm)
  rw [← sum_neg_distrib, neg_neg] at h
  rw [levelL1Norm, ← h]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [fourierCoeff_signVal_majority_card_three hm (mem_filter.mp hS).2, abs_neg, neg_neg,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by positivity)))]

private lemma centralBinom_div_four_pow_succ (m : ℕ) :
    ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
      (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
  have hrec : ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 2 from rfl,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ m)
  have hm : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  rw [show 2 * (m + 1) = 2 * m + 2 from rfl, pow_succ]
  field_simp [hm]
  linarith [hrec]

/-- Wallis lower bound `1 / √(4m + 1) ≤ C(2m, m) / 4 ^ m` for every `m : ℕ`. -/
theorem inv_sqrt_le_centralBinom_div_four_pow (m : ℕ) :
    1 / Real.sqrt (4 * (m : ℝ) + 1) ≤ ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  have hsq : ∀ k : ℕ, 1 ≤ (4 * (k : ℝ) + 1) * (((2 * k).choose k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [centralBinom_div_four_pow_succ, mul_pow, div_pow, ← mul_assoc]
      push_cast
      refine ih.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
  have hpos : 0 < Real.sqrt (4 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hu_nonneg : 0 ≤ ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpos]
  have hprod_sq :
      1 ≤ ((((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) * Real.sqrt (4 * (m : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact hsq m
  nlinarith [mul_nonneg hu_nonneg hpos.le]

/-- Wallis upper bound `C(2m, m) / 4 ^ m ≤ 1 / √(2m + 1)` for every `m : ℕ`. -/
theorem centralBinom_div_four_pow_le_inv_sqrt (m : ℕ) :
    ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hsq : ∀ k : ℕ, (2 * (k : ℝ) + 1) * (((2 * k).choose k : ℝ) / (4 : ℝ) ^ k) ^ 2 ≤ 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [centralBinom_div_four_pow_succ, mul_pow, div_pow, ← mul_assoc]
      push_cast
      refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans ih
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  have hpos : 0 < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hpos]
  refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, mul_comm]
  exact hsq m

/-- Sharp `Ω(n^{3/2})` lower bound on the level-`3` Fourier `ℓ₁` norm of odd majority (`m ≥ 1`,
`n = 2m + 1`): `(1 / 13) * n * √n ≤ levelL1Norm 3 (signVal ∘ majority (2 * m + 1))`. -/
theorem majority_levelThreeNorm_lower {m : ℕ} (hm : 1 ≤ m) :
    (1 / 13 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * m + 1 : ℕ) ≤
      levelL1Norm 3 (fun x ↦ signVal (majority (2 * m + 1) x)) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt4 : 0 < Real.sqrt (4 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hrad :
      3 * Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (4 * (m : ℝ) + 1) ≤ 13 * (m : ℝ) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  have hstep1 :
      (1 / 13 : ℝ) * (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) ≤
        ((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (1 / Real.sqrt (4 * (m : ℝ) + 1)) := by
    rw [mul_one_div, le_div_iff₀ hsqrt4]
    have hn_pos : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrad hn_pos]
  rw [levelThreeNorm_signVal_majority_eq hm]
  push_cast
  exact hstep1.trans
    (mul_le_mul_of_nonneg_left (inv_sqrt_le_centralBinom_div_four_pow m) (by positivity))

/-- Sharp `O(n^{3/2})` upper bound on the level-`3` Fourier `ℓ₁` norm of odd majority (`m ≥ 1`,
`n = 2m + 1`): `levelL1Norm 3 (signVal ∘ majority (2 * m + 1)) ≤ (1 / 6) * n * √n`. -/
theorem majority_levelThreeNorm_upper {m : ℕ} (hm : 1 ≤ m) :
    levelL1Norm 3 (fun x ↦ signVal (majority (2 * m + 1) x)) ≤
      (1 / 6 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * m + 1 : ℕ) := by
  have hsqrt2 : 0 < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hstep1 :
      ((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ≤
        ((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (1 / Real.sqrt (2 * (m : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (centralBinom_div_four_pow_le_inv_sqrt m) (by positivity)
  have hstep2 :
      ((2 * (m : ℝ) + 1) * (m : ℝ) / 3) * (1 / Real.sqrt (2 * (m : ℝ) + 1)) ≤
        (1 / 6 : ℝ) * (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) := by
    rw [mul_one_div, div_le_iff₀ hsqrt2]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]
  rw [levelThreeNorm_signVal_majority_eq hm]
  push_cast
  exact hstep1.trans hstep2

-- Non-vacuity and sharpness sanity checks on `Fin 2 → Bool` and `Fin 3 → Bool`
example :
    IsSignMonotone (fun x : Fin 2 → Bool ↦ signVal (x 0)) ∧
      levelL1Norm 1 (fun x : Fin 2 → Bool ↦ signVal (x 0)) = 1 ∧
      totalInfluence (fun x : Fin 2 → Bool ↦ signVal (x 0)) = 1 ∧
      ∀ ε : ℝ, biasedExpect ε (fun x : Fin 2 → Bool ↦ signVal (x 0)) = ε := by
  have heq : (fun x : Fin 2 → Bool ↦ signVal (x 0)) = chi ℝ ({0} : Finset (Fin 2)) :=
    funext fun x ↦ (chi_singleton 0 x).symm
  refine ⟨isSignMonotone_signVal_coord 0, ?_, ?_, ?_⟩
  · rw [heq, levelL1Norm_chi]
    simp
  · rw [heq, totalInfluence_chi]
    simp
  · intro ε
    rw [heq, biasedExpect_chi]
    simp

example :
    levelL1Norm 3 (fun x : Fin 3 → Bool ↦ signVal (majority 3 x)) = 1 / 2 := by
  have h := levelThreeNorm_signVal_majority_eq (m := 1) le_rfl
  norm_num [Nat.choose] at h
  exact h

end MajorityLevelThree

end PaperLib.BooleanFunction
