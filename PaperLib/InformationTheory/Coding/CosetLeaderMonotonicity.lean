module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Probability.Percolation.PivotalRusso

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.Sort
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.Reindex
import TauCeti.InformationTheory.Hamming

/-!
# Canonical Coset Leaders and BSC Decoding Error Monotonicity

This module develops bitwise bridges between `Bool` and `ZMod 2`, binary symmetric channel (BSC)
noise distributions, weight-then-lexicographic canonical coset leaders, Peterson–Weldon's
upward-closure theorem for coset decoding error sets, and Margulis–Russo monotonicity of the
minimum-distance / maximum-likelihood BSC decoding error probability for binary linear codes:

1. **Bitwise equivalences and BSC noise probability**: `InformationTheory.boolZModTwoEquiv`,
   `InformationTheory.boolVecEquivZModTwo`, and `InformationTheory.bscNoiseProb`, together with
   nonnegativity, unit total mass, exact identification with homogeneous Bernoulli product
   measures `(bernoulliHomMeasure ι p).real`, and strict weight-antitonicity for $0 < p < 1/2$.
2. **Weight-then-lexicographic coset leaders and Peterson–Weldon upward closure**:
   `InformationTheory.lexNat`, `InformationTheory.weightLexRank`,
   `InformationTheory.lexCosetLeader`, and `InformationTheory.lexCosetErrorSet`, proving unique
   coset-leader selection, additivity of `lexNat` on disjoint supports, and Peterson–Weldon's
   theorem (`InformationTheory.isUpperSet_lexCosetErrorSet`) that the error set of canonical
   coset-leader decoding is an upper set in `ι → Bool`.
3. **BSC coset decoding error and strict monotonicity**:
   `InformationTheory.bscCosetDecodingError`, independence of the error probability from the
   choice of coset-leader section, equivalence with syndrome maximum-likelihood decoding for
   $0 < p < 1/2$, monotonicity on $[0, 1]$, and strict monotonicity on $[0, 1]$ whenever
   $C \ne \bot$.
4. **Sharp Margulis derivative positivity and $(3, 1)$ repetition code witness**:
   `InformationTheory.deriv_bernoulliHomMeasure_multilinearExt_nonneg`,
   `InformationTheory.deriv_bernoulliHomMeasure_multilinearExt_pos`, and the explicit
   `repetitionCode (ZMod 2) (Fin 3)` witness whose error probability derivative is $6 p (1 - p)$.

## Main declarations

* `InformationTheory.boolZModTwoEquiv`, `InformationTheory.boolVecEquivZModTwo`: canonical
  equivalences between `Bool` and `ZMod 2` and their coordinate spaces.
* `InformationTheory.bscNoiseProb`, `InformationTheory.bscNoiseProb_nonneg`,
  `InformationTheory.sum_bscNoiseProb_eq_one`, `InformationTheory.tsum_bscNoiseProb_eq_one`,
  `InformationTheory.bernoulliHomMeasure_real_eq_sum_bscNoiseProb`: BSC noise mass function and
  identification with homogeneous Bernoulli product measures.
* `InformationTheory.lexNat`, `InformationTheory.weightLexRank`,
  `InformationTheory.lexCosetLeader`, `InformationTheory.lexCosetErrorSet`,
  `InformationTheory.isUpperSet_lexCosetErrorSet`,
  `InformationTheory.lexCosetErrorSet_nonempty_iff`: weight-then-lexicographic coset leader
  selection and Peterson–Weldon upward closure of the decoding error set.
* `InformationTheory.bscCosetDecodingError`,
  `InformationTheory.bscCosetDecodingError_eq_sum_of_section`,
  `InformationTheory.bscCosetDecodingError_eq_sum_of_syndrome_ml`,
  `InformationTheory.bscCosetDecodingError_eq_bernoulliHomMeasure`,
  `InformationTheory.bscCosetDecodingError_mono`,
  `InformationTheory.bscCosetDecodingError_strictMono_of_ne_bot`: BSC coset decoding error
  formulas and monotonicity theorems.
* `InformationTheory.deriv_bernoulliHomMeasure_multilinearExt_nonneg`,
  `InformationTheory.deriv_bernoulliHomMeasure_multilinearExt_pos`,
  `InformationTheory.deriv_multilinearExt_lexCosetErrorSet_repetitionCode_fin_three`: sharp
  Margulis derivative positivity and explicit $(3, 1)$ binary repetition code calculation.

## References

* Chunxuan Ye, Prakash Narayan, *Secret Key and Private Key Constructions for Simple
  Multiterminal Source Models*, arXiv:1008.2122 (2010) (source licensed under CC BY 3.0).
-/

public section

open Finset Function Matrix MeasureTheory ProbabilityTheory Set TauCeti unitInterval

namespace InformationTheory

/-! ### Bitwise bridges and BSC noise probability -/

section BitwiseAndBSC

/-- Canonical equivalence between `Bool` and `ZMod 2` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolZModTwoEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x ≠ 0)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Definitional expansion of `boolZModTwoEquiv`. -/
theorem boolZModTwoEquiv_def :
    boolZModTwoEquiv =
      { toFun := fun b : Bool ↦ if b then (1 : ZMod 2) else 0
        invFun := fun x : ZMod 2 ↦ decide (x ≠ 0)
        left_inv := fun b ↦ by cases b <;> rfl
        right_inv := fun x ↦ by fin_cases x <;> rfl } := by
  unfold boolZModTwoEquiv
  rfl

/-- Evaluation of `boolZModTwoEquiv` on a Boolean `b`. -/
@[simp, grind =]
theorem boolZModTwoEquiv_apply (b : Bool) :
    boolZModTwoEquiv b = if b then (1 : ZMod 2) else 0 := by
  unfold boolZModTwoEquiv
  rfl

/-- Evaluation of `boolZModTwoEquiv.symm` on `x : ZMod 2`. -/
@[simp, grind =]
theorem boolZModTwoEquiv_symm_apply (x : ZMod 2) :
    boolZModTwoEquiv.symm x = decide (x ≠ 0) := by
  unfold boolZModTwoEquiv
  rfl

/-- Coordinatewise equivalence `(ι → Bool) ≃ (ι → ZMod 2)` induced by `boolZModTwoEquiv`. -/
def boolVecEquivZModTwo (ι : Type*) : (ι → Bool) ≃ (ι → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolZModTwoEquiv

/-- Definitional expansion of `boolVecEquivZModTwo`. -/
theorem boolVecEquivZModTwo_def (ι : Type*) :
    boolVecEquivZModTwo ι = Equiv.piCongrRight fun _ ↦ boolZModTwoEquiv := by
  unfold boolVecEquivZModTwo
  rfl

/-- Coordinatewise evaluation of `boolVecEquivZModTwo ι ω`. -/
@[simp, grind =]
theorem boolVecEquivZModTwo_apply {ι : Type*} (ω : ι → Bool) (i : ι) :
    boolVecEquivZModTwo ι ω i = boolZModTwoEquiv (ω i) := by
  unfold boolVecEquivZModTwo
  rfl

/-- Coordinatewise evaluation of `(boolVecEquivZModTwo ι).symm x`. -/
@[simp, grind =]
theorem boolVecEquivZModTwo_symm_apply {ι : Type*} (x : ι → ZMod 2) (i : ι) :
    (boolVecEquivZModTwo ι).symm x i = boolZModTwoEquiv.symm (x i) := by
  unfold boolVecEquivZModTwo
  rfl

/-- A Boolean configuration `ω` is coordinatewise below `ω'` if and only if the support of
`boolVecEquivZModTwo ι ω` is contained in the support of `boolVecEquivZModTwo ι ω'`. -/
theorem le_iff_support_boolVecEquivZModTwo_subset {ι : Type*} (ω ω' : ι → Bool) :
    ω ≤ ω' ↔
      Function.support (boolVecEquivZModTwo ι ω) ⊆
        Function.support (boolVecEquivZModTwo ι ω') := by
  constructor
  · intro h i hi
    simp only [Function.mem_support, boolVecEquivZModTwo_apply, boolZModTwoEquiv_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi ⊢
    exact Bool.eq_true_of_true_le (hi ▸ h i)
  · intro h i
    by_cases hω : ω i = true
    · have hi : i ∈ Function.support (boolVecEquivZModTwo ι ω) := by simp [hω]
      have hi' := h hi
      simp only [Function.mem_support, boolVecEquivZModTwo_apply, boolZModTwoEquiv_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi'
      simp [hω, hi']
    · have hfalse : ω i = false := Bool.eq_false_iff.mpr hω
      simp [hfalse]

/-- Binary symmetric channel (BSC) noise probability
$\mathbb{P}_p(x) = p^{\mathrm{wt}(x)} (1 - p)^{|\iota| - \mathrm{wt}(x)}$ of an error vector
$x : \iota \to \mathbb{Z}/2\mathbb{Z}$ with crossover probability $p \in \mathbb{R}$. -/
def bscNoiseProb (ι : Type*) [Fintype ι] (p : ℝ) (x : ι → ZMod 2) : ℝ :=
  p ^ hammingNorm x * (1 - p) ^ (Fintype.card ι - hammingNorm x)

/-- Definitional expansion of `bscNoiseProb`. -/
theorem bscNoiseProb_def (ι : Type*) [Fintype ι] (p : ℝ) (x : ι → ZMod 2) :
    bscNoiseProb ι p x = p ^ hammingNorm x * (1 - p) ^ (Fintype.card ι - hammingNorm x) := by
  unfold bscNoiseProb
  rfl

/-- Coordinatewise product expansion of `bscNoiseProb`. -/
theorem bscNoiseProb_eq_prod {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → ZMod 2) :
    bscNoiseProb ι p x = ∏ i : ι, if x i = 0 then 1 - p else p := by
  rw [bscNoiseProb_def, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, mul_comm]

/-- Nonnegativity of `bscNoiseProb ι p x` for $p \in [0, 1]$. -/
theorem bscNoiseProb_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → ZMod 2) :
    0 ≤ bscNoiseProb ι p x :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- Total BSC noise mass over `ι → ZMod 2` equals `1` for every $p \in \mathbb{R}$. -/
theorem sum_bscNoiseProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ x : ι → ZMod 2, bscNoiseProb ι p x = 1 := by
  simp_rw [bscNoiseProb_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : ι) (b : ZMod 2) ↦ if b = 0 then 1 - p else p)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h2 : (∑ j : ZMod 2, if j = 0 then 1 - p else p) =
      ∑ j : Fin 2, if (j : ZMod 2) = 0 then 1 - p else p := rfl
  rw [h2, Fin.sum_univ_two]
  simp

/-- Unconditional `tsum` form of total BSC noise mass over `ι → ZMod 2`. -/
theorem tsum_bscNoiseProb_eq_one {ι : Type*} [Fintype ι] (p : ℝ) :
    ∑' x : ι → ZMod 2, bscNoiseProb ι p x = 1 := by
  classical
  rw [tsum_fintype (f := fun x : ι → ZMod 2 ↦ bscNoiseProb ι p x)]
  exact @sum_bscNoiseProb_eq_one ι _ (Classical.decEq ι) p

/-- Singleton probability of `ω : ι → Bool` under `bernoulliHomMeasure ι p` equals
`bscNoiseProb ι (p : ℝ) (boolVecEquivZModTwo ι ω)`. -/
theorem bernoulliHomMeasure_real_singleton_eq_bscNoiseProb {ι : Type*} [Fintype ι]
    (p : unitInterval) (ω : ι → Bool) :
    (bernoulliHomMeasure ι p).real {ω} = bscNoiseProb ι (p : ℝ) (boolVecEquivZModTwo ι ω) := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton, bscNoiseProb_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases h : ω i <;> simp [h]

/-- Real probability of an event $A \subseteq (\iota \to \mathrm{Bool})$ under
`bernoulliHomMeasure ι p` expressed as a finite sum of `bscNoiseProb` over `A.toFinset`. -/
theorem bernoulliHomMeasure_real_eq_sum_bscNoiseProb {ι : Type*} [Fintype ι]
    (p : unitInterval) (A : Set (ι → Bool)) [Fintype A] :
    (bernoulliHomMeasure ι p).real A =
      ∑ ω ∈ A.toFinset, bscNoiseProb ι (p : ℝ) (boolVecEquivZModTwo ι ω) := by
  have hU : A = ⋃ ω ∈ A.toFinset, ({ω} : Set (ι → Bool)) := by ext ω; simp
  nth_rw 1 [hU]
  rw [measureReal_biUnion_finset
    (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun ω _ ↦ measurableSet_singleton ω)]
  exact Finset.sum_congr rfl fun ω _ ↦ bernoulliHomMeasure_real_singleton_eq_bscNoiseProb p ω

/-- For $0 < p < 1/2$, `bscNoiseProb ι p` is antitonic in Hamming weight:
$\mathbb{P}_p(y) \le \mathbb{P}_p(x) \iff \mathrm{wt}(x) \le \mathrm{wt}(y)$. -/
theorem bscNoiseProb_le_bscNoiseProb_iff_hammingNorm_le {ι : Type*} [Fintype ι]
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) (x y : ι → ZMod 2) :
    bscNoiseProb ι p y ≤ bscNoiseProb ι p x ↔ hammingNorm x ≤ hammingNorm y := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hp_lt_1p : p < 1 - p := by linarith
  have hx_le : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype
  have hy_le : hammingNorm y ≤ Fintype.card ι := hammingNorm_le_card_fintype
  constructor
  · intro hprob
    by_contra hlt
    push Not at hlt
    have hd : 1 ≤ hammingNorm x - hammingNorm y := by omega
    have hpow_p : p ^ hammingNorm x =
        p ^ hammingNorm y * p ^ (hammingNorm x - hammingNorm y) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hpow_1p : (1 - p) ^ (Fintype.card ι - hammingNorm y) =
        (1 - p) ^ (Fintype.card ι - hammingNorm x) *
          (1 - p) ^ (hammingNorm x - hammingNorm y) := by
      rw [← pow_add]
      congr 1
      omega
    have hstrict : p ^ (hammingNorm x - hammingNorm y) <
        (1 - p) ^ (hammingNorm x - hammingNorm y) :=
      pow_lt_pow_left₀ hp_lt_1p hp0.le (by omega)
    have hprod_pos :
        0 < p ^ hammingNorm y * (1 - p) ^ (Fintype.card ι - hammingNorm x) :=
      mul_pos (pow_pos hp0 _) (pow_pos h1p_pos _)
    have hmul := mul_lt_mul_of_pos_left hstrict hprod_pos
    have hprob_lt : bscNoiseProb ι p x < bscNoiseProb ι p y := by
      rw [bscNoiseProb_def, bscNoiseProb_def, hpow_p, hpow_1p]
      linarith
    linarith
  · intro hle
    have hpow_p : p ^ hammingNorm y =
        p ^ hammingNorm x * p ^ (hammingNorm y - hammingNorm x) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hpow_1p : (1 - p) ^ (Fintype.card ι - hammingNorm x) =
        (1 - p) ^ (Fintype.card ι - hammingNorm y) *
          (1 - p) ^ (hammingNorm y - hammingNorm x) := by
      rw [← pow_add]
      congr 1
      omega
    have hweak : p ^ (hammingNorm y - hammingNorm x) ≤
        (1 - p) ^ (hammingNorm y - hammingNorm x) :=
      pow_le_pow_left₀ hp0.le hp_lt_1p.le _
    have hprod_pos :
        0 < p ^ hammingNorm x * (1 - p) ^ (Fintype.card ι - hammingNorm y) :=
      mul_pos (pow_pos hp0 _) (pow_pos h1p_pos _)
    have hmul := mul_le_mul_of_nonneg_left hweak hprod_pos.le
    rw [bscNoiseProb_def, bscNoiseProb_def, hpow_p, hpow_1p]
    linarith

/-- Strict weight-antitonicity of `bscNoiseProb ι p` for $0 < p < 1/2$:
$\mathbb{P}_p(y) < \mathbb{P}_p(x) \iff \mathrm{wt}(x) < \mathrm{wt}(y)$. -/
theorem bscNoiseProb_lt_bscNoiseProb_iff_hammingNorm_lt {ι : Type*} [Fintype ι]
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) (x y : ι → ZMod 2) :
    bscNoiseProb ι p y < bscNoiseProb ι p x ↔ hammingNorm x < hammingNorm y := by
  rw [← not_le, bscNoiseProb_le_bscNoiseProb_iff_hammingNorm_le hp0 hp_half, not_le]

end BitwiseAndBSC

/-! ### Weight-then-lexicographic canonical coset leaders and Peterson–Weldon upward closure -/

section LexCosetLeaders

private def binNat : ∀ n : ℕ, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 * 2 ^ n + binNat n (fun k ↦ f k.succ)

private lemma binNat_lt_two_pow : ∀ (n : ℕ) (f : Fin n → ℕ), (∀ k, f k < 2) → binNat n f < 2 ^ n
  | 0, _, _ => by simp [binNat]
  | n + 1, f, hf => by
    have h0 : f 0 ≤ 1 := Nat.lt_succ_iff.mp (hf 0)
    have hmul : f 0 * 2 ^ n ≤ 2 ^ n := by simpa using Nat.mul_le_mul_right (2 ^ n) h0
    have hrec := binNat_lt_two_pow n (fun k ↦ f k.succ) (fun k ↦ hf k.succ)
    rw [binNat, pow_succ']
    omega

private lemma binNat_injective :
    ∀ (n : ℕ) {f g : Fin n → ℕ}, (∀ k, f k < 2) → (∀ k, g k < 2) →
      binNat n f = binNat n g → f = g
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, f, g, hf, hg, heq => by
    have hf_rec := binNat_lt_two_pow n (fun k ↦ f k.succ) (fun k ↦ hf k.succ)
    have hg_rec := binNat_lt_two_pow n (fun k ↦ g k.succ) (fun k ↦ hg k.succ)
    rw [binNat, binNat] at heq
    have h0_lt : f 0 < 2 := hf 0
    have hg0_lt : g 0 < 2 := hg 0
    have h0_eq : f 0 = g 0 := by
      rcases lt_trichotomy (f 0) (g 0) with hlt | heq0 | hgt
      · have hstep : (f 0 + 1) * 2 ^ n ≤ g 0 * 2 ^ n :=
          Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hstep
        omega
      · exact heq0
      · have hstep : (g 0 + 1) * 2 ^ n ≤ f 0 * 2 ^ n :=
          Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at hstep
        omega
    have hrec_eq : binNat n (fun k ↦ f k.succ) = binNat n (fun k ↦ g k.succ) := by
      rw [h0_eq] at heq
      omega
    have htail := binNat_injective n (fun k ↦ hf k.succ) (fun k ↦ hg k.succ) hrec_eq
    ext k
    exact Fin.cases h0_eq (fun j ↦ congrFun htail j) k

private lemma binNat_eq_sum :
    ∀ (n : ℕ) (f : Fin n → ℕ), binNat n f = ∑ k : Fin n, f k * 2 ^ (n - 1 - k.val)
  | 0, _ => by simp [binNat]
  | n + 1, f => by
    rw [binNat, binNat_eq_sum n (fun k ↦ f k.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, tsub_zero, Fin.val_succ, add_right_inj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    omega

/-- Lexicographic binary integer encoding of `v : ι → ZMod 2` with respect to the canonical order
isomorphism `Fin (Fintype.card ι) ≃o ι`. -/
def lexNat {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → ZMod 2) : ℕ :=
  ∑ k : Fin (Fintype.card ι),
    (if v (Fintype.orderIsoFinOfCardEq ι rfl k) = 0 then 0 else 1) *
      2 ^ (Fintype.card ι - 1 - k.val)

/-- Definitional expansion of `lexNat`. -/
theorem lexNat_def {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → ZMod 2) :
    lexNat v =
      ∑ k : Fin (Fintype.card ι),
        (if v (Fintype.orderIsoFinOfCardEq ι rfl k) = 0 then 0 else 1) *
          2 ^ (Fintype.card ι - 1 - k.val) := by
  unfold lexNat
  rfl

private lemma lexNat_eq_binNat {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → ZMod 2) :
    lexNat v =
      binNat (Fintype.card ι)
        (fun k ↦ if v (Fintype.orderIsoFinOfCardEq ι rfl k) = 0 then 0 else 1) := by
  rw [lexNat_def, binNat_eq_sum]

/-- `lexNat v` is strictly bounded by $2^{|\iota|}$. -/
theorem lexNat_lt_two_pow {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → ZMod 2) :
    lexNat v < 2 ^ Fintype.card ι := by
  rw [lexNat_eq_binNat]
  refine binNat_lt_two_pow _ _ fun k ↦ ?_
  split_ifs <;> decide

/-- `lexNat : (ι → ZMod 2) → ℕ` is injective. -/
theorem lexNat_injective {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Function.Injective (lexNat (ι := ι)) := by
  intro u v huv
  rw [lexNat_eq_binNat, lexNat_eq_binNat] at huv
  have hfun := binNat_injective (Fintype.card ι)
    (fun k ↦ by split_ifs <;> decide)
    (fun k ↦ by split_ifs <;> decide) huv
  ext i
  have hk := congrFun hfun ((Fintype.orderIsoFinOfCardEq ι rfl).symm i)
  simp only [OrderIso.apply_symm_apply] at hk
  have hui : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a ha ↦ by
    fin_cases a
    · exact absurd rfl ha
    · rfl
  by_cases hu0 : u i = 0 <;> by_cases hv0 : v i = 0
  · rw [hu0, hv0]
  · simp [hu0, hv0] at hk
  · simp [hu0, hv0] at hk
  · rw [hui _ hu0, hui _ hv0]

/-- `lexNat` is additive on binary vectors with disjoint supports. -/
theorem lexNat_add_of_disjoint {ι : Type*} [Fintype ι] [LinearOrder ι] {a b : ι → ZMod 2}
    (hdisj : Disjoint (Function.support a) (Function.support b)) :
    lexNat (a + b) = lexNat a + lexNat b := by
  rw [lexNat_def, lexNat_def, lexNat_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set i := Fintype.orderIsoFinOfCardEq ι rfl k
  by_cases hai : a i = 0
  · simp [hai]
  · have hbi : b i = 0 :=
      Function.notMem_support.mp (Set.disjoint_left.mp hdisj (Function.mem_support.mpr hai))
    simp [hai, hbi]

/-- Weight-then-lexicographic rank
$\mathrm{rank}(v) = \mathrm{wt}(v) \cdot 2^{|\iota|} + \mathrm{lexNat}(v)$ on `ι → ZMod 2`. -/
def weightLexRank {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → ZMod 2) : ℕ :=
  hammingNorm v * 2 ^ Fintype.card ι + lexNat v

/-- Definitional expansion of `weightLexRank`. -/
theorem weightLexRank_def {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → ZMod 2) :
    weightLexRank v = hammingNorm v * 2 ^ Fintype.card ι + lexNat v := by
  unfold weightLexRank
  rfl

/-- `weightLexRank` is injective on `ι → ZMod 2`. -/
theorem weightLexRank_injective {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Function.Injective (weightLexRank (ι := ι)) := by
  intro u v huv
  rw [weightLexRank_def, weightLexRank_def] at huv
  have hu := lexNat_lt_two_pow u
  have hv := lexNat_lt_two_pow v
  have hwt : hammingNorm u = hammingNorm v := by
    rcases lt_trichotomy (hammingNorm u) (hammingNorm v) with hlt | heq | hgt
    · have hstep :
          (hammingNorm u + 1) * 2 ^ Fintype.card ι ≤ hammingNorm v * 2 ^ Fintype.card ι :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hstep
      omega
    · exact heq
    · have hstep :
          (hammingNorm v + 1) * 2 ^ Fintype.card ι ≤ hammingNorm u * 2 ^ Fintype.card ι :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hstep
      omega
  have hlex : lexNat u = lexNat v := by
    rw [hwt] at huv
    omega
  exact lexNat_injective hlex

private lemma existsUnique_weightLexRank_min {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    ∃! e : ι → ZMod 2,
      Submodule.Quotient.mk e = u ∧
        ∀ v : ι → ZMod 2, Submodule.Quotient.mk v = u → weightLexRank e ≤ weightLexRank v := by
  classical
  have : Fintype (ι → ZMod 2) := Fintype.ofFinite (ι → ZMod 2)
  let fib : Finset (ι → ZMod 2) := Finset.univ.filter fun v ↦ Submodule.Quotient.mk v = u
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective C u
  have hfib_ne : fib.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  obtain ⟨e, he_mem, he_min⟩ := fib.exists_min_image weightLexRank hfib_ne
  refine ⟨e, ⟨(Finset.mem_filter.mp he_mem).2, fun v hv ↦
    he_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩, ?_⟩
  rintro e' ⟨he'_mk, he'_min⟩
  have hle₁ := he'_min e (Finset.mem_filter.mp he_mem).2
  have hle₂ := he_min e' (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'_mk⟩)
  exact weightLexRank_injective (le_antisymm hle₁ hle₂)

/-- The canonical weight-then-lexicographic coset leader of a coset `u : (ι → ZMod 2) ⧸ C`,
defined as the unique representative of `u` minimizing `weightLexRank`. -/
noncomputable def lexCosetLeader {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) : ι → ZMod 2 :=
  Classical.choose (existsUnique_weightLexRank_min C u).exists

/-- Specification of `lexCosetLeader C u`: it lies in the coset `u` and minimizes
`weightLexRank` across all representatives of `u`. -/
theorem lexCosetLeader_spec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    Submodule.Quotient.mk (lexCosetLeader C u) = u ∧
      ∀ v : ι → ZMod 2, Submodule.Quotient.mk v = u →
        weightLexRank (lexCosetLeader C u) ≤ weightLexRank v :=
  Classical.choose_spec (existsUnique_weightLexRank_min C u).exists

/-- `lexCosetLeader C u` represents the coset `u`. -/
@[simp]
theorem mk_lexCosetLeader {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    Submodule.Quotient.mk (lexCosetLeader C u) = u :=
  (lexCosetLeader_spec C u).1

/-- `lexCosetLeader C u` has minimal `weightLexRank` among all representatives of `u`. -/
theorem weightLexRank_lexCosetLeader_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) {v : ι → ZMod 2}
    (hv : Submodule.Quotient.mk v = u) :
    weightLexRank (lexCosetLeader C u) ≤ weightLexRank v :=
  (lexCosetLeader_spec C u).2 v hv

/-- Characterization of `lexCosetLeader C u` as the unique representative of `u` minimizing
`weightLexRank`. -/
theorem eq_lexCosetLeader_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) (e : ι → ZMod 2) :
    e = lexCosetLeader C u ↔
      Submodule.Quotient.mk e = u ∧
        ∀ v : ι → ZMod 2, Submodule.Quotient.mk v = u → weightLexRank e ≤ weightLexRank v := by
  constructor
  · rintro rfl
    exact lexCosetLeader_spec C u
  · intro he
    exact (existsUnique_weightLexRank_min C u).unique he (lexCosetLeader_spec C u)

/-- Membership in the range of `lexCosetLeader C` characterized by `weightLexRank` minimality
across translates by codewords `c ∈ C`. -/
theorem mem_range_lexCosetLeader_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (e : ι → ZMod 2) :
    e ∈ Set.range (lexCosetLeader C) ↔ ∀ c ∈ C, weightLexRank e ≤ weightLexRank (e + c) := by
  constructor
  · rintro ⟨u, rfl⟩ c hc
    refine weightLexRank_lexCosetLeader_le C u ?_
    rw [Submodule.Quotient.mk_add, mk_lexCosetLeader, add_eq_left,
      Submodule.Quotient.mk_eq_zero]
    exact hc
  · intro hmin
    refine ⟨Submodule.Quotient.mk e, Eq.symm ((eq_lexCosetLeader_iff C _ e).mpr ⟨rfl, ?_⟩)⟩
    intro v hv
    have hsub : v - e ∈ C := (Submodule.Quotient.eq C).mp hv
    have hve : e + (v - e) = v := add_sub_cancel e v
    simpa [hve] using hmin (v - e) hsub

/-- Every canonical `lexCosetLeader C u` is a coset leader in the sense of
`LinearCode.IsCosetLeader`. -/
theorem isCosetLeader_lexCosetLeader {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    C.IsCosetLeader (lexCosetLeader C u) := by
  rw [LinearCode.isCosetLeader_iff]
  intro c hc
  have hrank := (mem_range_lexCosetLeader_iff C (lexCosetLeader C u)).mp ⟨u, rfl⟩ c hc
  rw [weightLexRank_def, weightLexRank_def] at hrank
  have hlex₁ := lexNat_lt_two_pow (lexCosetLeader C u)
  have hlex₂ := lexNat_lt_two_pow (lexCosetLeader C u + c)
  by_contra hlt
  push Not at hlt
  have hstep : (hammingNorm (lexCosetLeader C u + c) + 1) * 2 ^ Fintype.card ι ≤
      hammingNorm (lexCosetLeader C u) * 2 ^ Fintype.card ι :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
  rw [Nat.succ_mul] at hstep
  omega

/-- The Hamming weight of `lexCosetLeader C u` equals `C.cosetWeight u`. -/
@[simp]
theorem hammingNorm_lexCosetLeader {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    hammingNorm (lexCosetLeader C u) = C.cosetWeight u := by
  have hcl := LinearCode.isCosetLeader_iff_cosetWeight.mp (isCosetLeader_lexCosetLeader C u)
  simpa [mk_lexCosetLeader] using hcl

/-- `lexCosetLeader C` is injective. -/
theorem lexCosetLeader_injective {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) :
    Function.Injective (lexCosetLeader C) := by
  intro u₁ u₂ heq
  rw [← mk_lexCosetLeader C u₁, ← mk_lexCosetLeader C u₂, heq]

/-- The zero coset `0 : (ι → ZMod 2) ⧸ C` has canonical coset leader `0`. -/
@[simp]
theorem lexCosetLeader_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) :
    lexCosetLeader C 0 = 0 := by
  symm
  rw [eq_lexCosetLeader_iff]
  refine ⟨Submodule.Quotient.mk_zero C, fun v _ ↦ ?_⟩
  rw [weightLexRank_def, weightLexRank_def]
  simp [lexNat_def]

/-- The Boolean error event `lexCosetErrorSet C ⊆ (ι → Bool)` of error patterns that are not
canonical coset leaders of `C`. -/
def lexCosetErrorSet {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) : Set (ι → Bool) :=
  {ω | boolVecEquivZModTwo ι ω ∉ Set.range (lexCosetLeader C)}

/-- Definitional expansion of `lexCosetErrorSet`. -/
theorem lexCosetErrorSet_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) :
    lexCosetErrorSet C = {ω | boolVecEquivZModTwo ι ω ∉ Set.range (lexCosetLeader C)} := by
  unfold lexCosetErrorSet
  rfl

/-- Membership characterization of `lexCosetErrorSet C`. -/
@[simp, grind =]
theorem mem_lexCosetErrorSet {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (ω : ι → Bool) :
    ω ∈ lexCosetErrorSet C ↔ boolVecEquivZModTwo ι ω ∉ Set.range (lexCosetLeader C) := by
  unfold lexCosetErrorSet
  rfl

/-- **Peterson–Weldon Theorem (upward closure of coset decoding error sets)**: for any binary
linear code `C : LinearCode (ZMod 2) ι` on a finite linearly ordered coordinate set `ι`, the
decoding error set `lexCosetErrorSet C` is an upper set in `ι → Bool`. -/
theorem isUpperSet_lexCosetErrorSet {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) :
    IsUpperSet (lexCosetErrorSet C) := by
  intro ω₁ ω₂ hle hω₁
  rw [mem_lexCosetErrorSet] at hω₁ ⊢
  intro hω₂
  apply hω₁
  set v₁ : ι → ZMod 2 := boolVecEquivZModTwo ι ω₁
  set v₂ : ι → ZMod 2 := boolVecEquivZModTwo ι ω₂
  have hsupp : Function.support v₁ ⊆ Function.support v₂ :=
    (le_iff_support_boolVecEquivZModTwo_subset ω₁ ω₂).mp hle
  set v₃ : ι → ZMod 2 := v₂ - v₁
  have hv₂_split : v₂ = v₁ + v₃ := (add_sub_cancel v₁ v₂).symm
  have hdisj₁₃ : Disjoint (Function.support v₁) (Function.support v₃) := by
    rw [Set.disjoint_left]
    intro i hi₁ hi₃
    have hi₂ : i ∈ Function.support v₂ := hsupp hi₁
    simp only [Function.mem_support, v₁, v₂, v₃, Pi.sub_apply, boolVecEquivZModTwo_apply,
      boolZModTwoEquiv_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      at hi₁ hi₂ hi₃
    simp [hi₁, hi₂] at hi₃
  set e : ι → ZMod 2 := lexCosetLeader C (Submodule.Quotient.mk v₁)
  have he_mem : e ∈ Set.range (lexCosetLeader C) := ⟨Submodule.Quotient.mk v₁, rfl⟩
  have he_ne_v₁ : e ≠ v₁ := fun heq ↦ hω₁ (heq ▸ he_mem)
  have hrank_lt : weightLexRank e < weightLexRank v₁ :=
    lt_of_le_of_ne (weightLexRank_lexCosetLeader_le C _ rfl)
      (weightLexRank_injective.ne he_ne_v₁)
  have hv₂_wt_add : hammingNorm v₂ = hammingNorm v₁ + hammingNorm v₃ := by
    rw [hv₂_split]
    exact TauCeti.hammingNorm_add_of_disjoint hdisj₁₃
  have hv₂_lex_add : lexNat v₂ = lexNat v₁ + lexNat v₃ := by
    rw [hv₂_split]
    exact lexNat_add_of_disjoint hdisj₁₃
  have hcoset_eq :
      (Submodule.Quotient.mk (e + v₃) : (ι → ZMod 2) ⧸ C) = Submodule.Quotient.mk v₂ := by
    rw [hv₂_split, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, mk_lexCosetLeader]
  have hrank_v₂_le : weightLexRank v₂ ≤ weightLexRank (e + v₃) := by
    obtain ⟨u, hu⟩ := hω₂
    have hu_eq : u = Submodule.Quotient.mk v₂ := by rw [← hu, mk_lexCosetLeader]
    rw [← hu]
    exact weightLexRank_lexCosetLeader_le C u (hcoset_eq.trans hu_eq.symm)
  have hwt_ev₃_le : hammingNorm (e + v₃) ≤ hammingNorm e + hammingNorm v₃ :=
    TauCeti.hammingNorm_add_le e v₃
  have he_wt_le : hammingNorm e ≤ hammingNorm v₁ := by
    rw [weightLexRank_def, weightLexRank_def] at hrank_lt
    have hlex_e := lexNat_lt_two_pow e
    have hlex_v₁ := lexNat_lt_two_pow v₁
    by_contra hgt
    push Not at hgt
    have hstep : (hammingNorm v₁ + 1) * 2 ^ Fintype.card ι ≤ hammingNorm e * 2 ^ Fintype.card ι :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hstep
    omega
  rcases eq_or_lt_of_le he_wt_le with he_wt_eq | he_wt_lt
  · have hlex_lt : lexNat e < lexNat v₁ := by
      rw [weightLexRank_def, weightLexRank_def, he_wt_eq] at hrank_lt
      omega
    have hwt_ev₃_eq : hammingNorm (e + v₃) = hammingNorm v₂ := by
      have hge : hammingNorm v₂ ≤ hammingNorm (e + v₃) := by
        rw [weightLexRank_def, weightLexRank_def] at hrank_v₂_le
        have hlex_v₂ := lexNat_lt_two_pow v₂
        have hlex_ev₃ := lexNat_lt_two_pow (e + v₃)
        by_contra hlt2
        push Not at hlt2
        have hstep : (hammingNorm (e + v₃) + 1) * 2 ^ Fintype.card ι ≤
            hammingNorm v₂ * 2 ^ Fintype.card ι :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt2)
        rw [Nat.succ_mul] at hstep
        omega
      omega
    have hdisj_e₃ : Disjoint (Function.support e) (Function.support v₃) := by
      by_contra hndisj
      rw [Set.not_disjoint_iff] at hndisj
      obtain ⟨i, hie, hiv₃⟩ := hndisj
      have hcard_pos : 0 < (Function.support e ∩ Function.support v₃).ncard :=
        (Set.ncard_pos (s := Function.support e ∩ Function.support v₃)).mpr ⟨i, hie, hiv₃⟩
      have hsum_id := TauCeti.hammingNorm_add_add_ncard_inter_add_ncard_sdiff e v₃
      omega
    have hlex_ev₃ : lexNat (e + v₃) = lexNat e + lexNat v₃ := lexNat_add_of_disjoint hdisj_e₃
    rw [weightLexRank_def, weightLexRank_def, hwt_ev₃_eq, hlex_ev₃, hv₂_lex_add] at hrank_v₂_le
    omega
  · have hwt_ev₃_lt : hammingNorm (e + v₃) < hammingNorm v₂ := by omega
    rw [weightLexRank_def, weightLexRank_def] at hrank_v₂_le
    have hlex_v₂ := lexNat_lt_two_pow v₂
    have hlex_ev₃ := lexNat_lt_two_pow (e + v₃)
    have hstep : (hammingNorm (e + v₃) + 1) * 2 ^ Fintype.card ι ≤
        hammingNorm v₂ * 2 ^ Fintype.card ι :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hwt_ev₃_lt)
    rw [Nat.succ_mul] at hstep
    omega

/-- The decoding error set `lexCosetErrorSet C` is never all of `ι → Bool` (it never contains
the all-`false` configuration). -/
theorem lexCosetErrorSet_ne_univ {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) :
    lexCosetErrorSet C ≠ Set.univ := by
  intro huniv
  have h0 : (fun _ : ι ↦ false) ∈ lexCosetErrorSet C := huniv ▸ Set.mem_univ _
  rw [mem_lexCosetErrorSet] at h0
  apply h0
  refine ⟨0, ?_⟩
  rw [lexCosetLeader_zero]
  ext i
  simp

/-- The decoding error set `lexCosetErrorSet C` is nonempty if and only if `C ≠ ⊥`. -/
theorem lexCosetErrorSet_nonempty_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) :
    (lexCosetErrorSet C).Nonempty ↔ C ≠ ⊥ := by
  constructor
  · rintro ⟨ω, hω⟩ hbot
    rw [mem_lexCosetErrorSet] at hω
    apply hω
    refine ⟨Submodule.Quotient.mk (boolVecEquivZModTwo ι ω), ?_⟩
    have hmk_inj :
        Function.Injective (Submodule.Quotient.mk : (ι → ZMod 2) → (ι → ZMod 2) ⧸ C) := by
      intro x y hxy
      have hsub : x - y ∈ C := (Submodule.Quotient.eq C).mp hxy
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub
      exact hsub
    exact hmk_inj (mk_lexCosetLeader C _)
  · intro hne
    have hex : ∃ c ∈ C, c ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ C.zero_mem⟩
    obtain ⟨c, hc, hc0⟩ := hex
    refine ⟨(boolVecEquivZModTwo ι).symm c, ?_⟩
    rw [mem_lexCosetErrorSet, Equiv.apply_symm_apply]
    rintro ⟨u, hu⟩
    have hu0 : u = 0 := by
      rw [← mk_lexCosetLeader C u, hu, Submodule.Quotient.mk_eq_zero]
      exact hc
    subst hu0
    rw [lexCosetLeader_zero] at hu
    exact hc0 hu.symm

end LexCosetLeaders

/-! ### BSC coset decoding error probability and strict monotonicity -/

section BSCCosetError

/-- The coset decoding error probability of a binary linear code `C : LinearCode (ZMod 2) ι`
over a binary symmetric channel with crossover probability `p : ℝ`, defined directly in terms of
canonical coset weights `C.cosetWeight u` without requiring a coordinate order. -/
noncomputable def bscCosetDecodingError {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (p : ℝ) : ℝ :=
  1 - ∑' u : (ι → ZMod 2) ⧸ C,
    p ^ C.cosetWeight u * (1 - p) ^ (Fintype.card ι - C.cosetWeight u)

/-- Definitional expansion of `bscCosetDecodingError`. -/
theorem bscCosetDecodingError_def {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (p : ℝ) :
    bscCosetDecodingError C p =
      1 - ∑' u : (ι → ZMod 2) ⧸ C,
        p ^ C.cosetWeight u * (1 - p) ^ (Fintype.card ι - C.cosetWeight u) := by
  unfold bscCosetDecodingError
  rfl

/-- Finite-sum formula for `bscCosetDecodingError` whenever `[Fintype ((ι → ZMod 2) ⧸ C)]` is
available. -/
theorem bscCosetDecodingError_eq_one_sub_sum {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) [Fintype ((ι → ZMod 2) ⧸ C)] (p : ℝ) :
    bscCosetDecodingError C p =
      1 - ∑ u : (ι → ZMod 2) ⧸ C,
        p ^ C.cosetWeight u * (1 - p) ^ (Fintype.card ι - C.cosetWeight u) := by
  rw [bscCosetDecodingError_def, tsum_fintype]

private lemma tsum_bscCosetDecodingError_eq_tsum_of_section {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (p : ℝ)
    (dec : ((ι → ZMod 2) ⧸ C) → (ι → ZMod 2))
    (hsec : ∀ u, Submodule.Quotient.mk (dec u) = u ∧ C.IsCosetLeader (dec u)) :
    ∑' v : ι → ZMod 2, (if dec (Submodule.Quotient.mk v) ≠ v then bscNoiseProb ι p v else 0) =
      bscCosetDecodingError C p := by
  classical
  have : Fintype (ι → ZMod 2) := Fintype.ofFinite (ι → ZMod 2)
  have : Fintype ((ι → ZMod 2) ⧸ C) := Fintype.ofFinite ((ι → ZMod 2) ⧸ C)
  rw [tsum_fintype, bscCosetDecodingError_eq_one_sub_sum]
  have hsum_split :
      (∑ v : ι → ZMod 2, if dec (Submodule.Quotient.mk v) ≠ v then bscNoiseProb ι p v else 0) +
        (∑ v : ι → ZMod 2, if dec (Submodule.Quotient.mk v) = v then bscNoiseProb ι p v else 0) =
      ∑ v : ι → ZMod 2, bscNoiseProb ι p v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : dec (Submodule.Quotient.mk v) = v <;> simp [hv]
  have hcorrect :
      (∑ v : ι → ZMod 2, if dec (Submodule.Quotient.mk v) = v then bscNoiseProb ι p v else 0) =
        ∑ u : (ι → ZMod 2) ⧸ C,
          p ^ C.cosetWeight u * (1 - p) ^ (Fintype.card ι - C.cosetWeight u) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ ↦ Submodule.Quotient.mk v) (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ hmk ↦ ?_)
      (fun u _ ↦ ⟨dec u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(hsec u).1]⟩,
        (hsec u).1⟩)
      (fun v hv ↦ ?_)
    · have h1 : dec (Submodule.Quotient.mk v₁) = v₁ := (Finset.mem_filter.mp hv₁).2
      have h2 : dec (Submodule.Quotient.mk v₂) = v₂ := (Finset.mem_filter.mp hv₂).2
      rw [← h1, ← h2, hmk]
    · have hv_eq : dec (Submodule.Quotient.mk v) = v := (Finset.mem_filter.mp hv).2
      have hcl : C.IsCosetLeader v := hv_eq ▸ (hsec (Submodule.Quotient.mk v)).2
      have hwt : hammingNorm v = C.cosetWeight (Submodule.Quotient.mk v) :=
        LinearCode.isCosetLeader_iff_cosetWeight.mp hcl
      rw [bscNoiseProb_def, hwt]
  have htot : ∑ v : ι → ZMod 2, bscNoiseProb ι p v = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)
      (f := fun v : ι → ZMod 2 ↦ bscNoiseProb ι p v)]
    exact tsum_bscNoiseProb_eq_one p
  linarith

/-- **Section independence of BSC coset decoding error**: for ANY coset-leader section
`dec : ((ι → ZMod 2) ⧸ C) → (ι → ZMod 2)`, the total noise probability of vectors not chosen by
`dec` equals `bscCosetDecodingError C p`. -/
theorem bscCosetDecodingError_eq_sum_of_section {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearCode (ZMod 2) ι) (p : ℝ)
    (dec : ((ι → ZMod 2) ⧸ C) → (ι → ZMod 2))
    (hsec : ∀ u, Submodule.Quotient.mk (dec u) = u ∧ C.IsCosetLeader (dec u)) :
    ∑ v : ι → ZMod 2, (if dec (Submodule.Quotient.mk v) ≠ v then bscNoiseProb ι p v else 0) =
      bscCosetDecodingError C p := by
  have heq :
      (∑ v : ι → ZMod 2, if dec (Submodule.Quotient.mk v) ≠ v then bscNoiseProb ι p v else 0) =
        ∑' v : ι → ZMod 2,
          if dec (Submodule.Quotient.mk v) ≠ v then bscNoiseProb ι p v else 0 :=
    (tsum_fintype (f := fun v : ι → ZMod 2 ↦
      if dec (Submodule.Quotient.mk v) ≠ v then bscNoiseProb ι p v else 0)).symm
  rw [heq]
  exact tsum_bscCosetDecodingError_eq_tsum_of_section C p dec hsec

/-- **Syndrome maximum-likelihood decoding equivalence**: for $0 < p < 1/2$ and any parity-check
matrix $H$ for $C$, any syndrome decoder `f : (ρ → ZMod 2) → (ι → ZMod 2)` selecting a
maximum-likelihood error pattern in each nonempty syndrome fiber `{v | H *ᵥ v = s}` achieves
exact error probability `bscCosetDecodingError C p`. -/
theorem bscCosetDecodingError_eq_sum_of_syndrome_ml {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (f : (ρ → ZMod 2) → (ι → ZMod 2))
    (hf : ∀ v : ι → ZMod 2,
      H *ᵥ f (H *ᵥ v) = H *ᵥ v ∧
        ∀ v' : ι → ZMod 2, H *ᵥ v' = H *ᵥ v →
          bscNoiseProb ι p v' ≤ bscNoiseProb ι p (f (H *ᵥ v))) :
    ∑ v : ι → ZMod 2, (if f (H *ᵥ v) ≠ v then bscNoiseProb ι p v else 0) =
      bscCosetDecodingError C p := by
  let dec : ((ι → ZMod 2) ⧸ C) → (ι → ZMod 2) := fun u ↦
    f (hH.syndromeQuotientEquiv u : ρ → ZMod 2)
  have hdec_mk : ∀ v : ι → ZMod 2, dec (Submodule.Quotient.mk v) = f (H *ᵥ v) := fun v ↦ by
    simp [dec, LinearCode.IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk]
  have hsec : ∀ u, Submodule.Quotient.mk (dec u) = u ∧ C.IsCosetLeader (dec u) := by
    intro u
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective C u
    rw [hdec_mk]
    refine ⟨?_, ?_⟩
    · rw [Submodule.Quotient.eq, hH.sub_mem_iff_mulVec_eq]
      exact (hf v).1
    · rw [LinearCode.isCosetLeader_iff]
      intro c hc
      have hHc : H *ᵥ c = 0 := (LinearCode.isParityCheckMatrix_iff_mem.mp hH c).mp hc
      have hsyn : H *ᵥ (f (H *ᵥ v) + c) = H *ᵥ v := by
        rw [Matrix.mulVec_add, hHc, add_zero, (hf v).1]
      have hprob := (hf v).2 (f (H *ᵥ v) + c) hsyn
      exact (bscNoiseProb_le_bscNoiseProb_iff_hammingNorm_le hp0 hp_half _ _).mp hprob
  have hsum := bscCosetDecodingError_eq_sum_of_section C p dec hsec
  simpa only [hdec_mk] using hsum

/-- Bridge to homogeneous Bernoulli product measure: on a finite linearly ordered coordinate set
`ι`, for every $p \in [0, 1]$, `bscCosetDecodingError C (p : ℝ)` equals the Bernoulli measure of
the upward-closed error event `lexCosetErrorSet C`. -/
theorem bscCosetDecodingError_eq_bernoulliHomMeasure {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : LinearCode (ZMod 2) ι) (p : unitInterval) :
    bscCosetDecodingError C (p : ℝ) = (bernoulliHomMeasure ι p).real (lexCosetErrorSet C) := by
  classical
  have : Fintype (lexCosetErrorSet C) := Fintype.ofFinite (lexCosetErrorSet C)
  rw [bernoulliHomMeasure_real_eq_sum_bscNoiseProb,
    ← bscCosetDecodingError_eq_sum_of_section C (p : ℝ) (lexCosetLeader C)
      (fun u ↦ ⟨mk_lexCosetLeader C u, isCosetLeader_lexCosetLeader C u⟩)]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun ω _ ↦ boolVecEquivZModTwo ι ω)
    (fun ω hω ↦ ?_)
    (fun ω₁ _ ω₂ _ h ↦ (boolVecEquivZModTwo ι).injective h)
    (fun v hv ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  · rw [Set.mem_toFinset, mem_lexCosetErrorSet] at hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hω ?_⟩
    exact ⟨Submodule.Quotient.mk (boolVecEquivZModTwo ι ω), heq⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨(boolVecEquivZModTwo ι).symm v, ?_, (boolVecEquivZModTwo ι).apply_symm_apply v⟩
    rw [Set.mem_toFinset, mem_lexCosetErrorSet, Equiv.apply_symm_apply]
    rintro ⟨u, hu⟩
    apply hv
    have hu_eq : Submodule.Quotient.mk v = u := by rw [← hu, mk_lexCosetLeader]
    rw [hu_eq, hu]

private lemma bscCosetDecodingError_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : LinearCode (ZMod 2) ι) (e : κ ≃ ι) (p : ℝ) :
    bscCosetDecodingError (TauCeti.reindex C e) p = bscCosetDecodingError C p := by
  classical
  have : Fintype ((κ → ZMod 2) ⧸ TauCeti.reindex C e) :=
    Fintype.ofFinite ((κ → ZMod 2) ⧸ TauCeti.reindex C e)
  have : Fintype ((ι → ZMod 2) ⧸ C) := Fintype.ofFinite ((ι → ZMod 2) ⧸ C)
  rw [bscCosetDecodingError_eq_one_sub_sum, bscCosetDecodingError_eq_one_sub_sum]
  congr 1
  let f : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).symm
  have hmap : C.map f.symm.toLinearMap = TauCeti.reindex C e := by
    rw [TauCeti.reindex_def]
    rfl
  have hmap' : (TauCeti.reindex C e).map f.toLinearMap = C := by
    rw [← hmap, ← Submodule.map_comp]
    have hcomp : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
      ext x i
      simp [f]
    rw [hcomp, Submodule.map_id]
  let qEquiv : ((κ → ZMod 2) ⧸ TauCeti.reindex C e) ≃ₗ[ZMod 2] ((ι → ZMod 2) ⧸ C) :=
    Submodule.Quotient.equiv (TauCeti.reindex C e) C f hmap'
  have hcw : ∀ u : (κ → ZMod 2) ⧸ TauCeti.reindex C e,
      (TauCeti.reindex C e).cosetWeight u = C.cosetWeight (qEquiv u) := by
    intro u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (TauCeti.reindex C e) u
    have hq_apply : qEquiv (Submodule.Quotient.mk y) = Submodule.Quotient.mk (f y) := rfl
    rw [hq_apply, LinearCode.cosetWeight_mk_eq_hammingDistInf,
      LinearCode.cosetWeight_mk_eq_hammingDistInf, TauCeti.hammingDistInf_def,
      TauCeti.hammingDistInf_def]
    congr 1
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨f c, ?_, ?_⟩
      · rw [← hmap']
        exact Submodule.mem_map_of_mem hc
      · have h1 : f y = y ∘ e.symm := funext fun _ ↦ rfl
        have h2 : f c = c ∘ e.symm := funext fun _ ↦ rfl
        rw [h1, h2, Equiv.hammingDist_comp]
    · rintro ⟨c', hc', rfl⟩
      rw [← hmap', SetLike.mem_coe, Submodule.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      refine ⟨c, hc, ?_⟩
      have h1 : f y = y ∘ e.symm := funext fun _ ↦ rfl
      have h2 : f.toLinearMap c = c ∘ e.symm := funext fun _ ↦ rfl
      rw [h1, h2, Equiv.hammingDist_comp]
  refine Finset.sum_bij (fun u _ ↦ qEquiv u) (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ _ u₂ _ h ↦ qEquiv.injective h)
    (fun v _ ↦ ⟨qEquiv.symm v, Finset.mem_univ _, qEquiv.apply_symm_apply v⟩)
    (fun u _ ↦ ?_)
  rw [hcw u, Fintype.card_congr e]

/-- **Strict monotonicity of BSC coset decoding error**: for any nonzero binary linear code
$C \ne \bot$ over a finite coordinate set $\iota$ (without requiring a `LinearOrder ι` instance),
the BSC coset decoding error probability `bscCosetDecodingError C p` is strictly increasing for
$0 \le p_1 < p_2 \le 1$. -/
theorem bscCosetDecodingError_strictMono_of_ne_bot {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ 1) (hlt : p₁ < p₂) :
    bscCosetDecodingError C p₁ < bscCosetDecodingError C p₂ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C' : LinearCode (ZMod 2) (Fin (Fintype.card ι)) := TauCeti.reindex C e
  have hC' : C' ≠ ⊥ := by
    intro hbot
    apply hC
    have hre := congrArg (fun D ↦ TauCeti.reindex D e.symm) hbot
    simpa [C', TauCeti.reindex_reindex, TauCeti.reindex_refl, TauCeti.reindex_bot] using hre
  rw [← bscCosetDecodingError_reindex C e p₁, ← bscCosetDecodingError_reindex C e p₂]
  let u₁ : unitInterval := ⟨p₁, hp₁, hlt.le.trans hp₂⟩
  let u₂ : unitInterval := ⟨p₂, hp₁.trans hlt.le, hp₂⟩
  change bscCosetDecodingError C' (u₁ : ℝ) < bscCosetDecodingError C' (u₂ : ℝ)
  rw [bscCosetDecodingError_eq_bernoulliHomMeasure C' u₁,
    bscCosetDecodingError_eq_bernoulliHomMeasure C' u₂]
  exact bernoulliHomMeasure_real_strictMono_of_isUpperSet
    (isUpperSet_lexCosetErrorSet C')
    ((lexCosetErrorSet_nonempty_iff C').mpr hC')
    (lexCosetErrorSet_ne_univ C')
    (Subtype.mk_lt_mk.mpr hlt)

/-- **Monotonicity of BSC coset decoding error**: for every binary linear code
`C : LinearCode (ZMod 2) ι` over a finite coordinate set $\iota$, `bscCosetDecodingError C p` is
monotone for $0 \le p_1 \le p_2 \le 1$. -/
theorem bscCosetDecodingError_mono {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ 1) (hle : p₁ ≤ p₂) :
    bscCosetDecodingError C p₁ ≤ bscCosetDecodingError C p₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_cases hC : C = ⊥
    · subst hC
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      rw [← bscCosetDecodingError_reindex (⊥ : LinearCode (ZMod 2) ι) e p₁,
        ← bscCosetDecodingError_reindex (⊥ : LinearCode (ZMod 2) ι) e p₂,
        TauCeti.reindex_bot]
      let u₁ : unitInterval := ⟨p₁, hp₁, hlt.le.trans hp₂⟩
      let u₂ : unitInterval := ⟨p₂, hp₁.trans hlt.le, hp₂⟩
      change bscCosetDecodingError (⊥ : LinearCode (ZMod 2) (Fin (Fintype.card ι))) (u₁ : ℝ) ≤
        bscCosetDecodingError (⊥ : LinearCode (ZMod 2) (Fin (Fintype.card ι))) (u₂ : ℝ)
      rw [bscCosetDecodingError_eq_bernoulliHomMeasure,
        bscCosetDecodingError_eq_bernoulliHomMeasure]
      have hemp : lexCosetErrorSet (⊥ : LinearCode (ZMod 2) (Fin (Fintype.card ι))) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro ω hω
        exact ((lexCosetErrorSet_nonempty_iff _).mp ⟨ω, hω⟩) rfl
      simp [hemp]
    · exact (bscCosetDecodingError_strictMono_of_ne_bot hC hp₁ hp₂ hlt).le

end BSCCosetError

/-! ### Sharp Margulis derivative positivity and explicit `(3, 1)` repetition code witness -/

section MargulisDerivativeWitness

/-- **Nonnegativity of the Margulis derivative**: for any finite index set $\iota$, any increasing
event $A \subseteq (\iota \to \mathrm{Bool})$, and any $t \in [0, 1]$, the derivative of
$s \mapsto \Phi_A(s, \dots, s)$ at $t$ is nonnegative. -/
theorem deriv_bernoulliHomMeasure_multilinearExt_nonneg {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (t : unitInterval) :
    0 ≤ deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (t : ℝ) := by
  rw [deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA t]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- **Sharp Margulis derivative positivity**: for any finite index set $\iota$, any nonempty
proper increasing event $A \subseteq (\iota \to \mathrm{Bool})$, and every interior parameter
$t \in (0, 1)$, the derivative of $s \mapsto \Phi_A(s, \dots, s)$ at $t$ is strictly positive. -/
theorem deriv_bernoulliHomMeasure_multilinearExt_pos {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (hne : A.Nonempty) (hproper : A ≠ Set.univ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) t := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    exfalso
    rcases hne with ⟨ω₀, hω₀⟩
    apply hproper
    ext ω
    have heq : ω = ω₀ := Subsingleton.elim ω ω₀
    simpa [heq] using hω₀
  | inr hnonempty =>
    let u : unitInterval := ⟨t, ht0.le, ht1.le⟩
    change 0 < deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (u : ℝ)
    rw [deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA u]
    rcases hne with ⟨ω₁, hω₁⟩
    have htop : (fun _ : ι ↦ true) ∈ A := hA (fun _ ↦ Bool.le_true _) hω₁
    have hbot : (fun _ : ι ↦ false) ∉ A := fun h0 ↦
      hproper (Set.eq_univ_of_forall fun _ ↦ hA (fun _ ↦ Bool.false_le _) h0)
    have hex_piv : ∃ (i₀ : ι) (ω₀ : ι → Bool), ω₀ ∈ pivotalSet A i₀ := by
      suffices ∀ S : Finset ι, (fun j : ι ↦ decide (j ∈ S)) ∈ A →
          ∃ i ∈ S, ∃ ω : ι → Bool, ω ∈ pivotalSet A i by
        rcases this Finset.univ (by simpa using htop) with ⟨i, _, ω, hω⟩
        exact ⟨i, ω, hω⟩
      intro S
      induction S using Finset.induction with
      | empty => exact fun hmem ↦ False.elim (hbot (by simpa using hmem))
      | insert a s has ih =>
        intro hmem
        by_cases hs : (fun j : ι ↦ decide (j ∈ s)) ∈ A
        · rcases ih hs with ⟨i, hi, ω, hω⟩
          exact ⟨i, Finset.mem_insert_of_mem hi, ω, hω⟩
        · refine ⟨a, Finset.mem_insert_self a s, fun j ↦ decide (j ∈ s), ?_, ?_⟩
          · have heq : setCoord (fun j : ι ↦ decide (j ∈ s)) a true =
                fun j : ι ↦ decide (j ∈ insert a s) := by
              ext j
              by_cases hja : j = a
              · subst hja; simp
              · rw [setCoord_of_ne _ _ hja]; simp [hja]
            rwa [heq]
          · have heq : setCoord (fun j : ι ↦ decide (j ∈ s)) a false =
                fun j : ι ↦ decide (j ∈ s) := by
              ext j
              by_cases hja : j = a
              · subst hja; simp [has]
              · rw [setCoord_of_ne _ _ hja]
            rwa [heq]
    obtain ⟨i₀, ω₀, hω₀⟩ := hex_piv
    have hsing_pos : 0 < (bernoulliHomMeasure ι u).real {ω₀} := by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
      refine Finset.prod_pos fun j _ ↦ ?_
      cases ω₀ j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sub_pos.mpr ht1
      · simp only [↓reduceIte]
        exact ht0
    exact hsing_pos.trans_le ((measureReal_mono (Set.singleton_subset_iff.mpr hω₀)).trans
      (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i₀)))

private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun ω := (ω 0, ω 1, ω 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv ω := by
    ext i
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨b₀, b₁, b₂⟩
    rfl

/-- **Explicit `(3, 1)` binary repetition code witness**: for $C = \mathrm{Rep}_3(\mathbb{F}_2)$,
the canonical coset decoding error set `lexCosetErrorSet C` consists of all words of Hamming
weight $2$ or $3$, has multilinear error polynomial $3 p^2 - 2 p^3$, and has Margulis derivative
$6 p (1 - p)$ for every $p \in \mathbb{R}$ (strictly positive on $(0, 1)$ and vanishing at the
endpoints $p = 0$ and $p = 1$). -/
theorem deriv_multilinearExt_lexCosetErrorSet_repetitionCode_fin_three (p : ℝ) :
    deriv (fun s : ℝ ↦
      multilinearExt (lexCosetErrorSet (repetitionCode (ZMod 2) (Fin 3))) (fun _ ↦ s)) p =
      6 * p * (1 - p) := by
  let C : LinearCode (ZMod 2) (Fin 3) := repetitionCode (ZMod 2) (Fin 3)
  let A : Set (Fin 3 → Bool) := lexCosetErrorSet C
  have hmin : Set.hammingMinDist (C : Set (Fin 3 → ZMod 2)) = 3 := by
    simp [C, TauCeti.hammingMinDist_repetitionCode]
  have hmem_iff : ∀ ω : Fin 3 → Bool,
      ω ∈ A ↔ 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card := by
    intro ω
    rw [mem_lexCosetErrorSet]
    set v := boolVecEquivZModTwo (Fin 3) ω
    have hv_wt : hammingNorm v = (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card := by
      simp only [hammingNorm, v, boolVecEquivZModTwo_apply, boolZModTwoEquiv_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    have hcard_le : (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    constructor
    · intro hnot
      by_contra hlt
      push Not at hlt
      have hwt_le1 : hammingNorm v ≤ 1 := by omega
      have hcl : LinearCode.IsCosetLeader C v :=
        LinearCode.isCosetLeader_of_hammingNorm_le (t := 1) (by omega) hwt_le1
      have heq_leader : lexCosetLeader C (Submodule.Quotient.mk v) = v := by
        symm
        rw [eq_lexCosetLeader_iff]
        refine ⟨rfl, fun v' hv' ↦ ?_⟩
        have hsub : v' - v ∈ C := (Submodule.Quotient.eq C).mp hv'
        have hnorm_le : hammingNorm v ≤ hammingNorm v' := by
          have hve : v + (v' - v) = v' := add_sub_cancel v v'
          simpa [hve] using (LinearCode.isCosetLeader_iff.mp hcl) (v' - v) hsub
        rcases eq_or_lt_of_le hnorm_le with heq_norm | hlt_norm
        · have hv'_eq := LinearCode.eq_of_sub_mem_of_hammingNorm_le (t := 1)
            (by omega) hwt_le1 hsub heq_norm.symm.le
          rw [hv'_eq]
        · rw [weightLexRank_def, weightLexRank_def]
          have hlex_v := lexNat_lt_two_pow v
          have hlex_v' := lexNat_lt_two_pow v'
          have hstep : (hammingNorm v + 1) * 2 ^ Fintype.card (Fin 3) ≤
              hammingNorm v' * 2 ^ Fintype.card (Fin 3) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt_norm)
          rw [Nat.succ_mul] at hstep
          omega
      exact hnot ⟨Submodule.Quotient.mk v, heq_leader⟩
    · intro hge
      rintro ⟨u, hu⟩
      have hcl := isCosetLeader_lexCosetLeader C u
      rw [hu] at hcl
      have hle_one := (LinearCode.isCosetLeader_iff.mp hcl) (Function.const (Fin 3) 1)
        ((mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩)
      have hwt_add :
          hammingNorm (v + Function.const (Fin 3) (1 : ZMod 2)) = 3 - hammingNorm v := by
        have h := TauCeti.hammingNorm_add_add_two_mul_card_support_inter v
          (Function.const (Fin 3) (1 : ZMod 2))
        have hconst : hammingNorm (Function.const (Fin 3) (1 : ZMod 2)) = 3 := by
          rw [TauCeti.hammingNorm_const]
          simp
        have hinter :
            (Finset.univ.filter fun i : Fin 3 ↦
              v i ≠ 0 ∧ Function.const (Fin 3) (1 : ZMod 2) i ≠ 0).card = hammingNorm v := by
          simp [hammingNorm]
        omega
      omega
  have hpoly : ∀ s : ℝ, multilinearExt A (fun _ ↦ s) = 3 * s ^ 2 - 2 * s ^ 3 := by
    intro s
    rw [multilinearExt_def, tsum_fintype]
    have hsum_eq :
        (∑ ω : Fin 3 → Bool,
          A.indicator (fun ω ↦ ∏ _ : Fin 3, if ω ‹_› then s else 1 - s) ω) =
        ∑ ω : Fin 3 → Bool,
          (if 2 ≤ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) + (if ω 2 then 1 else 0) then
            ∏ i : Fin 3, if ω i then s else 1 - s
          else 0) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hcard_eq : (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card =
          (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) + (if ω 2 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]
      by_cases hω : ω ∈ A
      · have hcard : 2 ≤ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) +
            (if ω 2 then 1 else 0) := by
          rw [← hcard_eq]
          exact (hmem_iff ω).mp hω
        rw [Set.indicator_of_mem hω, ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
      · have hncard : ¬ 2 ≤ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) +
            (if ω 2 then 1 else 0) := by
          rw [← hcard_eq]
          exact mt (hmem_iff ω).mpr hω
        rw [Set.indicator_of_notMem hω, ite_eq_right_iff.mpr fun h ↦ absurd h hncard]
    rw [hsum_eq, ← Equiv.sum_comp finThreeBoolEquiv.symm]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, finThreeBoolEquiv, Equiv.coe_fn_symm_mk,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring
  have heq_fn : (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) =
      fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3 := funext hpoly
  rw [heq_fn]
  have hsq : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) * s ^ 2) (3 * ((2 : ℕ) * p ^ (2 - 1))) p :=
    (hasDerivAt_pow 2 p).const_mul 3
  have hcu : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s ^ 3) (2 * ((3 : ℕ) * p ^ (3 - 1))) p :=
    (hasDerivAt_pow 3 p).const_mul 2
  have hsub : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3)
      (3 * ((2 : ℕ) * p ^ (2 - 1)) - 2 * ((3 : ℕ) * p ^ (3 - 1))) p :=
    HasDerivAt.sub hsq hcu
  have heq_deriv :
      3 * ((2 : ℕ) * p ^ (2 - 1)) - 2 * ((3 : ℕ) * p ^ (3 - 1)) = 6 * p * (1 - p) := by
    norm_num
    ring
  rw [hsub.deriv, heq_deriv]

end MargulisDerivativeWitness

end InformationTheory
