module

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.MinimalCode
public import Mathlib.Data.Fintype.Pi
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Minimal Codewords, Ashikhmin–Barg Criterion, and Massey Secret Sharing

This module develops minimal codewords in linear codes over fields, the Ashikhmin–Barg weight-ratio
sufficient condition for universal codeword minimality, and Massey's correspondence between minimal
access sets of the Euclidean dual code $C^\perp$ and normalized minimal codewords of $C$, proved
under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.Cryptography.StrictlyCoversWord`: strict Hamming-support containment
  $\mathrm{supp}(y) \subsetneq \mathrm{supp}(x)$.
- `PaperLib.InformationTheory.Cryptography.IsMinimalCodeword`: nonzero codewords of a linear code
  that strictly cover no nonzero codeword of the code.
- `PaperLib.InformationTheory.Cryptography.maxNonzeroWeight`: maximum Hamming weight $w_{\max}(C)$
  among nonzero codewords of a finite linear code $C$.
- `PaperLib.InformationTheory.Cryptography.IsDualAccessSet`: participant subsets in the secret
  sharing scheme based on $C^\perp$ whose shares uniquely determine the dealer secret.
- `PaperLib.InformationTheory.Cryptography.IsMinimalDualAccessSet`: inclusion-minimal dual access
  sets.

## Main results

(All declarations below live in `PaperLib.InformationTheory.Cryptography`.)

- `LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword`: equivalence between $1$-minimal
  linear codes and universal codeword minimality.
- `PaperLib.InformationTheory.Cryptography.isMinimalCodeword_of_card_mul_minDist_gt`,
  `PaperLib.InformationTheory.Cryptography.isMinimalCodeword_of_minDist_div_maxNonzeroWeight_gt`,
  `PaperLib.InformationTheory.Cryptography.LinearCode.isMinimalCode_one_of_card_mul_minDist_gt`,
  `LinearCode.isMinimalCode_one_of_minDist_div_maxNonzeroWeight_gt`: Ashikhmin–Barg sufficient
  condition $q\,w_{\min}(C) > (q - 1)\,w_{\max}(C)$.
- `PaperLib.InformationTheory.Cryptography.card_participants`,
  `PaperLib.InformationTheory.Cryptography.isDualAccessSet_iff_ker`,
  `PaperLib.InformationTheory.Cryptography.isDualAccessSet_iff_exists_minimalDualAccessSet_subset`:
  participant count, kernel characterization, and monotone access structure properties.
- `PaperLib.InformationTheory.Cryptography.linearSecretRecovery`,
  `PaperLib.InformationTheory.Cryptography.secret_eq_neg_sum_of_mem_euclideanDual`,
  `PaperLib.InformationTheory.Cryptography.isDualAccessSet_iff_exists_codeword`,
  `PaperLib.InformationTheory.Cryptography.isDualAccessSet_iff_col_mem_span`:
  linear secret recovery, normalized codeword characterization, and column-span criterion.
- `PaperLib.InformationTheory.Cryptography.isMinimalDualAccessSet_iff_exists_minimalCodeword`,
  `PaperLib.InformationTheory.Cryptography.eq_of_isMinimalCodeword_same_participant_support`:
  Massey's bijection between minimal dual access sets and normalized minimal codewords, and
  uniqueness of the representing normalized minimal codeword.

## References

- J. L. Massey, *Minimal Codewords and Secret Sharing*, Proceedings of the 6th Joint
  Swedish-Russian International Workshop on Information Theory (1999), OpenAlex:W1533708960.
- A. Ashikhmin, A. Barg, G. Cohen, and L. Huguet, *Variations on minimal codewords in linear
  codes*, Lecture Notes in Computer Science (1995), doi:10.1007/3-540-60114-7_7,
  OpenAlex:W1597601442.
- A. Ashikhmin and A. Barg, *Minimal vectors in linear codes*, IEEE Transactions on Information
  Theory 44(5) (1998), 2010–2017, doi:10.1109/18.705584, Zbl 0932.94032.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7, doi:10.1017/cbo9780511807077, Zbl 1099.94030.
-/

public section

namespace PaperLib.InformationTheory.Cryptography

open Finset
open PaperLib.InformationTheory.Coding
open TauCeti

/-! ### 1. Word Support, Covering, Minimal Codewords, and Ashikhmin–Barg -/

section CoveringAndAshikhminBarg

private lemma wordSupport_eq_empty_iff {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {x : ι → α} : wordSupport x = ∅ ↔ x = 0 := by
  rw [← card_eq_zero, card_wordSupport, hammingNorm_eq_zero]

/-- A word $x$ *strictly covers* a word $y$ if $\mathrm{supp}(y) \subsetneq \mathrm{supp}(x)$. -/
def StrictlyCoversWord {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (x y : ι → α) : Prop :=
  wordSupport y ⊂ wordSupport x

/-- Definitional unfolding of `StrictlyCoversWord`. -/
theorem strictlyCoversWord_def {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (x y : ι → α) :
    StrictlyCoversWord x y = (wordSupport y ⊂ wordSupport x) := by rfl

@[simp, grind =]
theorem strictlyCoversWord_iff {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {x y : ι → α} :
    StrictlyCoversWord x y ↔ wordSupport y ⊂ wordSupport x := Iff.rfl

/-- A *minimal codeword* of a linear code $\mathcal{C}$ is a nonzero codeword that does not strictly
cover any nonzero codeword of $\mathcal{C}$. -/
def IsMinimalCodeword {ι K : Type*} [Fintype ι] [Semiring K] [DecidableEq K]
    (C : LinearCode K ι) (c : ι → K) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧ ∀ y ∈ C, y ≠ 0 → ¬ StrictlyCoversWord c y

/-- Definitional unfolding of `IsMinimalCodeword`. -/
theorem isMinimalCodeword_def {ι K : Type*} [Fintype ι] [Semiring K] [DecidableEq K]
    (C : LinearCode K ι) (c : ι → K) :
    IsMinimalCodeword C c = (c ∈ C ∧ c ≠ 0 ∧ ∀ y ∈ C, y ≠ 0 → ¬ StrictlyCoversWord c y) := by
  rfl

/-- Characterization of `IsMinimalCodeword`. -/
theorem isMinimalCodeword_iff {ι K : Type*} [Fintype ι] [Semiring K] [DecidableEq K]
    {C : LinearCode K ι} {c : ι → K} :
    IsMinimalCodeword C c ↔
      c ∈ C ∧ c ≠ 0 ∧ ∀ y ∈ C, y ≠ 0 → ¬ StrictlyCoversWord c y := Iff.rfl

/-- Every minimal codeword of `C` belongs to `C`. -/
theorem IsMinimalCodeword.mem {ι K : Type*} [Fintype ι] [Semiring K] [DecidableEq K]
    {C : LinearCode K ι} {c : ι → K} (hc : IsMinimalCodeword C c) : c ∈ C :=
  hc.1

/-- Every minimal codeword of `C` is nonzero. -/
theorem IsMinimalCodeword.ne_zero {ι K : Type*} [Fintype ι] [Semiring K] [DecidableEq K]
    {C : LinearCode K ι} {c : ι → K} (hc : IsMinimalCodeword C c) : c ≠ 0 :=
  hc.2.1

/-- A minimal codeword of `C` strictly covers no nonzero codeword of `C`. -/
theorem IsMinimalCodeword.not_strictlyCoversWord {ι K : Type*} [Fintype ι] [Semiring K]
    [DecidableEq K] {C : LinearCode K ι} {c : ι → K} (hc : IsMinimalCodeword C c)
    {y : ι → K} (hy : y ∈ C) (hy0 : y ≠ 0) : ¬ StrictlyCoversWord c y :=
  hc.2.2 y hy hy0

/-- Non-vacuity witness on $\mathbb{F}_3^3$: in the full ambient code $\top$, $(1, 0, 0)$ is a
minimal codeword whereas $(1, 1, 0)$ is not minimal (it covers $(1, 0, 0)$). -/
theorem exists_isMinimalCodeword_and_not_isMinimalCodeword :
    Nontrivial (ZMod 3) ∧
      IsMinimalCodeword (⊤ : LinearCode (ZMod 3) (Fin 3)) ![1, 0, 0] ∧
      ¬ IsMinimalCodeword (⊤ : LinearCode (ZMod 3) (Fin 3)) ![1, 1, 0] := by
  refine ⟨inferInstance, ⟨Submodule.mem_top, ?_, fun y _ hy0 hcov ↦ ?_⟩, fun h ↦ ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 0)
  · have hlt := (card_lt_card hcov).trans_le (card_le_card (show wordSupport ![1, 0, 0] ⊆ {0} by
      intro i hi; fin_cases i <;> simp at hi ⊢))
    rw [card_singleton] at hlt
    have hc0 : (wordSupport y).card = 0 := by omega
    exact hy0 (wordSupport_eq_empty_iff.mp (card_eq_zero.mp hc0))
  · apply h.2.2 ![1, 0, 0] Submodule.mem_top (fun h0 ↦ one_ne_zero (congrFun h0 0))
    rw [strictlyCoversWord_def, ssubset_iff_subset_not_subset]
    refine ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
    · fin_cases i <;> simp at hi ⊢
    · have h1 : (1 : Fin 3) ∈ wordSupport (![1, 1, 0] : Fin 3 → ZMod 3) := by simp
      have h1' := hsub h1
      simp at h1'

/-- Maximum Hamming weight $w_{\max}(\mathcal{C})$ among nonzero codewords of $\mathcal{C}$. -/
noncomputable def maxNonzeroWeight {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] (C : LinearCode K ι) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  ((univ : Finset (ι → K)).filter fun c ↦ c ∈ C ∧ c ≠ 0).sup hammingNorm

/-- Definitional unfolding of `maxNonzeroWeight`. -/
theorem maxNonzeroWeight_def {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] (C : LinearCode K ι) :
    maxNonzeroWeight C =
      (let _ : DecidableEq ι := Classical.decEq ι
       let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
       ((univ : Finset (ι → K)).filter fun c ↦ c ∈ C ∧ c ≠ 0).sup hammingNorm) := by rfl

/-- Every codeword $c \in \mathcal{C}$ has Hamming weight at most `maxNonzeroWeight C`. -/
theorem hammingNorm_le_maxNonzeroWeight {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] {C : LinearCode K ι} {c : ι → K} (hc : c ∈ C) :
    hammingNorm c ≤ maxNonzeroWeight C := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  by_cases hc0 : c = 0
  · simp [hc0]
  · rw [maxNonzeroWeight_def]
    exact le_sup (f := hammingNorm) (mem_filter.mpr ⟨mem_univ c, hc, hc0⟩)

/-- Upper-bound universal property of `maxNonzeroWeight`. -/
@[grind =]
theorem maxNonzeroWeight_le_iff {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] {C : LinearCode K ι} {B : ℕ} :
    maxNonzeroWeight C ≤ B ↔ ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ B := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  rw [maxNonzeroWeight_def, Finset.sup_le_iff]
  refine ⟨fun h c hc hc0 ↦ h c (mem_filter.mpr ⟨mem_univ c, hc, hc0⟩),
    fun h c hc ↦ h c (mem_filter.mp hc).2.1 (mem_filter.mp hc).2.2⟩

/-- Attainment of `maxNonzeroWeight` whenever `0 < maxNonzeroWeight C`. -/
theorem exists_mem_eq_maxNonzeroWeight {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] {C : LinearCode K ι} (hpos : 0 < maxNonzeroWeight C) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = maxNonzeroWeight C := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  rw [maxNonzeroWeight_def] at hpos ⊢
  dsimp only at hpos ⊢
  set S := (univ : Finset (ι → K)).filter fun c ↦ c ∈ C ∧ c ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sup_empty, Nat.bot_eq_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨c, hcS, hsup⟩ := exists_mem_eq_sup S hS hammingNorm
  rcases mem_filter.mp hcS with ⟨_, hcC, hc0⟩
  exact ⟨c, hcC, hc0, hsup.symm⟩

/-- Every nonzero linear code $\mathcal{C} \neq \bot$ has `0 < maxNonzeroWeight C`. -/
theorem maxNonzeroWeight_pos {ι K : Type*} [Fintype ι] [Field K] [Fintype K] [DecidableEq K]
    {C : LinearCode K ι} (hC : C ≠ ⊥) : 0 < maxNonzeroWeight C := by
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff C).mp hC
  exact (Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hc0)).trans_le
    (hammingNorm_le_maxNonzeroWeight hc)

/-- Division-free Ashikhmin–Barg minimal-codeword criterion: if a linear code $\mathcal{C}$ over
a finite field $K$ of order $q$ satisfies $(q - 1) w_{\max}(\mathcal{C}) < q \, d(\mathcal{C})$,
then every nonzero codeword of $\mathcal{C}$ is minimal. -/
theorem isMinimalCodeword_of_card_mul_minDist_gt {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] {C : LinearCode K ι}
    (hbound : (Fintype.card K - 1) * maxNonzeroWeight C <
      Fintype.card K * (C : Set (ι → K)).hammingMinDist)
    {c : ι → K} (hc : c ∈ C) (hc0 : c ≠ 0) :
    IsMinimalCodeword C c := by
  classical
  refine ⟨hc, hc0, fun y hy hy0 hcov ↦ ?_⟩
  obtain ⟨i_diff, hi_c, hi_ny⟩ := exists_of_ssubset hcov
  have hsub_ne : ∀ u : Kˣ, c - (u : K) • y ≠ 0 := by
    intro u h0
    have hci : (c - (u : K) • y) i_diff = 0 := congrFun h0 i_diff
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      not_not.mp (mt mem_wordSupport.mpr hi_ny), mul_zero, sub_zero] at hci
    exact (mem_wordSupport.mp hi_c) hci
  have hmin_each : ∀ u : Kˣ,
      (C : Set (ι → K)).hammingMinDist ≤ hammingNorm (c - (u : K) • y) := fun u ↦
    Set.hammingMinDist_le_hammingNorm C.zero_mem (C.sub_mem hc (C.smul_mem _ hy)) (hsub_ne u)
  have hdouble : (∑ u : Kˣ, hammingNorm (c - (u : K) • y)) + hammingNorm y =
      (Fintype.card K - 1) * hammingNorm c := by
    have hterm : ∀ u : Kˣ, hammingNorm (c - (u : K) • y) =
        ∑ i : ι, if c i - (u : K) * y i ≠ 0 then 1 else 0 := fun u ↦ by
      rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
      simp_rw [mem_wordSupport]; rfl
    simp_rw [hterm]
    rw [sum_comm]
    have hcoord : ∀ i : ι,
        (∑ u : Kˣ, if c i - (u : K) * y i ≠ 0 then (1 : ℕ) else 0) +
          (if y i ≠ 0 then 1 else 0) =
        if c i ≠ 0 then Fintype.card K - 1 else 0 := by
      intro i
      by_cases hci : c i = 0
      · have hyi : y i = 0 := by
          by_contra hne
          exact (mem_wordSupport.mp (hcov.1 (mem_wordSupport.mpr hne))) hci
        simp [hci, hyi]
      · by_cases hyi : y i = 0
        · simp [hci, hyi, Fintype.card_units]
        · simp only [hci, hyi, ne_eq, not_false_eq_true, ↓reduceIte]
          let u₀ : Kˣ := Units.mk0 (c i * (y i)⁻¹) (mul_ne_zero hci (inv_ne_zero hyi))
          have huniq : ∀ u : Kˣ, c i - (u : K) * y i = 0 ↔ u = u₀ := by
            intro u
            constructor
            · intro h0
              apply Units.ext
              dsimp [u₀]
              apply mul_right_cancel₀ hyi
              rw [inv_mul_cancel_right₀ hyi]
              exact (sub_eq_zero.mp h0).symm
            · rintro rfl
              dsimp [u₀]
              rw [inv_mul_cancel_right₀ hyi, sub_self]
          have hcnt : (∑ u : Kˣ, if c i - (u : K) * y i ≠ 0 then (1 : ℕ) else 0) =
              ((univ : Finset Kˣ).erase u₀).card := by
            rw [← card_filter]
            congr 1
            ext u
            simp [huniq, and_comm]
          rw [hcnt, card_erase_of_mem (mem_univ u₀), card_univ, Fintype.card_units]
          have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
          omega
    have hsum_y : hammingNorm y = ∑ i : ι, if y i ≠ 0 then 1 else 0 := by
      rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
      simp_rw [mem_wordSupport]
    have hsum_c : (Fintype.card K - 1) * hammingNorm c =
        ∑ i : ι, if c i ≠ 0 then Fintype.card K - 1 else 0 := by
      rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter,
        mul_sum]
      simp_rw [mem_wordSupport]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_y, hsum_c, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ hcoord i
  have hlow_sum : (Fintype.card K - 1) * (C : Set (ι → K)).hammingMinDist ≤
      ∑ u : Kˣ, hammingNorm (c - (u : K) • y) := by
    calc
      (Fintype.card K - 1) * (C : Set (ι → K)).hammingMinDist
        = ∑ _u : Kˣ, (C : Set (ι → K)).hammingMinDist := by
            rw [sum_const, card_univ, Fintype.card_units, smul_eq_mul]
      _ ≤ ∑ u : Kˣ, hammingNorm (c - (u : K) • y) := sum_le_sum fun u _ ↦ hmin_each u
  have hy_ge : (C : Set (ι → K)).hammingMinDist ≤ hammingNorm y :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hy hy0
  have hc_le : hammingNorm c ≤ maxNonzeroWeight C := hammingNorm_le_maxNonzeroWeight hc
  have hmul_c : (Fintype.card K - 1) * hammingNorm c ≤
      (Fintype.card K - 1) * maxNonzeroWeight C := Nat.mul_le_mul_left _ hc_le
  have hq_ge : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcomb : ((Fintype.card K - 1) + 1) * (C : Set (ι → K)).hammingMinDist ≤
      (Fintype.card K - 1) * maxNonzeroWeight C := by
    rw [add_mul, one_mul]
    omega
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card K)] at hcomb
  omega

/-- Exact real-ratio Ashikhmin–Barg lemma: if $\mathcal{C} \neq \bot$ over a finite field $K$ of
order $q$ satisfies $\frac{w_{\min}}{w_{\max}} > \frac{q - 1}{q}$, then every nonzero codeword of
$\mathcal{C}$ is minimal. -/
theorem isMinimalCodeword_of_minDist_div_maxNonzeroWeight_gt {ι K : Type*} [Fintype ι] [Field K]
    [Fintype K] [DecidableEq K] {C : LinearCode K ι} (hC : C ≠ ⊥)
    (hratio : ((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) <
      ((C : Set (ι → K)).hammingMinDist : ℝ) / (maxNonzeroWeight C : ℝ))
    {c : ι → K} (hc : c ∈ C) (hc0 : c ≠ 0) :
    IsMinimalCodeword C c := by
  have hq_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hw_pos : (0 : ℝ) < maxNonzeroWeight C := Nat.cast_pos.mpr (maxNonzeroWeight_pos hC)
  rw [div_lt_div_iff₀ hq_pos hw_pos] at hratio
  have hnat : (Fintype.card K - 1) * maxNonzeroWeight C <
      Fintype.card K * (C : Set (ι → K)).hammingMinDist := by
    have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
    have hcast : (((Fintype.card K - 1) * maxNonzeroWeight C : ℕ) : ℝ) <
        ((Fintype.card K * (C : Set (ι → K)).hammingMinDist : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
      linarith
    exact_mod_cast hcast
  exact isMinimalCodeword_of_card_mul_minDist_gt hnat hc hc0


private lemma coordSupport_span_singleton_eq_coe_wordSupport {ι K : Type*} [Fintype ι]
    [Semiring K] [DecidableEq K] (c : ι → K) :
    (Submodule.span K ({c} : Set (ι → K))).coordSupport = (wordSupport c : Set ι) := by
  ext i
  rw [Submodule.coordSupport_span]
  simp [mem_wordSupport]

private lemma exists_span_singleton_of_finrank_eq_one {ι K : Type*} [Finite ι] [Field K]
    {X : Submodule K (ι → K)} (hX1 : Module.finrank K X = 1) :
    ∃ x ∈ X, x ≠ 0 ∧ Submodule.span K ({x} : Set (ι → K)) = X := by
  have hex : ∃ x ∈ X, x ≠ 0 := by
    by_contra! hall0
    have hbot : X = ⊥ :=
      le_antisymm (fun x hx ↦ (hall0 x hx).symm ▸ (⊥ : Submodule K (ι → K)).zero_mem) bot_le
    rw [hbot, finrank_bot] at hX1
    exact zero_ne_one hX1
  obtain ⟨x, hxX, hx0⟩ := hex
  exact ⟨x, hxX, hx0,
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxX))
      (by rw [finrank_span_singleton hx0, hX1])⟩

/-- **Equivalence between $1$-minimal linear codes and universal codeword minimality**: a linear
code `C : LinearCode K ι` over a field `K` on a finite coordinate set `ι` satisfies
`C.IsMinimalCode 1` if and only if every nonzero codeword of `C` is a minimal codeword. -/
theorem LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword {ι K : Type*} [Fintype ι]
    [Field K] [DecidableEq K] (C : LinearCode K ι) :
    C.IsMinimalCode 1 ↔ ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c := by
  rw [LinearCode.isMinimalCode_iff]
  constructor
  · intro hmin c hcC hc0
    refine ⟨hcC, hc0, fun y hyC hy0 hcov ↦ ?_⟩
    have hEq := hmin (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyC))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcC))
      (finrank_span_singleton hy0) (finrank_span_singleton hc0)
      (by
        rw [coordSupport_span_singleton_eq_coe_wordSupport,
          coordSupport_span_singleton_eq_coe_wordSupport]
        exact Finset.coe_subset.mpr hcov.1)
    have hsupp := congrArg Submodule.coordSupport hEq
    rw [coordSupport_span_singleton_eq_coe_wordSupport,
      coordSupport_span_singleton_eq_coe_wordSupport, Finset.coe_inj] at hsupp
    exact hcov.ne hsupp
  · intro hall X Y hXC hYC hX1 hY1 hsub
    obtain ⟨x, hxX, hx0, hX_span⟩ := exists_span_singleton_of_finrank_eq_one hX1
    obtain ⟨y, hyY, hy0, hY_span⟩ := exists_span_singleton_of_finrank_eq_one hY1
    rw [← hX_span, ← hY_span, coordSupport_span_singleton_eq_coe_wordSupport,
      coordSupport_span_singleton_eq_coe_wordSupport, Finset.coe_subset] at hsub
    obtain ⟨i₀, hi₀⟩ : (wordSupport x).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp (mt wordSupport_eq_empty_iff.mp hx0)
    have hyi₀ : y i₀ ≠ 0 := mem_wordSupport.mp (hsub hi₀)
    let a : K := x i₀ * (y i₀)⁻¹
    have hz0 : x - a • y = 0 := by
      by_contra hzne
      have hcov : StrictlyCoversWord y (x - a • y) := by
        rw [strictlyCoversWord_def, ssubset_iff_subset_not_subset]
        refine ⟨fun j hj ↦ ?_, fun hysub ↦ ?_⟩
        · have hj_ne : x j - a * y j ≠ 0 := by simpa [smul_eq_mul] using mem_wordSupport.mp hj
          by_contra hjy
          have hyj0 : y j = 0 := not_not.mp (mt mem_wordSupport.mpr hjy)
          have hxj0 : x j = 0 := not_not.mp (mt mem_wordSupport.mpr fun hjx ↦ hjy (hsub hjx))
          simp [hxj0, hyj0] at hj_ne
        · have hi₀_z := mem_wordSupport.mp (hysub (hsub hi₀))
          simp [a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hyi₀] at hi₀_z
      exact (hall y (hYC hyY) hy0).2.2 (x - a • y)
        (C.sub_mem (hXC hxX) (C.smul_mem a (hYC hyY))) hzne hcov
    have hxy : x = a • y := sub_eq_zero.mp hz0
    have hx_in_Y : x ∈ Y := hxy ▸ Y.smul_mem a hyY
    have hXY : X ≤ Y := hX_span ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_in_Y)
    exact Submodule.eq_of_le_of_finrank_eq hXY (hX1.trans hY1.symm)

/-- **Ashikhmin–Barg $1$-minimality corollary** (natural-number form): if
`(q - 1) * maxNonzeroWeight C < q * d_min(C)`, then `C.IsMinimalCode 1`. -/
theorem LinearCode.isMinimalCode_one_of_card_mul_minDist_gt {ι K : Type*} [Fintype ι] [Field K]
    [Fintype K] [DecidableEq K] {C : LinearCode K ι}
    (hbound : (Fintype.card K - 1) * maxNonzeroWeight C <
      Fintype.card K * (C : Set (ι → K)).hammingMinDist) :
    C.IsMinimalCode 1 :=
  (LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword C).mpr fun _ hc hc0 ↦
    isMinimalCodeword_of_card_mul_minDist_gt hbound hc hc0

/-- **Ashikhmin–Barg $1$-minimality corollary** (ratio form): if `C ≠ ⊥` satisfies
`(q - 1) / q < w_min(C) / w_max(C)`, then `C.IsMinimalCode 1`. -/
theorem LinearCode.isMinimalCode_one_of_minDist_div_maxNonzeroWeight_gt {ι K : Type*} [Fintype ι]
    [Field K] [Fintype K] [DecidableEq K] {C : LinearCode K ι} (hC : C ≠ ⊥)
    (hratio : ((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) <
      ((C : Set (ι → K)).hammingMinDist : ℝ) / (maxNonzeroWeight C : ℝ)) :
    C.IsMinimalCode 1 :=
  (LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword C).mpr fun _ hc hc0 ↦
    isMinimalCodeword_of_minDist_div_maxNonzeroWeight_gt hC hratio hc hc0

end CoveringAndAshikhminBarg

/-! ### 2. Dual-Code Secret Sharing Access Structure and Minimal-Codeword Bijection -/

section AccessStructure

/-- Number of participants $\lvert \{i \in \iota \mid i \neq i_0\} \rvert = \lvert \iota \rvert - 1$
relative to dealer coordinate $i_0$. -/
theorem card_participants (ι : Type*) [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ i₀), card_univ]

/-- Intrinsic access-set predicate for the secret sharing scheme based on $\mathcal{C}^\perp$: a
participant subset $P \subseteq \{i \in \iota \mid i \neq i_0\}$ is an *access set* if the shares
$(t_p)_{p \in P}$ of any codeword $t \in \mathcal{C}^\perp$ uniquely determine the secret
$t_{i_0}$. -/
def IsDualAccessSet {ι K : Type*} [Fintype ι] [CommRing K] (C : LinearCode K ι) (i₀ : ι)
    (P : Finset {i : ι // i ≠ i₀}) : Prop :=
  ∀ t₁ ∈ Submodule.euclideanDual C, ∀ t₂ ∈ Submodule.euclideanDual C,
    (∀ p ∈ P, t₁ p.val = t₂ p.val) → t₁ i₀ = t₂ i₀

/-- Definitional unfolding of `IsDualAccessSet`. -/
theorem isDualAccessSet_def {ι K : Type*} [Fintype ι] [CommRing K] (C : LinearCode K ι) (i₀ : ι)
    (P : Finset {i : ι // i ≠ i₀}) :
    IsDualAccessSet C i₀ P =
      (∀ t₁ ∈ Submodule.euclideanDual C, ∀ t₂ ∈ Submodule.euclideanDual C,
        (∀ p ∈ P, t₁ p.val = t₂ p.val) → t₁ i₀ = t₂ i₀) := by rfl

/-- Kernel characterization of `IsDualAccessSet`: every $t \in \mathcal{C}^\perp$ vanishing on $P$
also vanishes at the dealer coordinate $i_0$. -/
theorem isDualAccessSet_iff_ker {ι K : Type*} [Fintype ι] [CommRing K] (C : LinearCode K ι)
    (i₀ : ι) (P : Finset {i : ι // i ≠ i₀}) :
    IsDualAccessSet C i₀ P ↔
      ∀ t ∈ Submodule.euclideanDual C, (∀ p ∈ P, t p.val = 0) → t i₀ = 0 := by
  refine ⟨fun h t ht hzero ↦ ?_, fun h t₁ ht₁ t₂ ht₂ heq ↦ ?_⟩
  · simpa using h t ht 0 (Submodule.euclideanDual C).zero_mem (fun p hp ↦ by simp [hzero p hp])
  · have hsub := h (t₁ - t₂) ((Submodule.euclideanDual C).sub_mem ht₁ ht₂)
      (fun p hp ↦ sub_eq_zero.mpr (heq p hp))
    exact sub_eq_zero.mp hsub

/-- Monotone access structure: every superset of an access set is an access set. -/
theorem IsDualAccessSet.mono {ι K : Type*} [Fintype ι] [CommRing K] {C : LinearCode K ι}
    {i₀ : ι} {P Q : Finset {i : ι // i ≠ i₀}} (hP : IsDualAccessSet C i₀ P) (hPQ : P ⊆ Q) :
    IsDualAccessSet C i₀ Q :=
  fun t₁ ht₁ t₂ ht₂ heq ↦ hP t₁ ht₁ t₂ ht₂ fun p hp ↦ heq p (hPQ hp)

/-- A *minimal access set* is an access set whose proper subsets are not access sets. -/
def IsMinimalDualAccessSet {ι K : Type*} [Fintype ι] [CommRing K] (C : LinearCode K ι) (i₀ : ι)
    (P : Finset {i : ι // i ≠ i₀}) : Prop :=
  IsDualAccessSet C i₀ P ∧ ∀ Q : Finset {i : ι // i ≠ i₀}, Q ⊂ P → ¬ IsDualAccessSet C i₀ Q

/-- Definitional unfolding of `IsMinimalDualAccessSet`. -/
theorem isMinimalDualAccessSet_def {ι K : Type*} [Fintype ι] [CommRing K] (C : LinearCode K ι)
    (i₀ : ι) (P : Finset {i : ι // i ≠ i₀}) :
    IsMinimalDualAccessSet C i₀ P =
      (IsDualAccessSet C i₀ P ∧
        ∀ Q : Finset {i : ι // i ≠ i₀}, Q ⊂ P → ¬ IsDualAccessSet C i₀ Q) := by rfl

/-- Monotone characterization: $P$ is an access set if and only if $P$ contains a minimal access
set. -/
theorem isDualAccessSet_iff_exists_minimalDualAccessSet_subset {ι K : Type*} [Fintype ι]
    [CommRing K] (C : LinearCode K ι) (i₀ : ι) (P : Finset {i : ι // i ≠ i₀}) :
    IsDualAccessSet C i₀ P ↔ ∃ M ⊆ P, IsMinimalDualAccessSet C i₀ M := by
  suffices h : ∀ n : ℕ, ∀ Q : Finset {i : ι // i ≠ i₀}, Q.card = n →
      IsDualAccessSet C i₀ Q → ∃ M ⊆ Q, IsMinimalDualAccessSet C i₀ M from
    ⟨h P.card P rfl, fun ⟨M, hMP, hM⟩ ↦ hM.1.mono hMP⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q hQn hQ
    classical
    by_cases hmin : ∀ R : Finset {i : ι // i ≠ i₀}, R ⊂ Q → ¬ IsDualAccessSet C i₀ R
    · exact ⟨Q, Subset.rfl, hQ, hmin⟩
    · push Not at hmin
      obtain ⟨R, hRQ, hR⟩ := hmin
      obtain ⟨M, hMR, hM⟩ := ih R.card (hQn ▸ card_lt_card hRQ) R rfl hR
      exact ⟨M, hMR.trans hRQ.1, hM⟩

/-- Linear secret recovery formula: if the dealer column $\mathbf{h}_{i_0}$ of $H$ satisfies
$\mathbf{h}_{i_0} = \sum_{p \in P} x_p \mathbf{h}_p$, then for every randomness vector $u$ and
share codeword $t = u H$, the secret $t_{i_0} = u \cdot \mathbf{h}_{i_0}$ equals
$\sum_{p \in P} x_p t_p$. -/
theorem linearSecretRecovery {ρ ι K : Type*} [Fintype ρ] [CommRing K]
    (H : Matrix ρ ι K) (i₀ : ι) (P : Finset {i : ι // i ≠ i₀})
    (x : {i : ι // i ≠ i₀} → K)
    (hcol : (fun r ↦ H r i₀) = ∑ p ∈ P, x p • (fun r ↦ H r p.val)) (u : ρ → K) :
    let t := Matrix.vecMul u H
    t i₀ = u ⬝ᵥ (fun r ↦ H r i₀) ∧ t i₀ = ∑ p ∈ P, x p * t p.val := by
  refine ⟨rfl, ?_⟩
  change u ⬝ᵥ (fun r ↦ H r i₀) = ∑ p ∈ P, x p * (u ⬝ᵥ fun r ↦ H r p.val)
  rw [hcol, dotProduct_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]

/-- Unit-dealer codeword characterization of `IsDualAccessSet`: $P$ is an access set for
$\mathcal{C}^\perp$ if and only if $\mathcal{C}$ contains a codeword $c$ with $c(i_0) = 1$ and
$c(p) = 0$ for all participants $p \notin P$. -/
theorem isDualAccessSet_iff_exists_codeword {ι K : Type*} [Fintype ι] [Field K]
    (C : LinearCode K ι) (i₀ : ι) (P : Finset {i : ι // i ≠ i₀}) :
    IsDualAccessSet C i₀ P ↔
      ∃ c ∈ C, c i₀ = 1 ∧ ∀ p : {i : ι // i ≠ i₀}, p ∉ P → c p.val = 0 := by
  classical
  rw [isDualAccessSet_iff_ker]
  let S_P : Submodule K (ι → K) :=
    Submodule.span K ((fun p : {i : ι // i ≠ i₀} ↦ Pi.single p.val (1 : K)) '' (P : Set _))
  have hmem_dual_SP : ∀ t : ι → K,
      t ∈ Submodule.euclideanDual S_P ↔ ∀ p ∈ P, t p.val = 0 := by
    intro t
    rw [Submodule.mem_euclideanDual_span]
    simp only [Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, single_dotProduct, one_mul]
  have hmem_dual_i0 : ∀ t : ι → K,
      t ∈ Submodule.euclideanDual (Submodule.span K {Pi.single i₀ (1 : K)}) ↔ t i₀ = 0 := by
    intro t
    rw [Submodule.mem_euclideanDual_span]
    simp [single_dotProduct]
  have hle_iff : (∀ t ∈ Submodule.euclideanDual C, (∀ p ∈ P, t p.val = 0) → t i₀ = 0) ↔
      Pi.single i₀ (1 : K) ∈ C ⊔ S_P := by
    trans (Submodule.euclideanDual C ⊓ Submodule.euclideanDual S_P ≤
        Submodule.euclideanDual (Submodule.span K {Pi.single i₀ (1 : K)}))
    · refine ⟨fun h t ht ↦ (hmem_dual_i0 t).mpr (h t ht.1 ((hmem_dual_SP t).mp ht.2)),
        fun h t ht hp ↦ (hmem_dual_i0 t).mp (h ⟨ht, (hmem_dual_SP t).mpr hp⟩)⟩
    · rw [← Submodule.euclideanDual_sup, Submodule.euclideanDual_le_euclideanDual_iff,
        Submodule.span_singleton_le_iff_mem]
  rw [hle_iff, Submodule.mem_sup]
  have hSP_support : ∀ w ∈ S_P, w i₀ = 0 ∧ ∀ p : {i : ι // i ≠ i₀}, p ∉ P → w p.val = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, hpP, rfl⟩
      refine ⟨Pi.single_eq_of_ne p.property.symm 1, fun q hqP ↦ ?_⟩
      have hne : q.val ≠ p.val := fun hEq ↦ hqP (Subtype.ext hEq ▸ hpP)
      exact Pi.single_eq_of_ne hne 1
    · exact ⟨rfl, fun _ _ ↦ rfl⟩
    · rintro x y _ _ ⟨hx0, hxp⟩ ⟨hy0, hyp⟩
      exact ⟨by simp [hx0, hy0], fun q hq ↦ by simp [hxp q hq, hyp q hq]⟩
    · intro a x _ ⟨hx0, hxp⟩
      exact ⟨by simp [hx0], fun q hq ↦ by simp [hxp q hq]⟩
  constructor
  · rintro ⟨c, hcC, w, hwS, hcw⟩
    rcases hSP_support w hwS with ⟨hw0, hwp⟩
    refine ⟨c, hcC, ?_, fun q hq ↦ ?_⟩
    · simpa [hw0] using congrFun hcw i₀
    · have hq0 := congrFun hcw q.val
      rw [Pi.add_apply, hwp q hq, add_zero, Pi.single_eq_of_ne q.property 1] at hq0
      exact hq0
  · rintro ⟨c, hcC, hci0, hcp⟩
    classical
    let w : ι → K := ∑ p ∈ P, (-c p.val) • Pi.single p.val (1 : K)
    have hwS : w ∈ S_P := Submodule.sum_mem _ fun p hp ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    refine ⟨c, hcC, w, hwS, ?_⟩
    ext i
    by_cases hi0 : i = i₀
    · subst hi0
      rcases hSP_support w hwS with ⟨hw0, _⟩
      simp [hci0, hw0]
    · let q : {j : ι // j ≠ i₀} := ⟨i, hi0⟩
      rw [Pi.add_apply, Pi.single_eq_of_ne hi0]
      by_cases hqP : q ∈ P
      · have hwq : w i = -c i := by
          simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [sum_eq_single q]
          · simp [q]
          · intro p _ hpq
            have hne : i ≠ p.val := fun h ↦ hpq (Subtype.ext h.symm)
            simp [Pi.single_eq_of_ne hne]
          · intro hnot
            exact absurd hqP hnot
        rw [hwq, add_neg_cancel]
      · rcases hSP_support w hwS with ⟨_, hwp⟩
        rw [hcp q hqP, hwp q hqP, add_zero]

/-- Codeword secret recovery formula: if $c \in \mathcal{C}$ satisfies $c(i_0) = 1$ and vanishes
outside $P \cup \{i_0\}$, then every $y \in \mathcal{C}^\perp$ satisfies
$y(i_0) = -\sum_{p \in P} c(p)\,y(p)$. -/
theorem secret_eq_neg_sum_of_mem_euclideanDual {ι K : Type*} [Fintype ι]
    [CommRing K] {C : LinearCode K ι} {i₀ : ι} {P : Finset {i : ι // i ≠ i₀}}
    {c : ι → K} (hcC : c ∈ C) (hci0 : c i₀ = 1)
    (hcp : ∀ p : {i : ι // i ≠ i₀}, p ∉ P → c p.val = 0)
    {y : ι → K} (hy : y ∈ Submodule.euclideanDual C) :
    y i₀ = -∑ p ∈ P, c p.val * y p.val := by
  classical
  have hr0 : c ⬝ᵥ y = 0 := Submodule.mem_euclideanDual.mp hy c hcC
  have hsplit : c ⬝ᵥ y = c i₀ * y i₀ + ∑ p : {i : ι // i ≠ i₀}, c p.val * y p.val := by
    change (∑ i : ι, c i * y i) = _
    rw [← add_sum_erase _ _ (mem_univ i₀)]
    congr 1
    refine sum_bij (fun i hi ↦ ⟨i, (mem_erase.mp hi).1⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p _ ↦ ⟨p.val, mem_erase.mpr ⟨p.property, mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hsubP : (∑ p : {i : ι // i ≠ i₀}, c p.val * y p.val) = ∑ p ∈ P, c p.val * y p.val := by
    rw [← sum_subset (subset_univ P)]
    intro p _ hpP
    rw [hcp p hpP, zero_mul]
  rw [hsplit, hci0, one_mul, hsubP] at hr0
  exact eq_neg_of_add_eq_zero_left hr0

/-- Generator-matrix column-span equivalence: for any matrix $H : \rho \to \iota \to K$ whose rows
generate $\mathcal{C}^\perp$, $P$ is an access set if and only if the dealer column
$\mathbf{h}_{i_0}$ lies in the $K$-span of the participant columns $\{\mathbf{h}_p : p \in P\}$. -/
theorem isDualAccessSet_iff_col_mem_span {ρ ι K : Type*} [Finite ρ] [Fintype ι]
    [Field K] (C : LinearCode K ι) (H : Matrix ρ ι K)
    (hH : Submodule.span K (Set.range H) = Submodule.euclideanDual C) (i₀ : ι)
    (P : Finset {i : ι // i ≠ i₀}) :
    IsDualAccessSet C i₀ P ↔
      (fun r ↦ H r i₀) ∈
        Submodule.span K ((fun p : {i : ι // i ≠ i₀} ↦ fun r ↦ H r p.val) '' (P : Set _)) := by
  classical
  let _ : Fintype ρ := Fintype.ofFinite ρ
  constructor
  · intro hacc
    obtain ⟨c, hcC, hci0, hcp⟩ := (isDualAccessSet_iff_exists_codeword C i₀ P).mp hacc
    have horth : ∀ r : ρ, c ⬝ᵥ H r = 0 := by
      intro r
      have hr : H r ∈ Submodule.euclideanDual C := hH ▸ Submodule.subset_span ⟨r, rfl⟩
      exact Submodule.mem_euclideanDual.mp hr c hcC
    have hcol_eq : (fun r ↦ H r i₀) = ∑ p ∈ P, (-c p.val) • (fun r ↦ H r p.val) := by
      ext r
      have hr0 := horth r
      have hsplit : c ⬝ᵥ H r = c i₀ * H r i₀ + ∑ p : {i : ι // i ≠ i₀}, c p.val * H r p.val := by
        change (∑ i : ι, c i * H r i) = _
        rw [← add_sum_erase _ _ (mem_univ i₀)]
        congr 1
        refine sum_bij (fun i hi ↦ ⟨i, (mem_erase.mp hi).1⟩) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p _ ↦ ⟨p.val, mem_erase.mpr ⟨p.property, mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
      have hsubP : (∑ p : {i : ι // i ≠ i₀}, c p.val * H r p.val) =
          ∑ p ∈ P, c p.val * H r p.val := by
        rw [← sum_subset (subset_univ P)]
        intro p _ hpP
        rw [hcp p hpP, zero_mul]
      rw [hsplit, hci0, one_mul, hsubP] at hr0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left hr0
    rw [hcol_eq]
    exact Submodule.sum_mem _ fun p hp ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · intro hspan
    rw [isDualAccessSet_iff_ker]
    intro t ht hp0
    classical
    rw [← hH] at ht
    have hex_u : ∃ u : ρ → K, Matrix.vecMul u H = t := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
      · rintro _ ⟨r, rfl⟩
        exact ⟨Pi.single r 1, by ext i; simp [Matrix.vecMul, single_dotProduct]⟩
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        exact ⟨u₁ + u₂, by ext i; simp [Matrix.vecMul, add_dotProduct]⟩
      · rintro a x _ ⟨u, rfl⟩
        exact ⟨a • u, by ext i; simp [Matrix.vecMul, smul_dotProduct]⟩
    obtain ⟨u, rfl⟩ := hex_u
    have hdot_zero : ∀ w ∈ Submodule.span K
        ((fun p : {i : ι // i ≠ i₀} ↦ fun r ↦ H r p.val) '' (P : Set _)),
        u ⬝ᵥ w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨p, hpP, rfl⟩
        exact hp0 p hpP
      · simp
      · intro x y _ _ hx hy
        rw [dotProduct_add, hx, hy, add_zero]
      · intro a x _ hx
        rw [dotProduct_smul, hx, smul_zero]
    exact hdot_zero (fun r ↦ H r i₀) hspan

/-- Minimal access sets of $\mathcal{C}^\perp$ correspond to minimal codewords $c \in \mathcal{C}$
with $c(i_0) = 1$, via $c \mapsto \{p \neq i_0 \mid c(p) \neq 0\}$. -/
theorem isMinimalDualAccessSet_iff_exists_minimalCodeword {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [DecidableEq K] (C : LinearCode K ι) (i₀ : ι)
    (P : Finset {i : ι // i ≠ i₀}) :
    IsMinimalDualAccessSet C i₀ P ↔
      ∃ c ∈ C, IsMinimalCodeword C c ∧ c i₀ = 1 ∧
        P = univ.filter (fun p : {i : ι // i ≠ i₀} ↦ c p.val ≠ 0) := by
  constructor
  · rintro ⟨hacc, hminP⟩
    obtain ⟨c, hcC, hci0, hcp⟩ := (isDualAccessSet_iff_exists_codeword C i₀ P).mp hacc
    have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (hci0 ▸ congrFun h0 i₀)
    let P_c : Finset {i : ι // i ≠ i₀} := univ.filter fun p ↦ c p.val ≠ 0
    have hPc_sub : P_c ⊆ P := by
      intro p hp
      by_contra hpP
      exact (mem_filter.mp hp).2 (hcp p hpP)
    have hPc_acc : IsDualAccessSet C i₀ P_c :=
      (isDualAccessSet_iff_exists_codeword C i₀ P_c).mpr
        ⟨c, hcC, hci0, fun p hp ↦ by by_contra hne; exact hp (mem_filter.mpr ⟨mem_univ p, hne⟩)⟩
    have hP_eq : P = P_c := by
      by_contra hne
      exact hminP P_c (ssubset_of_subset_of_ne hPc_sub (Ne.symm hne)) hPc_acc
    refine ⟨c, hcC, ⟨hcC, hc_ne, fun y hyC hy0 hcov ↦ ?_⟩, hci0, hP_eq⟩
    by_cases hyi0 : y i₀ = 0
    · -- If `y i₀ = 0` and `supp(y) ⊂ supp(c)`, pick `j ∈ supp(y)` (`j ≠ i₀`)
      obtain ⟨j, hjy⟩ := nonempty_of_ne_empty (wordSupport_eq_empty_iff.not.mpr hy0)
      have hj_ne0 : j ≠ i₀ := fun hEq ↦ (mem_wordSupport.mp hjy) (hEq ▸ hyi0)
      let c' : ι → K := c - (c j * (y j)⁻¹) • y
      have hc'C : c' ∈ C := C.sub_mem hcC (C.smul_mem _ hyC)
      have hc'i0 : c' i₀ = 1 := by simp [c', hci0, hyi0]
      let Q : Finset {i : ι // i ≠ i₀} := univ.filter fun p ↦ c' p.val ≠ 0
      have hQ_sub : Q ⊂ P := by
        rw [hP_eq, ssubset_iff_subset_not_subset]
        refine ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
        · have hcp' : c' p.val ≠ 0 := (mem_filter.mp hp).2
          rw [mem_filter]
          refine ⟨mem_univ _, fun hcp0 ↦ hcp' ?_⟩
          have hyp0 : y p.val = 0 := by
            by_contra hyp_ne
            exact (mem_wordSupport.mp (hcov.1 (mem_wordSupport.mpr hyp_ne))) hcp0
          simp [c', hcp0, hyp0]
        · have hj_P : (⟨j, hj_ne0⟩ : {i : ι // i ≠ i₀}) ∈ P_c := by
            rw [mem_filter]
            exact ⟨mem_univ _, mem_wordSupport.mp (hcov.1 hjy)⟩
          have hj_Q := hsub hj_P
          have hcj' : c' j = 0 := by
            dsimp [c']
            rw [inv_mul_cancel_right₀ (mem_wordSupport.mp hjy), sub_self]
          exact (mem_filter.mp hj_Q).2 hcj'
      have hQ_acc : IsDualAccessSet C i₀ Q :=
        (isDualAccessSet_iff_exists_codeword C i₀ Q).mpr
          ⟨c', hc'C, hc'i0, fun p hp ↦ by
            by_contra hne; exact hp (mem_filter.mpr ⟨mem_univ p, hne⟩)⟩
      exact hminP Q hQ_sub hQ_acc
    · let y' : ι → K := (y i₀)⁻¹ • y
      have hy'C : y' ∈ C := C.smul_mem _ hyC
      have hy'i0 : y' i₀ = 1 := by simp [y', inv_mul_cancel₀ hyi0]
      let Q : Finset {i : ι // i ≠ i₀} := univ.filter fun p ↦ y' p.val ≠ 0
      have hsupp_y' : wordSupport y' = wordSupport y := by
        ext i
        simp [y', inv_ne_zero hyi0]
      have hQ_ssub : Q ⊂ P := by
        rw [hP_eq, ssubset_iff_subset_not_subset]
        obtain ⟨k, hkc, hky⟩ := exists_of_ssubset hcov
        have hk_ne0 : k ≠ i₀ := fun hEq ↦ hky (mem_wordSupport.mpr (hEq ▸ hyi0))
        refine ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
        · have hyp' : y' p.val ≠ 0 := (mem_filter.mp hp).2
          have hyp : p.val ∈ wordSupport y := by rwa [← hsupp_y', mem_wordSupport]
          exact mem_filter.mpr ⟨mem_univ _, mem_wordSupport.mp (hcov.1 hyp)⟩
        · have hkP : (⟨k, hk_ne0⟩ : {i : ι // i ≠ i₀}) ∈ P_c :=
            mem_filter.mpr ⟨mem_univ _, mem_wordSupport.mp hkc⟩
          have hkQ := hsub hkP
          have hky' : k ∈ wordSupport y' := mem_wordSupport.mpr (mem_filter.mp hkQ).2
          exact hky (hsupp_y' ▸ hky')
      have hQ_acc : IsDualAccessSet C i₀ Q :=
        (isDualAccessSet_iff_exists_codeword C i₀ Q).mpr
          ⟨y', hy'C, hy'i0, fun p hp ↦ by
            by_contra hne; exact hp (mem_filter.mpr ⟨mem_univ p, hne⟩)⟩
      exact hminP Q hQ_ssub hQ_acc
  · rintro ⟨c, hcC, hminC, hci0, rfl⟩
    refine ⟨(isDualAccessSet_iff_exists_codeword C i₀ _).mpr
      ⟨c, hcC, hci0, fun p hp ↦ by
        by_contra hne; exact hp (mem_filter.mpr ⟨mem_univ p, hne⟩)⟩,
      fun Q hQP hQ_acc ↦ ?_⟩
    obtain ⟨d, hdC, hdi0, hdQ⟩ := (isDualAccessSet_iff_exists_codeword C i₀ Q).mp hQ_acc
    have hd_ne : d ≠ 0 := fun h0 ↦ one_ne_zero (hdi0 ▸ congrFun h0 i₀)
    obtain ⟨p₀, hp₀c, hp₀Q⟩ := exists_of_ssubset hQP
    have hcov : StrictlyCoversWord c d := by
      rw [strictlyCoversWord_def, ssubset_iff_subset_not_subset]
      refine ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
      · by_cases hi0 : i = i₀
        · subst hi0; exact mem_wordSupport.mpr (by rw [hci0]; exact one_ne_zero)
        · have hpQ : (⟨i, hi0⟩ : {j : ι // j ≠ i₀}) ∈ Q := by
            by_contra hnQ
            exact (mem_wordSupport.mp hi) (hdQ ⟨i, hi0⟩ hnQ)
          exact mem_wordSupport.mpr (mem_filter.mp (hQP.1 hpQ)).2
      · have hp₀_supp : p₀.val ∈ wordSupport c := mem_wordSupport.mpr (mem_filter.mp hp₀c).2
        exact (mem_wordSupport.mp (hsub hp₀_supp)) (hdQ p₀ hp₀Q)
    exact hminC.2.2 d hdC hd_ne hcov

/-- Uniqueness of the minimal codeword with $c(i_0) = 1$ representing a minimal access set. -/
theorem eq_of_isMinimalCodeword_same_participant_support {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [DecidableEq K] {C : LinearCode K ι} {i₀ : ι} {c₁ c₂ : ι → K}
    (hm₁ : IsMinimalCodeword C c₁) (hci₁ : c₁ i₀ = 1)
    (hm₂ : IsMinimalCodeword C c₂) (hci₂ : c₂ i₀ = 1)
    (hsupp : (univ.filter fun p : {i : ι // i ≠ i₀} ↦ c₁ p.val ≠ 0) =
      univ.filter fun p : {i : ι // i ≠ i₀} ↦ c₂ p.val ≠ 0) :
    c₁ = c₂ := by
  by_contra hne
  have hdiff_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcov : StrictlyCoversWord c₁ (c₁ - c₂) := by
    rw [strictlyCoversWord_def, ssubset_iff_subset_not_subset]
    refine ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
    · by_cases hi0 : i = i₀
      · subst hi0; simp [hci₁, hci₂] at hi
      · have hne12 : c₁ i - c₂ i ≠ 0 := by simpa using mem_wordSupport.mp hi
        by_contra hc10
        have hc10' : c₁ i = 0 := not_not.mp (mt mem_wordSupport.mpr hc10)
        have hnp1 : (⟨i, hi0⟩ : {j : ι // j ≠ i₀}) ∉
            univ.filter (fun p : {j : ι // j ≠ i₀} ↦ c₁ p.val ≠ 0) := by simp [hc10']
        rw [hsupp] at hnp1
        have hc20 : c₂ i = 0 := by simpa using hnp1
        simp [hc10', hc20] at hne12
    · have hi0_c1 : i₀ ∈ wordSupport c₁ :=
        mem_wordSupport.mpr (by rw [hci₁]; exact one_ne_zero)
      have hi0_diff := mem_wordSupport.mp (hsub hi0_c1)
      simp [hci₁, hci₂] at hi0_diff
  exact hm₁.2.2 (c₁ - c₂) (C.sub_mem hm₁.1 hm₂.1) hdiff_ne hcov

end AccessStructure

end PaperLib.InformationTheory.Cryptography
