module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Matrix.Basic

import PaperLib.Combinatorics.BlockDesign.DifferenceSet
import PaperLib.Combinatorics.BlockDesign.Hadamard
import PaperLib.Combinatorics.Design.IoninExpansion
import PaperLib.Combinatorics.Design.ProjectiveWeighing
import PaperLib.Combinatorics.DifferenceSet.Singer
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Brouwer's Infinite Family of Symmetric Designs and Whiteman's `{±1}` Gram Identity

Parameter arithmetic, `{±1}`-incidence Gram matrix identities, small-order base cases and
hypothesis-sharpness obstructions, and a proof of Brouwer's theorem on the existence of
symmetric `(1 + 2(q + q^2 + ⋯ + q^h), q^h, (q^h - q^(h - 1)) / 2)`-BIBDs for odd prime powers
`q` and positive exponents `h ≥ 1`:

1. **Brouwer parameter family (`Finset.brouwerNumPoints`, `Finset.brouwerLambda`)**:
   closed-form specializations at `h = 0, 1, 2`, oddness of `brouwerNumPoints q h`, positivity of
   `brouwerLambda q h` for `3 ≤ q` and `1 ≤ h`, and Fisher's parameter identity
   `q ^ h * (q ^ h - 1) = brouwerLambda q h * (brouwerNumPoints q h - 1)` for odd `q`.
2. **`{±1}`-incidence matrix and Whiteman's Gram identity (`Finset.sbibdPmOneMatrix`)**:
   for any symmetric `(v, k, l)`-BIBD `B`, replacing `(0, 1)` point-block incidence by `(-1, 1)`
   produces a `v × v` `{±1}`-matrix `S` satisfying both
   `S * Sᵀ = 4(k - l) I + (v - 4k + 4l) J` and `Sᵀ * S = 4(k - l) I + (v - 4k + 4l) J`. At
   Whiteman's `h = 2` parameters `(1 + 2q + 2q^2, q^2, q(q - 1) / 2)` (`2 ≤ q`), this specializes
   to `S * Sᵀ = (v - 1) I + J`.
3. **Small-order realizations and sharpness counterexamples**:
   explicit difference-set realizations at `(q, h) = (3, 1)` (`(7, 3, 1)`), `(5, 1)`
   (`(11, 5, 2)`), and `(2, 2)` (`(13, 4, 1)`), contrasted with nonexistence when dropping
   `Odd q` at `(q, h) = (2, 1)`, dropping `IsPrimePow q` at `(q, h) = (1, 1)`, or dropping
   `1 ≤ h` at `h = 0`.
4. **Brouwer's symmetric design theorem (`Finset.exists_isSymmetricBIBD_brouwer`)**:
   proof (Brouwer 1983; Beth, Jungnickel, and Lenz 1999; Ionin and Shrikhande 2006) via the
   projective balanced generalized weighing matrix over `GaloisField p k`
   (`PaperLib.Combinatorics.Design.ProjectiveWeighing`), Paley Hadamard `2`-designs, and
   Ionin's bordered expansion (`PaperLib.Combinatorics.Design.IoninExpansion`), together
   with specializations to `Fin` and to Whiteman's `h = 2` `{±1}` Gram matrices (Whiteman 1990).

## Main declarations

- `Finset.brouwerNumPoints`, `Finset.brouwerNumPoints_def`, `Finset.brouwerNumPoints_zero`,
  `Finset.brouwerNumPoints_succ`, `Finset.brouwerNumPoints_one`, `Finset.brouwerNumPoints_two`,
  `Finset.odd_brouwerNumPoints`, `Finset.brouwerNumPoints_pos`,
  `Finset.pow_lt_brouwerNumPoints`: point count `1 + 2 * ∑ i ∈ Icc 1 h, q ^ i` and arithmetic API.
- `Finset.brouwerLambda`, `Finset.brouwerLambda_def`, `Finset.brouwerLambda_zero`,
  `Finset.brouwerLambda_one`, `Finset.brouwerLambda_two`, `Finset.two_mul_brouwerLambda_of_odd`,
  `Finset.brouwerLambda_pos`, `Finset.mul_sub_one_eq_brouwerLambda_mul`: pair-coverage index
  `(q ^ h - q ^ (h - 1)) / 2` and Fisher parameter identity.
- `Finset.IsSymmetricBIBD.lt_ground_of_two_le`, `Finset.sbibdPmOneMatrix`,
  `Finset.sbibdPmOneMatrix_def`, `Finset.sbibdPmOneMatrix_apply`,
  `Finset.sbibdPmOneMatrix_entry_eq_one_or_neg_one`,
  `Finset.IsSymmetricBIBD.sbibdPmOneMatrix_mul_transpose_self`,
  `Finset.IsSymmetricBIBD.transpose_sbibdPmOneMatrix_mul_self`,
  `Finset.IsSymmetricBIBD.sbibdPmOneMatrix_mul_transpose_whiteman`,
  `Finset.IsSymmetricBIBD.exists_whiteman_gram_matrix`: `{±1}`-incidence matrix and Gram identities.
- `Finset.exists_isSymmetricBIBD_brouwer_three_one`,
  `Finset.exists_isSymmetricBIBD_brouwer_five_one`,
  `Finset.exists_isSymmetricBIBD_brouwer_two_two`,
  `Finset.not_exists_isSymmetricBIBD_five_two`,
  `Finset.not_exists_isSymmetricBIBD_brouwer_two_one`,
  `Finset.not_exists_isSymmetricBIBD_brouwer_one_one`,
  `Finset.not_exists_isSymmetricBIBD_brouwer_zero`: small-order realizations and
  hypothesis-sharpness obstructions.
- `Finset.exists_isSymmetricBIBD_brouwer`, `Finset.exists_isSymmetricBIBD_brouwer_fin`,
  `Finset.exists_isSymmetricBIBD_whiteman`,
  `Finset.exists_whiteman_gram_matrix_of_odd_prime_pow`: Brouwer's symmetric design theorem and
  Whiteman specializations.

## References

* Dragomir Ž. Djoković, *A few new orders for D-optimal matrices*, arXiv:2210.03931 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Finset

/-! ### 1. Brouwer Symmetric Design Parameters and Fisher Arithmetic -/

section Parameters

/-- Number of points `v = 1 + 2 * (q + q^2 + ⋯ + q^h)` in Brouwer's symmetric design family for
base `q` and positive exponent `h`. -/
def brouwerNumPoints (q h : ℕ) : ℕ :=
  1 + 2 * ∑ i ∈ Finset.Icc 1 h, q ^ i

/-- Definitional unfolding of `Finset.brouwerNumPoints`. -/
theorem brouwerNumPoints_def (q h : ℕ) :
    brouwerNumPoints q h = 1 + 2 * ∑ i ∈ Finset.Icc 1 h, q ^ i := by rfl

/-- At `h = 0`, `Finset.brouwerNumPoints q 0 = 1`. -/
@[simp, grind =]
theorem brouwerNumPoints_zero (q : ℕ) : brouwerNumPoints q 0 = 1 := by
  simp [brouwerNumPoints_def]

/-- Step recurrence `brouwerNumPoints q (h + 1) = brouwerNumPoints q h + 2 * q ^ (h + 1)`. -/
theorem brouwerNumPoints_succ (q h : ℕ) :
    brouwerNumPoints q (h + 1) = brouwerNumPoints q h + 2 * q ^ (h + 1) := by
  have hdisj : h + 1 ∉ Finset.Icc 1 h := by simp
  have hIcc : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [brouwerNumPoints_def, brouwerNumPoints_def, hIcc, sum_insert hdisj]
  ring

/-- At `h = 1`, `Finset.brouwerNumPoints q 1 = 1 + 2 * q`. -/
@[simp, grind =]
theorem brouwerNumPoints_one (q : ℕ) : brouwerNumPoints q 1 = 1 + 2 * q := by
  rw [brouwerNumPoints_succ, brouwerNumPoints_zero, pow_one]

/-- At `h = 2`, `Finset.brouwerNumPoints q 2 = 1 + 2 * q + 2 * q ^ 2`. -/
@[simp, grind =]
theorem brouwerNumPoints_two (q : ℕ) : brouwerNumPoints q 2 = 1 + 2 * q + 2 * q ^ 2 := by
  rw [brouwerNumPoints_succ, brouwerNumPoints_one]

/-- `Finset.brouwerNumPoints q h` is odd for all `q, h : ℕ`. -/
theorem odd_brouwerNumPoints (q h : ℕ) : Odd (brouwerNumPoints q h) :=
  ⟨∑ i ∈ Finset.Icc 1 h, q ^ i, by rw [brouwerNumPoints_def, add_comm]⟩

/-- `Finset.brouwerNumPoints q h` is strictly positive for all `q, h : ℕ`. -/
theorem brouwerNumPoints_pos (q h : ℕ) : 0 < brouwerNumPoints q h := by
  rw [brouwerNumPoints_def]
  omega

/-- For `1 ≤ q` and `1 ≤ h`, the block size `q ^ h` is strictly smaller than
`Finset.brouwerNumPoints q h`. -/
theorem pow_lt_brouwerNumPoints {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    q ^ h < brouwerNumPoints q h := by
  have hmem : h ∈ Finset.Icc 1 h := mem_Icc.mpr ⟨hh, le_rfl⟩
  have hle : q ^ h ≤ ∑ i ∈ Finset.Icc 1 h, q ^ i :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hpos : 1 ≤ q ^ h := Nat.one_le_pow h q hq
  rw [brouwerNumPoints_def]
  omega

/-- Pair-coverage index `λ = (q^h - q^(h - 1)) / 2` in Brouwer's symmetric design family. -/
def brouwerLambda (q h : ℕ) : ℕ :=
  (q ^ h - q ^ (h - 1)) / 2

/-- Definitional unfolding of `Finset.brouwerLambda`. -/
theorem brouwerLambda_def (q h : ℕ) :
    brouwerLambda q h = (q ^ h - q ^ (h - 1)) / 2 := by rfl

/-- At `h = 0`, `Finset.brouwerLambda q 0 = 0`. -/
@[simp, grind =]
theorem brouwerLambda_zero (q : ℕ) : brouwerLambda q 0 = 0 := by
  simp [brouwerLambda_def]

/-- At `h = 1`, `Finset.brouwerLambda q 1 = (q - 1) / 2`. -/
@[simp, grind =]
theorem brouwerLambda_one (q : ℕ) : brouwerLambda q 1 = (q - 1) / 2 := by
  simp [brouwerLambda_def]

/-- At `h = 2`, `Finset.brouwerLambda q 2 = q * (q - 1) / 2`. -/
@[simp, grind =]
theorem brouwerLambda_two (q : ℕ) : brouwerLambda q 2 = q * (q - 1) / 2 := by
  rw [brouwerLambda_def]
  have hsub : q ^ 2 - q ^ (2 - 1) = q * (q - 1) := by
    change q ^ 2 - q ^ 1 = q * (q - 1)
    rw [sq, pow_one, ← Nat.mul_sub_one]
  rw [hsub]

/-- When `q` is odd, `2 * brouwerLambda q h = q ^ h - q ^ (h - 1)` without remainder. -/
theorem two_mul_brouwerLambda_of_odd {q : ℕ} (hodd : Odd q) (h : ℕ) :
    2 * brouwerLambda q h = q ^ h - q ^ (h - 1) := by
  rcases h with _ | m
  · simp
  · rcases hodd with ⟨r, rfl⟩
    rw [brouwerLambda_def]
    have hsub : (2 * r + 1) ^ (m + 1) - (2 * r + 1) ^ m = 2 * ((2 * r + 1) ^ m * r) := by
      calc (2 * r + 1) ^ (m + 1) - (2 * r + 1) ^ m
          = (2 * r + 1) ^ m * (2 * r + 1) - (2 * r + 1) ^ m * 1 := by rw [pow_succ, mul_one]
        _ = (2 * r + 1) ^ m * ((2 * r + 1) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
        _ = 2 * ((2 * r + 1) ^ m * r) := by rw [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, hsub, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- For `3 ≤ q` and `1 ≤ h`, `Finset.brouwerLambda q h` is strictly positive. -/
theorem brouwerLambda_pos {q h : ℕ} (hq : 3 ≤ q) (hh : 1 ≤ h) :
    0 < brouwerLambda q h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [brouwerLambda_def, Nat.add_sub_cancel]
  have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hdiff : 2 ≤ q ^ (m + 1) - q ^ m := by
    calc 2 = 1 * 2 := by ring
      _ ≤ q ^ m * (q - 1) := Nat.mul_le_mul hpow (by omega)
      _ = q ^ m * q - q ^ m * 1 := Nat.mul_sub_left_distrib _ _ _
      _ = q ^ (m + 1) - q ^ m := by rw [pow_succ, mul_one]
  omega

private lemma geom_sum_odd_aux (r h : ℕ) :
    (2 * r) * (∑ i ∈ Finset.Icc 1 h, (2 * r + 1) ^ i) + (2 * r + 1) =
      (2 * r + 1) ^ (h + 1) := by
  induction h with
  | zero => simp
  | succ m ih =>
    have hdisj : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert hdisj]
    calc (2 * r) * ((2 * r + 1) ^ (m + 1) + ∑ i ∈ Finset.Icc 1 m, (2 * r + 1) ^ i) + (2 * r + 1)
        = ((2 * r) * (∑ i ∈ Finset.Icc 1 m, (2 * r + 1) ^ i) + (2 * r + 1)) +
            (2 * r) * (2 * r + 1) ^ (m + 1) := by ring
      _ = (2 * r + 1) ^ (m + 1) + (2 * r) * (2 * r + 1) ^ (m + 1) := by rw [ih]
      _ = (2 * r + 1) ^ (m + 1) * (2 * r + 1) := by ring
      _ = (2 * r + 1) ^ (m + 2) := (pow_succ _ _).symm

/-- **Fisher's parameter identity for Brouwer designs**: for every odd `q` and every `h : ℕ`,
`q ^ h * (q ^ h - 1) = brouwerLambda q h * (brouwerNumPoints q h - 1)`. -/
theorem mul_sub_one_eq_brouwerLambda_mul {q : ℕ} (hodd : Odd q) (h : ℕ) :
    q ^ h * (q ^ h - 1) = brouwerLambda q h * (brouwerNumPoints q h - 1) := by
  rcases h with _ | m
  · simp
  · rcases hodd with ⟨r, rfl⟩
    set q₀ := 2 * r + 1
    have hlam : brouwerLambda q₀ (m + 1) = q₀ ^ m * r := by
      have h2 := two_mul_brouwerLambda_of_odd ⟨r, rfl⟩ (m + 1)
      have hsub : q₀ ^ (m + 1) - q₀ ^ m = 2 * (q₀ ^ m * r) := by
        calc q₀ ^ (m + 1) - q₀ ^ m = q₀ ^ m * q₀ - q₀ ^ m * 1 := by rw [pow_succ, mul_one]
          _ = q₀ ^ m * (q₀ - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
          _ = 2 * (q₀ ^ m * r) := by dsimp [q₀]; ring
      rw [Nat.add_sub_cancel, hsub] at h2
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2
    have hv : brouwerNumPoints q₀ (m + 1) - 1 = 2 * ∑ i ∈ Finset.Icc 1 (m + 1), q₀ ^ i := by
      rw [brouwerNumPoints_def]
      omega
    have hgeom : (2 * r) * (∑ i ∈ Finset.Icc 1 (m + 1), q₀ ^ i) = q₀ * (q₀ ^ (m + 1) - 1) := by
      have haux := geom_sum_odd_aux r (m + 1)
      change (2 * r) * (∑ i ∈ Finset.Icc 1 (m + 1), q₀ ^ i) + q₀ = q₀ ^ (m + 2) at haux
      have hpow : q₀ ^ (m + 2) = q₀ * q₀ ^ (m + 1) := by rw [pow_succ, mul_comm]
      rw [hpow] at haux
      calc (2 * r) * (∑ i ∈ Finset.Icc 1 (m + 1), q₀ ^ i)
          = q₀ * q₀ ^ (m + 1) - q₀ * 1 := by rw [mul_one, ← haux, Nat.add_sub_cancel]
        _ = q₀ * (q₀ ^ (m + 1) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
    rw [hlam, hv]
    symm
    calc (q₀ ^ m * r) * (2 * ∑ i ∈ Finset.Icc 1 (m + 1), q₀ ^ i)
        = q₀ ^ m * ((2 * r) * ∑ i ∈ Finset.Icc 1 (m + 1), q₀ ^ i) := by ring
      _ = q₀ ^ m * (q₀ * (q₀ ^ (m + 1) - 1)) := by rw [hgeom]
      _ = (q₀ ^ m * q₀) * (q₀ ^ (m + 1) - 1) := by ring
      _ = q₀ ^ (m + 1) * (q₀ ^ (m + 1) - 1) := by rw [← pow_succ]

end Parameters

/-! ### 2. `{±1}`-Incidence Matrix of a Symmetric BIBD and Whiteman's Gram Identity -/

section PmOneMatrix

/-- In any symmetric `(v, k, l)`-BIBD on `v ≥ 2` points, the block size satisfies `k < v`. -/
theorem IsSymmetricBIBD.lt_ground_of_two_le {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) :
    k < v := by
  classical
  have hle : k ≤ v := (hB.isTDesign.le_of_isTDesign hv).2
  by_contra hnotlt
  have hkv : k = v := by omega
  have hcardB : 1 < #B := by rw [hB.card_blocks]; omega
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hne⟩ := one_lt_card.mp hcardB
  have h₁ : β₁ = Finset.univ := eq_univ_of_card β₁
    (by rw [hB.isBIBD.card_block hβ₁, hkv, hB.isBIBD.card_ground])
  have h₂ : β₂ = Finset.univ := eq_univ_of_card β₂
    (by rw [hB.isBIBD.card_block hβ₂, hkv, hB.isBIBD.card_ground])
  exact hne (h₁.trans h₂.symm)

/-- The `v × v` `{±1}`-incidence matrix of a block family `B : Finset (Finset V)` indexed by
equivalences `eV : Fin v ≃ V` (columns = points) and `eB : Fin v ≃ B` (rows = blocks), with entry
`+1` when `eV j ∈ (eB i).1` and `-1` otherwise. -/
def sbibdPmOneMatrix {V : Type*} [DecidableEq V] {v : ℕ} (eV : Fin v ≃ V)
    {B : Finset (Finset V)} (eB : Fin v ≃ B) : Matrix (Fin v) (Fin v) ℤ :=
  Matrix.of fun i j ↦ if eV j ∈ (eB i).val then 1 else -1

/-- Definitional unfolding of `Finset.sbibdPmOneMatrix`. -/
theorem sbibdPmOneMatrix_def {V : Type*} [DecidableEq V] {v : ℕ} (eV : Fin v ≃ V)
    {B : Finset (Finset V)} (eB : Fin v ≃ B) :
    sbibdPmOneMatrix eV eB = Matrix.of fun i j ↦ if eV j ∈ (eB i).val then 1 else -1 := by rfl

/-- Entrywise evaluation of `Finset.sbibdPmOneMatrix`. -/
@[simp, grind =]
theorem sbibdPmOneMatrix_apply {V : Type*} [DecidableEq V] {v : ℕ} (eV : Fin v ≃ V)
    {B : Finset (Finset V)} (eB : Fin v ≃ B) (i j : Fin v) :
    sbibdPmOneMatrix eV eB i j = if eV j ∈ (eB i).val then 1 else -1 := by rfl

/-- Every entry of `Finset.sbibdPmOneMatrix eV eB` is either `1` or `-1`. -/
theorem sbibdPmOneMatrix_entry_eq_one_or_neg_one {V : Type*} [DecidableEq V] {v : ℕ}
    (eV : Fin v ≃ V) {B : Finset (Finset V)} (eB : Fin v ≃ B) (i j : Fin v) :
    sbibdPmOneMatrix eV eB i j = 1 ∨ sbibdPmOneMatrix eV eB i j = -1 := by
  rw [sbibdPmOneMatrix_apply]
  split_ifs <;> simp

private lemma pmOne_mul_pmOne (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℤ) else -1) * (if Q then (1 : ℤ) else -1) =
      4 * (if P ∧ Q then (1 : ℤ) else 0) - 2 * (if P then (1 : ℤ) else 0) -
        2 * (if Q then (1 : ℤ) else 0) + 1 := by
  split_ifs <;> simp_all

private lemma sum_univ_boole_mem {V : Type*} [Fintype V] [DecidableEq V] (γ : Finset V) :
    (∑ p : V, if p ∈ γ then (1 : ℤ) else 0) = (#γ : ℤ) := by
  rw [sum_boole]
  congr 2
  ext p
  simp

/-- **Row Gram identity for the `{±1}`-incidence matrix of a symmetric BIBD**: for any symmetric
`(v, k, l)`-BIBD `B` and equivalences `eV : Fin v ≃ V`, `eB : Fin v ≃ B`, setting
`S = sbibdPmOneMatrix eV eB` yields
`S * Sᵀ = 4(k - l) • 1 + (v - 4k + 4l) • J`. -/
theorem IsSymmetricBIBD.sbibdPmOneMatrix_mul_transpose_self {V : Type*} [Fintype V]
    [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l)
    (eV : Fin v ≃ V) (eB : Fin v ≃ B) :
    sbibdPmOneMatrix eV eB * (sbibdPmOneMatrix eV eB)ᵀ =
      (4 * ((k : ℤ) - (l : ℤ))) • (1 : Matrix (Fin v) (Fin v) ℤ) +
        ((v : ℤ) - 4 * (k : ℤ) + 4 * (l : ℤ)) • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext i₁ i₂
  have hsum : (sbibdPmOneMatrix eV eB * (sbibdPmOneMatrix eV eB)ᵀ) i₁ i₂ =
      ∑ p : V, (if p ∈ (eB i₁).val then (1 : ℤ) else -1) *
        (if p ∈ (eB i₂).val then (1 : ℤ) else -1) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, sbibdPmOneMatrix_apply]
    exact Equiv.sum_comp eV fun p ↦
      (if p ∈ (eB i₁).val then (1 : ℤ) else -1) * (if p ∈ (eB i₂).val then (1 : ℤ) else -1)
  rw [hsum, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    have hsq : ∀ p : V,
        (if p ∈ (eB i₁).val then (1 : ℤ) else -1) * (if p ∈ (eB i₁).val then (1 : ℤ) else -1) =
            1 := by
      intro p
      split_ifs <;> rfl
    simp only [hsq, sum_const, card_univ, hB.isBIBD.card_ground, nsmul_eq_mul, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul, mul_one]
    ring
  · have hv2 : 2 ≤ v := by
      have hne_val : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hi
      have h₁ := i₁.isLt
      have h₂ := i₂.isLt
      omega
    have hkv : k < v := hB.lt_ground_of_two_le hv2
    have hβne : (eB i₁).val ≠ (eB i₂).val := Subtype.coe_ne_coe.mpr (eB.injective.ne hi)
    have hpt : ∀ p : V,
        (if p ∈ (eB i₁).val then (1 : ℤ) else -1) * (if p ∈ (eB i₂).val then (1 : ℤ) else -1) =
          4 * (if p ∈ (eB i₁).val ∩ (eB i₂).val then (1 : ℤ) else 0) -
            2 * (if p ∈ (eB i₁).val then (1 : ℤ) else 0) -
              2 * (if p ∈ (eB i₂).val then (1 : ℤ) else 0) + 1 := by
      intro p
      simpa only [mem_inter] using pmOne_mul_pmOne (p ∈ (eB i₁).val) (p ∈ (eB i₂).val)
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_univ_boole_mem, sum_const,
      card_univ, nsmul_eq_mul, hB.card_inter_eq hkv (eB i₁).property (eB i₂).property hβne,
      hB.isBIBD.card_block (eB i₁).property, hB.isBIBD.card_block
          (eB i₂).property, hB.isBIBD.card_ground,
      Matrix.one_apply_ne hi, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
    ring

/-- **Column Gram identity for the `{±1}`-incidence matrix of a symmetric BIBD**: for any symmetric
`(v, k, l)`-BIBD `B` and equivalences `eV : Fin v ≃ V`, `eB : Fin v ≃ B`, setting
`S = sbibdPmOneMatrix eV eB` yields
`Sᵀ * S = 4(k - l) • 1 + (v - 4k + 4l) • J`. -/
theorem IsSymmetricBIBD.transpose_sbibdPmOneMatrix_mul_self {V : Type*} [Fintype V]
    [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l)
    (eV : Fin v ≃ V) (eB : Fin v ≃ B) :
    (sbibdPmOneMatrix eV eB)ᵀ * sbibdPmOneMatrix eV eB =
      (4 * ((k : ℤ) - (l : ℤ))) • (1 : Matrix (Fin v) (Fin v) ℤ) +
        ((v : ℤ) - 4 * (k : ℤ) + 4 * (l : ℤ)) • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext j₁ j₂
  have hsum : ((sbibdPmOneMatrix eV eB)ᵀ * sbibdPmOneMatrix eV eB) j₁ j₂ =
      ∑ β ∈ B, (if eV j₁ ∈ β then (1 : ℤ) else -1) * (if eV j₂ ∈ β then (1 : ℤ) else -1) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, sbibdPmOneMatrix_apply]
    rw [Equiv.sum_comp eB fun β : B ↦
      (if eV j₁ ∈ β.val then (1 : ℤ) else -1) * (if eV j₂ ∈ β.val then (1 : ℤ) else -1)]
    rw [univ_eq_attach]
    exact sum_attach B fun β ↦
      (if eV j₁ ∈ β then (1 : ℤ) else -1) * (if eV j₂ ∈ β then (1 : ℤ) else -1)
  rw [hsum, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    have hsq : ∀ β : Finset V,
        (if eV j₁ ∈ β then (1 : ℤ) else -1) * (if eV j₁ ∈ β then (1 : ℤ) else -1) = 1 := by
      intro β
      split_ifs <;> rfl
    simp only [hsq, sum_const, hB.card_blocks, nsmul_eq_mul, Matrix.one_apply_eq, Matrix.of_apply,
      smul_eq_mul, mul_one]
    ring
  · have hv2 : 2 ≤ v := by
      have hne_val : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hj
      have h₁ := j₁.isLt
      have h₂ := j₂.isLt
      omega
    have hpne : eV j₁ ≠ eV j₂ := eV.injective.ne hj
    have hpt : ∀ β : Finset V,
        (if eV j₁ ∈ β then (1 : ℤ) else -1) * (if eV j₂ ∈ β then (1 : ℤ) else -1) =
          4 * (if eV j₁ ∈ β ∧ eV j₂ ∈ β then (1 : ℤ) else 0) -
            2 * (if eV j₁ ∈ β then (1 : ℤ) else 0) -
              2 * (if eV j₂ ∈ β then (1 : ℤ) else 0) + 1 :=
      fun β ↦ pmOne_mul_pmOne (eV j₁ ∈ β) (eV j₂ ∈ β)
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      nsmul_eq_mul, hB.isBIBD.card_filter_pair_eq hpne, hB.card_filter_mem_eq hv2,
      hB.card_blocks, Matrix.one_apply_ne hj, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero,
      zero_add]
    ring

/-- **Whiteman's Gram identity (`h = 2` specialization, Whiteman 1990)**: for `2 ≤ q` and any
symmetric `(1 + 2q + 2q^2, q^2, q(q - 1) / 2)`-BIBD `B`, the `{±1}`-incidence matrix
`S = sbibdPmOneMatrix eV eB` satisfies
`S * Sᵀ = ((1 + 2q + 2q^2) - 1) • 1 + J`. -/
theorem IsSymmetricBIBD.sbibdPmOneMatrix_mul_transpose_whiteman {V : Type*} [Fintype V]
    [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (1 + 2 * q + 2 * q ^ 2) (q ^ 2) (q * (q - 1) / 2))
    (eV : Fin (1 + 2 * q + 2 * q ^ 2) ≃ V) (eB : Fin (1 + 2 * q + 2 * q ^ 2) ≃ B) :
    sbibdPmOneMatrix eV eB * (sbibdPmOneMatrix eV eB)ᵀ =
      ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 + Matrix.of fun _ _ ↦ 1 := by
  rw [hB.sbibdPmOneMatrix_mul_transpose_self eV eB]
  have hdvd : 2 ∣ q * (q - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self q)
  have hlam : 2 * ((q * (q - 1) / 2 : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
    have hnat : 2 * (q * (q - 1) / 2) = q * (q - 1) := Nat.mul_div_cancel' hdvd
    have hcast : (2 : ℤ) * ((q * (q - 1) / 2 : ℕ) : ℤ) = ((q * (q - 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hq), Nat.cast_one] at hcast
  have hc1 : 4 * (((q ^ 2 : ℕ) : ℤ) - ((q * (q - 1) / 2 : ℕ) : ℤ)) =
      (1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1 := by
    rw [Nat.cast_pow]
    linear_combination -2 * hlam
  have hc2 : ((1 + 2 * q + 2 * q ^ 2 : ℕ) : ℤ) - 4 * ((q ^ 2 : ℕ) : ℤ) +
      4 * ((q * (q - 1) / 2 : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow]
    linear_combination 2 * hlam
  rw [hc1, hc2, one_smul]

/-- Existential `{±1}` Gram matrix realization for any symmetric
`(1 + 2q + 2q^2, q^2, q(q - 1) / 2)`-BIBD (`2 ≤ q`, Whiteman 1990). -/
theorem IsSymmetricBIBD.exists_whiteman_gram_matrix {V : Type*} [Fintype V] {q : ℕ} (hq : 2 ≤ q)
    {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (1 + 2 * q + 2 * q ^ 2) (q ^ 2) (q * (q - 1) / 2)) :
    ∃ S : Matrix (Fin (1 + 2 * q + 2 * q ^ 2)) (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ,
      (∀ i j, S i j = 1 ∨ S i j = -1) ∧
        S * Sᵀ = ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 + Matrix.of fun _ _ ↦ 1 := by
  classical
  let eV : Fin (1 + 2 * q + 2 * q ^ 2) ≃ V :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hB.isBIBD.card_ground])
  let eB : Fin (1 + 2 * q + 2 * q ^ 2) ≃ B :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hB.card_blocks])
  exact ⟨sbibdPmOneMatrix eV eB, sbibdPmOneMatrix_entry_eq_one_or_neg_one eV eB,
    hB.sbibdPmOneMatrix_mul_transpose_whiteman hq eV eB⟩

end PmOneMatrix

/-! ### 3. Small-Order Realizations and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

private lemma exists_fin_of_zmod {v v' k l : ℕ} [NeZero v] (hv : v' = v)
    {B : Finset (Finset (ZMod v))} (hB : B.IsSymmetricBIBD v k l) :
    ∃ B' : Finset (Finset (Fin v')), B'.IsSymmetricBIBD v' k l := by
  subst v'
  let e : ZMod v ≃ Fin v := (ZMod.finEquiv v).toEquiv.symm
  exact ⟨B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    (Equiv.isSymmetricBIBD_map_iff e).mpr hB⟩

/-- Brouwer base case `(q, h) = (3, 1)`: a symmetric `(7, 3, 1)`-BIBD exists on
`Fin (brouwerNumPoints 3 1)` via the Paley `(7, 3, 1)` difference set `{1, 2, 4} ⊆ ZMod 7`. -/
theorem exists_isSymmetricBIBD_brouwer_three_one :
    ∃ B : Finset (Finset (Fin (brouwerNumPoints 3 1))),
      B.IsSymmetricBIBD (brouwerNumPoints 3 1) (3 ^ 1) (brouwerLambda 3 1) := by
  rw [pow_one, brouwerLambda_one]
  exact exists_fin_of_zmod (by simp) isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet

private lemma isDifferenceSet_paleyEleven :
    ({1, 3, 4, 5, 9} : Finset (ZMod 11)).IsDifferenceSet 11 5 2 := by
  rw [isDifferenceSet_iff, ZMod.card 11]
  decide

/-- Brouwer base case `(q, h) = (5, 1)`: a symmetric `(11, 5, 2)`-BIBD exists on
`Fin (brouwerNumPoints 5 1)` via the Paley `(11, 5, 2)` quadratic residue difference set
`{1, 3, 4, 5, 9} ⊆ ZMod 11`. -/
theorem exists_isSymmetricBIBD_brouwer_five_one :
    ∃ B : Finset (Finset (Fin (brouwerNumPoints 5 1))),
      B.IsSymmetricBIBD (brouwerNumPoints 5 1) (5 ^ 1) (brouwerLambda 5 1) := by
  rw [pow_one, brouwerLambda_one]
  exact exists_fin_of_zmod (by simp)
    (isDifferenceSet_paleyEleven.isSymmetricBIBD_differenceSetDevelopment (by decide) (by decide))

/-- Accidental even-base realization at `(q, h) = (2, 2)`: although `q = 2` fails at `h = 1`, at
`h = 2` the parameters `(13, 4, 1)` are realized by the projective plane `PG(2, 3)` via Singer's
`(13, 4, 1)` difference set `{0, 1, 4, 6} ⊆ ZMod 13`. -/
theorem exists_isSymmetricBIBD_brouwer_two_two :
    ∃ B : Finset (Finset (Fin (brouwerNumPoints 2 2))),
      B.IsSymmetricBIBD (brouwerNumPoints 2 2) (2 ^ 2) (brouwerLambda 2 2) := by
  rw [show 2 ^ 2 = 4 by rfl, brouwerLambda_two]
  exact exists_fin_of_zmod (by simp)
    (isDifferenceSet_zero_one_four_six_zmod_thirteen.isSymmetricBIBD_differenceSetDevelopment
      (by decide) (by decide))

/-- Divisibility obstruction on `Fin 5` for block size `2`: for every `l : ℕ`, no symmetric
`(5, 2, l)`-BIBD exists (since `5 * C(2, 2) = l * C(5, 2)` would force `5 = 10 * l`). -/
theorem not_exists_isSymmetricBIBD_five_two (l : ℕ) :
    ¬ ∃ B : Finset (Finset (Fin 5)), B.IsSymmetricBIBD 5 2 l := by
  rintro ⟨B, hB⟩
  have h := hB.isTDesign.card_mul_choose_eq
  rw [hB.card_blocks, show Nat.choose 2 2 = 1 by decide, show Nat.choose 5 2 = 10 by decide] at h
  omega

/-- **Hypothesis sharpness for `Odd q`**: `q = 2` is a prime power (`IsPrimePow 2`) and `h = 1 ≥ 1`,
yet no symmetric `(brouwerNumPoints 2 1, 2 ^ 1, brouwerLambda 2 1)`-BIBD exists. -/
theorem not_exists_isSymmetricBIBD_brouwer_two_one :
    IsPrimePow 2 ∧
      ¬ ∃ B : Finset (Finset (Fin (brouwerNumPoints 2 1))),
          B.IsSymmetricBIBD (brouwerNumPoints 2 1) (2 ^ 1) (brouwerLambda 2 1) := by
  refine ⟨Nat.prime_two.isPrimePow, ?_⟩
  rw [brouwerNumPoints_one, pow_one]
  exact not_exists_isSymmetricBIBD_five_two (brouwerLambda 2 1)

/-- **Hypothesis sharpness for `IsPrimePow q`**: `q = 1` is odd (`Odd 1`) and `h = 1 ≥ 1`, yet no
symmetric `(brouwerNumPoints 1 1, 1 ^ 1, brouwerLambda 1 1)`-BIBD exists. -/
theorem not_exists_isSymmetricBIBD_brouwer_one_one :
    Odd 1 ∧
      ¬ ∃ B : Finset (Finset (Fin (brouwerNumPoints 1 1))),
          B.IsSymmetricBIBD (brouwerNumPoints 1 1) (1 ^ 1) (brouwerLambda 1 1) := by
  refine ⟨odd_one, ?_⟩
  rintro ⟨B, hB⟩
  have hpos := hB.isBIBD.pos
  rw [brouwerLambda_one] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- **Hypothesis sharpness for `1 ≤ h`**: at `h = 0`, for every `q : ℕ` (in particular every odd
prime power `q`), no symmetric `(brouwerNumPoints q 0, q ^ 0, brouwerLambda q 0)`-BIBD exists. -/
theorem not_exists_isSymmetricBIBD_brouwer_zero (q : ℕ) :
    ¬ ∃ B : Finset (Finset (Fin (brouwerNumPoints q 0))),
        B.IsSymmetricBIBD (brouwerNumPoints q 0) (q ^ 0) (brouwerLambda q 0) := by
  rintro ⟨B, hB⟩
  have hpos := hB.isBIBD.pos
  rw [brouwerLambda_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

end BaseCasesAndSharpness

/-! ### 4. Brouwer's Symmetric Design Theorem and Whiteman Corollaries -/

section BrouwerTheorem

private theorem two_le_of_ne_proj {F : Type*} [Field F] {h : ℕ}
    {x₁ x₂ : Projectivization F (Fin h → F)} (hne : x₁ ≠ x₂) : 2 ≤ h := by
  by_contra hlt
  have h1 : h = 0 ∨ h = 1 := by omega
  rcases h1 with rfl | rfl
  · exact x₁.rep_ne_zero (Subsingleton.elim _ _)
  · have h10 : x₁.rep 0 ≠ 0 :=
      fun h0 ↦ x₁.rep_ne_zero (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    have hsmul : (x₂.rep 0 * (x₁.rep 0)⁻¹) • x₁.rep = x₂.rep := by
      funext i
      rw [Fin.eq_zero i]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ h10, mul_one]
    apply hne.symm
    rw [← Projectivization.mk_rep x₂, ← Projectivization.mk_rep x₁, Projectivization.mk_eq_mk_iff']
    exact ⟨x₂.rep 0 * (x₁.rep 0)⁻¹, hsmul⟩

private theorem projectiveBGW_isFieldBGW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 1 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    [DecidableEq (Projectivization F (Fin h → F))] :
    PaperLib.Matrix.IsFieldBGW (PaperLib.Matrix.projectiveBGW F h) h where
  one_le_h := hh
  card_mul := PaperLib.Matrix.card_projectivization_fin_mul F h
  row_ne_zero := PaperLib.Matrix.card_filter_projectiveBGW_ne_zero hh
  col_ne_zero := PaperLib.Matrix.card_filter_projectiveBGW_col_ne_zero hh
  pair_zero_ne hne := PaperLib.Matrix.card_filter_projectiveBGW_zero_ne (two_le_of_ne_proj hne) hne
  pair_ne_zero hne :=
    PaperLib.Matrix.card_filter_projectiveBGW_ne_zero_zero (two_le_of_ne_proj hne) hne
  pair_ratio hne g := PaperLib.Matrix.card_filter_projectiveBGW_ratio (two_le_of_ne_proj hne) hne g

/-- **Brouwer's Infinite Family of Symmetric Designs** (Brouwer 1983; Beth, Jungnickel, and Lenz
1999; Ionin and Shrikhande 2006): for every odd prime power `q`, every positive integer `h ≥ 1`,
and every finite type `V` of cardinality `brouwerNumPoints q h = 1 + 2(q + q^2 + ⋯ + q^h)`, there
exists a symmetric `(brouwerNumPoints q h, q ^ h, (q ^ h - q ^ (h - 1)) / 2)`-BIBD on `V`. -/
theorem exists_isSymmetricBIBD_brouwer {V : Type*} [Fintype V] {q h : ℕ}
    (hq : IsPrimePow q) (hodd : Odd q) (hh : 1 ≤ h)
    (hcard : Fintype.card V = brouwerNumPoints q h) :
    ∃ B : Finset (Finset V),
      B.IsSymmetricBIBD (brouwerNumPoints q h) (q ^ h) (brouwerLambda q h) := by
  have hbase := PaperLib.Finset.exists_isSymmetricBIBD_paleyHadamard hq hodd
  rw [isPrimePow_def] at hq
  obtain ⟨p, k, hp_prime, hk_pos, hpk⟩ := hq
  have hp : Nat.Prime p := Nat.prime_iff.mpr hp_prime
  have : Fact p.Prime := ⟨hp⟩
  classical
  let F := GaloisField p k
  have : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk_pos.ne', hpk]
  have : Finite (Projectivization F (Fin h → F)) := Quotient.finite _
  have : Fintype (Projectivization F (Fin h → F)) := Fintype.ofFinite _
  have hW : PaperLib.Matrix.IsFieldBGW (PaperLib.Matrix.projectiveBGW F h) h :=
    projectiveBGW_isFieldBGW hh
  rw [brouwerNumPoints_def, brouwerLambda_def, ← hFcard]
  exact PaperLib.Finset.exists_isSymmetricBIBD_of_isFieldBGW (F := F) (hFcard.symm ▸ hodd) hW
    (hFcard.symm ▸ hbase) (by rw [hcard, brouwerNumPoints_def, hFcard])

/-- Specialization of Brouwer's symmetric design theorem to `Fin (brouwerNumPoints q h)`. -/
theorem exists_isSymmetricBIBD_brouwer_fin {q h : ℕ}
    (hq : IsPrimePow q) (hodd : Odd q) (hh : 1 ≤ h) :
    ∃ B : Finset (Finset (Fin (brouwerNumPoints q h))),
      B.IsSymmetricBIBD (brouwerNumPoints q h) (q ^ h) (brouwerLambda q h) :=
  exists_isSymmetricBIBD_brouwer hq hodd hh (Fintype.card_fin _)

/-- **Whiteman's symmetric `(1 + 2q + 2q^2, q^2, q(q - 1) / 2)`-BIBD family** (`h = 2` case of
Brouwer's theorem; Brouwer 1983, Whiteman 1990): for every odd prime power `q` and every finite
type `V` of cardinality `1 + 2q + 2q^2`, there exists a symmetric
`(1 + 2q + 2q^2, q^2, q(q - 1) / 2)`-BIBD on `V`. -/
theorem exists_isSymmetricBIBD_whiteman {V : Type*} [Fintype V] {q : ℕ}
    (hq : IsPrimePow q) (hodd : Odd q)
    (hcard : Fintype.card V = 1 + 2 * q + 2 * q ^ 2) :
    ∃ B : Finset (Finset V),
      B.IsSymmetricBIBD (1 + 2 * q + 2 * q ^ 2) (q ^ 2) (q * (q - 1) / 2) := by
  rw [← brouwerNumPoints_two, ← brouwerLambda_two]
  exact exists_isSymmetricBIBD_brouwer hq hodd (by decide : 1 ≤ 2)
    (by rwa [brouwerNumPoints_two])

/-- **Whiteman's `{±1}` Gram matrix existence for odd prime powers** (Whiteman 1990): for every odd
prime power `q`, there exists a `(1 + 2q + 2q^2) × (1 + 2q + 2q^2)` `{±1}`-matrix `S` satisfying
`S * Sᵀ = ((1 + 2q + 2q^2) - 1) • 1 + J`. -/
theorem exists_whiteman_gram_matrix_of_odd_prime_pow {q : ℕ}
    (hq : IsPrimePow q) (hodd : Odd q) :
    ∃ S : Matrix (Fin (1 + 2 * q + 2 * q ^ 2)) (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ,
      (∀ i j, S i j = 1 ∨ S i j = -1) ∧
        S * Sᵀ = ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 + Matrix.of fun _ _ ↦ 1 := by
  obtain ⟨B, hB⟩ := exists_isSymmetricBIBD_whiteman
    (V := Fin (1 + 2 * q + 2 * q ^ 2)) hq hodd (Fintype.card_fin _)
  exact hB.exists_whiteman_gram_matrix hq.two_le

end BrouwerTheorem

end Finset
