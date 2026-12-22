module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Field.ZMod

/-!
# Generalized Hadamard Matrices over Finite Groups

This module formalizes generalized Hadamard matrices $GH(q, \lambda)$ over a finite multiplicative
or additive group $G$ of order $q$, following Horadam (2007, Definition 4.32) and Drake (1979).

A square matrix `H : Matrix ι ι G` over a finite group `(G, *)` is a **generalized Hadamard matrix**
with parameters `(q, lam)` (`Matrix.IsGeneralizedHadamard H q lam`) when `Fintype.card G = q`,
`Fintype.card ι = q * lam`, and for all distinct row indices `i₁ ≠ i₂`, every group element
`g : G` occurs exactly `lam` times as the ratio `H i₁ j * (H i₂ j)⁻¹` (equivalently in additive
groups via `Multiplicative`, `H i₁ j - H i₂ j`).

The main structural application to coding theory is the constant-weight code construction from
all group shifts of the rows of `H`: translating each row by `G` yields `q * (q * lam) = q^2 * lam`
codewords of length `q * lam` over `G` whose pairwise Hamming distances are either `q * lam` (same
row, distinct shifts) or `(q - 1) * lam` (distinct rows, arbitrary shifts), hence always at least
`(q - 1) * lam` (cf. `N_H(M, (q - 1) * lam) ≤ q * lam` for `M ≤ q^2 * lam`).

## Main declarations

* `Matrix.IsGeneralizedHadamard`: predicate asserting that `H : Matrix ι ι G` is a generalized
  Hadamard matrix `GH(q, lam)` over `[Group G] [Fintype G] [DecidableEq G]`.
* `Matrix.isGeneralizedHadamard_def`, `Matrix.isGeneralizedHadamard_iff`: definitional
  expansion and equivalence characterization.
* `Matrix.IsGeneralizedHadamard.card_index_eq`, `Matrix.IsGeneralizedHadamard.card_group_eq`,
  `Matrix.IsGeneralizedHadamard.count_mul_inv_eq`: basic parameter and row-difference count API.
* `Matrix.IsGeneralizedHadamard.count_mul_eq_same_mul`: shifted-row equality count for distinct rows
  (`g₁ * H i₁ j = g₂ * H i₂ j` holds at exactly `lam` columns).
* `Matrix.IsGeneralizedHadamard.hammingDist_const_mul_row`: exact Hamming distance between shifted
  rows (`q * lam` for same row and distinct shifts, `(q - 1) * lam` for distinct rows).
* `Matrix.IsGeneralizedHadamard.ge_hammingDist_const_mul_row`: lower bound
  `(q - 1) * lam ≤ hammingDist (fun j ↦ g₁ * H i₁ j) (fun j ↦ g₂ * H i₂ j)` for distinct
  `(i₁, g₁) ≠ (i₂, g₂)`.
* `Matrix.isGeneralizedHadamard_fieldMul`, `Matrix.isGeneralizedHadamard_zmod_three`, and
  `Matrix.not_isGeneralizedHadamard_const_one`: generalized Hadamard matrix `GH(q, 1)` from
  the multiplication table `(x, y) ↦ x * y` of a finite field `F` (together with an explicit
  `ZMod 3` witness) and a negative constant-matrix witness.

## References

* Anamika Singh, Abhay Kumar Singh, Eitan Yaakobi, *Function-Correcting Codes for b-Symbol Read
  Channels*, arXiv:2503.12894 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-- A square matrix `H : Matrix ι ι G` over a finite group `(G, *)` is a **generalized Hadamard
matrix** $GH(q, \lambda)$ when `Fintype.card G = q`, `Fintype.card ι = q * lam`, and for any
distinct rows `i₁ ≠ i₂` and every `g : G`, the row-wise quotient `H i₁ j * (H i₂ j)⁻¹ = g`
occurs at exactly `lam` columns `j : ι`. -/
def IsGeneralizedHadamard {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    (H : Matrix ι ι G) (q lam : ℕ) : Prop :=
  Fintype.card G = q ∧
    Fintype.card ι = q * lam ∧
      ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → ∀ g : G,
        (Finset.univ.filter fun j : ι ↦ H i₁ j * (H i₂ j)⁻¹ = g).card = lam

section API

variable {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]

/-- Definitional expansion of `Matrix.IsGeneralizedHadamard`. -/
theorem isGeneralizedHadamard_def (H : Matrix ι ι G) (q lam : ℕ) :
    IsGeneralizedHadamard H q lam =
      (Fintype.card G = q ∧
        Fintype.card ι = q * lam ∧
          ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → ∀ g : G,
            (Finset.univ.filter fun j : ι ↦ H i₁ j * (H i₂ j)⁻¹ = g).card = lam) :=
  rfl

/-- Equivalence characterization of `Matrix.IsGeneralizedHadamard`. -/
@[simp, grind =]
theorem isGeneralizedHadamard_iff {H : Matrix ι ι G} {q lam : ℕ} :
    IsGeneralizedHadamard H q lam ↔
      Fintype.card G = q ∧
        Fintype.card ι = q * lam ∧
          ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → ∀ g : G,
            (Finset.univ.filter fun j : ι ↦ H i₁ j * (H i₂ j)⁻¹ = g).card = lam :=
  Iff.rfl

/-- Parameter identity `Fintype.card G = q` for a generalized Hadamard matrix `GH(q, lam)`. -/
theorem IsGeneralizedHadamard.card_group_eq {H : Matrix ι ι G} {q lam : ℕ}
    (hH : IsGeneralizedHadamard H q lam) : Fintype.card G = q :=
  hH.1

/-- Order identity `Fintype.card ι = q * lam` for a generalized Hadamard matrix `GH(q, lam)`. -/
theorem IsGeneralizedHadamard.card_index_eq {H : Matrix ι ι G} {q lam : ℕ}
    (hH : IsGeneralizedHadamard H q lam) : Fintype.card ι = q * lam :=
  hH.2.1

/-- Row-quotient multiplicity property of a generalized Hadamard matrix `GH(q, lam)`. -/
theorem IsGeneralizedHadamard.count_mul_inv_eq {H : Matrix ι ι G} {q lam : ℕ}
    (hH : IsGeneralizedHadamard H q lam) {i₁ i₂ : ι} (hi : i₁ ≠ i₂) (g : G) :
    (Finset.univ.filter fun j : ι ↦ H i₁ j * (H i₂ j)⁻¹ = g).card = lam :=
  hH.2.2 hi g

/-- For distinct rows `i₁ ≠ i₂` and arbitrary shifts `g₁, g₂ : G`, the shifted rows
`j ↦ g₁ * H i₁ j` and `j ↦ g₂ * H i₂ j` agree in exactly `lam` coordinates. -/
theorem IsGeneralizedHadamard.count_mul_eq_same_mul {H : Matrix ι ι G} {q lam : ℕ}
    (hH : IsGeneralizedHadamard H q lam) {i₁ i₂ : ι} (hi : i₁ ≠ i₂) (g₁ g₂ : G) :
    (Finset.univ.filter fun j : ι ↦ g₁ * H i₁ j = g₂ * H i₂ j).card = lam := by
  have hfilter :
      (Finset.univ.filter fun j : ι ↦ g₁ * H i₁ j = g₂ * H i₂ j) =
        Finset.univ.filter fun j : ι ↦ H i₁ j * (H i₂ j)⁻¹ = g₁⁻¹ * g₂ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      calc H i₁ j * (H i₂ j)⁻¹ = (g₁⁻¹ * (g₁ * H i₁ j)) * (H i₂ j)⁻¹ := by
            rw [inv_mul_cancel_left]
        _ = (g₁⁻¹ * (g₂ * H i₂ j)) * (H i₂ j)⁻¹ := by rw [hj]
        _ = g₁⁻¹ * g₂ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    · intro hj
      calc g₁ * H i₁ j = g₁ * (H i₁ j * ((H i₂ j)⁻¹ * H i₂ j)) := by
            rw [inv_mul_cancel, mul_one]
        _ = g₁ * ((H i₁ j * (H i₂ j)⁻¹) * H i₂ j) := by rw [← mul_assoc (H i₁ j)]
        _ = g₁ * ((g₁⁻¹ * g₂) * H i₂ j) := by rw [hj]
        _ = g₂ * H i₂ j := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hfilter]
  exact hH.count_mul_inv_eq hi (g₁⁻¹ * g₂)

/-- Exact Hamming distance between two left-shifted rows `fun j ↦ g₁ * H i₁ j` and
`fun j ↦ g₂ * H i₂ j` of a generalized Hadamard matrix `GH(q, lam)`:
* `0` if `i₁ = i₂` and `g₁ = g₂`;
* `q * lam` if `i₁ = i₂` and `g₁ ≠ g₂`;
* `(q - 1) * lam` if `i₁ ≠ i₂`. -/
theorem IsGeneralizedHadamard.hammingDist_const_mul_row [DecidableEq ι]
    {H : Matrix ι ι G} {q lam : ℕ} (hH : IsGeneralizedHadamard H q lam)
    (i₁ i₂ : ι) (g₁ g₂ : G) :
    hammingDist (fun j ↦ g₁ * H i₁ j) (fun j ↦ g₂ * H i₂ j) =
      if i₁ = i₂ then (if g₁ = g₂ then 0 else q * lam) else (q - 1) * lam := by
  have hq : 1 ≤ q := hH.card_group_eq ▸ Fintype.card_pos
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hg : g₁ = g₂
    · subst hg
      simp
    · simp only [↓reduceIte, hg]
      have hfilt :
          (Finset.univ.filter fun j : ι ↦ g₁ * H i₁ j ≠ g₂ * H i₁ j) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        exact hg (mul_right_cancel h)
      rw [hammingDist, hfilt, Finset.card_univ, hH.card_index_eq]
  · simp only [hi, ↓reduceIte]
    have hsplit :
        (Finset.univ.filter fun j : ι ↦ g₁ * H i₁ j = g₂ * H i₂ j).card +
          (Finset.univ.filter fun j : ι ↦ g₁ * H i₁ j ≠ g₂ * H i₂ j).card = Fintype.card ι := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun j ↦ g₁ * H i₁ j = g₂ * H i₂ j)
    rw [hH.count_mul_eq_same_mul hi g₁ g₂, hH.card_index_eq] at hsplit
    rw [hammingDist, Nat.sub_mul, one_mul]
    have hle : lam ≤ q * lam := Nat.le_mul_of_pos_left lam (by omega)
    omega

/-- Any two distinct pairs `(i₁, g₁) ≠ (i₂, g₂)` give left-shifted rows of `H` at Hamming
distance at least `(q - 1) * lam`. -/
theorem IsGeneralizedHadamard.ge_hammingDist_const_mul_row {H : Matrix ι ι G} {q lam : ℕ}
    (hH : IsGeneralizedHadamard H q lam) {i₁ i₂ : ι} {g₁ g₂ : G}
    (hne : (i₁, g₁) ≠ (i₂, g₂)) :
    (q - 1) * lam ≤ hammingDist (fun j ↦ g₁ * H i₁ j) (fun j ↦ g₂ * H i₂ j) := by
  classical
  rw [hH.hammingDist_const_mul_row]
  split_ifs with hi hg
  · subst hi hg
    exact absurd rfl hne
  · exact Nat.mul_le_mul_right lam (Nat.sub_le q 1)
  · exact le_rfl

/-- The multiplication matrix `(x, y) ↦ Multiplicative.ofAdd (x * y)` over any finite field `F`
of cardinality `q` is a generalized Hadamard matrix `GH(q, 1)`. -/
theorem isGeneralizedHadamard_fieldMul (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsGeneralizedHadamard
      (Matrix.of fun x y : F ↦ Multiplicative.ofAdd (x * y)) (Fintype.card F) 1 := by
  refine ⟨by simp, by simp, fun x₁ x₂ hx g ↦ ?_⟩
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hfilt :
      (Finset.univ.filter fun y : F ↦
          (Matrix.of fun a b : F ↦ Multiplicative.ofAdd (a * b)) x₁ y *
            ((Matrix.of fun a b : F ↦ Multiplicative.ofAdd (a * b)) x₂ y)⁻¹ = g) =
        {Multiplicative.toAdd g / (x₁ - x₂)} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ y)]
    dsimp only [Matrix.of_apply]
    rw [← ofAdd_neg, ← ofAdd_add]
    constructor
    · intro h
      have heq : x₁ * y + -(x₂ * y) = Multiplicative.toAdd g := by
        simpa using congrArg Multiplicative.toAdd h
      rw [← sub_eq_add_neg, ← sub_mul] at heq
      exact eq_div_of_mul_eq hsub (by rw [mul_comm, heq])
    · rintro rfl
      rw [← sub_eq_add_neg, ← sub_mul, mul_div_cancel₀ _ hsub]
      simp
  rw [hfilt, Finset.card_singleton]

/-- Positive witness: `Matrix.of (fun x y : ZMod 3 ↦ Multiplicative.ofAdd (x * y))` is a
generalized Hadamard matrix `GH(3, 1)`. -/
theorem isGeneralizedHadamard_zmod_three :
    IsGeneralizedHadamard
      (Matrix.of fun x y : ZMod 3 ↦ Multiplicative.ofAdd (x * y)) 3 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [ZMod.card] using isGeneralizedHadamard_fieldMul (ZMod 3)

/-- Negative witness: the constant matrix `1 : Matrix (Fin 2) (Fin 2) (Multiplicative (ZMod 2))`
is not a generalized Hadamard matrix `GH(2, 1)`. -/
theorem not_isGeneralizedHadamard_const_one :
    ¬ IsGeneralizedHadamard
      (Matrix.of fun _ _ : Fin 2 ↦ (1 : Multiplicative (ZMod 2))) 2 1 := by
  intro h
  have hc := h.count_mul_inv_eq (i₁ := (0 : Fin 2)) (i₂ := 1) (by decide)
    (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [Matrix.of_apply, inv_one, mul_one] at hc
  have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  rw [Finset.filter_eq_empty_iff.mpr (fun _ _ ↦ hne), Finset.card_empty] at hc
  omega

end API

end Matrix
