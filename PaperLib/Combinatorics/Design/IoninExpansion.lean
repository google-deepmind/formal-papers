module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Ionin's Bordered BGW Expansion for Symmetric BIBDs

Reusable combinatorial-design infrastructure bridging `(0, 1)`-incidence Gram equations,
balanced generalized weighing matrices over finite fields, and Ionin's bordered expansion
producing infinite families of symmetric balanced incomplete block designs (BIBDs).

## Main declarations

- **Zero-one Gram matrix to symmetric BIBD (`PaperLib.Finset`)**:
  - `PaperLib.Finset.isSymmetricBIBD_of_zeroOne_mul_transpose_eq`: derives a symmetric
    `(v, k, l)`-BIBD from a `(0, 1)`-valued square integer matrix with constant column sum `k` and
    Gram equation `A * Aᵀ = (k - l) • 1 + l • J`.
- **Balanced generalized weighing matrices over finite fields (`PaperLib.Matrix`)**:
  - `PaperLib.Matrix.IsFieldBGW`: predicate for a
    `BGW((q^h - 1)/(q - 1), q^(h - 1), q^(h - 2) * (q - 1))` matrix over a finite field `F` of
    order `q` with multiplicative group `Fˣ`.
  - `PaperLib.Matrix.IsFieldBGW.row_eq_zero_mul`, `PaperLib.Matrix.IsFieldBGW.col_eq_zero_mul`,
    `PaperLib.Matrix.IsFieldBGW.pair_zero_zero_mul`: zero-entry count identities.
- **Ionin's bordered BGW expansion (`PaperLib.Finset`)**:
  - `PaperLib.Finset.exists_isSymmetricBIBD_of_isFieldBGW`: given a finite field `F` of odd order
    `q`, a field BGW matrix `W` of parameter `h ≥ 1`, and a base symmetric
    `(2q + 1, q, (q - 1)/2)`-BIBD, constructs a symmetric
    `(1 + 2 * ∑ i ∈ Icc 1 h, q^i, q^h, (q^h - q^(h - 1)) / 2)`-BIBD.
- **Concrete witnesses**:
  - `PaperLib.Matrix.isFieldBGW_one_unit_zmod_three`,
    `PaperLib.Matrix.not_isFieldBGW_zero_unit_zmod_three`,
    `PaperLib.Finset.exists_isSymmetricBIBD_of_zeroOne_fin_four`,
    `PaperLib.Finset.exists_isSymmetricBIBD_of_isFieldBGW_unit_zmod_three`.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators Finset Matrix

/-! ### Section 1: Zero-one Gram matrix to symmetric BIBD -/

namespace PaperLib.Finset

private theorem injective_cols_of_zeroOne_gram {V : Type*} [Fintype V] [DecidableEq V]
    {k l : ℕ} {A : Matrix V V ℤ} (hlk : l < k)
    (hgram : A * Aᵀ = ((k : ℤ) - (l : ℤ)) • (1 : Matrix V V ℤ) +
      (l : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ)) :
    ∀ j₁ j₂ : V, (∀ i : V, A i j₁ = A i j₂) → j₁ = j₂ := by
  let AQ : Matrix V V ℚ := A.map (Int.castRingHom ℚ)
  have hgramQ : AQ * AQᵀ = ((k : ℚ) - (l : ℚ)) • (1 : Matrix V V ℚ) +
      (l : ℚ) • Matrix.of fun _ _ ↦ (1 : ℚ) := by
    ext i j
    have hcast := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hgram i) j)
    by_cases h : i = j
    · subst h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, mul_one, Int.cast_sum, Int.cast_mul,
        Int.cast_add, Int.cast_sub, Int.cast_natCast] at hcast
      simpa [AQ, Matrix.mul_apply, Matrix.transpose_apply] using hcast
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne h, Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add,
        Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hcast
      simpa [AQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne h] using hcast
  have hinjT : Function.Injective (Matrix.mulVecLin AQᵀ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdot0 : dotProduct (AQᵀ *ᵥ x) (AQᵀ *ᵥ x) = 0 := by
      have hx' : AQᵀ *ᵥ x = 0 := hx; rw [hx', dotProduct_zero]
    have hdot_eq : dotProduct (AQᵀ *ᵥ x) (AQᵀ *ᵥ x) =
        ((k : ℚ) - (l : ℚ)) * ∑ i : V, x i * x i + (l : ℚ) * (∑ i : V, x i) ^ 2 := by
      have hdot1 : dotProduct (AQᵀ *ᵥ x) (AQᵀ *ᵥ x) = dotProduct x ((AQ * AQᵀ) *ᵥ x) := by
        calc dotProduct (AQᵀ *ᵥ x) (AQᵀ *ᵥ x)
            = dotProduct (x ᵥ* AQ) (AQᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
          _ = dotProduct x (AQ *ᵥ (AQᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x AQ (AQᵀ *ᵥ x)).symm
          _ = dotProduct x ((AQ * AQᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      rw [hdot1, hgramQ]
      have hmul : ((((k : ℚ) - (l : ℚ)) • (1 : Matrix V V ℚ) +
          (l : ℚ) • Matrix.of fun _ _ ↦ (1 : ℚ)) *ᵥ x) =
          fun i ↦ ((k : ℚ) - (l : ℚ)) * x i + (l : ℚ) * ∑ j : V, x j := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [Matrix.one_apply_ne' hbi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hmul]
      calc dotProduct x (fun i ↦ ((k : ℚ) - (l : ℚ)) * x i + (l : ℚ) * ∑ j : V, x j)
          = ∑ i : V, ((((k : ℚ) - (l : ℚ)) * (x i * x i)) + (l : ℚ) * (x i * ∑ j : V, x j)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ((k : ℚ) - (l : ℚ)) * ∑ i : V, x i * x i + (l : ℚ) * (∑ i : V, x i) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hkl_pos : (0 : ℚ) < (k : ℚ) - (l : ℚ) := by
      have : (l : ℚ) < (k : ℚ) := by exact_mod_cast hlk
      linarith
    have hsq_nonneg : ∀ i : V, (0 : ℚ) ≤ x i * x i := fun i ↦ mul_self_nonneg (x i)
    have hterm1 : ((k : ℚ) - (l : ℚ)) * ∑ i : V, x i * x i = 0 := by
      have h1 : 0 ≤ ((k : ℚ) - (l : ℚ)) * ∑ i : V, x i * x i :=
        mul_nonneg (le_of_lt hkl_pos) (Finset.sum_nonneg fun i _ ↦ hsq_nonneg i)
      have h2 : 0 ≤ (l : ℚ) * (∑ i : V, x i) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith [hdot_eq.symm.trans hdot0]
    have hsum_sq0 : ∑ i : V, x i * x i = 0 :=
      (mul_eq_zero.mp hterm1).resolve_left (ne_of_gt hkl_pos)
    funext i
    exact mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hsq_nonneg j).mp hsum_sq0 i (Finset.mem_univ i)
  let e : (V → ℚ) ≃ₗ[ℚ] (V → ℚ) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin AQᵀ) ⟨hinjT,
      LinearMap.injective_iff_surjective.mp hinjT⟩
  let M : Matrix V V ℚ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAM : AQᵀ * M = 1 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v ↦ ?_
    have hv : (AQᵀ * M).mulVecLin v = e (e.symm v) := by
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix']; rfl
    simpa [Matrix.mulVecLin_one] using hv.trans (e.apply_symm_apply v)
  have hMA : Mᵀ * AQ = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hAM
  intro j₁ j₂ hcol
  let w : V → ℚ := Pi.single j₁ 1 - Pi.single j₂ 1
  have hAw : AQ *ᵥ w = 0 := by
    funext i
    simp only [w, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, AQ, Matrix.map_apply, Int.coe_castRingHom]
    rw [hcol i, sub_self]
  have hw0 : w = 0 := by
    calc w = (1 : Matrix V V ℚ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (Mᵀ * AQ) *ᵥ w := by rw [hMA]
      _ = Mᵀ *ᵥ (AQ *ᵥ w) := (Matrix.mulVec_mulVec w Mᵀ AQ).symm
      _ = 0 := by rw [hAw, Matrix.mulVec_zero]
  by_contra hne
  have hj := congrFun hw0 j₁
  simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hj

/-- A `(0, 1)`-valued square integer matrix `A` on a `v`-element ground set with constant column
sum `k` and Gram equation `A * Aᵀ = (k - l) • 1 + l • J` (`0 < l < k`) induces a symmetric
`(v, k, l)`-BIBD whose blocks are the supports of the columns of `A`. -/
theorem isSymmetricBIBD_of_zeroOne_mul_transpose_eq {V : Type*} [Fintype V] [DecidableEq V]
    {v k l : ℕ} {A : Matrix V V ℤ} (hv : Fintype.card V = v) (hl : 0 < l) (hlk : l < k)
    (hzo : ∀ i j, A i j = 0 ∨ A i j = 1) (hcol : ∀ j, ∑ i : V, A i j = (k : ℤ))
    (hgram : A * Aᵀ = ((k : ℤ) - (l : ℤ)) • (1 : Matrix V V ℤ) +
      (l : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ)) :
    ∃ B : Finset (Finset V), B.IsSymmetricBIBD v k l := by
  let β : V → Finset V := fun j ↦ Finset.univ.filter fun i ↦ A i j = 1
  have hβ_inj : Function.Injective β := by
    intro j₁ j₂ hβ
    refine injective_cols_of_zeroOne_gram hlk hgram j₁ j₂ fun i ↦ ?_
    have hiff : A i j₁ = 1 ↔ A i j₂ = 1 := by simpa [β] using congrArg (i ∈ ·) hβ
    rcases hzo i j₁ with h1 | h1 <;> rcases hzo i j₂ with h2 | h2
    · rw [h1, h2]
    · exact absurd (hiff.mpr h2) (by omega)
    · exact absurd (hiff.mp h1) (by omega)
    · rw [h1, h2]
  have hβ_card : ∀ j : V, #(β j) = k := by
    intro j
    have hsum : ∑ i : V, A i j = (#(β j) : ℤ) := by
      have hite : ∀ i : V, A i j = if A i j = 1 then (1 : ℤ) else 0 := fun i ↦ by
        rcases hzo i j with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ hite i, Finset.sum_boole]
    exact Int.ofNat.inj (hsum.symm.trans (hcol j))
  refine ⟨Finset.univ.image β, ?_⟩
  rw [Finset.isSymmetricBIBD_iff, Finset.isBIBD_iff]
  refine ⟨⟨hv, hl, ?_, ?_⟩, ?_⟩
  · rintro b hb; rcases Finset.mem_image.mp hb with ⟨j, -, rfl⟩; exact hβ_card j
  · intro T hT
    rcases Finset.card_eq_two.mp hT with ⟨p₁, p₂, hne, rfl⟩
    have hfilt : (Finset.univ.image β).filter ({p₁, p₂} ⊆ ·) =
        (Finset.univ.filter fun j ↦ A p₁ j = 1 ∧ A p₂ j = 1).image β := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hsub⟩
        exact ⟨j, by simpa [β] using And.intro (hsub (by simp)) (hsub (by simp)), rfl⟩
      · rintro ⟨j, ⟨hp₁, hp₂⟩, rfl⟩
        refine ⟨⟨j, rfl⟩, fun x hx ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa [β]
    rw [hfilt, Finset.card_image_of_injective _ hβ_inj]
    have hmul : (A * Aᵀ) p₁ p₂ =
        (#(Finset.univ.filter fun j ↦ A p₁ j = 1 ∧ A p₂ j = 1) : ℤ) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ j : V, A p₁ j * Aᵀ j p₂ =
          if A p₁ j = 1 ∧ A p₂ j = 1 then (1 : ℤ) else 0 := fun j ↦ by
        simp only [Matrix.transpose_apply]
        rcases hzo p₁ j with h1 | h1 <;> rcases hzo p₂ j with h2 | h2 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_boole]
    have hgram_entry : (A * Aᵀ) p₁ p₂ = (l : ℤ) := by
      rw [hgram]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
        Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
    exact Int.ofNat.inj (hmul.symm.trans hgram_entry)
  · rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_univ, hv]

end PaperLib.Finset

/-! ### Section 2: Balanced generalized weighing matrices over finite fields -/

namespace PaperLib.Matrix

/-- A square matrix `W` over a finite field `F` of order `q` is a field balanced generalized
weighing matrix of parameter `h ≥ 1` (a `BGW((q^h - 1)/(q - 1), q^(h - 1), q^(h - 2) * (q - 1))`
over `Fˣ`) if `|P| * (q - 1) = q^h - 1`, every row and column has `q^(h - 1)` nonzero entries,
and for any two distinct rows `x₁ ≠ x₂`, the `(0, ≠ 0)` and `(≠ 0, 0)` patterns as well as each
nonzero ratio `g ∈ Fˣ` occur exactly `q^(h - 2)` times. -/
structure IsFieldBGW {P F : Type*} [Fintype P] [DecidableEq P] [Field F] [Fintype F]
    [DecidableEq F] (W : Matrix P P F) (h : ℕ) : Prop where
  /-- The exponent parameter `h` is at least `1`. -/
  one_le_h : 1 ≤ h
  /-- The matrix order satisfies `|P| * (q - 1) = q^h - 1`. -/
  card_mul : Fintype.card P * (Fintype.card F - 1) = Fintype.card F ^ h - 1
  /-- Every row contains `q^(h - 1)` nonzero entries. -/
  row_ne_zero : ∀ x : P, (Finset.univ.filter fun y ↦ W x y ≠ 0).card = Fintype.card F ^ (h - 1)
  /-- Every column contains `q^(h - 1)` nonzero entries. -/
  col_ne_zero : ∀ y : P, (Finset.univ.filter fun x ↦ W x y ≠ 0).card = Fintype.card F ^ (h - 1)
  /-- Distinct rows have `q^(h - 2)` columns where the first entry is 0 and the second is not. -/
  pair_zero_ne : ∀ {x₁ x₂ : P}, x₁ ≠ x₂ →
    (Finset.univ.filter fun y ↦ W x₁ y = 0 ∧ W x₂ y ≠ 0).card = Fintype.card F ^ (h - 2)
  /-- Distinct rows have `q^(h - 2)` columns where the first entry is nonzero and the second
  is 0. -/
  pair_ne_zero : ∀ {x₁ x₂ : P}, x₁ ≠ x₂ →
    (Finset.univ.filter fun y ↦ W x₁ y ≠ 0 ∧ W x₂ y = 0).card = Fintype.card F ^ (h - 2)
  /-- Distinct rows achieve every nonzero ratio `g : Fˣ` in exactly `q^(h - 2)` columns. -/
  pair_ratio : ∀ {x₁ x₂ : P}, x₁ ≠ x₂ → ∀ g : Fˣ,
    (Finset.univ.filter fun y ↦
      W x₁ y ≠ 0 ∧ W x₂ y ≠ 0 ∧ W x₁ y * (W x₂ y)⁻¹ = (g : F)).card = Fintype.card F ^ (h - 2)

private theorem zero_count_mul_aux {P F : Type*} [Fintype P] [Field F] [Fintype F]
    {h : ℕ} (hh : 1 ≤ h) (hcm : Fintype.card P * (Fintype.card F - 1) = Fintype.card F ^ h - 1)
    {p : P → Prop} [DecidablePred p]
    (hne : (Finset.univ.filter fun z ↦ ¬p z).card = Fintype.card F ^ (h - 1)) :
    (Finset.univ.filter p).card * (Fintype.card F - 1) = Fintype.card F ^ (h - 1) - 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpart : (Finset.univ.filter p).card + (Finset.univ.filter fun z ↦ ¬p z).card =
      Fintype.card P := by
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P)) p
  have hmul : ((Finset.univ.filter p).card + Fintype.card F ^ (h - 1)) * (Fintype.card F - 1) =
      Fintype.card F ^ h - 1 := by
    rw [← hne, hpart, hcm]
  have hpow : Fintype.card F ^ (h - 1) * Fintype.card F = Fintype.card F ^ h := by
    conv_rhs => rw [← Nat.sub_add_cancel hh, pow_succ]
  have hpos : 1 ≤ Fintype.card F ^ (h - 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : Fintype.card F ^ (h - 1) * (Fintype.card F - 1) =
      Fintype.card F ^ h - Fintype.card F ^ (h - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, hpow]
  have hle : Fintype.card F ^ (h - 1) ≤ Fintype.card F ^ h := by
    calc Fintype.card F ^ (h - 1) = Fintype.card F ^ (h - 1) * 1 := (mul_one _).symm
      _ ≤ Fintype.card F ^ (h - 1) * Fintype.card F := Nat.mul_le_mul_left _ (by omega)
      _ = Fintype.card F ^ h := hpow
  rw [add_mul, hsub] at hmul
  omega

/-- Zero-entry count identity for each row of a field BGW matrix. -/
theorem IsFieldBGW.row_eq_zero_mul {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h : ℕ}
    (hW : IsFieldBGW W h) (x : P) :
    (Finset.univ.filter fun y ↦ W x y = 0).card * (Fintype.card F - 1) =
      Fintype.card F ^ (h - 1) - 1 :=
  zero_count_mul_aux hW.one_le_h hW.card_mul (hW.row_ne_zero x)

/-- Zero-entry count identity for each column of a field BGW matrix. -/
theorem IsFieldBGW.col_eq_zero_mul {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h : ℕ}
    (hW : IsFieldBGW W h) (y : P) :
    (Finset.univ.filter fun x ↦ W x y = 0).card * (Fintype.card F - 1) =
      Fintype.card F ^ (h - 1) - 1 :=
  zero_count_mul_aux hW.one_le_h hW.card_mul (hW.col_ne_zero y)

private theorem IsFieldBGW.two_le_of_ne {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h : ℕ}
    (hW : IsFieldBGW W h) {x₁ x₂ : P} (hne : x₁ ≠ x₂) : 2 ≤ h := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hP2 : 2 ≤ Fintype.card P := Fintype.one_lt_card_iff.mpr ⟨x₁, x₂, hne⟩
  by_contra hh
  have hh1 : h = 1 := by have := hW.one_le_h; omega
  have hcm := hW.card_mul
  rw [hh1, pow_one] at hcm
  have hP1 : Fintype.card P = 1 :=
    Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card F - 1 by omega) (by rw [one_mul]; exact hcm)
  omega

/-- Common-zero count identity for any two distinct rows of a field BGW matrix. -/
theorem IsFieldBGW.pair_zero_zero_mul {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h : ℕ}
    (hW : IsFieldBGW W h) {x₁ x₂ : P} (hne : x₁ ≠ x₂) :
    (Finset.univ.filter fun y ↦ W x₁ y = 0 ∧ W x₂ y = 0).card * (Fintype.card F - 1) =
      Fintype.card F ^ (h - 2) - 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hh2 : 2 ≤ h := hW.two_le_of_ne hne
  let S00 := Finset.univ.filter fun y : P ↦ W x₁ y = 0 ∧ W x₂ y = 0
  let S01 := Finset.univ.filter fun y : P ↦ W x₁ y = 0 ∧ W x₂ y ≠ 0
  let S10 := Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0 ∧ W x₂ y = 0
  let S11 := Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0 ∧ W x₂ y ≠ 0
  have hS11_card : S11.card = (Fintype.card F - 1) * Fintype.card F ^ (h - 2) := by
    let fiber : Fˣ → Finset P := fun g ↦
      Finset.univ.filter fun y ↦ W x₁ y ≠ 0 ∧ W x₂ y ≠ 0 ∧ W x₁ y * (W x₂ y)⁻¹ = (g : F)
    have hbi : S11 = Finset.univ.biUnion fiber := by
      ext y
      simp only [S11, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Units.mk0 (W x₁ y * (W x₂ y)⁻¹) (mul_ne_zero h1 (inv_ne_zero h2)), h1, h2, rfl⟩
      · rintro ⟨_, h1, h2, -⟩; exact ⟨h1, h2⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Fˣ)) fiber := by
      intro g₁ _ g₂ _ hne_g
      change Disjoint (fiber g₁) (fiber g₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne_g (Units.ext (hy₁.2.2.symm.trans hy₂.2.2))
    rw [hbi, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun g _ ↦ hW.pair_ratio hne g,
      Finset.sum_const, Finset.card_univ, Fintype.card_units, smul_eq_mul]
  have htot : S00.card + S01.card + S10.card + S11.card = Fintype.card P := by
    have hA := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun y : P ↦ W x₁ y = 0) (fun y ↦ W x₂ y = 0)
    have hB := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0) (fun y ↦ W x₂ y = 0)
    have hC := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
      (fun y ↦ W x₁ y = 0)
    simp only [Finset.filter_filter, Finset.card_univ] at hA hB hC
    change S00.card + S01.card = (Finset.univ.filter fun y : P ↦ W x₁ y = 0).card at hA
    change S10.card + S11.card = (Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0).card at hB
    change (Finset.univ.filter fun y : P ↦ W x₁ y = 0).card +
      (Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0).card = Fintype.card P at hC
    omega
  have hP_eq : S00.card + (Fintype.card F + 1) * Fintype.card F ^ (h - 2) = Fintype.card P := by
    have hS01 : S01.card = Fintype.card F ^ (h - 2) := hW.pair_zero_ne hne
    have hS10 : S10.card = Fintype.card F ^ (h - 2) := hW.pair_ne_zero hne
    rw [hS01, hS10, hS11_card] at htot
    have h1 : Fintype.card F ^ (h - 2) + Fintype.card F ^ (h - 2) +
        (Fintype.card F - 1) * Fintype.card F ^ (h - 2) =
        (Fintype.card F + 1) * Fintype.card F ^ (h - 2) := by
      have : 1 + 1 + (Fintype.card F - 1) = Fintype.card F + 1 := by omega
      calc Fintype.card F ^ (h - 2) + Fintype.card F ^ (h - 2) +
            (Fintype.card F - 1) * Fintype.card F ^ (h - 2)
          = (1 + 1 + (Fintype.card F - 1)) * Fintype.card F ^ (h - 2) := by ring
        _ = (Fintype.card F + 1) * Fintype.card F ^ (h - 2) := by rw [this]
    omega
  have hmul : (S00.card + (Fintype.card F + 1) * Fintype.card F ^ (h - 2)) *
      (Fintype.card F - 1) = Fintype.card F ^ h - 1 := by
    rw [hP_eq, hW.card_mul]
  have hpow2 : Fintype.card F ^ (h - 2) * Fintype.card F ^ 2 = Fintype.card F ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hh2]
  have hpos : 1 ≤ Fintype.card F ^ (h - 2) := Nat.one_le_pow _ _ (by omega)
  have hle : Fintype.card F ^ (h - 2) ≤ Fintype.card F ^ h := by
    calc Fintype.card F ^ (h - 2) = Fintype.card F ^ (h - 2) * 1 := (mul_one _).symm
      _ ≤ Fintype.card F ^ (h - 2) * Fintype.card F ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ = Fintype.card F ^ h := hpow2
  have hprod : (Fintype.card F + 1) * Fintype.card F ^ (h - 2) * (Fintype.card F - 1) =
      Fintype.card F ^ h - Fintype.card F ^ (h - 2) := by
    have hsq : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
      zify [show 1 ≤ Fintype.card F by omega,
        show 1 ≤ Fintype.card F ^ 2 by exact Nat.one_le_pow _ _ (by omega)]
      ring
    calc (Fintype.card F + 1) * Fintype.card F ^ (h - 2) * (Fintype.card F - 1)
        = Fintype.card F ^ (h - 2) * ((Fintype.card F + 1) * (Fintype.card F - 1)) := by ring
      _ = Fintype.card F ^ (h - 2) * (Fintype.card F ^ 2 - 1) := by rw [hsq]
      _ = Fintype.card F ^ (h - 2) * Fintype.card F ^ 2 - Fintype.card F ^ (h - 2) * 1 :=
          Nat.mul_sub_left_distrib _ _ _
      _ = Fintype.card F ^ h - Fintype.card F ^ (h - 2) := by rw [hpow2, mul_one]
  rw [add_mul, hprod] at hmul
  change S00.card * (Fintype.card F - 1) = Fintype.card F ^ (h - 2) - 1
  omega

end PaperLib.Matrix

/-! ### Section 3: Ionin's bordered BGW expansion -/

namespace PaperLib.Finset

private theorem sum_ite_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (a b : ℤ) :
    (∑ x : α, if p x then a else b) =
      ((Finset.univ.filter p).card : ℤ) * a + ((Finset.univ.filter fun x ↦ ¬p x).card : ℤ) * b := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ ↦ a) fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ b) fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]

private theorem sum_indicator_subtype_equiv {α β : Type*} [Fintype α]
    {S : Finset β} (e : α ≃ S) (p : β → Prop) [DecidablePred p] :
    (∑ i : α, if p (e i).val then (1 : ℤ) else 0) = (#(S.filter p) : ℤ) := by
  rw [Fintype.sum_equiv e _ (fun c : S ↦ if p c.val then (1 : ℤ) else 0) (fun _ ↦ rfl),
    Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun c _ ↦ c.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro c hc; exact Finset.mem_filter.mpr ⟨c.property, (Finset.mem_filter.mp hc).2⟩
  · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS, hpx⟩
    exact ⟨⟨x, hxS⟩, by simp [hpx], rfl⟩

private theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have : CharP F 2 := h2 ▸ ringChar.charP F
  have hord : addOrderOf (1 : F) = 2 :=
    addOrderOf_eq_prime (by simpa using CharP.cast_eq_zero F 2) one_ne_zero
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (hord ▸ addOrderOf_dvd_card)) hodd

private theorem card_units_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hodd : Odd (Fintype.card F)) (hq : Fintype.card F = 2 * m + 1) :
    (Finset.univ.filter fun g : Fˣ ↦ quadraticChar F (g : F) = 1).card = m ∧
    (Finset.univ.filter fun g : Fˣ ↦ quadraticChar F (g : F) ≠ 1).card = m := by
  have hsumF : ∑ a : F, quadraticChar F a = 0 :=
    quadraticChar_sum_zero (ringChar_ne_two_of_odd_card hodd)
  have hsumU : ∑ g : Fˣ, quadraticChar F (g : F) = 0 := by
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun a : F ↦ quadraticChar F a) 0
    rw [hsumF, quadraticChar_zero, zero_add] at hsplit
    have heq : ∑ g : Fˣ, quadraticChar F (g : F) =
        ∑ a : {a : F // a ≠ 0}, quadraticChar F a.val :=
      Fintype.sum_equiv (unitsEquivNeZero (G₀ := F)) _ _ fun _ ↦ rfl
    rw [heq, ← hsplit]
  set c₁ := (Finset.univ.filter fun g : Fˣ ↦ quadraticChar F (g : F) = 1).card
  set c₂ := (Finset.univ.filter fun g : Fˣ ↦ quadraticChar F (g : F) ≠ 1).card
  have hadd : c₁ + c₂ = 2 * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Fˣ))
      (fun g : Fˣ ↦ quadraticChar F (g : F) = 1)
    rw [Finset.card_univ, Fintype.card_units, hq] at h1
    change c₁ + c₂ = 2 * m + 1 - 1 at h1
    omega
  have hdiff : (c₁ : ℤ) - (c₂ : ℤ) = 0 := by
    have h1 : ∑ g : Fˣ, quadraticChar F (g : F) = (c₁ : ℤ) - (c₂ : ℤ) := by
      have hite : ∀ g : Fˣ, quadraticChar F (g : F) =
          if quadraticChar F (g : F) = 1 then (1 : ℤ) else -1 := fun g ↦ by
        rcases quadraticChar_dichotomy g.ne_zero with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun g _ ↦ hite g, sum_ite_const]
      change (c₁ : ℤ) * 1 + (c₂ : ℤ) * -1 = (c₁ : ℤ) - (c₂ : ℤ)
      ring
    exact h1.symm.trans hsumU
  omega

private theorem sum_geom_Icc_mul {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    (∑ i ∈ Finset.Icc 1 h, q ^ i) * (q - 1) = q * (q ^ h - 1) := by
  induction h with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    zify [hq, h1, h2]; ring

private theorem sum_quadTwist_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : Fintype.card F = 2 * m + 1)
    {f₁ f₂ : Fin (Fintype.card F + 1) → ℤ}
    (hf₁ : ∑ j, f₁ j = (m : ℤ) + 1) (hf₂ : ∑ j, f₂ j = (m : ℤ) + 1) (g₁ g₂ : Fˣ) :
    (∑ j, (if quadraticChar F (g₁ : F) = 1 then f₁ j else 1 - f₁ j) *
          (if quadraticChar F (g₂ : F) = 1 then f₂ j else 1 - f₂ j)) =
    (∑ j, (if quadraticChar F ((g₁ * g₂⁻¹ : Fˣ) : F) = 1 then f₁ j else 1 - f₁ j) * f₂ j) := by
  have hinv : quadraticChar F ((g₂⁻¹ : Fˣ) : F) = quadraticChar F (g₂ : F) := by
    have hmul : quadraticChar F (g₂ : F) * quadraticChar F ((g₂⁻¹ : Fˣ) : F) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rcases quadraticChar_dichotomy g₂.ne_zero with h | h <;> rw [h] at hmul ⊢ <;> linarith
  have hmul_char : quadraticChar F ((g₁ * g₂⁻¹ : Fˣ) : F) =
      quadraticChar F (g₁ : F) * quadraticChar F (g₂ : F) := by
    rw [Units.val_mul, map_mul, hinv]
  have hcard : (Fintype.card (Fin (Fintype.card F + 1)) : ℤ) = 2 * (m : ℤ) + 2 := by
    rw [Fintype.card_fin, hq]; push_cast; ring
  rcases quadraticChar_dichotomy g₁.ne_zero with h₁ | h₁ <;>
    rcases quadraticChar_dichotomy g₂.ne_zero with h₂ | h₂
  · simp only [hmul_char, h₁, h₂, mul_one, ↓reduceIte]
  · simp only [hmul_char, h₁, h₂, mul_neg, mul_one, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
    have hL : ∑ j, f₁ j * (1 - f₂ j) = (m : ℤ) + 1 - ∑ j, f₁ j * f₂ j := by
      rw [Finset.sum_congr rfl fun j _ ↦ show f₁ j * (1 - f₂ j) = f₁ j - f₁ j * f₂ j by ring,
        Finset.sum_sub_distrib, hf₁]
    have hR : ∑ j, (1 - f₁ j) * f₂ j = (m : ℤ) + 1 - ∑ j, f₁ j * f₂ j := by
      rw [Finset.sum_congr rfl fun j _ ↦ show (1 - f₁ j) * f₂ j = f₂ j - f₁ j * f₂ j by ring,
        Finset.sum_sub_distrib, hf₂]
    rw [hL, hR]
  · simp only [hmul_char, h₁, h₂, neg_mul, one_mul, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
  · simp only [hmul_char, h₁, h₂, mul_neg, neg_neg, mul_one, ↓reduceIte, show (-1 : ℤ) ≠
    1 by decide]
    calc ∑ j, (1 - f₁ j) * (1 - f₂ j)
        = ∑ j, (1 - f₁ j - f₂ j + f₁ j * f₂ j) := Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ _j : Fin (Fintype.card F + 1), (1 : ℤ)) - ∑ j, f₁ j - ∑ j, f₂ j +
            ∑ j, f₁ j * f₂ j := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ j, f₁ j * f₂ j := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard, hf₁, hf₂]; ring

private theorem sum_units_quadTwist_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hodd : Odd (Fintype.card F)) (hq : Fintype.card F = 2 * m + 1)
    {f₁ f₂ : Fin (Fintype.card F + 1) → ℤ} (hf₂ : ∑ j, f₂ j = (m : ℤ) + 1) :
    ∑ g : Fˣ, ∑ j, (if quadraticChar F (g : F) = 1 then f₁ j else 1 - f₁ j) * f₂ j =
      (m : ℤ) * ((m : ℤ) + 1) := by
  obtain ⟨hc₁, hc₂⟩ := card_units_quadraticChar hodd hq
  set S : ℤ := ∑ j, f₁ j * f₂ j
  have hite : ∀ g : Fˣ,
      (∑ j, (if quadraticChar F (g : F) = 1 then f₁ j else 1 - f₁ j) * f₂ j) =
        if quadraticChar F (g : F) = 1 then S else (m : ℤ) + 1 - S := by
    intro g; by_cases hχ : quadraticChar F (g : F) = 1
    · simp [hχ, S]
    · simp only [hχ, ↓reduceIte]
      rw [Finset.sum_congr rfl fun j _ ↦ show (1 - f₁ j) * f₂ j = f₂ j - f₁ j * f₂ j by ring,
        Finset.sum_sub_distrib, hf₂]
  simp_rw [hite, sum_ite_const, hc₁, hc₂]; ring

private theorem exists_core_matrices_of_base_design {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) (hq : Fintype.card F = 2 * m + 1)
    {B₀ : Finset (Finset (Fin (2 * Fintype.card F + 1)))}
    (hB₀ : B₀.IsSymmetricBIBD (2 * Fintype.card F + 1) (Fintype.card F) m) :
    ∃ (U : Matrix Fˣ Fˣ ℤ) (V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ)
      (X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ)
      (Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ),
      (∀ i j, U i j = 0 ∨ U i j = 1) ∧ (∀ i j, V i j = 0 ∨ V i j = 1) ∧
      (∀ i j, X i j = 0 ∨ X i j = 1) ∧ (∀ i j, Y i j = 0 ∨ Y i j = 1) ∧
      (∀ i, ∑ j, U i j = (m : ℤ) - 1) ∧ (∀ i, ∑ j, V i j = (m : ℤ) + 1) ∧
      (∀ i, ∑ j, X i j = (m : ℤ)) ∧ (∀ i, ∑ j, Y i j = (m : ℤ) + 1) ∧
      (∀ j, (∑ i, U i j) + (∑ i, X i j) = 2 * (m : ℤ)) ∧
      (∀ j, (∑ i, V i j) + (∑ i, Y i j) = 2 * (m : ℤ) + 1) ∧
      (∀ i₁ i₂, (U * Uᵀ + V * Vᵀ) i₁ i₂ = if i₁ = i₂ then 2 * (m : ℤ) else (m : ℤ) - 1) ∧
      (∀ i₁ i₂, (U * Xᵀ + V * Yᵀ) i₁ i₂ = (m : ℤ)) ∧
      (∀ i₁ i₂, (X * Uᵀ + Y * Vᵀ) i₁ i₂ = (m : ℤ)) ∧
      (∀ i₁ i₂, (X * Xᵀ + Y * Yᵀ) i₁ i₂ = if i₁ = i₂ then 2 * (m : ℤ) + 1 else (m : ℤ)) := by
  let q := Fintype.card F
  have hB₀_card : #B₀ = 2 * q + 1 := hB₀.card_blocks
  obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.mp (by omega : 0 < #B₀)
  have hβ₀_card : #β₀ = q := hB₀.isBIBD.card_block hβ₀
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < #β₀)
  let R₁ := (B₀.erase β₀).filter (p₀ ∈ ·)
  let R₀ := (B₀.erase β₀).filter (p₀ ∉ ·)
  let C₁ := β₀.erase p₀
  let C₀ := (Finset.univ : Finset (Fin (2 * q + 1))).filter (· ∉ β₀)
  have hR₁_card : #R₁ = q - 1 := by
    have hfilt : R₁ = (B₀.filter (p₀ ∈ ·)).erase β₀ := by
      ext β; simp only [R₁, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hβ₀, hp₀⟩),
      hB₀.card_filter_mem_eq (by omega)]
  have hR₀_card : #R₀ = q + 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := B₀.erase β₀) (p₀ ∈ ·)
    rw [Finset.card_erase_of_mem hβ₀, hB₀_card] at hpart
    change #R₁ + #R₀ = 2 * q + 1 - 1 at hpart; omega
  have hC₁_card : #C₁ = q - 1 := by rw [Finset.card_erase_of_mem hp₀, hβ₀_card]
  have hC₀_card : #C₀ = q + 1 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * q + 1)))) (· ∈ β₀)
    have hfilt : (Finset.univ : Finset (Fin (2 * q + 1))).filter (· ∈ β₀) = β₀ := by ext x; simp
    rw [hfilt, hβ₀_card, Finset.card_univ, Fintype.card_fin] at hpart
    change q + #C₀ = 2 * q + 1 at hpart; omega
  let eR₁ : Fˣ ≃ R₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_units, Fintype.card_coe, hR₁_card])
  let eR₀ : Fin (q + 1) ≃ R₀ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hR₀_card])
  let eC₁ : Fˣ ≃ C₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_units, Fintype.card_coe, hC₁_card])
  let eC₀ : Fin (q + 1) ≃ C₀ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hC₀_card])
  let U : Matrix Fˣ Fˣ ℤ := Matrix.of fun i j ↦ if (eC₁ j).val ∈ (eR₁ i).val then 1 else 0
  let V : Matrix Fˣ (Fin (q + 1)) ℤ :=
      Matrix.of fun i j ↦ if (eC₀ j).val ∈ (eR₁ i).val then 1 else 0
  let X : Matrix (Fin (q + 1)) Fˣ ℤ :=
      Matrix.of fun i j ↦ if (eC₁ j).val ∈ (eR₀ i).val then 1 else 0
  let Y : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ :=
    Matrix.of fun i j ↦ if (eC₀ j).val ∈ (eR₀ i).val then 1 else 0
  have hsum_pair_C : ∀ β₁ β₂ : Finset (Fin (2 * q + 1)),
      (∑ j : Fˣ, (if (eC₁ j).val ∈ β₁ then (1 : ℤ) else 0) *
          (if (eC₁ j).val ∈ β₂ then (1 : ℤ) else 0)) +
      (∑ j : Fin (q + 1), (if (eC₀ j).val ∈ β₁ then (1 : ℤ) else 0) *
          (if (eC₀ j).val ∈ β₂ then (1 : ℤ) else 0)) =
      (#((β₁ ∩ β₂).erase p₀) : ℤ) := by
    intro β₁ β₂
    have hmul_ite : ∀ x : Fin (2 * q + 1),
        (if x ∈ β₁ then (1 : ℤ) else 0) * (if x ∈ β₂ then (1 : ℤ) else 0) =
          if x ∈ β₁ ∩ β₂ then 1 else 0 := fun x ↦ by
      by_cases h1 : x ∈ β₁ <;> by_cases h2 : x ∈ β₂ <;> simp [h1, h2]
    simp_rw [hmul_ite, sum_indicator_subtype_equiv]
    rw [← Nat.cast_add]; congr 1
    have hdisj : Disjoint (C₁.filter (· ∈ β₁ ∩ β₂)) (C₀.filter (· ∈ β₁ ∩ β₂)) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₀
      simp only [C₁, C₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hx₁ hx₀
      exact hx₀.1 hx₁.1.2
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x
    simp only [C₁, C₀, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and]
    by_cases hxp : x = p₀
    · subst hxp; simp [hp₀]
    · by_cases hxβ : x ∈ β₀ <;> simp [hxp, hxβ]
  have hsum_R : ∀ p : Fin (2 * q + 1),
      (∑ i : Fˣ, if p ∈ (eR₁ i).val then (1 : ℤ) else 0) +
      (∑ i : Fin (q + 1), if p ∈ (eR₀ i).val then (1 : ℤ) else 0) =
      (#((B₀.erase β₀).filter (p ∈ ·)) : ℤ) := by
    intro p
    rw [sum_indicator_subtype_equiv eR₁ (p ∈ ·), sum_indicator_subtype_equiv eR₀ (p ∈ ·),
      ← Nat.cast_add]; congr 1
    have hdisj : Disjoint (R₁.filter (p ∈ ·)) (R₀.filter (p ∈ ·)) := by
      rw [Finset.disjoint_left]; intro β hβ₁ hβ₀
      simp only [R₁, R₀, Finset.mem_filter] at hβ₁ hβ₀; exact hβ₀.1.2 hβ₁.1.2
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext β
    simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
    by_cases h : p₀ ∈ β <;> simp [h]
  have hcard_C₀ : ∀ β ∈ B₀.erase β₀, #(C₀.filter (· ∈ β)) = m + 1 := by
    intro β hβ
    rcases Finset.mem_erase.mp hβ with ⟨hne, hβB⟩
    have hsz : #β = q := hB₀.isBIBD.card_block hβB
    have hinter : #(β ∩ β₀) = m := hB₀.card_inter_eq (by omega) hβB hβ₀ hne
    have hpart := Finset.card_filter_add_card_filter_not (s := β) (· ∈ β₀)
    have h1 : β.filter (· ∈ β₀) = β ∩ β₀ := by ext x; simp
    have h2 : β.filter (· ∉ β₀) = C₀.filter (· ∈ β) := by ext x; simp [C₀, and_comm]
    rw [h1, h2, hinter, hsz] at hpart; omega
  refine ⟨U, V, X, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp [U]; split_ifs <;> simp
  · intro i j; dsimp [V]; split_ifs <;> simp
  · intro i j; dsimp [X]; split_ifs <;> simp
  · intro i j; dsimp [Y]; split_ifs <;> simp
  · intro i
    have hr := (eR₁ i).property; simp only [R₁, Finset.mem_filter, Finset.mem_erase] at hr
    have hC₁_eq : C₁.filter (· ∈ (eR₁ i).val) = ((eR₁ i).val ∩ β₀).erase p₀ := by
      ext x; simp only [C₁, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]; tauto
    change (∑ j : Fˣ, if (eC₁ j).val ∈ (eR₁ i).val then (1 : ℤ) else 0) = (m : ℤ) - 1
    rw [sum_indicator_subtype_equiv eC₁ (· ∈ (eR₁ i).val), hC₁_eq,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hr.2, hp₀⟩),
      hB₀.card_inter_eq (by omega) hr.1.2 hβ₀ hr.1.1, Nat.cast_sub hm, Nat.cast_one]
  · intro i
    change (∑ j : Fin (q + 1), if (eC₀ j).val ∈ (eR₁ i).val then (1 : ℤ) else 0) = (m : ℤ) + 1
    rw [sum_indicator_subtype_equiv eC₀ (· ∈ (eR₁ i).val),
      hcard_C₀ (eR₁ i).val (Finset.mem_filter.mp (eR₁ i).property).1]; push_cast; ring
  · intro i
    have hr := (eR₀ i).property; simp only [R₀, Finset.mem_filter, Finset.mem_erase] at hr
    have hC₁_eq : C₁.filter (· ∈ (eR₀ i).val) = (eR₀ i).val ∩ β₀ := by
      ext x; simp only [C₁, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨fun hx ↦ hr.2 (hx ▸ h1), h2⟩, h1⟩⟩
    change (∑ j : Fˣ, if (eC₁ j).val ∈ (eR₀ i).val then (1 : ℤ) else 0) = (m : ℤ)
    rw [sum_indicator_subtype_equiv eC₁ (· ∈ (eR₀ i).val), hC₁_eq,
      hB₀.card_inter_eq (by omega) hr.1.2 hβ₀ hr.1.1]
  · intro i
    change (∑ j : Fin (q + 1), if (eC₀ j).val ∈ (eR₀ i).val then (1 : ℤ) else 0) = (m : ℤ) + 1
    rw [sum_indicator_subtype_equiv eC₀ (· ∈ (eR₀ i).val),
      hcard_C₀ (eR₀ i).val (Finset.mem_filter.mp (eR₀ i).property).1]; push_cast; ring
  · intro j
    have hj : (eC₁ j).val ∈ β₀ := (Finset.mem_erase.mp (eC₁ j).property).2
    change (∑ i : Fˣ, if (eC₁ j).val ∈ (eR₁ i).val then (1 : ℤ) else 0) +
      (∑ i : Fin (q + 1), if (eC₁ j).val ∈ (eR₀ i).val then (1 : ℤ) else 0) = 2 * (m : ℤ)
    rw [hsum_R]
    have hfilt : (B₀.erase β₀).filter ((eC₁ j).val ∈ ·) =
        (B₀.filter ((eC₁ j).val ∈ ·)).erase β₀ := by
      ext β; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hβ₀, hj⟩),
      hB₀.card_filter_mem_eq (by omega)]
    rw [show q - 1 = 2 * m by omega]; push_cast; ring
  · intro j
    have hj : (eC₀ j).val ∉ β₀ := (Finset.mem_filter.mp (eC₀ j).property).2
    change (∑ i : Fˣ, if (eC₀ j).val ∈ (eR₁ i).val then (1 : ℤ) else 0) +
      (∑ i : Fin (q + 1), if (eC₀ j).val ∈ (eR₀ i).val then (1 : ℤ) else 0) = 2 * (m : ℤ) + 1
    rw [hsum_R]
    have hfilt : (B₀.erase β₀).filter ((eC₀ j).val ∈ ·) = B₀.filter ((eC₀ j).val ∈ ·) := by
      ext β; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ hj (h ▸ h2), h1⟩, h2⟩⟩
    rw [hfilt, hB₀.card_filter_mem_eq (by omega), hq]; push_cast; ring
  · intro i₁ i₂
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ j : Fˣ, (if (eC₁ j).val ∈ (eR₁ i₁).val then (1 : ℤ) else 0) *
        (if (eC₁ j).val ∈ (eR₁ i₂).val then (1 : ℤ) else 0)) +
      (∑ j : Fin (q + 1), (if (eC₀ j).val ∈ (eR₁ i₁).val then (1 : ℤ) else 0) *
        (if (eC₀ j).val ∈ (eR₁ i₂).val then (1 : ℤ) else 0)) = _
    rw [hsum_pair_C]
    have hr₁ := (eR₁ i₁).property; have hr₂ := (eR₁ i₂).property
    simp only [R₁, Finset.mem_filter, Finset.mem_erase] at hr₁ hr₂
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hr₁.2, hr₂.2⟩)]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.inter_self,
        hB₀.isBIBD.card_block hr₁.1.2, show q - 1 = 2 * m by omega]; push_cast; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have hne : (eR₁ i₁).val ≠ (eR₁ i₂).val := fun h ↦ hi (eR₁.injective (Subtype.ext h))
      rw [hB₀.card_inter_eq (by omega) hr₁.1.2 hr₂.1.2 hne, Nat.cast_sub hm, Nat.cast_one]
  · intro i₁ i₂
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ j : Fˣ, (if (eC₁ j).val ∈ (eR₁ i₁).val then (1 : ℤ) else 0) *
        (if (eC₁ j).val ∈ (eR₀ i₂).val then (1 : ℤ) else 0)) +
      (∑ j : Fin (q + 1), (if (eC₀ j).val ∈ (eR₁ i₁).val then (1 : ℤ) else 0) *
        (if (eC₀ j).val ∈ (eR₀ i₂).val then (1 : ℤ) else 0)) = _
    rw [hsum_pair_C]
    have hr₁ := (eR₁ i₁).property; have hr₂ := (eR₀ i₂).property
    simp only [R₁, R₀, Finset.mem_filter, Finset.mem_erase] at hr₁ hr₂
    rw [Finset.erase_eq_of_notMem (fun hx ↦ hr₂.2 (Finset.mem_inter.mp hx).2),
      hB₀.card_inter_eq (by omega) hr₁.1.2 hr₂.1.2 (fun h ↦ hr₂.2 (h ▸ hr₁.2))]
  · intro i₁ i₂
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ j : Fˣ, (if (eC₁ j).val ∈ (eR₀ i₁).val then (1 : ℤ) else 0) *
        (if (eC₁ j).val ∈ (eR₁ i₂).val then (1 : ℤ) else 0)) +
      (∑ j : Fin (q + 1), (if (eC₀ j).val ∈ (eR₀ i₁).val then (1 : ℤ) else 0) *
        (if (eC₀ j).val ∈ (eR₁ i₂).val then (1 : ℤ) else 0)) = _
    rw [hsum_pair_C]
    have hr₁ := (eR₀ i₁).property; have hr₂ := (eR₁ i₂).property
    simp only [R₁, R₀, Finset.mem_filter, Finset.mem_erase] at hr₁ hr₂
    rw [Finset.erase_eq_of_notMem (fun hx ↦ hr₁.2 (Finset.mem_inter.mp hx).1),
      hB₀.card_inter_eq (by omega) hr₁.1.2 hr₂.1.2 (fun h ↦ hr₁.2 (h ▸ hr₂.2))]
  · intro i₁ i₂
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ j : Fˣ, (if (eC₁ j).val ∈ (eR₀ i₁).val then (1 : ℤ) else 0) *
        (if (eC₁ j).val ∈ (eR₀ i₂).val then (1 : ℤ) else 0)) +
      (∑ j : Fin (q + 1), (if (eC₀ j).val ∈ (eR₀ i₁).val then (1 : ℤ) else 0) *
        (if (eC₀ j).val ∈ (eR₀ i₂).val then (1 : ℤ) else 0)) = _
    rw [hsum_pair_C]
    have hr₁ := (eR₀ i₁).property; have hr₂ := (eR₀ i₂).property
    simp only [R₀, Finset.mem_filter, Finset.mem_erase] at hr₁ hr₂
    rw [Finset.erase_eq_of_notMem (fun hx ↦ hr₁.2 (Finset.mem_inter.mp hx).1)]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.inter_self,
        hB₀.isBIBD.card_block hr₁.1.2, hq]; push_cast; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have hne : (eR₀ i₁).val ≠ (eR₀ i₂).val := fun h ↦ hi (eR₀.injective (Subtype.ext h))
      rw [hB₀.card_inter_eq (by omega) hr₁.1.2 hr₂.1.2 hne]

private def ioninBlock {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (U : Matrix Fˣ Fˣ ℤ) (V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ)
    (X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ)
    (Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ)
    (g : Fˣ) : Matrix (Fˣ ⊕ Fin (Fintype.card F + 1)) (Fˣ ⊕ Fin (Fintype.card F + 1)) ℤ :=
  Matrix.of fun r s ↦
    match r, s with
    | Sum.inl i, Sum.inl j => U i (g * j)
    | Sum.inl i, Sum.inr j => if quadraticChar F (g : F) = 1 then V i j else 1 - V i j
    | Sum.inr i, Sum.inl j => X i (g * j)
    | Sum.inr i, Sum.inr j => if quadraticChar F (g : F) = 1 then Y i j else 1 - Y i j

private def ioninZeroBlock (F : Type*) [Field F] [Fintype F] :
    Matrix (Fˣ ⊕ Fin (Fintype.card F + 1)) (Fˣ ⊕ Fin (Fintype.card F + 1)) ℤ :=
  Matrix.of fun r s ↦ match r, s with | Sum.inl _, Sum.inl _ => 1 | _, _ => 0

private def ioninBorderedMatrix {P F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : Matrix P P F) (U : Matrix Fˣ Fˣ ℤ) (V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ)
    (X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ)
    (Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ) :
    Matrix (Option (P × (Fˣ ⊕ Fin (Fintype.card F + 1))))
      (Option (P × (Fˣ ⊕ Fin (Fintype.card F + 1)))) ℤ :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => 1
    | none, some (_, Sum.inl _) => 1
    | none, some (_, Sum.inr _) => 0
    | some (_, Sum.inl _), none => 1
    | some (_, Sum.inr _), none => 0
    | some (x, r), some (y, s) =>
      if hxy : W x y = 0 then ioninZeroBlock F r s
      else ioninBlock U V X Y (Units.mk0 (W x y) hxy) r s

private theorem ioninZeroBlock_mul_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : Fintype.card F = 2 * m + 1) (r₁ r₂ : Fˣ ⊕ Fin (Fintype.card F + 1)) :
    (ioninZeroBlock F * (ioninZeroBlock F)ᵀ) r₁ r₂ =
      match r₁, r₂ with
      | Sum.inl _, Sum.inl _ => 2 * (m : ℤ)
      | _, _ => 0 := by
  have hU_card : (Fintype.card Fˣ : ℤ) = 2 * (m : ℤ) := by
    rw [Fintype.card_units, hq]; push_cast; omega
  cases r₁ <;> cases r₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, ioninZeroBlock, hU_card]

private theorem ioninBlock_mul_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : Fintype.card F = 2 * m + 1)
    (U : Matrix Fˣ Fˣ ℤ) {V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ}
    (X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ)
    {Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ}
    (hV : ∀ i, ∑ j, V i j = (m : ℤ) + 1) (hY : ∀ i, ∑ j, Y i j = (m : ℤ) + 1) (g₁ g₂ : Fˣ) :
    ioninBlock U V X Y g₁ * (ioninBlock U V X Y g₂)ᵀ =
      ioninBlock U V X Y (g₁ * g₂⁻¹) * (ioninBlock U V X Y 1)ᵀ := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]
  have hreindex : ∀ (f₁ f₂ : Fˣ → ℤ),
      ∑ j : Fˣ, f₁ (g₁ * j) * f₂ (g₂ * j) = ∑ j : Fˣ, f₁ ((g₁ * g₂⁻¹) * j) * f₂ (1 * j) :=
    fun f₁ f₂ ↦ Fintype.sum_equiv (Equiv.mulLeft g₂) _ _ fun j ↦ by simp [mul_assoc]
  cases r₁ with
  | inl i₁ => cases r₂ with
    | inl i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hreindex (fun j ↦ U i₁ j) (fun j ↦ U i₂ j), sum_quadTwist_mul hq (hV i₁) (hV i₂) g₁ g₂]
    | inr i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hreindex (fun j ↦ U i₁ j) (fun j ↦ X i₂ j), sum_quadTwist_mul hq (hV i₁) (hY i₂) g₁ g₂]
  | inr i₁ => cases r₂ with
    | inl i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hreindex (fun j ↦ X i₁ j) (fun j ↦ U i₂ j), sum_quadTwist_mul hq (hY i₁) (hV i₂) g₁ g₂]
    | inr i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hreindex (fun j ↦ X i₁ j) (fun j ↦ X i₂ j), sum_quadTwist_mul hq (hY i₁) (hY i₂) g₁ g₂]

private theorem sum_units_ioninBlock_mul_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hodd : Odd (Fintype.card F)) (hq : Fintype.card F = 2 * m + 1)
    {U : Matrix Fˣ Fˣ ℤ} {V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ}
    {X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ}
    {Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ}
    (hU : ∀ i, ∑ j, U i j = (m : ℤ) - 1) (hX : ∀ i, ∑ j, X i j = (m : ℤ))
    (hV : ∀ i, ∑ j, V i j = (m : ℤ) + 1) (hY : ∀ i, ∑ j, Y i j = (m : ℤ) + 1)
    (r₁ r₂ : Fˣ ⊕ Fin (Fintype.card F + 1)) :
    ∑ g : Fˣ, (ioninBlock U V X Y g * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ =
      match r₁, r₂ with
      | Sum.inl _, Sum.inl _ => 2 * (m : ℤ) ^ 2 - (m : ℤ) + 1
      | Sum.inl _, Sum.inr _ => 2 * (m : ℤ) ^ 2
      | Sum.inr _, Sum.inl _ => 2 * (m : ℤ) ^ 2
      | Sum.inr _, Sum.inr _ => 2 * (m : ℤ) ^ 2 + (m : ℤ) := by
  have hsum_left : ∀ (f₁ f₂ : Fˣ → ℤ) (s₁ s₂ : ℤ), (∑ j, f₁ j = s₁) → (∑ j, f₂ j = s₂) →
      ∑ g : Fˣ, ∑ j : Fˣ, f₁ (g * j) * f₂ (1 * j) = s₁ * s₂ := by
    intro f₁ f₂ s₁ s₂ hs₁ hs₂
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fˣ, ∑ g : Fˣ, f₁ (g * j) * f₂ (1 * j) = s₁ * f₂ j := fun j ↦ by
      rw [one_mul, ← Finset.sum_mul,
        Fintype.sum_equiv (Equiv.mulRight j) (fun g ↦ f₁ (g * j)) f₁ (fun _ ↦ rfl), hs₁]
    simp_rw [hinner, ← Finset.mul_sum, hs₂]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
  cases r₁ with
  | inl i₁ => cases r₂ with
    | inl i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hsum_left (fun j ↦ U i₁ j) (fun j ↦ U i₂ j) _ _ (hU i₁) (hU i₂),
        sum_units_quadTwist_mul hodd hq (hV i₂)]; ring
    | inr i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hsum_left (fun j ↦ U i₁ j) (fun j ↦ X i₂ j) _ _ (hU i₁) (hX i₂),
        sum_units_quadTwist_mul hodd hq (hY i₂)]; ring
  | inr i₁ => cases r₂ with
    | inl i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hsum_left (fun j ↦ X i₁ j) (fun j ↦ U i₂ j) _ _ (hX i₁) (hU i₂),
        sum_units_quadTwist_mul hodd hq (hV i₂)]; ring
    | inr i₂ =>
      simp only [ioninBlock, Matrix.of_apply, Units.val_one, map_one, ↓reduceIte]
      rw [hsum_left (fun j ↦ X i₁ j) (fun j ↦ X i₂ j) _ _ (hX i₁) (hX i₂),
        sum_units_quadTwist_mul hodd hq (hY i₂)]; ring

private theorem ioninBorderedMatrix_col_sum {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h m : ℕ}
    (hq : Fintype.card F = 2 * m + 1) (hW : PaperLib.Matrix.IsFieldBGW W h)
    {U : Matrix Fˣ Fˣ ℤ} {V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ}
    {X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ}
    {Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ}
    (hUX : ∀ j, (∑ i, U i j) + (∑ i, X i j) = 2 * (m : ℤ))
    (hVY : ∀ j, (∑ i, V i j) + (∑ i, Y i j) = 2 * (m : ℤ) + 1)
    (b : Option (P × (Fˣ ⊕ Fin (Fintype.card F + 1)))) :
    ∑ a, ioninBorderedMatrix W U V X Y a b = ((Fintype.card F ^ h : ℕ) : ℤ) := by
  have hU_card : (Fintype.card Fˣ : ℤ) = 2 * (m : ℤ) := by
    rw [Fintype.card_units, hq]; push_cast; omega
  have hFin_card : (Fintype.card (Fin (Fintype.card F + 1)) : ℤ) = 2 * (m : ℤ) + 2 := by
    rw [Fintype.card_fin, hq]; push_cast; ring
  have hPmul : (Fintype.card P : ℤ) * (2 * (m : ℤ)) = (Fintype.card F : ℤ) ^ h - 1 := by
    have hcm := hW.card_mul
    rw [show Fintype.card F - 1 = 2 * m by omega] at hcm
    zify [Nat.one_le_pow h (Fintype.card F) (by omega)] at hcm
    simpa [mul_assoc] using hcm
  have hpow : (Fintype.card F : ℤ) ^ (h - 1) * (2 * (m : ℤ) + 1) = (Fintype.card F : ℤ) ^ h := by
    have h1 : Fintype.card F ^ (h - 1) * Fintype.card F = Fintype.card F ^ h := by
      conv_rhs => rw [← Nat.sub_add_cancel hW.one_le_h, pow_succ]
    rw [show (2 * (m : ℤ) + 1) = (Fintype.card F : ℤ) by rw [hq]; push_cast; ring]
    exact_mod_cast h1
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  cases b with
  | none =>
    simp only [ioninBorderedMatrix, Matrix.of_apply, Fintype.sum_sum_type, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hU_card, hPmul]; push_cast; ring
  | some ys =>
    rcases ys with ⟨y, j | j⟩
    · have hinner : ∀ x : P,
          ∑ r, ioninBorderedMatrix W U V X Y (some (x, r)) (some (y, Sum.inl j)) =
            2 * (m : ℤ) := fun x ↦ by
        simp only [ioninBorderedMatrix, Matrix.of_apply, Fintype.sum_sum_type]
        split_ifs with hxy
        · simp [ioninZeroBlock, hU_card]
        · exact hUX (Units.mk0 (W x y) hxy * j)
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hPmul]
      simp only [ioninBorderedMatrix, Matrix.of_apply]; push_cast; ring
    · have hinner : ∀ x : P,
          ∑ r, ioninBorderedMatrix W U V X Y (some (x, r)) (some (y, Sum.inr j)) =
            if W x y = 0 then 0 else 2 * (m : ℤ) + 1 := fun x ↦ by
        simp only [ioninBorderedMatrix, Matrix.of_apply, Fintype.sum_sum_type]
        split_ifs with hxy
        · simp [ioninZeroBlock]
        · simp only [ioninBlock, Matrix.of_apply]
          by_cases hχ : quadraticChar F ((Units.mk0 (W x y) hxy : Fˣ) : F) = 1
          · simp only [hχ, ↓reduceIte]; exact hVY j
          · simp only [hχ, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one, hU_card, hFin_card]
            linarith [hVY j]
      simp_rw [hinner, sum_ite_const]
      rw [hW.col_ne_zero y]
      simp only [ioninBorderedMatrix, Matrix.of_apply, mul_zero, zero_add]
      push_cast; exact hpow

private theorem ioninBorderedMatrix_gram_none_some {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h m : ℕ}
    (hq : Fintype.card F = 2 * m + 1) (hW : PaperLib.Matrix.IsFieldBGW W h)
    {U : Matrix Fˣ Fˣ ℤ} {V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ}
    {X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ}
    {Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ}
    (hU : ∀ i, ∑ j, U i j = (m : ℤ) - 1) (hX : ∀ i, ∑ j, X i j = (m : ℤ))
    (x : P) (r : Fˣ ⊕ Fin (Fintype.card F + 1)) :
    (ioninBorderedMatrix W U V X Y * (ioninBorderedMatrix W U V X Y)ᵀ) none (some (x, r)) =
      (m : ℤ) * (Fintype.card F : ℤ) ^ (h - 1) := by
  have hU_card : (Fintype.card Fˣ : ℤ) = 2 * (m : ℤ) := by
    rw [Fintype.card_units, hq]; push_cast; omega
  have hrow0 : ((Finset.univ.filter fun y : P ↦ W x y = 0).card : ℤ) * (2 * (m : ℤ)) =
      (Fintype.card F : ℤ) ^ (h - 1) - 1 := by
    have h0 := hW.row_eq_zero_mul x
    rw [show Fintype.card F - 1 = 2 * m by omega] at h0
    zify [Nat.one_le_pow (h - 1) (Fintype.card F) (by omega)] at h0
    simpa [mul_assoc] using h0
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  cases r with
  | inl i =>
    have hinner : ∀ y : P,
        ∑ s, ioninBorderedMatrix W U V X Y none (some (y, s)) *
            (ioninBorderedMatrix W U V X Y)ᵀ (some (y, s)) (some (x, Sum.inl i)) =
          if W x y = 0 then 2 * (m : ℤ) else (m : ℤ) - 1 := fun y ↦ by
      simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
      split_ifs with hxy
      · simp [ioninZeroBlock, hU_card]
      · simp only [ioninBlock, Matrix.of_apply]
        have hmul := Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 (W x y) hxy))
          (fun j : Fˣ ↦ U i (Units.mk0 (W x y) hxy * j)) (fun j : Fˣ ↦ U i j) (fun _ ↦ rfl)
        exact hmul.trans (hU i)
    simp_rw [hinner, sum_ite_const]
    rw [hrow0, hW.row_ne_zero x]
    simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_one]
    push_cast; ring
  | inr i =>
    have hinner : ∀ y : P,
        ∑ s, ioninBorderedMatrix W U V X Y none (some (y, s)) *
            (ioninBorderedMatrix W U V X Y)ᵀ (some (y, s)) (some (x, Sum.inr i)) =
          if W x y = 0 then 0 else (m : ℤ) := fun y ↦ by
      simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
      split_ifs with hxy
      · simp [ioninZeroBlock]
      · simp only [ioninBlock, Matrix.of_apply]
        have hmul := Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 (W x y) hxy))
          (fun j : Fˣ ↦ X i (Units.mk0 (W x y) hxy * j)) (fun j : Fˣ ↦ X i j) (fun _ ↦ rfl)
        exact hmul.trans (hX i)
    simp_rw [hinner, sum_ite_const]
    rw [hW.row_ne_zero x]
    simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_zero, zero_add]
    push_cast; ring

private theorem ioninBorderedMatrix_gram_same {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h m : ℕ}
    (hq : Fintype.card F = 2 * m + 1) (hW : PaperLib.Matrix.IsFieldBGW W h)
    {U : Matrix Fˣ Fˣ ℤ} {V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ}
    {X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ}
    {Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ}
    (hV : ∀ i, ∑ j, V i j = (m : ℤ) + 1) (hY : ∀ i, ∑ j, Y i j = (m : ℤ) + 1)
    (hUV : ∀ i₁ i₂, (U * Uᵀ + V * Vᵀ) i₁ i₂ = if i₁ = i₂ then 2 * (m : ℤ) else (m : ℤ) - 1)
    (hUXY : ∀ i₁ i₂, (U * Xᵀ + V * Yᵀ) i₁ i₂ = (m : ℤ))
    (hXUV : ∀ i₁ i₂, (X * Uᵀ + Y * Vᵀ) i₁ i₂ = (m : ℤ))
    (hXY : ∀ i₁ i₂, (X * Xᵀ + Y * Yᵀ) i₁ i₂ = if i₁ = i₂ then 2 * (m : ℤ) + 1 else (m : ℤ))
    (x : P) (r₁ r₂ : Fˣ ⊕ Fin (Fintype.card F + 1)) :
    (ioninBorderedMatrix W U V X Y * (ioninBorderedMatrix W U V X Y)ᵀ)
        (some (x, r₁)) (some (x, r₂)) =
      if r₁ = r₂ then (Fintype.card F : ℤ) ^ h else (m : ℤ) * (Fintype.card F : ℤ) ^ (h - 1) := by
  have hpow : (Fintype.card F : ℤ) ^ (h - 1) * (2 * (m : ℤ) + 1) = (Fintype.card F : ℤ) ^ h := by
    have h1 : Fintype.card F ^ (h - 1) * Fintype.card F = Fintype.card F ^ h := by
      conv_rhs => rw [← Nat.sub_add_cancel hW.one_le_h, pow_succ]
    rw [show (2 * (m : ℤ) + 1) = (Fintype.card F : ℤ) by rw [hq]; push_cast; ring]
    exact_mod_cast h1
  have hrow0 : ((Finset.univ.filter fun y : P ↦ W x y = 0).card : ℤ) * (2 * (m : ℤ)) =
      (Fintype.card F : ℤ) ^ (h - 1) - 1 := by
    have h0 := hW.row_eq_zero_mul x
    rw [show Fintype.card F - 1 = 2 * m by omega] at h0
    zify [Nat.one_le_pow (h - 1) (Fintype.card F) (by omega)] at h0
    simpa [mul_assoc] using h0
  have hB1 : (ioninBlock U V X Y 1 * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ =
      match r₁, r₂ with
      | Sum.inl i₁, Sum.inl i₂ => if i₁ = i₂ then 2 * (m : ℤ) else (m : ℤ) - 1
      | Sum.inl _, Sum.inr _ => (m : ℤ)
      | Sum.inr _, Sum.inl _ => (m : ℤ)
      | Sum.inr i₁, Sum.inr i₂ => if i₁ = i₂ then 2 * (m : ℤ) + 1 else (m : ℤ) := by
    cases r₁ with
    | inl i₁ => cases r₂ with
      | inl i₂ =>
        have h := hUV i₁ i₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
          Fintype.sum_sum_type, ioninBlock, Matrix.of_apply, Units.val_one, map_one,
          ↓reduceIte, one_mul] at h ⊢; exact h
      | inr i₂ =>
        have h := hUXY i₁ i₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
          Fintype.sum_sum_type, ioninBlock, Matrix.of_apply, Units.val_one, map_one,
          ↓reduceIte, one_mul] at h ⊢; exact h
    | inr i₁ => cases r₂ with
      | inl i₂ =>
        have h := hXUV i₁ i₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
          Fintype.sum_sum_type, ioninBlock, Matrix.of_apply, Units.val_one, map_one,
          ↓reduceIte, one_mul] at h ⊢; exact h
      | inr i₂ =>
        have h := hXY i₁ i₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
          Fintype.sum_sum_type, ioninBlock, Matrix.of_apply, Units.val_one, map_one,
          ↓reduceIte, one_mul] at h ⊢; exact h
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  have hinner : ∀ y : P,
      ∑ s, ioninBorderedMatrix W U V X Y (some (x, r₁)) (some (y, s)) *
          (ioninBorderedMatrix W U V X Y)ᵀ (some (y, s)) (some (x, r₂)) =
        if W x y = 0 then (ioninZeroBlock F * (ioninZeroBlock F)ᵀ) r₁ r₂
        else (ioninBlock U V X Y 1 * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ := fun y ↦ by
    simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply]
    split_ifs with hxy
    · rfl
    · have hbm := congrFun (congrFun (ioninBlock_mul_transpose hq U X hV hY
        (Units.mk0 (W x y) hxy) (Units.mk0 (W x y) hxy)) r₁) r₂
      simp only [mul_inv_cancel] at hbm
      rw [← hbm, Matrix.mul_apply]
      rfl
  simp_rw [hinner, sum_ite_const]
  rw [hW.row_ne_zero x, ioninZeroBlock_mul_transpose hq, hB1]
  cases r₁ <;> cases r₂
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_one, Sum.inl.injEq]
    rw [hrow0]; split_ifs <;> push_cast <;> linarith [hpow]
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_zero,
      zero_add, reduceCtorEq, ↓reduceIte]; push_cast; ring
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, zero_mul,
      mul_zero, zero_add, reduceCtorEq, ↓reduceIte]; push_cast; ring
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_zero,
      zero_add, Sum.inr.injEq]; split_ifs <;> push_cast <;> linarith [hpow]

private theorem ioninBorderedMatrix_gram_diff {P F : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] {W : Matrix P P F} {h m : ℕ}
    (hodd : Odd (Fintype.card F)) (hq : Fintype.card F = 2 * m + 1)
    (hW : PaperLib.Matrix.IsFieldBGW W h)
    {U : Matrix Fˣ Fˣ ℤ} {V : Matrix Fˣ (Fin (Fintype.card F + 1)) ℤ}
    {X : Matrix (Fin (Fintype.card F + 1)) Fˣ ℤ}
    {Y : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ}
    (hU : ∀ i, ∑ j, U i j = (m : ℤ) - 1) (hV : ∀ i, ∑ j, V i j = (m : ℤ) + 1)
    (hX : ∀ i, ∑ j, X i j = (m : ℤ)) (hY : ∀ i, ∑ j, Y i j = (m : ℤ) + 1)
    {x₁ x₂ : P} (hne : x₁ ≠ x₂) (r₁ r₂ : Fˣ ⊕ Fin (Fintype.card F + 1)) :
    (ioninBorderedMatrix W U V X Y * (ioninBorderedMatrix W U V X Y)ᵀ)
        (some (x₁, r₁)) (some (x₂, r₂)) =
      (m : ℤ) * (Fintype.card F : ℤ) ^ (h - 1) := by
  have hh2 : 2 ≤ h := hW.two_le_of_ne hne
  have hpow : (Fintype.card F : ℤ) ^ (h - 2) * (2 * (m : ℤ) + 1) =
      (Fintype.card F : ℤ) ^ (h - 1) := by
    have h1 : Fintype.card F ^ (h - 2) * Fintype.card F = Fintype.card F ^ (h - 1) := by
      rw [← pow_succ, show h - 2 + 1 = h - 1 by omega]
    rw [show (2 * (m : ℤ) + 1) = (Fintype.card F : ℤ) by rw [hq]; push_cast; ring]
    exact_mod_cast h1
  have hpair00 : ((Finset.univ.filter fun y : P ↦ W x₁ y = 0 ∧ W x₂ y = 0).card : ℤ) *
      (2 * (m : ℤ)) = (Fintype.card F : ℤ) ^ (h - 2) - 1 := by
    have h0 := hW.pair_zero_zero_mul hne
    rw [show Fintype.card F - 1 = 2 * m by omega] at h0
    zify [Nat.one_le_pow (h - 2) (Fintype.card F) (by omega)] at h0
    simpa [mul_assoc] using h0
  have hZB : ∀ g : Fˣ, (ioninZeroBlock F * (ioninBlock U V X Y g)ᵀ) r₁ r₂ =
      (match r₁, r₂ with
      | Sum.inl _, Sum.inl _ => (m : ℤ) - 1
      | Sum.inl _, Sum.inr _ => (m : ℤ)
      | Sum.inr _, _ => 0) := fun g ↦ by
    cases r₁ with
    | inl i₁ => cases r₂ with
      | inl i₂ =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          ioninZeroBlock, ioninBlock, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
          one_mul]
        exact (Fintype.sum_equiv (Equiv.mulLeft g) (fun j : Fˣ ↦ U i₂ (g * j))
          (fun j : Fˣ ↦ U i₂ j) (fun _ ↦ rfl)).trans (hU i₂)
      | inr i₂ =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          ioninZeroBlock, ioninBlock, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
          one_mul]
        exact (Fintype.sum_equiv (Equiv.mulLeft g) (fun j : Fˣ ↦ X i₂ (g * j))
          (fun j : Fˣ ↦ X i₂ j) (fun _ ↦ rfl)).trans (hX i₂)
    | inr i₁ => cases r₂ <;> simp [Matrix.mul_apply, Matrix.transpose_apply, ioninZeroBlock]
  have hBZ : ∀ g : Fˣ, (ioninBlock U V X Y g * (ioninZeroBlock F)ᵀ) r₁ r₂ =
      (match r₁, r₂ with
      | Sum.inl _, Sum.inl _ => (m : ℤ) - 1
      | Sum.inr _, Sum.inl _ => (m : ℤ)
      | _, Sum.inr _ => 0) := fun g ↦ by
    cases r₁ with
    | inl i₁ => cases r₂ with
      | inl i₂ =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          ioninZeroBlock, ioninBlock, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
          mul_one]
        exact (Fintype.sum_equiv (Equiv.mulLeft g) (fun j : Fˣ ↦ U i₁ (g * j))
          (fun j : Fˣ ↦ U i₁ j) (fun _ ↦ rfl)).trans (hU i₁)
      | inr i₂ => simp [Matrix.mul_apply, ioninZeroBlock]
    | inr i₁ => cases r₂ with
      | inl i₂ =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          ioninZeroBlock, ioninBlock, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
          mul_one]
        exact (Fintype.sum_equiv (Equiv.mulLeft g) (fun j : Fˣ ↦ X i₁ (g * j))
          (fun j : Fˣ ↦ X i₁ j) (fun _ ↦ rfl)).trans (hX i₁)
      | inr i₂ => simp [Matrix.mul_apply, ioninZeroBlock]
  let S00 := Finset.univ.filter fun y : P ↦ W x₁ y = 0 ∧ W x₂ y = 0
  let S01 := Finset.univ.filter fun y : P ↦ W x₁ y = 0 ∧ W x₂ y ≠ 0
  let S10 := Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0 ∧ W x₂ y = 0
  let S11 := Finset.univ.filter fun y : P ↦ W x₁ y ≠ 0 ∧ W x₂ y ≠ 0
  let term : P → ℤ := fun y ↦
    ∑ s, ioninBorderedMatrix W U V X Y (some (x₁, r₁)) (some (y, s)) *
      (ioninBorderedMatrix W U V X Y)ᵀ (some (y, s)) (some (x₂, r₂))
  have hpart_sum : ∑ y : P, term y =
      (∑ y ∈ S00, term y) + (∑ y ∈ S01, term y) + (∑ y ∈ S10, term y) + (∑ y ∈ S11, term y) := by
    have hA := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P)
      (fun y : P ↦ W x₁ y = 0) term
    have hB := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun y : P ↦ W x₁ y = 0) (fun y : P ↦ W x₂ y = 0) term
    have hC := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun y : P ↦ ¬W x₁ y = 0) (fun y : P ↦ W x₂ y = 0) term
    simp only [Finset.filter_filter] at hB hC
    change (∑ y ∈ S00, term y) + (∑ y ∈ S01, term y) = _ at hB
    change (∑ y ∈ S10, term y) + (∑ y ∈ S11, term y) = _ at hC; linarith
  have hS00_sum : ∑ y ∈ S00, term y =
      (S00.card : ℤ) * (ioninZeroBlock F * (ioninZeroBlock F)ᵀ) r₁ r₂ := by
    have hc : ∀ y ∈ S00, term y = (ioninZeroBlock F * (ioninZeroBlock F)ᵀ) r₁ r₂ := by
      intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
      simp [term, Matrix.transpose_apply, ioninBorderedMatrix, h1, h2, Matrix.mul_apply]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have hS01_sum : ∑ y ∈ S01, term y =
      ((Fintype.card F : ℤ) ^ (h - 2)) * (ioninZeroBlock F * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ := by
    have hc : ∀ y ∈ S01, term y = (ioninZeroBlock F * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ := by
      intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
      have ht : term y = (ioninZeroBlock F * (ioninBlock U V X Y (Units.mk0 (W x₂ y) h2))ᵀ) r₁ r₂ :=
        by simp [term, Matrix.transpose_apply, ioninBorderedMatrix, h1, h2, Matrix.mul_apply]
      rw [ht, hZB, hZB]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hW.pair_zero_ne hne]
    push_cast; rfl
  have hS10_sum : ∑ y ∈ S10, term y =
      ((Fintype.card F : ℤ) ^ (h - 2)) * (ioninBlock U V X Y 1 * (ioninZeroBlock F)ᵀ) r₁ r₂ := by
    have hc : ∀ y ∈ S10, term y = (ioninBlock U V X Y 1 * (ioninZeroBlock F)ᵀ) r₁ r₂ := by
      intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
      have ht : term y = (ioninBlock U V X Y (Units.mk0 (W x₁ y) h1) * (ioninZeroBlock F)ᵀ) r₁ r₂ :=
        by simp [term, Matrix.transpose_apply, ioninBorderedMatrix, h1, h2, Matrix.mul_apply]
      rw [ht, hBZ, hBZ]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hW.pair_ne_zero hne]
    push_cast; rfl
  have hS11_sum : ∑ y ∈ S11, term y = ((Fintype.card F : ℤ) ^ (h - 2)) *
      ∑ g : Fˣ, (ioninBlock U V X Y g * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ := by
    let fiber : Fˣ → Finset P := fun g ↦
      Finset.univ.filter fun y ↦ W x₁ y ≠ 0 ∧ W x₂ y ≠ 0 ∧ W x₁ y * (W x₂ y)⁻¹ = (g : F)
    have hbi : S11 = Finset.univ.biUnion fiber := by
      ext y; simp only [S11, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨Units.mk0 (W x₁ y * (W x₂ y)⁻¹) (mul_ne_zero h1 (inv_ne_zero h2)), h1, h2, rfl⟩,
        fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Fˣ)) fiber := by
      intro g₁ _ g₂ _ hne_g; change Disjoint (fiber g₁) (fiber g₂); rw [Finset.disjoint_left]
      intro y hy₁ hy₂; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne_g (Units.ext (hy₁.2.2.symm.trans hy₂.2.2))
    rw [hbi, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hc : ∀ y ∈ fiber g, term y = (ioninBlock U V X Y g * (ioninBlock U V X Y 1)ᵀ) r₁ r₂ := by
      intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2, hrat⟩
      have ht : term y = (ioninBlock U V X Y (Units.mk0 (W x₁ y) h1) *
          (ioninBlock U V X Y (Units.mk0 (W x₂ y) h2))ᵀ) r₁ r₂ := by
        simp [term, Matrix.transpose_apply, ioninBorderedMatrix, h1, h2, Matrix.mul_apply]
      have hg : Units.mk0 (W x₁ y) h1 * (Units.mk0 (W x₂ y) h2)⁻¹ = g :=
        Units.ext (by simpa [Units.val_mul, Units.val_inv_eq_inv_val] using hrat)
      rw [ht, ioninBlock_mul_transpose hq U X hV hY, hg]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hW.pair_ratio hne g]
    push_cast; rfl
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  change ioninBorderedMatrix W U V X Y (some (x₁, r₁)) none *
      (ioninBorderedMatrix W U V X Y)ᵀ none (some (x₂, r₂)) + ∑ y : P, term y = _
  rw [hpart_sum, hS00_sum, hS01_sum, hS10_sum, hS11_sum,
    sum_units_ioninBlock_mul_one hodd hq hU hX hV hY, ioninZeroBlock_mul_transpose hq, hZB, hBZ]
  cases r₁ <;> cases r₂
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_one]
    rw [hpair00]; rw [← hpow]; ring
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_zero,
      zero_add, add_zero]; rw [← hpow]; ring
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, zero_mul,
      mul_zero, zero_add, add_zero]; rw [← hpow]; ring
  · simp only [Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_zero,
      zero_add, add_zero]; rw [← hpow]; ring

/-- **Ionin's bordered BGW expansion theorem**: given a finite field `F` of odd order `q`, a
balanced generalized weighing matrix `W` over `F` of parameter `h ≥ 1`, and a symmetric
`(2q + 1, q, (q - 1)/2)`-BIBD, there exists a symmetric
`(1 + 2 * ∑ i ∈ Icc 1 h, q^i, q^h, (q^h - q^(h - 1)) / 2)`-BIBD on any ground set `V` of the
matching cardinality. -/
theorem exists_isSymmetricBIBD_of_isFieldBGW {P F V : Type*} [Fintype P] [DecidableEq P]
    [Field F] [Fintype F] [DecidableEq F] [Fintype V] {W : Matrix P P F} {h : ℕ}
    (hodd : Odd (Fintype.card F)) (hW : PaperLib.Matrix.IsFieldBGW W h)
    (hbase : ∃ B₀ : Finset (Finset (Fin (2 * Fintype.card F + 1))),
      B₀.IsSymmetricBIBD (2 * Fintype.card F + 1) (Fintype.card F) ((Fintype.card F - 1) / 2))
    (hcard : Fintype.card V = 1 + 2 * ∑ i ∈ Finset.Icc 1 h, Fintype.card F ^ i) :
    ∃ B : Finset (Finset V),
      B.IsSymmetricBIBD (1 + 2 * ∑ i ∈ Finset.Icc 1 h, Fintype.card F ^ i)
        (Fintype.card F ^ h) ((Fintype.card F ^ h - Fintype.card F ^ (h - 1)) / 2) := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hq⟩ := hodd
  have hm : 1 ≤ m := by omega
  have hl_eq : (Fintype.card F ^ h - Fintype.card F ^ (h - 1)) / 2 =
      m * Fintype.card F ^ (h - 1) := by
    have hpow : Fintype.card F ^ (h - 1) * Fintype.card F = Fintype.card F ^ h := by
      conv_rhs => rw [← Nat.sub_add_cancel hW.one_le_h, pow_succ]
    have hsub : Fintype.card F ^ h - Fintype.card F ^ (h - 1) =
        2 * (m * Fintype.card F ^ (h - 1)) := by
      have : Fintype.card F ^ h =
        Fintype.card F ^ (h - 1) + 2 * (m * Fintype.card F ^ (h - 1)) := by
        calc Fintype.card F ^ h = Fintype.card F ^ (h - 1) * Fintype.card F := hpow.symm
          _ = Fintype.card F ^ (h - 1) * (2 * m + 1) := by rw [hq]
          _ = Fintype.card F ^ (h - 1) + 2 * (m * Fintype.card F ^ (h - 1)) := by ring
      omega
    rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨B₀, hB₀⟩ := hbase
  rw [show (Fintype.card F - 1) / 2 = m by omega] at hB₀
  obtain ⟨U, Vm, X, Y, hU01, hV01, hX01, hY01, hU, hV, hX, hY, hUX, hVY,
    hUV, hUXY, hXUV, hXY⟩ := exists_core_matrices_of_base_design hm hq hB₀
  let ι := Option (P × (Fˣ ⊕ Fin (Fintype.card F + 1)))
  let A : Matrix ι ι ℤ := ioninBorderedMatrix W U Vm X Y
  have hι_card : Fintype.card ι = 1 + 2 * ∑ i ∈ Finset.Icc 1 h, Fintype.card F ^ i := by
    have h1 : Fintype.card ι = 1 + Fintype.card P * (2 * Fintype.card F) := by
      simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_units, Fintype.card_fin]
      rw [show Fintype.card F - 1 + (Fintype.card F + 1) = 2 * Fintype.card F by omega, add_comm]
    have hmul : Fintype.card P * (2 * Fintype.card F) * (Fintype.card F - 1) =
        (2 * ∑ i ∈ Finset.Icc 1 h, Fintype.card F ^ i) * (Fintype.card F - 1) := by
      calc Fintype.card P * (2 * Fintype.card F) * (Fintype.card F - 1)
          = 2 * Fintype.card F * (Fintype.card P * (Fintype.card F - 1)) := by ring
        _ = 2 * Fintype.card F * (Fintype.card F ^ h - 1) := by rw [hW.card_mul]
        _ = 2 * ((∑ i ∈ Finset.Icc 1 h, Fintype.card F ^ i) * (Fintype.card F - 1)) := by
            rw [mul_assoc, sum_geom_Icc_mul (by omega) h]
        _ = (2 * ∑ i ∈ Finset.Icc 1 h, Fintype.card F ^ i) * (Fintype.card F - 1) := by ring
    rw [h1, Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) hmul]
  have hzo : ∀ a b : ι, A a b = 0 ∨ A a b = 1 := by
    rintro (_ | ⟨x, i | i⟩) (_ | ⟨y, j | j⟩)
    · right; rfl
    · right; rfl
    · left; rfl
    · right; rfl
    · simp only [A, ioninBorderedMatrix, Matrix.of_apply]; split_ifs
      · right; rfl
      · exact hU01 i _
    · simp only [A, ioninBorderedMatrix, Matrix.of_apply]; split_ifs
      · left; rfl
      · simp only [ioninBlock, Matrix.of_apply]; split_ifs
        · exact hV01 i j
        · rcases hV01 i j with h0 | h1 <;> [right; left] <;> omega
    · left; rfl
    · simp only [A, ioninBorderedMatrix, Matrix.of_apply]; split_ifs
      · left; rfl
      · exact hX01 i _
    · simp only [A, ioninBorderedMatrix, Matrix.of_apply]; split_ifs
      · left; rfl
      · simp only [ioninBlock, Matrix.of_apply]; split_ifs
        · exact hY01 i j
        · rcases hY01 i j with h0 | h1 <;> [right; left] <;> omega
  have hgram : A * Aᵀ =
      (((Fintype.card F ^ h : ℕ) : ℤ) - ((m * Fintype.card F ^ (h - 1) : ℕ) : ℤ)) •
          (1 : Matrix ι ι ℤ) +
        ((m * Fintype.card F ^ (h - 1) : ℕ) : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ) := by
    have hPmul : (Fintype.card P : ℤ) * (2 * (m : ℤ)) = (Fintype.card F : ℤ) ^ h - 1 := by
      have hcm := hW.card_mul
      rw [show Fintype.card F - 1 = 2 * m by omega] at hcm
      zify [Nat.one_le_pow h (Fintype.card F) (by omega)] at hcm
      simpa [mul_assoc] using hcm
    have hU_card : (Fintype.card Fˣ : ℤ) = 2 * (m : ℤ) := by
      rw [Fintype.card_units, hq]; push_cast; omega
    ext a b
    cases a with
    | none => cases b with
      | none =>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
          smul_eq_mul, mul_one, sub_add_cancel]
        rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
        simp only [A, Matrix.transpose_apply, ioninBorderedMatrix, Matrix.of_apply, mul_one,
          Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_zero, add_zero]
        rw [hU_card, hPmul]; push_cast; ring
      | some xr =>
        rcases xr with ⟨x, r⟩
        have hne_ab : (none : ι) ≠ some (x, r) := by simp
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne_ab,
          Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
        push_cast; exact ioninBorderedMatrix_gram_none_some (V := Vm) (Y := Y) hq hW hU hX x r
    | some xr =>
      rcases xr with ⟨x₁, r₁⟩
      cases b with
      | none =>
        have hne_ab : (some (x₁, r₁) : ι) ≠ none := by simp
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne_ab,
          Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
        have hsym : (A * Aᵀ) (some (x₁, r₁)) none = (A * Aᵀ) none (some (x₁, r₁)) := by
          have := congrFun (congrFun (Matrix.transpose_mul A Aᵀ) none) (some (x₁, r₁))
          simpa [Matrix.transpose_transpose] using this
        rw [hsym]; push_cast
        exact ioninBorderedMatrix_gram_none_some (V := Vm) (Y := Y) hq hW hU hX x₁ r₁
      | some ys =>
        rcases ys with ⟨x₂, r₂⟩
        by_cases hx : x₁ = x₂
        · subst hx
          have hsame := ioninBorderedMatrix_gram_same hq hW hV hY hUV hUXY hXUV hXY x₁ r₁ r₂
          by_cases hr : r₁ = r₂
          · subst hr
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
              smul_eq_mul, mul_one, sub_add_cancel]
            rw [hsame, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; push_cast; rfl
          · have hne_ab : (some (x₁, r₁) : ι) ≠ some (x₁, r₂) := by simp [hr]
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne_ab,
              Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
            rw [hsame, ite_eq_right_iff.mpr fun h ↦ absurd h hr]; push_cast; rfl
        · have hne_ab : (some (x₁, r₁) : ι) ≠ some (x₂, r₂) := by simp [hx]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne_ab,
            Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
          push_cast; exact ioninBorderedMatrix_gram_diff ⟨m, hq⟩ hq hW hU hV hX hY hx r₁ r₂
  have hl_pos : 0 < m * Fintype.card F ^ (h - 1) :=
    Nat.mul_pos hm (Nat.pos_of_ne_zero (by positivity))
  have hlk : m * Fintype.card F ^ (h - 1) < Fintype.card F ^ h := by
    have hpow : Fintype.card F ^ (h - 1) * Fintype.card F = Fintype.card F ^ h := by
      conv_rhs => rw [← Nat.sub_add_cancel hW.one_le_h, pow_succ]
    have hpos : 0 < Fintype.card F ^ (h - 1) := Nat.pos_of_ne_zero (by positivity)
    rw [← hpow]
    calc m * Fintype.card F ^ (h - 1)
        < Fintype.card F * Fintype.card F ^ (h - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = Fintype.card F ^ (h - 1) * Fintype.card F := mul_comm _ _
  obtain ⟨Bι, hBι⟩ := isSymmetricBIBD_of_zeroOne_mul_transpose_eq hι_card hl_pos hlk hzo
    (ioninBorderedMatrix_col_sum hq hW hUX hVY) hgram
  rw [← hl_eq] at hBι
  let e : ι ≃ V := Fintype.equivOfCardEq (hι_card.trans hcard.symm)
  exact ⟨Bι.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    (Equiv.isSymmetricBIBD_map_iff e).mpr hBι⟩

end PaperLib.Finset

/-! ### Section 4: Concrete non-degenerate witnesses -/

namespace PaperLib.Matrix

/-- The `1 × 1` matrix with entry `1` over `ZMod 3` is a field BGW matrix with parameter `h = 1`. -/
theorem isFieldBGW_one_unit_zmod_three :
    IsFieldBGW (Matrix.of fun (_ _ : Unit) ↦ (1 : ZMod 3)) 1 where
  one_le_h := le_rfl
  card_mul := by decide
  row_ne_zero := by decide
  col_ne_zero := by decide
  pair_zero_ne := fun hne ↦ absurd rfl hne
  pair_ne_zero := fun hne ↦ absurd rfl hne
  pair_ratio := fun hne _ ↦ absurd rfl hne

/-- The `1 × 1` zero matrix over `ZMod 3` is not a field BGW matrix with parameter `h = 1`. -/
theorem not_isFieldBGW_zero_unit_zmod_three :
    ¬ IsFieldBGW (0 : Matrix Unit Unit (ZMod 3)) 1 := by
  intro hW
  have h := hW.row_ne_zero ()
  simp at h

end PaperLib.Matrix

namespace PaperLib.Finset

/-- Concrete witness for `isSymmetricBIBD_of_zeroOne_mul_transpose_eq`: the off-diagonal
`(0, 1)`-matrix of order `4` yields a symmetric `(4, 3, 2)`-BIBD. -/
theorem exists_isSymmetricBIBD_of_zeroOne_fin_four :
    ∃ B : Finset (Finset (Fin 4)), B.IsSymmetricBIBD 4 3 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine isSymmetricBIBD_of_zeroOne_mul_transpose_eq (A := A) (Fintype.card_fin 4)
    (by decide) (by decide) ?_ ?_ ?_
  · intro i j; dsimp [A]; split_ifs <;> simp
  · intro j; fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Concrete witness for `exists_isSymmetricBIBD_of_isFieldBGW`: applying Ionin's expansion with
`F = ZMod 3`, `h = 1`, and the Hadamard `(7, 3, 1)`-design recovers a symmetric `(7, 3, 1)`-BIBD
on `Fin 7`. -/
theorem exists_isSymmetricBIBD_of_isFieldBGW_unit_zmod_three :
    ∃ B : Finset (Finset (Fin 7)), B.IsSymmetricBIBD 7 3 1 := by
  have hodd : Odd (Fintype.card (ZMod 3)) := by decide
  have hbase : ∃ B₀ : Finset (Finset (Fin (2 * Fintype.card (ZMod 3) + 1))),
      B₀.IsSymmetricBIBD (2 * Fintype.card (ZMod 3) + 1) (Fintype.card (ZMod 3))
        ((Fintype.card (ZMod 3) - 1) / 2) :=
    ⟨Matrix.hadamardDesignFinset (m := 2) Matrix.hadamardEight,
      Matrix.isSymmetricBIBD_hadamardEight⟩
  have hcard : Fintype.card (Fin 7) = 1 + 2 * ∑ i ∈ Finset.Icc 1 1, Fintype.card (ZMod 3) ^ i := by
    decide
  simpa using exists_isSymmetricBIBD_of_isFieldBGW (V := Fin 7) hodd
    PaperLib.Matrix.isFieldBGW_one_unit_zmod_three hbase hcard

end PaperLib.Finset
