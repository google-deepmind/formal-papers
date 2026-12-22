module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Tensor Products and Check-Products of Linear Codes

This module develops pure tensor codewords, tensor products $C_1 \otimes C_2$, and check-products
$C_1 \boxplus C_2 = (C_1 \otimes R^{\iota_2}) \sqcup (R^{\iota_1} \otimes C_2)$ of linear codes on
Cartesian-product coordinate sets $\iota_1 \times \iota_2$:

1. **Pure tensor codewords**: `Coding.pureTensorCodeword x y` is the outer-product word
   $(i_1, i_2) \mapsto x(i_1) y(i_2)$, with bilinearity, nonvanishing over zero-divisor-free
   semirings, multiplicativity of Hamming weight (`Coding.hammingNorm_pureTensorCodeword`), and
   multiplicativity of the standard dot product (`Coding.dotProduct_pureTensorCodeword`).
2. **Tensor product codes**: `Coding.tensorProductCode C₁ C₂` is spanned by pure tensors
   $x \otimes y$ ($x \in C_1$, $y \in C_2$), equipped with lattice laws, zero-code
   characterization, pullback/puncturing/reindexing compatibility
   (`Coding.map_funLeft_prodMap_tensorProductCode`, `Coding.puncture_tensorProductCode`), and,
   over a field on finite coordinate sets, the slice characterization
   (`Coding.mem_tensorProductCode_iff`), product basis (`Coding.tensorProductCodeBasis`),
   dimension formula (`Coding.finrank_tensorProductCode`), and minimum distance formula
   (`Coding.hammingMinDist_tensorProductCode`).
3. **Check-product codes and Euclidean duality**: `Coding.checkProductCode C₁ C₂` equals
   `tensorProductCode C₁ ⊤ ⊔ tensorProductCode ⊤ C₂`. Over a field on finite coordinate sets, its
   summands intersect in `tensorProductCode C₁ C₂` (`Coding.tensorProductCode_top_inf_top`),
   Euclidean duality exchanges tensor products and check-products
   (`Coding.euclideanDual_tensorProductCode`, `Coding.euclideanDual_checkProductCode`), and
   `Coding.finrank_checkProductCode` computes
   $\dim_F(C_1 \boxplus C_2) = k_1 n_2 + n_1 k_2 - k_1 k_2$.
4. **Minimum distance and minimum-weight word classification of check-products**: via slice
   contractions (`Coding.contractLeftCodeword`, `Coding.contractRightCodeword`),
   `Coding.hammingMinDist_checkProductCode` and
   `Coding.hammingMinDist_euclideanDual_tensorProductCode` establish
   $d(C_1 \boxplus C_2) = \min(d(C_1), d(C_2))$ and
   $d((C_1 \otimes C_2)^\perp) = \min(d(C_1^\perp), d(C_2^\perp))$, while
   `Coding.mem_checkProductCode_and_hammingNorm_eq_iff` and
   `Coding.mem_checkProductCode_and_hammingNorm_eq_right_iff` classify all minimum-weight codewords
   when $2 \le d_1 < d_2$ (respectively $2 \le d_2 < d_1$).
5. **Concrete $\mathbb{F}_3$ benchmarks and sharpness**: ternary repetition and parity-check
   witnesses verify all parameter and classification theorems jointly and show that $d_1 < d_2$ in
   the single-slice classification cannot be weakened to $d_1 \le d_2$.

## Main declarations

* `Coding.pureTensorCodeword`, `Coding.pureTensorCodeword_def`,
  `Coding.pureTensorCodeword_apply`, `Coding.pureTensorCodeword_add_left`,
  `Coding.pureTensorCodeword_add_right`, `Coding.pureTensorCodeword_zero_left`,
  `Coding.pureTensorCodeword_zero_right`, `Coding.pureTensorCodeword_smul_left`,
  `Coding.pureTensorCodeword_smul_right`, `Coding.pureTensorCodeword_eq_zero_iff`,
  `Coding.hammingNorm_pureTensorCodeword`, `Coding.dotProduct_pureTensorCodeword`.
* `Coding.tensorProductCode`, `Coding.tensorProductCode_def`,
  `Coding.pureTensorCodeword_mem_tensorProductCode`, `Coding.tensorProductCode_mono`,
  `Coding.tensorProductCode_bot_left`, `Coding.tensorProductCode_bot_right`,
  `Coding.tensorProductCode_sup_left`, `Coding.tensorProductCode_sup_right`,
  `Coding.tensorProductCode_iSup_left`, `Coding.tensorProductCode_iSup_right`,
  `Coding.tensorProductCode_top_top`, `Coding.tensorProductCode_eq_bot_iff`,
  `Coding.map_funLeft_prodMap_tensorProductCode`,
  `Coding.map_funLeft_prodMap_subtype_tensorProductCode`,
  `Coding.puncture_tensorProductCode`, `Coding.reindex_prodCongr_tensorProductCode`,
  `Coding.reindex_prodComm_tensorProductCode`, `Coding.mem_tensorProductCode_iff`,
  `Coding.tensorProductCodeBasis`, `Coding.finrank_tensorProductCode`,
  `Coding.hammingMinDist_tensorProductCode`.
* `Coding.checkProductCode`, `Coding.checkProductCode_def`, `Coding.checkProductCode_mono`,
  `Coding.tensorProductCode_top_inf_top`, `Coding.euclideanDual_tensorProductCode`,
  `Coding.euclideanDual_checkProductCode`, `Coding.finrank_checkProductCode`.
* `Coding.contractLeftCodeword`, `Coding.contractRightCodeword`,
  `Coding.hammingNorm_contractLeftCodeword_le`, `Coding.hammingNorm_contractRightCodeword_le`,
  `Coding.contractLeftCodeword_mem_of_mem_checkProductCode`,
  `Coding.contractRightCodeword_mem_of_mem_checkProductCode`,
  `Coding.hammingMinDist_checkProductCode`,
  `Coding.hammingMinDist_euclideanDual_tensorProductCode`,
  `Coding.mem_checkProductCode_and_hammingNorm_eq_iff`,
  `Coding.mem_checkProductCode_and_hammingNorm_eq_right_iff`.
* `Coding.finrank_tensorProductCode_repetitionCode_zmod_three`,
  `Coding.hammingMinDist_tensorProductCode_repetitionCode_zmod_three`,
  `Coding.finrank_checkProductCode_repetitionCode_zmod_three`,
  `Coding.hammingMinDist_checkProductCode_repetitionCode_zmod_three`,
  `Coding.hammingMinDist_euclideanDual_tensorProductCode_singleParityCheckCode_zmod_three`,
  `Coding.mem_checkProductCode_repetitionCode_zmod_three_and_hammingNorm_eq_two_iff`,
  `Coding.exists_mem_checkProductCode_repetitionCode_zmod_three_hammingNorm_eq_two`,
  `Coding.exists_mem_checkProductCode_repetitionCode_eq_dist_not_single_col`.

## References

* Alix Barraud, *Dual of Algebraic Geometry codes from Hirzebruch surfaces*, arXiv:2509.07761
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Coding

open Finset Matrix Submodule TauCeti
open scoped BigOperators

/-! ### 1. Pure tensor codewords -/

section PureTensor

variable {R ι₁ ι₂ : Type*}

/-- The pure tensor (outer product) $(x \otimes y)(i_1, i_2) = x(i_1) y(i_2)$ of two words
$x \in R^{\iota_1}$ and $y \in R^{\iota_2}$. -/
def pureTensorCodeword [Mul R] (x : ι₁ → R) (y : ι₂ → R) : ι₁ × ι₂ → R :=
  fun p ↦ x p.1 * y p.2

/-- Explicit pointwise formula for `Coding.pureTensorCodeword`. -/
theorem pureTensorCodeword_def [Mul R] (x : ι₁ → R) (y : ι₂ → R) :
    pureTensorCodeword x y = fun p ↦ x p.1 * y p.2 := (rfl)

@[simp, grind =]
theorem pureTensorCodeword_apply [Mul R] (x : ι₁ → R) (y : ι₂ → R) (p : ι₁ × ι₂) :
    pureTensorCodeword x y p = x p.1 * y p.2 := (rfl)

/-- `Coding.pureTensorCodeword` distributes over addition in its left argument. -/
theorem pureTensorCodeword_add_left [Distrib R] (x₁ x₂ : ι₁ → R) (y : ι₂ → R) :
    pureTensorCodeword (x₁ + x₂) y = pureTensorCodeword x₁ y + pureTensorCodeword x₂ y :=
  funext fun p ↦ add_mul (x₁ p.1) (x₂ p.1) (y p.2)

/-- `Coding.pureTensorCodeword` distributes over addition in its right argument. -/
theorem pureTensorCodeword_add_right [Distrib R] (x : ι₁ → R) (y₁ y₂ : ι₂ → R) :
    pureTensorCodeword x (y₁ + y₂) = pureTensorCodeword x y₁ + pureTensorCodeword x y₂ :=
  funext fun p ↦ mul_add (x p.1) (y₁ p.2) (y₂ p.2)

/-- A pure tensor codeword with zero left factor is zero. -/
@[simp]
theorem pureTensorCodeword_zero_left [MulZeroClass R] (y : ι₂ → R) :
    pureTensorCodeword (0 : ι₁ → R) y = 0 :=
  funext fun p ↦ zero_mul (y p.2)

/-- A pure tensor codeword with zero right factor is zero. -/
@[simp]
theorem pureTensorCodeword_zero_right [MulZeroClass R] (x : ι₁ → R) :
    pureTensorCodeword x (0 : ι₂ → R) = 0 :=
  funext fun p ↦ mul_zero (x p.1)

/-- `Coding.pureTensorCodeword` commutes with negation in its left argument. -/
@[simp]
theorem pureTensorCodeword_neg_left [Ring R] (x : ι₁ → R) (y : ι₂ → R) :
    pureTensorCodeword (-x) y = -pureTensorCodeword x y :=
  funext fun p ↦ neg_mul (x p.1) (y p.2)

/-- `Coding.pureTensorCodeword` commutes with negation in its right argument. -/
@[simp]
theorem pureTensorCodeword_neg_right [Ring R] (x : ι₁ → R) (y : ι₂ → R) :
    pureTensorCodeword x (-y) = -pureTensorCodeword x y :=
  funext fun p ↦ mul_neg (x p.1) (y p.2)

/-- Scalar multiplication on the left factor pulls out of `Coding.pureTensorCodeword`. -/
theorem pureTensorCodeword_smul_left {S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (x : ι₁ → R) (y : ι₂ → R) :
    pureTensorCodeword (c • x) y = c • pureTensorCodeword x y :=
  funext fun p ↦ smul_mul_assoc c (x p.1) (y p.2)

/-- Scalar multiplication on the right factor pulls out of `Coding.pureTensorCodeword`. -/
theorem pureTensorCodeword_smul_right {S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (x : ι₁ → R) (y : ι₂ → R) :
    pureTensorCodeword x (c • y) = c • pureTensorCodeword x y :=
  funext fun p ↦ mul_smul_comm c (x p.1) (y p.2)

/-- Over an alphabet with zero and no zero divisors, a pure tensor codeword vanishes if and only if
at least one of its two factors vanishes. -/
@[simp]
theorem pureTensorCodeword_eq_zero_iff [MulZeroClass R] [NoZeroDivisors R]
    {x : ι₁ → R} {y : ι₂ → R} :
    pureTensorCodeword x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · exact .inl hx
    · obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hx
      exact .inr (funext fun i₂ ↦ (mul_eq_zero.mp (congrFun h (i₁, i₂))).resolve_left hi₁)
  · rintro (rfl | rfl) <;> simp

/-- The pure tensor of two standard unit words is the standard unit word at the pair coordinate. -/
theorem pureTensorCodeword_single_single [MulZeroOneClass R] [DecidableEq ι₁] [DecidableEq ι₂]
    (i₁ : ι₁) (i₂ : ι₂) :
    pureTensorCodeword (Pi.single i₁ 1 : ι₁ → R) (Pi.single i₂ 1 : ι₂ → R) =
      (Pi.single (i₁, i₂) 1 : ι₁ × ι₂ → R) := by
  ext ⟨j₁, j₂⟩
  by_cases h₁ : j₁ = i₁ <;> by_cases h₂ : j₂ = i₂ <;> simp [h₁, h₂, Prod.mk.injEq]

/-- Over a semiring with no zero divisors, the Hamming weight of a pure tensor codeword is the
product of the Hamming weights of its two factors. -/
theorem hammingNorm_pureTensorCodeword [Semiring R] [NoZeroDivisors R] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq R] (x : ι₁ → R) (y : ι₂ → R) :
    hammingNorm (pureTensorCodeword x y) = hammingNorm x * hammingNorm y := by
  simp only [hammingNorm]
  have hfilter :
      (Finset.univ.filter fun p : ι₁ × ι₂ ↦ pureTensorCodeword x y p ≠ 0) =
        (Finset.univ.filter fun i₁ : ι₁ ↦ x i₁ ≠ 0) ×ˢ
          (Finset.univ.filter fun i₂ : ι₂ ↦ y i₂ ≠ 0) := by
    ext ⟨i₁, i₂⟩
    simp
  rw [hfilter, Finset.card_product]

/-- Over a commutative semiring, the standard dot product of two pure tensor codewords is the
product of the dot products of their respective factors. -/
theorem dotProduct_pureTensorCodeword [CommSemiring R] [Fintype ι₁] [Fintype ι₂]
    (x₁ x₂ : ι₁ → R) (y₁ y₂ : ι₂ → R) :
    pureTensorCodeword x₁ y₁ ⬝ᵥ pureTensorCodeword x₂ y₂ = (x₁ ⬝ᵥ x₂) * (y₁ ⬝ᵥ y₂) := by
  simp only [dotProduct, pureTensorCodeword_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ mul_mul_mul_comm (x₁ i₁) (y₁ i₂) (x₂ i₁) (y₂ i₂)

private lemma hammingNorm_prod_eq_sum_fst {A : Type*} [Fintype ι₁] [Fintype ι₂]
    [Zero A] [DecidableEq A] (w : ι₁ × ι₂ → A) :
    hammingNorm w = ∑ i₁ : ι₁, hammingNorm (fun i₂ ↦ w (i₁, i₂)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type]

private lemma hammingNorm_prod_eq_sum_snd {A : Type*} [Fintype ι₁] [Fintype ι₂]
    [Zero A] [DecidableEq A] (w : ι₁ × ι₂ → A) :
    hammingNorm w = ∑ i₂ : ι₂, hammingNorm (fun i₁ ↦ w (i₁, i₂)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type_right]

private lemma hammingNorm_single_one [Semiring R] [Nontrivial R] [Fintype ι₁]
    [DecidableEq ι₁] [DecidableEq R] (i : ι₁) :
    hammingNorm (Pi.single i 1 : ι₁ → R) = 1 := by
  rw [hammingNorm, Finset.card_eq_one]
  exact ⟨i, by ext j; by_cases hj : j = i <;> simp [hj]⟩

private lemma hammingNorm_finset_sum_le {A γ : Type*} [Fintype ι₁] [AddCommMonoid A]
    [DecidableEq A] (s : Finset γ) (f : γ → ι₁ → A) :
    hammingNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, hammingNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hammingNorm_add_le (f a) (∑ b ∈ s, f b)).trans (Nat.add_le_add_left ih _)

private lemma toAddSubgroup_ne_bot_of_ne_bot {M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {C : Submodule R M} (hC : C ≠ ⊥) : C.toAddSubgroup ≠ ⊥ :=
  fun h ↦ hC (Submodule.toAddSubgroup_injective h)

end PureTensor

/-! ### 2. Tensor product of linear codes -/

section TensorProductSemiring

variable {R ι₁ ι₂ κ₁ κ₂ : Type*} [CommSemiring R]

/-- The tensor product $C_1 \otimes C_2 \le R^{\iota_1 \times \iota_2}$ of two linear codes over a
commutative semiring $R$, defined as the $R$-submodule spanned by all pure tensor codewords
$x \otimes y$ with $x \in C_1$ and $y \in C_2$. -/
def tensorProductCode (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    LinearCode R (ι₁ × ι₂) :=
  Submodule.span R {w | ∃ x ∈ C₁, ∃ y ∈ C₂, pureTensorCodeword x y = w}

/-- Explicit `Submodule.span` formula for `Coding.tensorProductCode`. -/
theorem tensorProductCode_def (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    tensorProductCode C₁ C₂ =
      Submodule.span R {w | ∃ x ∈ C₁, ∃ y ∈ C₂, pureTensorCodeword x y = w} := (rfl)

/-- Every pure tensor of codewords from $C_1$ and $C_2$ belongs to `tensorProductCode C₁ C₂`. -/
theorem pureTensorCodeword_mem_tensorProductCode
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂} {x : ι₁ → R} {y : ι₂ → R}
    (hx : x ∈ C₁) (hy : y ∈ C₂) :
    pureTensorCodeword x y ∈ tensorProductCode C₁ C₂ :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- `tensorProductCode C₁ C₂` is contained in a code $D$ if and only if every pure tensor of
codewords from $C_1$ and $C_2$ belongs to $D$. -/
theorem tensorProductCode_le_iff
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂} {D : LinearCode R (ι₁ × ι₂)} :
    tensorProductCode C₁ C₂ ≤ D ↔
      ∀ x ∈ C₁, ∀ y ∈ C₂, pureTensorCodeword x y ∈ D := by
  rw [tensorProductCode_def, Submodule.span_le]
  constructor
  · exact fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- `Coding.tensorProductCode` is monotone in both constituent codes. -/
@[gcongr]
theorem tensorProductCode_mono {C₁ C₁' : LinearCode R ι₁} {C₂ C₂' : LinearCode R ι₂}
    (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    tensorProductCode C₁ C₂ ≤ tensorProductCode C₁' C₂' :=
  tensorProductCode_le_iff.mpr fun _ hx _ hy ↦
    pureTensorCodeword_mem_tensorProductCode (h₁ hx) (h₂ hy)

/-- Tensoring with the zero code on the left yields the zero code. -/
@[simp]
theorem tensorProductCode_bot_left (C₂ : LinearCode R ι₂) :
    tensorProductCode (⊥ : LinearCode R ι₁) C₂ = ⊥ := by
  refine le_bot_iff.mp (tensorProductCode_le_iff.mpr ?_)
  rintro x rfl y _
  simp

/-- Tensoring with the zero code on the right yields the zero code. -/
@[simp]
theorem tensorProductCode_bot_right (C₁ : LinearCode R ι₁) :
    tensorProductCode C₁ (⊥ : LinearCode R ι₂) = ⊥ := by
  refine le_bot_iff.mp (tensorProductCode_le_iff.mpr ?_)
  rintro x _ y rfl
  simp

/-- `Coding.tensorProductCode` distributes over binary sums of codes in its left argument. -/
@[simp]
theorem tensorProductCode_sup_left (C₁ C₁' : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    tensorProductCode (C₁ ⊔ C₁') C₂ = tensorProductCode C₁ C₂ ⊔ tensorProductCode C₁' C₂ := by
  refine le_antisymm (tensorProductCode_le_iff.mpr fun x hx y hy ↦ ?_)
    (sup_le (tensorProductCode_mono le_sup_left le_rfl)
      (tensorProductCode_mono le_sup_right le_rfl))
  obtain ⟨x₁, hx₁, x₁', hx₁', rfl⟩ := Submodule.mem_sup.mp hx
  rw [pureTensorCodeword_add_left]
  exact Submodule.add_mem_sup (pureTensorCodeword_mem_tensorProductCode hx₁ hy)
    (pureTensorCodeword_mem_tensorProductCode hx₁' hy)

/-- `Coding.tensorProductCode` distributes over binary sums of codes in its right argument. -/
@[simp]
theorem tensorProductCode_sup_right (C₁ : LinearCode R ι₁) (C₂ C₂' : LinearCode R ι₂) :
    tensorProductCode C₁ (C₂ ⊔ C₂') = tensorProductCode C₁ C₂ ⊔ tensorProductCode C₁ C₂' := by
  refine le_antisymm (tensorProductCode_le_iff.mpr fun x hx y hy ↦ ?_)
    (sup_le (tensorProductCode_mono le_rfl le_sup_left)
      (tensorProductCode_mono le_rfl le_sup_right))
  obtain ⟨y₂, hy₂, y₂', hy₂', rfl⟩ := Submodule.mem_sup.mp hy
  rw [pureTensorCodeword_add_right]
  exact Submodule.add_mem_sup (pureTensorCodeword_mem_tensorProductCode hx hy₂)
    (pureTensorCodeword_mem_tensorProductCode hx hy₂')

/-- `Coding.tensorProductCode` distributes over arbitrary indexed suprema in its left argument. -/
theorem tensorProductCode_iSup_left {α : Type*}
    (C₁ : α → LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    tensorProductCode (⨆ a, C₁ a) C₂ = ⨆ a, tensorProductCode (C₁ a) C₂ := by
  let S : LinearCode R (ι₁ × ι₂) := ⨆ a, tensorProductCode (C₁ a) C₂
  refine le_antisymm (tensorProductCode_le_iff.mpr fun x hx y hy ↦ ?_)
    (iSup_le fun a ↦ tensorProductCode_mono (le_iSup C₁ a) le_rfl)
  refine Submodule.iSup_induction C₁ (motive := fun x ↦ pureTensorCodeword x y ∈ S) hx
    (fun a x hx ↦ Submodule.mem_iSup_of_mem a (pureTensorCodeword_mem_tensorProductCode hx hy))
    (by simp) fun x₁ x₂ ih₁ ih₂ ↦ ?_
  rw [pureTensorCodeword_add_left]
  exact S.add_mem ih₁ ih₂

/-- `Coding.tensorProductCode` distributes over arbitrary indexed suprema in its right argument. -/
theorem tensorProductCode_iSup_right {α : Type*}
    (C₁ : LinearCode R ι₁) (C₂ : α → LinearCode R ι₂) :
    tensorProductCode C₁ (⨆ a, C₂ a) = ⨆ a, tensorProductCode C₁ (C₂ a) := by
  let S : LinearCode R (ι₁ × ι₂) := ⨆ a, tensorProductCode C₁ (C₂ a)
  refine le_antisymm (tensorProductCode_le_iff.mpr fun x hx y hy ↦ ?_)
    (iSup_le fun a ↦ tensorProductCode_mono le_rfl (le_iSup C₂ a))
  refine Submodule.iSup_induction C₂ (motive := fun y ↦ pureTensorCodeword x y ∈ S) hy
    (fun a y hy ↦ Submodule.mem_iSup_of_mem a (pureTensorCodeword_mem_tensorProductCode hx hy))
    (by simp) fun y₁ y₂ ih₁ ih₂ ↦ ?_
  rw [pureTensorCodeword_add_right]
  exact S.add_mem ih₁ ih₂

/-- On finite coordinate sets, the tensor product of the two ambient word spaces is the full
product word space. -/
@[simp]
theorem tensorProductCode_top_top [Finite ι₁] [Finite ι₂] :
    tensorProductCode (⊤ : LinearCode R ι₁) (⊤ : LinearCode R ι₂) = ⊤ := by
  classical
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ p : ι₁ × ι₂,
      w p • pureTensorCodeword (Pi.single p.1 1 : ι₁ → R) (Pi.single p.2 1 : ι₂ → R) := by
    ext ⟨i₁, i₂⟩
    simp [pureTensorCodeword_single_single, Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact sum_mem fun p _ ↦ smul_mem _ _
    (pureTensorCodeword_mem_tensorProductCode Submodule.mem_top Submodule.mem_top)

/-- Over a commutative semiring with no zero divisors, a tensor product code is the zero code if
and only if at least one constituent code is the zero code. -/
@[simp]
theorem tensorProductCode_eq_bot_iff [NoZeroDivisors R]
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂} :
    tensorProductCode C₁ C₂ = ⊥ ↔ C₁ = ⊥ ∨ C₂ = ⊥ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff C₁).mp hne.1
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff C₂).mp hne.2
    have hmem : pureTensorCodeword x y ∈ (⊥ : LinearCode R (ι₁ × ι₂)) :=
      h ▸ pureTensorCodeword_mem_tensorProductCode hx hy
    simp only [Submodule.mem_bot, pureTensorCodeword_eq_zero_iff] at hmem
    exact hmem.elim hx0 hy0
  · rintro (rfl | rfl) <;> simp

/-- Every codeword in `tensorProductCode C₁ C₂` has row slices in $C_2$ and column slices in
$C_1$. -/
theorem slice_mem_of_mem_tensorProductCode
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂} {w : ι₁ × ι₂ → R}
    (hw : w ∈ tensorProductCode C₁ C₂) :
    (∀ i₁, (fun i₂ ↦ w (i₁, i₂)) ∈ C₂) ∧ (∀ i₂, (fun i₁ ↦ w (i₁, i₂)) ∈ C₁) := by
  refine ⟨fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
  · change w ∈ C₂.comap (LinearMap.funLeft R R (Prod.mk i₁))
    exact (tensorProductCode_le_iff.mpr fun x _ y hy ↦ C₂.smul_mem (x i₁) hy) hw
  · change w ∈ C₁.comap (LinearMap.funLeft R R (fun i₁ ↦ (i₁, i₂)))
    refine (tensorProductCode_le_iff.mpr fun x hx y _ ↦ ?_) hw
    change (fun i₁ ↦ x i₁ * y i₂) ∈ C₁
    have hsmul : (fun i₁ ↦ x i₁ * y i₂) = y i₂ • x := funext fun i₁ ↦ mul_comm (x i₁) (y i₂)
    exact hsmul ▸ C₁.smul_mem (y i₂) hx

/-- Pulling back a tensor product code along a product of coordinate maps `Prod.map f₁ f₂` equals
the tensor product of the pulled-back constituent codes. -/
theorem map_funLeft_prodMap_tensorProductCode
    (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) (f₁ : κ₁ → ι₁) (f₂ : κ₂ → ι₂) :
    (tensorProductCode C₁ C₂).map (LinearMap.funLeft R R (Prod.map f₁ f₂)) =
      tensorProductCode (C₁.map (LinearMap.funLeft R R f₁))
        (C₂.map (LinearMap.funLeft R R f₂)) := by
  rw [tensorProductCode_def, tensorProductCode_def, LinearMap.map_span]
  congr 1
  ext w'
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨LinearMap.funLeft R R f₁ x, Submodule.mem_map_of_mem hx,
      LinearMap.funLeft R R f₂ y, Submodule.mem_map_of_mem hy, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨pureTensorCodeword x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

/-- Pulling back `tensorProductCode C₁ C₂` along `Prod.swap` swaps the two constituent codes. -/
theorem map_funLeft_prodSwap_tensorProductCode
    (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    (tensorProductCode C₁ C₂).map (LinearMap.funLeft R R Prod.swap) =
      tensorProductCode C₂ C₁ := by
  rw [tensorProductCode_def, tensorProductCode_def, LinearMap.map_span]
  congr 1
  ext w'
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, x, hx, funext fun ⟨i₂, i₁⟩ ↦ mul_comm (y i₂) (x i₁)⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨pureTensorCodeword x y, ⟨x, hx, y, hy, rfl⟩,
      funext fun ⟨i₂, i₁⟩ ↦ mul_comm (x i₁) (y i₂)⟩

end TensorProductSemiring

/-! ### 3. Slice characterization, basis, dimension, puncturing, and minimum distance -/

section TensorProductField

variable {F ι₁ ι₂ κ₁ κ₂ : Type*} [Field F]

/-- Restricting a tensor product code along subtype inclusions `s₁ → ι₁` and `s₂ → ι₂` yields the
tensor product of the punctured constituent codes. -/
theorem map_funLeft_prodMap_subtype_tensorProductCode
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) (s₁ : Set ι₁) (s₂ : Set ι₂) :
    (tensorProductCode C₁ C₂).map
        (LinearMap.funLeft F F (Prod.map (Subtype.val : s₁ → ι₁) (Subtype.val : s₂ → ι₂))) =
      tensorProductCode (puncture C₁ s₁) (puncture C₂ s₂) := by
  rw [puncture_def, puncture_def, map_funLeft_prodMap_tensorProductCode]

/-- Puncturing a tensor product code to a Cartesian product `s₁ ×ˢ s₂` of retained coordinate sets
agrees with the tensor product of the punctured codes along `Equiv.Set.prod s₁ s₂`. -/
theorem puncture_tensorProductCode
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) (s₁ : Set ι₁) (s₂ : Set ι₂) :
    puncture (tensorProductCode C₁ C₂) (s₁ ×ˢ s₂) =
      reindex (tensorProductCode (puncture C₁ s₁) (puncture C₂ s₂)) (Equiv.Set.prod s₁ s₂) := by
  rw [puncture_def, reindex_def, ← map_funLeft_prodMap_subtype_tensorProductCode,
    ← Submodule.map_comp]
  rfl

/-- Reindexing a tensor product code along a product equivalence `e₁.prodCongr e₂` reindexes the
two constituent codes separately. -/
theorem reindex_prodCongr_tensorProductCode
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    reindex (tensorProductCode C₁ C₂) (e₁.prodCongr e₂) =
      tensorProductCode (reindex C₁ e₁) (reindex C₂ e₂) := by
  rw [reindex_def, reindex_def, reindex_def]
  exact map_funLeft_prodMap_tensorProductCode C₁ C₂ e₁ e₂

/-- Reindexing a tensor product code by swapping the two coordinate factors swaps the two codes. -/
theorem reindex_prodComm_tensorProductCode
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    reindex (tensorProductCode C₁ C₂) (Equiv.prodComm ι₂ ι₁) =
      tensorProductCode C₂ C₁ := by
  rw [reindex_def]
  exact map_funLeft_prodSwap_tensorProductCode C₁ C₂

/-- Given bases `b₁` of $C_1$ and `b₂` of $C_2$, the pure tensor codewords
`pureTensorCodeword (b₁ k₁) (b₂ k₂)` form an $F$-basis of `tensorProductCode C₁ C₂`. -/
noncomputable def tensorProductCodeBasis
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂}
    (b₁ : Module.Basis κ₁ F C₁) (b₂ : Module.Basis κ₂ F C₂) :
    Module.Basis (κ₁ × κ₂) F (tensorProductCode C₁ C₂) := by
  refine Module.Basis.mk
    (v := fun p : κ₁ × κ₂ ↦
      ⟨pureTensorCodeword (b₁ p.1 : ι₁ → F) (b₂ p.2 : ι₂ → F),
        pureTensorCodeword_mem_tensorProductCode (b₁ p.1).property (b₂ p.2).property⟩) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hg p hp
    have hval : ∑ q ∈ s, g q • pureTensorCodeword (b₁ q.1 : ι₁ → F) (b₂ q.2 : ι₂ → F) = 0 := by
      simpa using congrArg Subtype.val hg
    classical
    let s₁ : Finset κ₁ := s.image Prod.fst
    let s₂ : Finset κ₂ := s.image Prod.snd
    have hsub : s ⊆ s₁ ×ˢ s₂ := fun q hq ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    have hprod : ∑ k₁ ∈ s₁, ∑ k₂ ∈ s₂,
        (if (k₁, k₂) ∈ s then g (k₁, k₂) else 0) •
          pureTensorCodeword (b₁ k₁ : ι₁ → F) (b₂ k₂ : ι₂ → F) = 0 := by
      rw [← Finset.sum_product']
      have hite :
          (∑ q ∈ s₁ ×ˢ s₂,
            (if q ∈ s then g q else 0) •
              pureTensorCodeword (b₁ q.1 : ι₁ → F) (b₂ q.2 : ι₂ → F)) =
            ∑ q ∈ s, g q • pureTensorCodeword (b₁ q.1 : ι₁ → F) (b₂ q.2 : ι₂ → F) := by
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun q hq ↦ by simp only [hq, ↓reduceIte]
        · exact fun q _ hq ↦ by simp only [hq, ↓reduceIte, zero_smul]
      exact hite.trans hval
    let z : κ₁ → C₂ := fun k₁ ↦
      ∑ k₂ ∈ s₂, (if (k₁, k₂) ∈ s then g (k₁, k₂) else 0) • b₂ k₂
    have hz : ∀ i₂ : ι₂, (z p.1 : ι₂ → F) i₂ = 0 := by
      intro i₂
      have hC₁ : ∑ k₁ ∈ s₁, (z k₁ : ι₂ → F) i₂ • b₁ k₁ = 0 := by
        apply Subtype.ext
        ext i₁
        have heval := congrFun hprod (i₁, i₂)
        simp only [Finset.sum_apply, Pi.smul_apply, pureTensorCodeword_apply, smul_eq_mul,
          Pi.zero_apply] at heval
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, z, Finset.sum_mul]
        refine Eq.trans ?_ heval
        exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
      exact linearIndependent_iff'.mp b₁.linearIndependent s₁
        (fun k₁ ↦ (z k₁ : ι₂ → F) i₂) hC₁ p.1 (Finset.mem_image_of_mem _ hp)
    have hp₂ : (if (p.1, p.2) ∈ s then g (p.1, p.2) else 0) = 0 :=
      linearIndependent_iff'.mp b₂.linearIndependent s₂
        (fun k₂ ↦ if (p.1, k₂) ∈ s then g (p.1, k₂) else 0) (Subtype.ext (funext hz)) p.2
        (Finset.mem_image_of_mem _ hp)
    simpa [hp] using hp₂
  · rw [top_le_iff, eq_top_iff]
    let v : κ₁ × κ₂ → tensorProductCode C₁ C₂ := fun p ↦
      ⟨pureTensorCodeword (b₁ p.1 : ι₁ → F) (b₂ p.2 : ι₂ → F),
        pureTensorCodeword_mem_tensorProductCode (b₁ p.1).property (b₂ p.2).property⟩
    let S : LinearCode F (ι₁ × ι₂) :=
      (Submodule.span F (Set.range v)).map (tensorProductCode C₁ C₂).subtype
    have hmemS : ∀ k₁ : κ₁, ∀ k₂ : κ₂,
        pureTensorCodeword (b₁ k₁ : ι₁ → F) (b₂ k₂ : ι₂ → F) ∈ S := fun k₁ k₂ ↦
      Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range.mpr ⟨(k₁, k₂), rfl⟩))
    have hstep₁ : ∀ k₁ : κ₁, ∀ y : C₂,
        pureTensorCodeword (b₁ k₁ : ι₁ → F) (y : ι₂ → F) ∈ S := by
      intro k₁ y
      let L₁ : C₂ →ₗ[F] (ι₁ × ι₂ → F) :=
        { toFun := fun y' ↦ pureTensorCodeword (b₁ k₁ : ι₁ → F) (y' : ι₂ → F)
          map_add' := fun y₁ y₂ ↦ pureTensorCodeword_add_right _ _ _
          map_smul' := fun c y' ↦ pureTensorCodeword_smul_right c _ _ }
      have htop : S.comap L₁ = ⊤ := by
        rw [eq_top_iff, ← b₂.span_eq, Submodule.span_le]
        rintro _ ⟨k₂, rfl⟩
        exact hmemS k₁ k₂
      have hy : y ∈ S.comap L₁ := by rw [htop]; trivial
      exact hy
    have hstep₂ : tensorProductCode C₁ C₂ ≤ S := by
      refine tensorProductCode_le_iff.mpr fun x hx y hy ↦ ?_
      let L₂ : C₁ →ₗ[F] (ι₁ × ι₂ → F) :=
        { toFun := fun x' ↦ pureTensorCodeword (x' : ι₁ → F) y
          map_add' := fun x₁ x₂ ↦ pureTensorCodeword_add_left _ _ _
          map_smul' := fun c x' ↦ pureTensorCodeword_smul_left c _ _ }
      have htop : S.comap L₂ = ⊤ := by
        rw [eq_top_iff, ← b₁.span_eq, Submodule.span_le]
        rintro _ ⟨k₁, rfl⟩
        exact hstep₁ k₁ ⟨y, hy⟩
      have hx' : (⟨x, hx⟩ : C₁) ∈ S.comap L₂ := by rw [htop]; trivial
      exact hx'
    intro w _
    obtain ⟨w', hw', hw'_eq⟩ := hstep₂ w.property
    exact Subtype.ext hw'_eq ▸ hw'

@[simp]
theorem coe_tensorProductCodeBasis_apply
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂}
    (b₁ : Module.Basis κ₁ F C₁) (b₂ : Module.Basis κ₂ F C₂) (p : κ₁ × κ₂) :
    ((tensorProductCodeBasis b₁ b₂ p : tensorProductCode C₁ C₂) : ι₁ × ι₂ → F) =
      pureTensorCodeword (b₁ p.1 : ι₁ → F) (b₂ p.2 : ι₂ → F) := by
  simp [tensorProductCodeBasis]

section FiniteFieldCoords

/-- Over a field when the first coordinate set $\iota_1$ is finite, a word
$w \in F^{\iota_1 \times \iota_2}$ belongs to `tensorProductCode C₁ C₂` if and only if every row
slice belongs to $C_2$ and every column slice belongs to $C_1$. -/
theorem mem_tensorProductCode_iff [Finite ι₁]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} {w : ι₁ × ι₂ → F} :
    w ∈ tensorProductCode C₁ C₂ ↔
      (∀ i₁, (fun i₂ ↦ w (i₁, i₂)) ∈ C₂) ∧ (∀ i₂, (fun i₁ ↦ w (i₁, i₂)) ∈ C₁) := by
  refine ⟨slice_mem_of_mem_tensorProductCode, ?_⟩
  rintro ⟨hrow, hcol⟩
  classical
  cases nonempty_fintype ι₁
  let b₁ := Module.finBasis F C₁
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl C₁
  let Φ : Fin (Module.finrank F C₁) → ((ι₁ → F) →ₗ[F] F) :=
    fun k ↦ (b₁.coord k).comp (C₁.projectionOnto Q hQ)
  let y : Fin (Module.finrank F C₁) → (ι₂ → F) :=
    fun k i₂ ↦ Φ k (fun i₁ ↦ w (i₁, i₂))
  have hy : ∀ k, y k ∈ C₂ := by
    intro k
    have hy_eq : y k = ∑ i₁ : ι₁, Φ k (Pi.single i₁ 1 : ι₁ → F) • (fun i₂ ↦ w (i₁, i₂)) := by
      ext i₂
      have hexp : (fun i₁ ↦ w (i₁, i₂)) = ∑ i₁ : ι₁, w (i₁, i₂) • (Pi.single i₁ 1 : ι₁ → F) := by
        ext i₁
        simp [Finset.sum_apply, Pi.single_apply]
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hexp, map_sum]
      exact Finset.sum_congr rfl fun i₁ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    exact hy_eq ▸ sum_mem fun i₁ _ ↦ C₂.smul_mem _ (hrow i₁)
  have hw_eq : w = ∑ k, pureTensorCodeword (b₁ k : ι₁ → F) (y k) := by
    ext ⟨i₁, i₂⟩
    let c : C₁ := ⟨fun i₁' ↦ w (i₁', i₂), hcol i₂⟩
    have hc := congrFun (congrArg Subtype.val (b₁.sum_repr c)) i₁
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, pureTensorCodeword_apply] at hc ⊢
    change (c : ι₁ → F) i₁ = ∑ k, (b₁ k : ι₁ → F) i₁ * y k i₂
    rw [← hc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hΦ : y k i₂ = b₁.repr c k := by
      change b₁.coord k (C₁.projectionOnto Q hQ c.val) = b₁.repr c k
      rw [Submodule.projectionOnto_apply_left hQ c, Module.Basis.coord_apply]
    rw [hΦ, mul_comm]
  exact hw_eq ▸ sum_mem fun k _ ↦ pureTensorCodeword_mem_tensorProductCode (b₁ k).property (hy k)

/-- Over a field on finite coordinate sets, the dimension of `tensorProductCode C₁ C₂` is the
product of the dimensions of $C_1$ and $C_2$. -/
@[simp]
theorem finrank_tensorProductCode [Finite ι₁] [Finite ι₂]
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    Module.finrank F (tensorProductCode C₁ C₂) =
      Module.finrank F C₁ * Module.finrank F C₂ := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  rw [Module.finrank_eq_card_basis
    (tensorProductCodeBasis (Module.finBasis F C₁) (Module.finBasis F C₂)),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

variable [Fintype ι₁] [Fintype ι₂]

/-- Over a field on finite coordinate sets, the minimum Hamming distance of the tensor product of
two nonzero linear codes is the product of their minimum Hamming distances. -/
theorem hammingMinDist_tensorProductCode [DecidableEq F]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} (h₁ : C₁ ≠ ⊥) (h₂ : C₂ ≠ ⊥) :
    (tensorProductCode C₁ C₂ : Set (ι₁ × ι₂ → F)).hammingMinDist =
      (C₁ : Set (ι₁ → F)).hammingMinDist * (C₂ : Set (ι₂ → F)).hammingMinDist := by
  have h₁₂ : tensorProductCode C₁ C₂ ≠ ⊥ := by simp [h₁, h₂]
  obtain ⟨x, hx, hx0, hxd⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (toAddSubgroup_ne_bot_of_ne_bot h₁)
  obtain ⟨y, hy, hy0, hyd⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (toAddSubgroup_ne_bot_of_ne_bot h₂)
  apply le_antisymm
  · have hmem : pureTensorCodeword x y ∈ tensorProductCode C₁ C₂ :=
      pureTensorCodeword_mem_tensorProductCode hx hy
    have hne : pureTensorCodeword x y ≠ 0 := by simp [hx0, hy0]
    calc
      (tensorProductCode C₁ C₂ : Set (ι₁ × ι₂ → F)).hammingMinDist ≤
          hammingNorm (pureTensorCodeword x y) :=
        Set.hammingMinDist_le_hammingNorm (tensorProductCode C₁ C₂).zero_mem hmem hne
      _ = (C₁ : Set (ι₁ → F)).hammingMinDist * (C₂ : Set (ι₂ → F)).hammingMinDist := by
        rw [hammingNorm_pureTensorCodeword, hxd, hyd]
        rfl
  · refine (Set.le_hammingMinDist_iff_hammingNorm
        (toAddSubgroup_ne_bot_of_ne_bot h₁₂)).mpr fun w hw hw0 ↦ ?_
    obtain ⟨hrow, hcol⟩ := mem_tensorProductCode_iff.mp hw
    obtain ⟨⟨i₁₀, i₂₀⟩, hw_ne⟩ := Function.ne_iff.mp hw0
    classical
    let S : Finset ι₁ := Finset.univ.filter fun i₁ ↦ (fun i₂ ↦ w (i₁, i₂)) ≠ 0
    have hcol_ne : (fun i₁ ↦ w (i₁, i₂₀)) ≠ 0 := fun h ↦ hw_ne (congrFun h i₁₀)
    have hd₁_le : (C₁ : Set (ι₁ → F)).hammingMinDist ≤ #S :=
      (Set.hammingMinDist_le_hammingNorm C₁.zero_mem (hcol i₂₀) hcol_ne).trans
        (Finset.card_le_card fun i₁ hi₁ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi₁ ⊢
          exact fun h ↦ hi₁ (congrFun h i₂₀))
    calc
      (C₁ : Set (ι₁ → F)).hammingMinDist * (C₂ : Set (ι₂ → F)).hammingMinDist ≤
          #S * (C₂ : Set (ι₂ → F)).hammingMinDist := Nat.mul_le_mul_right _ hd₁_le
      _ = ∑ _i₁ ∈ S, (C₂ : Set (ι₂ → F)).hammingMinDist := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i₁ ∈ S, hammingNorm (fun i₂ ↦ w (i₁, i₂)) := Finset.sum_le_sum fun i₁ hi₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi₁
        exact Set.hammingMinDist_le_hammingNorm C₂.zero_mem (hrow i₁) hi₁
      _ ≤ ∑ i₁ : ι₁, hammingNorm (fun i₂ ↦ w (i₁, i₂)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = hammingNorm w := (hammingNorm_prod_eq_sum_fst w).symm

end FiniteFieldCoords

end TensorProductField

/-! ### 4. Check-product of linear codes and Euclidean duality -/

section CheckProductSemiring

variable {R ι₁ ι₂ : Type*} [CommSemiring R]

/-- The check-product
$C_1 \boxplus C_2 = (C_1 \otimes R^{\iota_2}) \sqcup (R^{\iota_1} \otimes C_2)$ of two linear codes
over a commutative semiring $R$. -/
def checkProductCode (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    LinearCode R (ι₁ × ι₂) :=
  tensorProductCode C₁ ⊤ ⊔ tensorProductCode ⊤ C₂

/-- Explicit supremum formula for `Coding.checkProductCode`. -/
theorem checkProductCode_def (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    checkProductCode C₁ C₂ = tensorProductCode C₁ ⊤ ⊔ tensorProductCode ⊤ C₂ := (rfl)

/-- `Coding.checkProductCode` is monotone in both constituent codes. -/
@[gcongr]
theorem checkProductCode_mono {C₁ C₁' : LinearCode R ι₁} {C₂ C₂' : LinearCode R ι₂}
    (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    checkProductCode C₁ C₂ ≤ checkProductCode C₁' C₂' :=
  sup_le_sup (tensorProductCode_mono h₁ le_rfl) (tensorProductCode_mono le_rfl h₂)

/-- `tensorProductCode C₁ C₂` is contained in `checkProductCode C₁ C₂`. -/
theorem tensorProductCode_le_checkProductCode
    (C₁ : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    tensorProductCode C₁ C₂ ≤ checkProductCode C₁ C₂ :=
  (tensorProductCode_mono le_rfl le_top).trans le_sup_left

/-- A pure tensor with left factor in $C_1$ and arbitrary right factor belongs to
`checkProductCode C₁ C₂`. -/
theorem pureTensorCodeword_mem_checkProductCode_left
    {C₁ : LinearCode R ι₁} (C₂ : LinearCode R ι₂) {x : ι₁ → R} (hx : x ∈ C₁) (y : ι₂ → R) :
    pureTensorCodeword x y ∈ checkProductCode C₁ C₂ :=
  Submodule.mem_sup_left (pureTensorCodeword_mem_tensorProductCode hx Submodule.mem_top)

/-- A pure tensor with arbitrary left factor and right factor in $C_2$ belongs to
`checkProductCode C₁ C₂`. -/
theorem pureTensorCodeword_mem_checkProductCode_right
    (C₁ : LinearCode R ι₁) {C₂ : LinearCode R ι₂} (x : ι₁ → R) {y : ι₂ → R} (hy : y ∈ C₂) :
    pureTensorCodeword x y ∈ checkProductCode C₁ C₂ :=
  Submodule.mem_sup_right (pureTensorCodeword_mem_tensorProductCode Submodule.mem_top hy)

@[simp]
theorem checkProductCode_bot_left (C₂ : LinearCode R ι₂) :
    checkProductCode (⊥ : LinearCode R ι₁) C₂ = tensorProductCode ⊤ C₂ := by
  simp [checkProductCode_def]

@[simp]
theorem checkProductCode_bot_right (C₁ : LinearCode R ι₁) :
    checkProductCode C₁ (⊥ : LinearCode R ι₂) = tensorProductCode C₁ ⊤ := by
  simp [checkProductCode_def]

/-- The check-product of two zero codes is the zero code. -/
theorem checkProductCode_bot_bot :
    checkProductCode (⊥ : LinearCode R ι₁) (⊥ : LinearCode R ι₂) = ⊥ := by
  simp [checkProductCode_def]

/-- `Coding.checkProductCode` distributes over binary sums in its left argument. -/
theorem checkProductCode_sup_left (C₁ C₁' : LinearCode R ι₁) (C₂ : LinearCode R ι₂) :
    checkProductCode (C₁ ⊔ C₁') C₂ = checkProductCode C₁ C₂ ⊔ checkProductCode C₁' C₂ := by
  simp only [checkProductCode_def, tensorProductCode_sup_left]
  ac_rfl

/-- `Coding.checkProductCode` distributes over binary sums in its right argument. -/
theorem checkProductCode_sup_right (C₁ : LinearCode R ι₁) (C₂ C₂' : LinearCode R ι₂) :
    checkProductCode C₁ (C₂ ⊔ C₂') = checkProductCode C₁ C₂ ⊔ checkProductCode C₁ C₂' := by
  simp only [checkProductCode_def, tensorProductCode_sup_right]
  ac_rfl

end CheckProductSemiring

section CheckProductField

variable {F ι₁ ι₂ : Type*} [Field F]

/-- Reindexing `checkProductCode C₁ C₂` by swapping the coordinate factors swaps $C_1$ and
$C_2$. -/
theorem reindex_prodComm_checkProductCode (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    reindex (checkProductCode C₁ C₂) (Equiv.prodComm ι₂ ι₁) =
      checkProductCode C₂ C₁ := by
  rw [checkProductCode_def, reindex_sup, reindex_prodComm_tensorProductCode,
    reindex_prodComm_tensorProductCode, checkProductCode_def, sup_comm]

/-- Restricting `checkProductCode C₁ C₂` along subtype inclusions `s₁ → ι₁` and `s₂ → ι₂` yields
the check-product of the punctured codes. -/
theorem map_funLeft_prodMap_subtype_checkProductCode
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) (s₁ : Set ι₁) (s₂ : Set ι₂) :
    (checkProductCode C₁ C₂).map
        (LinearMap.funLeft F F (Prod.map (Subtype.val : s₁ → ι₁) (Subtype.val : s₂ → ι₂))) =
      checkProductCode (puncture C₁ s₁) (puncture C₂ s₂) := by
  rw [checkProductCode_def, Submodule.map_sup, map_funLeft_prodMap_subtype_tensorProductCode,
    map_funLeft_prodMap_subtype_tensorProductCode, puncture_top, puncture_top,
    checkProductCode_def]

/-- Puncturing `checkProductCode C₁ C₂` to `s₁ ×ˢ s₂` agrees with the check-product of the
punctured codes along `Equiv.Set.prod s₁ s₂`. -/
theorem puncture_checkProductCode
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) (s₁ : Set ι₁) (s₂ : Set ι₂) :
    puncture (checkProductCode C₁ C₂) (s₁ ×ˢ s₂) =
      reindex (checkProductCode (puncture C₁ s₁) (puncture C₂ s₂)) (Equiv.Set.prod s₁ s₂) := by
  rw [puncture_def, reindex_def, ← map_funLeft_prodMap_subtype_checkProductCode,
    ← Submodule.map_comp]
  rfl

section FiniteFieldCheckProduct

/-- Over a field when $\iota_1$ is finite, the two summands $C_1 \otimes F^{\iota_2}$ and
$F^{\iota_1} \otimes C_2$ of `checkProductCode C₁ C₂` intersect in `tensorProductCode C₁ C₂`. -/
theorem tensorProductCode_top_inf_top [Finite ι₁]
    (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    tensorProductCode C₁ (⊤ : LinearCode F ι₂) ⊓ tensorProductCode (⊤ : LinearCode F ι₁) C₂ =
      tensorProductCode C₁ C₂ := by
  ext w
  simp only [Submodule.mem_inf, mem_tensorProductCode_iff, Submodule.mem_top, implies_true,
    true_and, and_true]
  exact and_comm

variable [Fintype ι₁] [Fintype ι₂]

private lemma euclideanDual_tensorProductCode_top_right (C₁ : LinearCode F ι₁) :
    (tensorProductCode C₁ (⊤ : LinearCode F ι₂)).euclideanDual =
      tensorProductCode C₁.euclideanDual (⊤ : LinearCode F ι₂) := by
  classical
  ext w
  rw [tensorProductCode_def, Submodule.mem_euclideanDual_span, mem_tensorProductCode_iff]
  simp only [Submodule.mem_top, implies_true, true_and, Submodule.mem_euclideanDual]
  constructor
  · intro hw i₂ x hx
    have hmem : pureTensorCodeword x (Pi.single i₂ 1 : ι₂ → F) ∈
        {z | ∃ x' ∈ C₁, ∃ y' : ι₂ → F, pureTensorCodeword x' y' = z} :=
      ⟨x, hx, Pi.single i₂ 1, rfl⟩
    have hsingle := hw hmem
    simp only [dotProduct, pureTensorCodeword_apply, Fintype.sum_prod_type] at hsingle
    rw [← hsingle]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · simp
    · exact fun j₂ _ hj₂ ↦ by simp [hj₂]
    · exact fun hi₂ ↦ False.elim (hi₂ (Finset.mem_univ i₂))
  · rintro hw _ ⟨x, hx, y, rfl⟩
    simp only [dotProduct, pureTensorCodeword_apply, Fintype.sum_prod_type_right]
    have hzero : ∀ i₂ : ι₂, ∑ i₁ : ι₁, x i₁ * y i₂ * w (i₁, i₂) = 0 := fun i₂ ↦ by
      have hcol : ∑ i₁ : ι₁, x i₁ * w (i₁, i₂) = 0 := hw i₂ x hx
      calc
        ∑ i₁ : ι₁, x i₁ * y i₂ * w (i₁, i₂) = y i₂ * ∑ i₁ : ι₁, x i₁ * w (i₁, i₂) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i₁ _ ↦ by ring
        _ = 0 := by rw [hcol, mul_zero]
    simp [hzero]

private lemma euclideanDual_tensorProductCode_top_left (C₂ : LinearCode F ι₂) :
    (tensorProductCode (⊤ : LinearCode F ι₁) C₂).euclideanDual =
      tensorProductCode (⊤ : LinearCode F ι₁) C₂.euclideanDual := by
  rw [← reindex_prodComm_tensorProductCode C₂ ⊤, euclideanDual_reindex,
    euclideanDual_tensorProductCode_top_right, reindex_prodComm_tensorProductCode]

/-- Over a field on finite coordinate sets, the Euclidean dual of `checkProductCode C₁ C₂` is the
tensor product of the Euclidean duals $C_1^\perp \otimes C_2^\perp$. -/
theorem euclideanDual_checkProductCode (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    (checkProductCode C₁ C₂).euclideanDual =
      tensorProductCode C₁.euclideanDual C₂.euclideanDual := by
  rw [checkProductCode_def, Submodule.euclideanDual_sup,
    euclideanDual_tensorProductCode_top_right, euclideanDual_tensorProductCode_top_left,
    tensorProductCode_top_inf_top]

/-- Over a field on finite coordinate sets, the Euclidean dual of `tensorProductCode C₁ C₂` is the
check-product of the Euclidean duals $C_1^\perp \boxplus C_2^\perp$. -/
theorem euclideanDual_tensorProductCode (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    (tensorProductCode C₁ C₂).euclideanDual =
      checkProductCode C₁.euclideanDual C₂.euclideanDual := by
  apply Submodule.euclideanDual_injective
  rw [Submodule.euclideanDual_euclideanDual, euclideanDual_checkProductCode,
    Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_euclideanDual]

/-- Over a field on finite coordinate sets, the dimension of `checkProductCode C₁ C₂` satisfies
$\dim_F(C_1 \boxplus C_2) = k_1 n_2 + n_1 k_2 - k_1 k_2$. -/
theorem finrank_checkProductCode (C₁ : LinearCode F ι₁) (C₂ : LinearCode F ι₂) :
    Module.finrank F (checkProductCode C₁ C₂) =
      Module.finrank F C₁ * Fintype.card ι₂ + Fintype.card ι₁ * Module.finrank F C₂ -
        Module.finrank F C₁ * Module.finrank F C₂ := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (tensorProductCode C₁ (⊤ : LinearCode F ι₂))
    (tensorProductCode (⊤ : LinearCode F ι₁) C₂)
  rw [← checkProductCode_def, tensorProductCode_top_inf_top, finrank_tensorProductCode,
    finrank_tensorProductCode, finrank_tensorProductCode, finrank_top, finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hgrass
  omega

end FiniteFieldCheckProduct

end CheckProductField

/-! ### 5. Contractions, minimum distance, and minimum-weight word classification -/

section Contraction

variable {R ι₁ ι₂ : Type*}

/-- Left slice contraction $(u \star w)(i_2) = \sum_{i_1} u(i_1) w(i_1, i_2)$ of a product word
$w \in R^{\iota_1 \times \iota_2}$ against $u \in R^{\iota_1}$. -/
def contractLeftCodeword [Semiring R] [Fintype ι₁] (u : ι₁ → R) (w : ι₁ × ι₂ → R) : ι₂ → R :=
  fun i₂ ↦ ∑ i₁ : ι₁, u i₁ * w (i₁, i₂)

/-- Explicit formula for `Coding.contractLeftCodeword`. -/
theorem contractLeftCodeword_def [Semiring R] [Fintype ι₁]
    (u : ι₁ → R) (w : ι₁ × ι₂ → R) :
    contractLeftCodeword u w = fun i₂ ↦ ∑ i₁ : ι₁, u i₁ * w (i₁, i₂) := (rfl)

@[simp, grind =]
theorem contractLeftCodeword_apply [Semiring R] [Fintype ι₁]
    (u : ι₁ → R) (w : ι₁ × ι₂ → R) (i₂ : ι₂) :
    contractLeftCodeword u w i₂ = ∑ i₁ : ι₁, u i₁ * w (i₁, i₂) := (rfl)

/-- Right slice contraction $(w \star v)(i_1) = \sum_{i_2} w(i_1, i_2) v(i_2)$ of a product word
$w \in R^{\iota_1 \times \iota_2}$ against $v \in R^{\iota_2}$. -/
def contractRightCodeword [Semiring R] [Fintype ι₂] (w : ι₁ × ι₂ → R) (v : ι₂ → R) : ι₁ → R :=
  fun i₁ ↦ ∑ i₂ : ι₂, w (i₁, i₂) * v i₂

/-- Explicit formula for `Coding.contractRightCodeword`. -/
theorem contractRightCodeword_def [Semiring R] [Fintype ι₂]
    (w : ι₁ × ι₂ → R) (v : ι₂ → R) :
    contractRightCodeword w v = fun i₁ ↦ ∑ i₂ : ι₂, w (i₁, i₂) * v i₂ := (rfl)

@[simp, grind =]
theorem contractRightCodeword_apply [Semiring R] [Fintype ι₂]
    (w : ι₁ × ι₂ → R) (v : ι₂ → R) (i₁ : ι₁) :
    contractRightCodeword w v i₁ = ∑ i₂ : ι₂, w (i₁, i₂) * v i₂ := (rfl)

/-- Left contraction never increases Hamming weight. -/
theorem hammingNorm_contractLeftCodeword_le [Semiring R] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq R] (u : ι₁ → R) (w : ι₁ × ι₂ → R) :
    hammingNorm (contractLeftCodeword u w) ≤ hammingNorm w := by
  classical
  let S : Finset ι₂ := Finset.univ.filter fun i₂ ↦ (fun i₁ ↦ w (i₁, i₂)) ≠ 0
  have hsub : (Finset.univ.filter fun i₂ ↦ contractLeftCodeword u w i₂ ≠ 0) ⊆ S := by
    intro i₂ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, contractLeftCodeword_apply, S]
      at hi₂ ⊢
    exact fun hcol ↦ hi₂ (by simp [fun i₁ ↦ congrFun hcol i₁])
  calc
    hammingNorm (contractLeftCodeword u w) ≤ #S := Finset.card_le_card hsub
    _ = ∑ _i₂ ∈ S, 1 := by simp
    _ ≤ ∑ i₂ ∈ S, hammingNorm (fun i₁ ↦ w (i₁, i₂)) := Finset.sum_le_sum fun i₂ hi₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi₂
      exact Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hi₂)
    _ ≤ ∑ i₂ : ι₂, hammingNorm (fun i₁ ↦ w (i₁, i₂)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = hammingNorm w := (hammingNorm_prod_eq_sum_snd w).symm

/-- Right contraction never increases Hamming weight. -/
theorem hammingNorm_contractRightCodeword_le [CommSemiring R] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq R] (w : ι₁ × ι₂ → R) (v : ι₂ → R) :
    hammingNorm (contractRightCodeword w v) ≤ hammingNorm w := by
  have heq : contractRightCodeword w v = contractLeftCodeword v (w ∘ Equiv.prodComm ι₂ ι₁) := by
    ext i₁
    simp only [contractRightCodeword_apply, contractLeftCodeword_apply, Function.comp_apply,
      Equiv.prodComm_apply]
    exact Finset.sum_congr rfl fun i₂ _ ↦ mul_comm (w (i₁, i₂)) (v i₂)
  rw [heq, ← Equiv.hammingNorm_comp (Equiv.prodComm ι₂ ι₁) w]
  exact hammingNorm_contractLeftCodeword_le v (w ∘ Equiv.prodComm ι₂ ι₁)

end Contraction

section CheckProductMinDist

variable {F ι₁ ι₂ : Type*} [Field F]

/-- Contracting a codeword $w \in C_1 \boxplus C_2$ on the left with any $u \in C_1^\perp$ produces
a codeword in $C_2$. -/
theorem contractLeftCodeword_mem_of_mem_checkProductCode [Fintype ι₁]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} {w : ι₁ × ι₂ → F}
    (hw : w ∈ checkProductCode C₁ C₂) {u : ι₁ → F} (hu : u ∈ C₁.euclideanDual) :
    contractLeftCodeword u w ∈ C₂ := by
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
  have h₁ : contractLeftCodeword u w₁ = 0 :=
    funext fun i₂ ↦ Submodule.mem_euclideanDual'.mp hu _ ((mem_tensorProductCode_iff.mp hw₁).2 i₂)
  have h₂ : contractLeftCodeword u w₂ = ∑ i₁ : ι₁, u i₁ • (fun i₂ ↦ w₂ (i₁, i₂)) := by
    ext i₂; simp [Finset.sum_apply]
  have hadd : contractLeftCodeword u (w₁ + w₂) =
      contractLeftCodeword u w₁ + contractLeftCodeword u w₂ := by
    ext i₂; simp [mul_add, Finset.sum_add_distrib]
  rw [hadd, h₁, zero_add, h₂]
  exact sum_mem fun i₁ _ ↦ C₂.smul_mem _ ((mem_tensorProductCode_iff.mp hw₂).1 i₁)

/-- Contracting a codeword $w \in C_1 \boxplus C_2$ on the right with any $v \in C_2^\perp$ produces
a codeword in $C_1$. -/
theorem contractRightCodeword_mem_of_mem_checkProductCode [Fintype ι₂]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} {w : ι₁ × ι₂ → F}
    (hw : w ∈ checkProductCode C₁ C₂) {v : ι₂ → F} (hv : v ∈ C₂.euclideanDual) :
    contractRightCodeword w v ∈ C₁ := by
  have hw' : w ∘ Equiv.prodComm ι₂ ι₁ ∈ checkProductCode C₂ C₁ := by
    rw [← reindex_prodComm_checkProductCode]
    exact mem_reindex.mpr ⟨w, hw, fun _ ↦ rfl⟩
  have heq : contractRightCodeword w v = contractLeftCodeword v (w ∘ Equiv.prodComm ι₂ ι₁) := by
    ext i₁
    simp only [contractRightCodeword_apply, contractLeftCodeword_apply, Function.comp_apply,
      Equiv.prodComm_apply]
    exact Finset.sum_congr rfl fun i₂ _ ↦ mul_comm (w (i₁, i₂)) (v i₂)
  exact heq ▸ contractLeftCodeword_mem_of_mem_checkProductCode hw' hv

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq F]

/-- Over a field on finite nonempty coordinate sets, the minimum Hamming distance of the
check-product of two nonzero codes is the minimum of their minimum Hamming distances. -/
theorem hammingMinDist_checkProductCode
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} [Nonempty ι₁] [Nonempty ι₂]
    (h₁ : C₁ ≠ ⊥) (h₂ : C₂ ≠ ⊥) :
    (checkProductCode C₁ C₂ : Set (ι₁ × ι₂ → F)).hammingMinDist =
      min (C₁ : Set (ι₁ → F)).hammingMinDist (C₂ : Set (ι₂ → F)).hammingMinDist := by
  classical
  obtain ⟨i₁₀⟩ := ‹Nonempty ι₁›
  obtain ⟨i₂₀⟩ := ‹Nonempty ι₂›
  obtain ⟨c₁, hc₁, hc₁0, hc₁d⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (toAddSubgroup_ne_bot_of_ne_bot h₁)
  obtain ⟨c₂, hc₂, hc₂0, hc₂d⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (toAddSubgroup_ne_bot_of_ne_bot h₂)
  have hw₁_mem : pureTensorCodeword c₁ (Pi.single i₂₀ 1 : ι₂ → F) ∈ checkProductCode C₁ C₂ :=
    pureTensorCodeword_mem_checkProductCode_left C₂ hc₁ _
  have hw₁_ne : pureTensorCodeword c₁ (Pi.single i₂₀ 1 : ι₂ → F) ≠ 0 := by
    simp [hc₁0, Pi.single_eq_zero_iff]
  have hw₂_mem : pureTensorCodeword (Pi.single i₁₀ 1 : ι₁ → F) c₂ ∈ checkProductCode C₁ C₂ :=
    pureTensorCodeword_mem_checkProductCode_right C₁ _ hc₂
  have hw₂_ne : pureTensorCodeword (Pi.single i₁₀ 1 : ι₁ → F) c₂ ≠ 0 := by
    simp [hc₂0, Pi.single_eq_zero_iff]
  have hcheck_ne : checkProductCode C₁ C₂ ≠ ⊥ := fun hbot ↦
    hw₁_ne (by simpa only [hbot, Submodule.mem_bot] using hw₁_mem)
  apply le_antisymm
  · refine le_min ?_ ?_
    · calc
        (checkProductCode C₁ C₂ : Set (ι₁ × ι₂ → F)).hammingMinDist ≤
            hammingNorm (pureTensorCodeword c₁ (Pi.single i₂₀ 1 : ι₂ → F)) :=
          Set.hammingMinDist_le_hammingNorm (checkProductCode C₁ C₂).zero_mem hw₁_mem hw₁_ne
        _ = (C₁ : Set (ι₁ → F)).hammingMinDist := by
          rw [hammingNorm_pureTensorCodeword, hammingNorm_single_one, mul_one, hc₁d]; rfl
    · calc
        (checkProductCode C₁ C₂ : Set (ι₁ × ι₂ → F)).hammingMinDist ≤
            hammingNorm (pureTensorCodeword (Pi.single i₁₀ 1 : ι₁ → F) c₂) :=
          Set.hammingMinDist_le_hammingNorm (checkProductCode C₁ C₂).zero_mem hw₂_mem hw₂_ne
        _ = (C₂ : Set (ι₂ → F)).hammingMinDist := by
          rw [hammingNorm_pureTensorCodeword, hammingNorm_single_one, one_mul, hc₂d]; rfl
  · refine (Set.le_hammingMinDist_iff_hammingNorm
        (toAddSubgroup_ne_bot_of_ne_bot hcheck_ne)).mpr fun w hw hw0 ↦ ?_
    by_cases hcontr : ∃ u ∈ C₁.euclideanDual, contractLeftCodeword u w ≠ 0
    · obtain ⟨u, hu, huw⟩ := hcontr
      have huC₂ := contractLeftCodeword_mem_of_mem_checkProductCode hw hu
      exact (min_le_right _ _).trans
        ((Set.hammingMinDist_le_hammingNorm C₂.zero_mem huC₂ huw).trans
          (hammingNorm_contractLeftCodeword_le u w))
    · push Not at hcontr
      obtain ⟨⟨i₁, i₂⟩, hwij⟩ := Function.ne_iff.mp hw0
      have hcol_mem : (fun i₁' ↦ w (i₁', i₂)) ∈ C₁ := by
        rw [← Submodule.euclideanDual_euclideanDual C₁, Submodule.mem_euclideanDual]
        exact fun u hu ↦ congrFun (hcontr u hu) i₂
      have hcol_ne : (fun i₁' ↦ w (i₁', i₂)) ≠ 0 := fun h ↦ hwij (congrFun h i₁)
      have hcol_le : hammingNorm (fun i₁' ↦ w (i₁', i₂)) ≤ hammingNorm w := by
        rw [hammingNorm_prod_eq_sum_snd]
        exact Finset.single_le_sum (f := fun j ↦ hammingNorm (fun i₁' ↦ w (i₁', j)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₂)
      exact (min_le_left _ _).trans
        ((Set.hammingMinDist_le_hammingNorm C₁.zero_mem hcol_mem hcol_ne).trans hcol_le)

/-- Over a field on finite nonempty coordinate sets, the minimum Hamming distance of the Euclidean
dual of `tensorProductCode C₁ C₂` is $\min(d(C_1^\perp), d(C_2^\perp))$ whenever both duals are
nonzero. -/
theorem hammingMinDist_euclideanDual_tensorProductCode
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} [Nonempty ι₁] [Nonempty ι₂]
    (h₁ : C₁.euclideanDual ≠ ⊥) (h₂ : C₂.euclideanDual ≠ ⊥) :
    ((tensorProductCode C₁ C₂).euclideanDual : Set (ι₁ × ι₂ → F)).hammingMinDist =
      min (C₁.euclideanDual : Set (ι₁ → F)).hammingMinDist
        (C₂.euclideanDual : Set (ι₂ → F)).hammingMinDist := by
  rw [euclideanDual_tensorProductCode]
  exact hammingMinDist_checkProductCode h₁ h₂

private lemma exists_mem_euclideanDual_eq_zero_ne_zero_of_three_le_hammingMinDist
    {C₂ : LinearCode F ι₂} (h₂ : C₂ ≠ ⊥)
    (hd₂ : 3 ≤ (C₂ : Set (ι₂ → F)).hammingMinDist) {j₁ j₂ : ι₂} (hj : j₁ ≠ j₂) :
    ∃ v ∈ C₂.euclideanDual, v j₁ = 0 ∧ v j₂ ≠ 0 := by
  classical
  have hC₂_le : ∀ y ∈ C₂, y ≠ 0 → 3 ≤ hammingNorm y := fun y hy hy0 ↦
    hd₂.trans ((Set.le_hammingMinDist_iff_hammingNorm
      (toAddSubgroup_ne_bot_of_ne_bot h₂)).mp le_rfl y hy hy0)
  by_contra! hall
  by_cases hex : ∃ v₀ ∈ C₂.euclideanDual, v₀ j₁ ≠ 0
  · obtain ⟨v₀, hv₀, hv₀j₁⟩ := hex
    let α : F := v₀ j₂ / v₀ j₁
    let c : ι₂ → F := (Pi.single j₂ 1 : ι₂ → F) - α • (Pi.single j₁ 1 : ι₂ → F)
    have hc_mem : c ∈ C₂ := by
      rw [← Submodule.euclideanDual_euclideanDual C₂, Submodule.mem_euclideanDual']
      intro v hv
      have hv' : v - (v j₁ / v₀ j₁) • v₀ ∈ C₂.euclideanDual :=
        C₂.euclideanDual.sub_mem hv (C₂.euclideanDual.smul_mem _ hv₀)
      have hv'j₁ : (v - (v j₁ / v₀ j₁) • v₀) j₁ = 0 := by simp [div_mul_cancel₀ _ hv₀j₁]
      have hv'j₂ : v j₂ - (v j₁ / v₀ j₁) * v₀ j₂ = 0 := hall _ hv' hv'j₁
      have hrel : v j₂ = α * v j₁ := by
        rw [sub_eq_zero] at hv'j₂; rw [hv'j₂]; simp only [α]; ring
      simp [c, smul_dotProduct, hrel]
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have := congrFun hc0 j₂
      simp [c, hj.symm] at this
    have hc_wt : hammingNorm c ≤ 2 := by
      have hadd := hammingNorm_add_le (Pi.single j₂ 1 : ι₂ → F) (-(α • (Pi.single j₁ 1 : ι₂ → F)))
      rw [← sub_eq_add_neg, hammingNorm_neg, hammingNorm_single_one] at hadd
      have hsmul : hammingNorm (α • (Pi.single j₁ 1 : ι₂ → F)) ≤ 1 := by
        rw [← hammingNorm_single_one (R := F) j₁]
        refine Finset.card_le_card fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
          smul_eq_mul] at hk ⊢
        exact right_ne_zero_of_mul hk
      dsimp only [c]
      omega
    exact absurd (hC₂_le c hc_mem hc_ne) (by omega)
  · push Not at hex
    have hsingle_mem : (Pi.single j₁ 1 : ι₂ → F) ∈ C₂ := by
      rw [← Submodule.euclideanDual_euclideanDual C₂, Submodule.mem_euclideanDual']
      exact fun v hv ↦ by simp [hex v hv]
    have hsingle_ne : (Pi.single j₁ 1 : ι₂ → F) ≠ 0 := by simp [Pi.single_eq_zero_iff]
    have hwt := hC₂_le _ hsingle_mem hsingle_ne
    rw [hammingNorm_single_one] at hwt
    omega

/-- **Classification of minimum-weight codewords in a check-product ($2 \le d_1 < d_2$).**
Let $C_1 \le F^{\iota_1}$ and $C_2 \le F^{\iota_2}$ be nonzero linear codes with minimum distances
satisfying $2 \le d(C_1) < d(C_2)$. A word $w \in F^{\iota_1 \times \iota_2}$ belongs to
`checkProductCode C₁ C₂` and has Hamming weight $d(C_1)$ if and only if $w = c \otimes e_j$ for
some coordinate $j \in \iota_2$ and some minimum-weight codeword $c \in C_1$. -/
theorem mem_checkProductCode_and_hammingNorm_eq_iff [DecidableEq ι₂]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂}
    (h₁ : C₁ ≠ ⊥) (h₂ : C₂ ≠ ⊥)
    (hd₁ : 2 ≤ (C₁ : Set (ι₁ → F)).hammingMinDist)
    (hd : (C₁ : Set (ι₁ → F)).hammingMinDist < (C₂ : Set (ι₂ → F)).hammingMinDist)
    {w : ι₁ × ι₂ → F} :
    w ∈ checkProductCode C₁ C₂ ∧ hammingNorm w = (C₁ : Set (ι₁ → F)).hammingMinDist ↔
      ∃ (j : ι₂) (c : ι₁ → F),
        c ∈ C₁ ∧ hammingNorm c = (C₁ : Set (ι₁ → F)).hammingMinDist ∧
          w = pureTensorCodeword c (Pi.single j 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hw, hwt⟩
    have hC₁_le : ∀ x ∈ C₁, x ≠ 0 → (C₁ : Set (ι₁ → F)).hammingMinDist ≤ hammingNorm x := by
      simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
        (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot_of_ne_bot h₁)).mp le_rfl
    have hC₂_le : ∀ y ∈ C₂, y ≠ 0 → (C₂ : Set (ι₂ → F)).hammingMinDist ≤ hammingNorm y := by
      simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
        (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot_of_ne_bot h₂)).mp le_rfl
    have hw_ne : w ≠ 0 := fun hw0 ↦ by rw [hw0, hammingNorm_zero] at hwt; omega
    obtain ⟨⟨i₁₀, j₀⟩, hwij₀⟩ := Function.ne_iff.mp hw_ne
    have hcol_j₀ : (fun i₁ ↦ w (i₁, j₀)) ≠ 0 := fun h ↦ hwij₀ (congrFun h i₁₀)
    have hsingle_col : ∀ j : ι₂, j ≠ j₀ → (fun i₁ ↦ w (i₁, j)) = 0 := by
      intro j₁ hj₁
      by_contra hcol_j₁
      obtain ⟨v₁, hv₁, hv₁_j₁, hv₁_j₀⟩ :=
        exists_mem_euclideanDual_eq_zero_ne_zero_of_three_le_hammingMinDist h₂ (by omega) hj₁
      have hkill : ∀ j' : ι₂, (fun i₁ ↦ w (i₁, j')) ≠ 0 →
          ∀ v ∈ C₂.euclideanDual, v j' = 0 → contractRightCodeword w v = 0 := by
        intro j' hj' v hv hvj'
        have hmem_C₁ := contractRightCodeword_mem_of_mem_checkProductCode hw hv
        have hexp : contractRightCodeword w v =
            ∑ j ∈ Finset.univ.erase j', v j • (fun i₁ ↦ w (i₁, j)) := by
          ext i₁
          simp only [contractRightCodeword_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), hvj', mul_zero, zero_add]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm (w (i₁, j)) (v j)
        have hj'_pos : 0 < hammingNorm (fun i₁ ↦ w (i₁, j')) :=
          Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hj')
        have hsum_erase : hammingNorm (fun i₁ ↦ w (i₁, j')) +
            ∑ j ∈ Finset.univ.erase j', hammingNorm (fun i₁ ↦ w (i₁, j)) =
            (C₁ : Set (ι₁ → F)).hammingMinDist := by
          rw [Finset.add_sum_erase Finset.univ (fun j ↦ hammingNorm (fun i₁ ↦ w (i₁, j)))
            (Finset.mem_univ j'), ← hammingNorm_prod_eq_sum_snd, hwt]
        have hle_sum : hammingNorm (contractRightCodeword w v) ≤
            ∑ j ∈ Finset.univ.erase j', hammingNorm (fun i₁ ↦ w (i₁, j)) := by
          rw [hexp]
          refine (hammingNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine Finset.card_le_card fun i₁ hi₁ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
            smul_eq_mul] at hi₁ ⊢
          exact right_ne_zero_of_mul hi₁
        by_contra hne
        exact absurd (hC₁_le _ hmem_C₁ hne) (by omega)
      have hall_v : ∀ v ∈ C₂.euclideanDual, contractRightCodeword w v = 0 := by
        intro v hv
        let u : ι₂ → F := v - (v j₀ / v₁ j₀) • v₁
        let z : ι₂ → F := (v j₀ / v₁ j₀) • v₁
        have hu : u ∈ C₂.euclideanDual :=
          C₂.euclideanDual.sub_mem hv (C₂.euclideanDual.smul_mem _ hv₁)
        have hz : z ∈ C₂.euclideanDual := C₂.euclideanDual.smul_mem _ hv₁
        have huj₀ : u j₀ = 0 := by simp [u, div_mul_cancel₀ _ hv₁_j₀]
        have hzj₁ : z j₁ = 0 := by simp [z, hv₁_j₁]
        have hv_eq : v = u + z := by simp [u, z]
        have hadd : contractRightCodeword w (u + z) =
            contractRightCodeword w u + contractRightCodeword w z := by
          ext i₁; simp [mul_add, Finset.sum_add_distrib]
        rw [hv_eq, hadd, hkill j₀ hcol_j₀ u hu huj₀, hkill j₁ hcol_j₁ z hz hzj₁, add_zero]
      have hrow_mem : (fun j ↦ w (i₁₀, j)) ∈ C₂ := by
        rw [← Submodule.euclideanDual_euclideanDual C₂, Submodule.mem_euclideanDual']
        exact fun v hv ↦ congrFun (hall_v v hv) i₁₀
      have hrow_ne : (fun j ↦ w (i₁₀, j)) ≠ 0 := fun h ↦ hwij₀ (congrFun h j₀)
      have hrow_le : hammingNorm (fun j ↦ w (i₁₀, j)) ≤ hammingNorm w := by
        rw [hammingNorm_prod_eq_sum_fst]
        exact Finset.single_le_sum (f := fun i₁ ↦ hammingNorm (fun j ↦ w (i₁, j)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁₀)
      have := (hC₂_le _ hrow_mem hrow_ne).trans hrow_le
      omega
    let c : ι₁ → F := fun i₁ ↦ w (i₁, j₀)
    have hw_pure : w = pureTensorCodeword c (Pi.single j₀ 1 : ι₂ → F) := by
      ext ⟨i₁, j⟩
      by_cases hj : j = j₀
      · subst hj; simp [c]
      · simp [hj, congrFun (hsingle_col j hj) i₁]
    have hc_wt : hammingNorm c = (C₁ : Set (ι₁ → F)).hammingMinDist := by
      have := hwt
      rw [hw_pure, hammingNorm_pureTensorCodeword, hammingNorm_single_one, mul_one] at this
      exact this
    have hnotMem : (Pi.single j₀ 1 : ι₂ → F) ∉ C₂ := fun hmem ↦ by
      have hne : (Pi.single j₀ 1 : ι₂ → F) ≠ 0 := by simp [Pi.single_eq_zero_iff]
      have := hC₂_le _ hmem hne
      rw [hammingNorm_single_one] at this
      omega
    have ⟨v, hv, hvj₀⟩ : ∃ v ∈ C₂.euclideanDual, v j₀ ≠ 0 := by
      by_contra! hall
      refine hnotMem ?_
      rw [← Submodule.euclideanDual_euclideanDual C₂, Submodule.mem_euclideanDual']
      exact fun v hv ↦ by simp [hall v hv]
    have hvc_mem : v j₀ • c ∈ C₁ := by
      have hcontr_mem := contractRightCodeword_mem_of_mem_checkProductCode hw hv
      have hcontr_eq : contractRightCodeword w v = v j₀ • c := by
        ext i₁
        rw [hw_pure, contractRightCodeword_apply, Finset.sum_eq_single j₀]
        · simp [mul_comm]
        · exact fun j _ hj ↦ by simp [hj]
        · exact fun hj₀ ↦ False.elim (hj₀ (Finset.mem_univ j₀))
      rwa [hcontr_eq] at hcontr_mem
    exact ⟨j₀, c, by simpa [inv_smul_smul₀ hvj₀] using C₁.smul_mem (v j₀)⁻¹ hvc_mem,
      hc_wt, hw_pure⟩
  · rintro ⟨j, c, hc, hcw, rfl⟩
    refine ⟨pureTensorCodeword_mem_checkProductCode_left C₂ hc _, ?_⟩
    rw [hammingNorm_pureTensorCodeword, hammingNorm_single_one, mul_one, hcw]

/-- **Symmetric classification of minimum-weight codewords in a check-product ($2 \le d_2 < d_1$).**
Let $C_1 \le F^{\iota_1}$ and $C_2 \le F^{\iota_2}$ be nonzero linear codes with minimum distances
satisfying $2 \le d(C_2) < d(C_1)$. A word $w \in F^{\iota_1 \times \iota_2}$ belongs to
`checkProductCode C₁ C₂` and has Hamming weight $d(C_2)$ if and only if $w = e_i \otimes c$ for
some coordinate $i \in \iota_1$ and some minimum-weight codeword $c \in C_2$. -/
theorem mem_checkProductCode_and_hammingNorm_eq_right_iff [DecidableEq ι₁]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂}
    (h₁ : C₁ ≠ ⊥) (h₂ : C₂ ≠ ⊥)
    (hd₂ : 2 ≤ (C₂ : Set (ι₂ → F)).hammingMinDist)
    (hd : (C₂ : Set (ι₂ → F)).hammingMinDist < (C₁ : Set (ι₁ → F)).hammingMinDist)
    {w : ι₁ × ι₂ → F} :
    w ∈ checkProductCode C₁ C₂ ∧ hammingNorm w = (C₂ : Set (ι₂ → F)).hammingMinDist ↔
      ∃ (i : ι₁) (c : ι₂ → F),
        c ∈ C₂ ∧ hammingNorm c = (C₂ : Set (ι₂ → F)).hammingMinDist ∧
          w = pureTensorCodeword (Pi.single i 1) c := by
  let w' : ι₂ × ι₁ → F := w ∘ Equiv.prodComm ι₂ ι₁
  have hmem_iff : w ∈ checkProductCode C₁ C₂ ↔ w' ∈ checkProductCode C₂ C₁ := by
    rw [← reindex_prodComm_checkProductCode C₁ C₂, mem_reindex]
    exact ⟨fun hw ↦ ⟨w, hw, fun _ ↦ rfl⟩,
      fun ⟨u, hu, huw⟩ ↦ by convert hu using 1; ext ⟨i₁, i₂⟩; exact (huw (i₂, i₁)).symm⟩
  have hwt_eq : hammingNorm w = hammingNorm w' :=
    (Equiv.hammingNorm_comp (Equiv.prodComm ι₂ ι₁) w).symm
  rw [hmem_iff, hwt_eq, mem_checkProductCode_and_hammingNorm_eq_iff h₂ h₁ hd₂ hd]
  constructor
  · rintro ⟨i, c, hc, hcw, hw'⟩
    refine ⟨i, c, hc, hcw, funext fun ⟨i₁, i₂⟩ ↦ ?_⟩
    simpa [w', pureTensorCodeword_apply, mul_comm] using congrFun hw' (i₂, i₁)
  · rintro ⟨i, c, hc, hcw, rfl⟩
    exact ⟨i, c, hc, hcw, funext fun ⟨i₂, i₁⟩ ↦ by simp [w', pureTensorCodeword_apply, mul_comm]⟩

end CheckProductMinDist

/-! ### 6. Concrete non-vacuity and sharpness benchmarks over $\mathbb{F}_3$ -/

section ZModThreeBenchmarks

private lemma finrank_repetitionCode_eq_one {F ι : Type*} [Field F] [Nonempty ι] :
    Module.finrank F (repetitionCode F ι) = 1 := by
  have hspan : repetitionCode F ι = Submodule.span F {Function.const ι (1 : F)} := by
    ext x
    rw [mem_repetitionCode, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ funext fun _ ↦ by simp⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ funext fun _ ↦ by simp⟩⟩
  rw [hspan, finrank_span_singleton ((Function.const_injective (α := ι)).ne one_ne_zero)]

private lemma repetitionCode_ne_bot {F ι : Type*} [Field F] [Nonempty ι] :
    repetitionCode F ι ≠ ⊥ := by
  intro h
  have hmem : Function.const ι (1 : F) ∈ (⊥ : LinearCode F ι) :=
    h ▸ (mem_repetitionCode F ι).mpr ⟨1, rfl⟩
  exact (Function.const_injective (α := ι)).ne one_ne_zero ((Submodule.mem_bot F).mp hmem)

/-- Concrete $\mathbb{F}_3$ dimension check: the tensor product of the ternary repetition codes of
lengths $2$ and $3$ has dimension $1$. -/
theorem finrank_tensorProductCode_repetitionCode_zmod_three :
    Module.finrank (ZMod 3)
        (tensorProductCode (repetitionCode (ZMod 3) (Fin 2))
          (repetitionCode (ZMod 3) (Fin 3))) = 1 := by
  rw [finrank_tensorProductCode, finrank_repetitionCode_eq_one, finrank_repetitionCode_eq_one]

/-- Concrete $\mathbb{F}_3$ minimum-distance check: the tensor product of the ternary repetition
codes of lengths $2$ and $3$ has minimum Hamming distance $6$. -/
theorem hammingMinDist_tensorProductCode_repetitionCode_zmod_three :
    (tensorProductCode (repetitionCode (ZMod 3) (Fin 2))
        (repetitionCode (ZMod 3) (Fin 3)) : Set (Fin 2 × Fin 3 → ZMod 3)).hammingMinDist = 6 := by
  rw [hammingMinDist_tensorProductCode repetitionCode_ne_bot repetitionCode_ne_bot,
    hammingMinDist_repetitionCode, hammingMinDist_repetitionCode]
  rfl

/-- Concrete $\mathbb{F}_3$ dimension check: the check-product of the ternary repetition codes of
lengths $2$ and $3$ has dimension $1 \cdot 3 + 2 \cdot 1 - 1 \cdot 1 = 4$. -/
theorem finrank_checkProductCode_repetitionCode_zmod_three :
    Module.finrank (ZMod 3)
        (checkProductCode (repetitionCode (ZMod 3) (Fin 2))
          (repetitionCode (ZMod 3) (Fin 3))) = 4 := by
  rw [finrank_checkProductCode, finrank_repetitionCode_eq_one, finrank_repetitionCode_eq_one]
  rfl

/-- Concrete $\mathbb{F}_3$ minimum-distance check: the check-product of the ternary repetition
codes of lengths $2$ and $3$ has minimum Hamming distance $\min(2, 3) = 2$. -/
theorem hammingMinDist_checkProductCode_repetitionCode_zmod_three :
    (checkProductCode (repetitionCode (ZMod 3) (Fin 2))
        (repetitionCode (ZMod 3) (Fin 3)) : Set (Fin 2 × Fin 3 → ZMod 3)).hammingMinDist = 2 := by
  rw [hammingMinDist_checkProductCode repetitionCode_ne_bot repetitionCode_ne_bot,
    hammingMinDist_repetitionCode, hammingMinDist_repetitionCode]
  rfl

/-- Concrete $\mathbb{F}_3$ dual-distance check: the Euclidean dual of the tensor product of the
ternary single-parity-check codes of lengths $2$ and $3$ has minimum Hamming distance $2$. -/
theorem hammingMinDist_euclideanDual_tensorProductCode_singleParityCheckCode_zmod_three :
    ((tensorProductCode (singleParityCheckCode (ZMod 3) (Fin 2))
        (singleParityCheckCode (ZMod 3) (Fin 3))).euclideanDual :
        Set (Fin 2 × Fin 3 → ZMod 3)).hammingMinDist = 2 := by
  have h₁ : (singleParityCheckCode (ZMod 3) (Fin 2)).euclideanDual ≠ ⊥ := by
    rw [euclideanDual_singleParityCheckCode]; exact repetitionCode_ne_bot
  have h₂ : (singleParityCheckCode (ZMod 3) (Fin 3)).euclideanDual ≠ ⊥ := by
    rw [euclideanDual_singleParityCheckCode]; exact repetitionCode_ne_bot
  rw [hammingMinDist_euclideanDual_tensorProductCode h₁ h₂,
    euclideanDual_singleParityCheckCode, euclideanDual_singleParityCheckCode,
    hammingMinDist_repetitionCode, hammingMinDist_repetitionCode]
  rfl

/-- Concrete instantiation of `Coding.mem_checkProductCode_and_hammingNorm_eq_iff` over
$\mathbb{F}_3$: the weight-$2$ codewords of
`checkProductCode (repetitionCode (ZMod 3) (Fin 2)) (repetitionCode (ZMod 3) (Fin 3))` (where
$2 = d_1 < d_2 = 3$) are precisely the single-column words $c \otimes e_j$ with
$c \in \mathrm{Rep}_3(2)$ of weight $2$. -/
theorem mem_checkProductCode_repetitionCode_zmod_three_and_hammingNorm_eq_two_iff
    {w : Fin 2 × Fin 3 → ZMod 3} :
    (w ∈ checkProductCode (repetitionCode (ZMod 3) (Fin 2)) (repetitionCode (ZMod 3) (Fin 3)) ∧
        hammingNorm w = 2) ↔
      ∃ (j : Fin 3) (c : Fin 2 → ZMod 3),
        c ∈ repetitionCode (ZMod 3) (Fin 2) ∧ hammingNorm c = 2 ∧
          w = pureTensorCodeword c (Pi.single j 1) := by
  have hd₁ : (repetitionCode (ZMod 3) (Fin 2) : Set (Fin 2 → ZMod 3)).hammingMinDist = 2 := by
    rw [hammingMinDist_repetitionCode, Fintype.card_fin]
  have hd₂ : (repetitionCode (ZMod 3) (Fin 3) : Set (Fin 3 → ZMod 3)).hammingMinDist = 3 := by
    rw [hammingMinDist_repetitionCode, Fintype.card_fin]
  have hiff := mem_checkProductCode_and_hammingNorm_eq_iff
    (C₁ := repetitionCode (ZMod 3) (Fin 2)) (C₂ := repetitionCode (ZMod 3) (Fin 3))
    (w := w) repetitionCode_ne_bot repetitionCode_ne_bot (by omega) (by omega)
  rwa [hd₁] at hiff

/-- Non-vacuity witness: $(1, 1) \otimes e_0$ is an explicit codeword of weight $2$ in
`checkProductCode (repetitionCode (ZMod 3) (Fin 2)) (repetitionCode (ZMod 3) (Fin 3))`. -/
theorem exists_mem_checkProductCode_repetitionCode_zmod_three_hammingNorm_eq_two :
    ∃ w : Fin 2 × Fin 3 → ZMod 3,
      w ∈ checkProductCode (repetitionCode (ZMod 3) (Fin 2)) (repetitionCode (ZMod 3) (Fin 3)) ∧
        hammingNorm w = 2 := by
  refine ⟨pureTensorCodeword (Function.const (Fin 2) 1) (Pi.single 0 1), ?_⟩
  rw [mem_checkProductCode_repetitionCode_zmod_three_and_hammingNorm_eq_two_iff]
  refine ⟨0, Function.const (Fin 2) 1, (mem_repetitionCode _ _).mpr ⟨1, rfl⟩, ?_, rfl⟩
  rw [hammingNorm_const]
  simp

/-- **Sharpness of $d(C_1) < d(C_2)$ in `Coding.mem_checkProductCode_and_hammingNorm_eq_iff`:**
when $C_1 = C_2 = \mathrm{Rep}_3(2) \le \mathbb{F}_3^2$ (so $d(C_1) = d(C_2) = 2 \ge 2$, violating
strict inequality $d(C_1) < d(C_2)$), there exists a codeword $w \in C_1 \boxplus C_2$ of minimum
weight $2$ that is not of the single-column form $c \otimes e_j$ for any $j \in \mathrm{Fin}\, 2$
and $c \in C_1$. -/
theorem exists_mem_checkProductCode_repetitionCode_eq_dist_not_single_col :
    ∃ w : Fin 2 × Fin 2 → ZMod 3,
      w ∈ checkProductCode (repetitionCode (ZMod 3) (Fin 2)) (repetitionCode (ZMod 3) (Fin 2)) ∧
        hammingNorm w =
          (repetitionCode (ZMod 3) (Fin 2) : Set (Fin 2 → ZMod 3)).hammingMinDist ∧
        ¬ ∃ (j : Fin 2) (c : Fin 2 → ZMod 3),
          c ∈ repetitionCode (ZMod 3) (Fin 2) ∧
            w = pureTensorCodeword c (Pi.single j 1) := by
  refine ⟨pureTensorCodeword (Pi.single 0 1) (Function.const (Fin 2) 1),
    pureTensorCodeword_mem_checkProductCode_right _ _ ((mem_repetitionCode _ _).mpr ⟨1, rfl⟩),
    ?_, ?_⟩
  · rw [hammingNorm_pureTensorCodeword, hammingNorm_single_one, hammingNorm_const,
      hammingMinDist_repetitionCode]
    simp
  · rintro ⟨j, c, -, h⟩
    fin_cases j
    · have h01 := congrFun h (0, 1); simp at h01
    · have h00 := congrFun h (0, 0); simp at h00

end ZModThreeBenchmarks

end Coding
