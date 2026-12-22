module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Superregular Matrices, Extended Cauchy Matrices, Extended GRS Codes, and Segre's MDS Conjecture

This module develops the determinantal theory of superregular matrices, the Roth–Lempel /
MacWilliams–Sloane systematic criterion for Maximum Distance Separable (`IsMDS`) linear codes,
superregularity of rectangular and Roth–Seroussi extended Cauchy matrices, doubly-extended and
triply-extended Generalized Reed–Solomon codes, and Segre's MDS Conjecture together with its
unconditional existence regimes, projective-line base cases, and characteristic-`2` sharpness
witnesses:

1. **Superregular matrices (`Matrix.IsSuperregular`)**: all-minors invertibility over commutative
   rings and nonvanishing over fields, equivalence with arbitrary finite square indexings,
   closure under transpose, injective submatrices, and unit diagonal scaling, entry/column
   nonvanishing, and pairwise column linear independence when `2 ≤ Fintype.card m`.
2. **Systematic MDS criterion**: `(Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy` is MDS iff
   `Nonempty ρ ∧ P.IsSuperregular`, extending to any information set `h : IsInformationSet C s`.
3. **Rectangular and extended Cauchy superregularity**: `Matrix.rectCauchySub x y` and
   `Matrix.extendedCauchySub x y` are superregular for injective `x, y` with disjoint images.
4. **Doubly-extended and triply-extended GRS codes**: `Coding.doublyExtendedGRS` (invertibility at
   `Fintype.card ι + 1 = r`, dimension `Fintype.card ι + 1 - r`, and MDS optimality for
   `r ≤ Fintype.card ι`) and `Coding.triplyExtendedGRS` (dimension `Fintype.card ι - 1`, MDS
   optimality in characteristic `2` for `2 ≤ Fintype.card ι`, and failure over `ZMod 5`).
5. **Segre's MDS Conjecture (`Coding.MDSConjectureFor`, `Coding.MDSConjecture`)**:
   `Prop` formulation under standard Lean axioms, field-isomorphism and finite-coordinate
   invariance, unconditional MDS existence across all conjectured regimes, unconditional proofs at
   `k = 2` and `k = n - 2` (`4 ≤ n`), and the `[6, 3]_4` sharpness witness over `GaloisField 2 2`.

## Main declarations

* `Matrix.IsSuperregular`, `Matrix.isSuperregular_def`, `Matrix.isSuperregular_iff_det_ne_zero`,
  `Matrix.isSuperregular_iff_forall_fintype`, `Matrix.IsSuperregular.transpose`,
  `Matrix.IsSuperregular.submatrix`, `Matrix.IsSuperregular.entry_ne_zero`,
  `Matrix.IsSuperregular.mul_diagonal`, `Matrix.IsSuperregular.diagonal_mul`,
  `Matrix.IsSuperregular.col_ne_zero`, `Matrix.IsSuperregular.not_smul_col_eq`,
  `Matrix.IsSuperregular.linearIndependent_pair_cols`.
* `Coding.isMDS_generatedBy_one_fromCols_iff`,
  `Coding.isMDS_generatedBy_one_fromCols_iff_isSuperregular`,
  `Coding.isMDS_iff_isSuperregular_of_isInformationSet`.
* `Matrix.rectCauchySub`, `Matrix.isSuperregular_rectCauchySub`,
  `Matrix.extendedCauchySub`, `Matrix.isSuperregular_extendedCauchySub`.
* `Coding.vandermondeParity`, `Coding.doublyExtVandermonde`,
  `Coding.bijective_vecMulLinear_doublyExtVandermonde`, `Coding.isUnit_doublyExtVandermonde`,
  `Coding.doublyExtVandermondeScaled`, `Coding.doublyExtendedGRS`,
  `Coding.finrank_doublyExtendedGRS`, `Coding.isMDS_doublyExtendedGRS`,
  `Coding.triplyExtVandermonde`, `Coding.triplyExtVandermondeScaled`,
  `Coding.triplyExtendedGRS`, `Coding.finrank_triplyExtendedGRS`,
  `Coding.isMDS_triplyExtendedGRS`, `Coding.not_isMDS_triplyExtendedGRS_zmod_five`.
* `Coding.MDSConjectureFor`, `Coding.MDSConjecture`, `Coding.mdsConjectureFor_congr`,
  `Coding.MDSConjecture.mdsConjectureFor`, `Coding.mdsConjectureFor_iff_fintype`,
  `Coding.exists_isMDS_fin_of_le_card_add_one`, `Coding.exists_isMDS_fin_char_two`,
  `Coding.exists_isMDS_fin`, `Coding.sub_one_le_card_of_isMDS_finrank_two`,
  `Coding.sub_one_le_card_of_isMDS_finrank_sub_two`, `Coding.mdsConjectureFor_two`,
  `Coding.mdsConjectureFor_sub_two`, `Coding.exists_isMDS_galoisField_two_two_fin_six`.

## References

* Vinayak Ramkumar, Xiangliang Kong, G. Yeswanth Sai, Myna Vajha, M. Nikhil Krishnan, *On MDS
  Convertible Codes in the Merge Regime*, arXiv:2508.06219 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

/-! ### 1. Superregular matrices -/

namespace Matrix

private lemma isUnit_iff_mulVec_eq_zero {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ F) : IsUnit M ↔ ∀ v : σ → F, M *ᵥ v = 0 → v = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun h v hv ↦ by_contra fun hv0 ↦ h ⟨v, hv0, hv⟩, fun h ⟨v, hv0, hv⟩ ↦ hv0 (h v hv)⟩

private lemma isUnit_iff_vecMul_eq_zero {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ F) : IsUnit M ↔ ∀ w : σ → F, w ᵥ* M = 0 → w = 0 := by
  rw [← Matrix.isUnit_transpose, isUnit_iff_mulVec_eq_zero]; simp only [Matrix.mulVec_transpose]

section CommRing

variable {R m n : Type*} [CommRing R]

/-- A matrix `A : Matrix m n R` over a commutative ring `R` is **superregular** if for every order
`s : ℕ` and injective maps `f : Fin s → m` and `g : Fin s → n`, `A.submatrix f g` has invertible
determinant. -/
def IsSuperregular (A : Matrix m n R) : Prop :=
  ∀ (s : ℕ) (f : Fin s → m) (g : Fin s → n),
    Function.Injective f → Function.Injective g → IsUnit (A.submatrix f g).det

/-- Definitional expansion of `Matrix.IsSuperregular`. -/
theorem isSuperregular_def (A : Matrix m n R) :
    A.IsSuperregular ↔ ∀ (s : ℕ) (f : Fin s → m) (g : Fin s → n),
      Function.Injective f → Function.Injective g → IsUnit (A.submatrix f g).det := Iff.rfl

/-- Every square submatrix of a superregular matrix indexed by a finite type `σ` along injective
row and column maps has invertible determinant. -/
theorem IsSuperregular.isUnit_det_submatrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix m n R} (hA : A.IsSuperregular)
    {f : σ → m} {g : σ → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsUnit (A.submatrix f g).det := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  have hdet : (A.submatrix (f ∘ e) (g ∘ e)).det = (A.submatrix f g).det :=
    Matrix.det_submatrix_equiv_self e (A.submatrix f g)
  rw [← hdet]; exact hA (Fintype.card σ) (f ∘ e) (g ∘ e) (hf.comp e.injective) (hg.comp e.injective)

/-- Every square submatrix of a superregular matrix indexed by a finite type `σ` along injective
row and column maps is invertible in `Matrix σ σ R`. -/
theorem IsSuperregular.isUnit_submatrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix m n R} (hA : A.IsSuperregular)
    {f : σ → m} {g : σ → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsUnit (A.submatrix f g) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (hA.isUnit_det_submatrix hf hg)

/-- Equivalence of `Matrix.IsSuperregular` with invertibility of `A.submatrix f g` across all
finite index types `σ` (in any universe `w`) and injective maps `f : σ → m`, `g : σ → n`. -/
theorem isSuperregular_iff_forall_fintype.{w} (A : Matrix m n R) :
    A.IsSuperregular ↔
      ∀ (σ : Type w) [Fintype σ] [DecidableEq σ] (f : σ → m) (g : σ → n),
        Function.Injective f → Function.Injective g → IsUnit (A.submatrix f g) := by
  refine ⟨fun hA _ _ _ _ _ hf hg ↦ hA.isUnit_submatrix hf hg, fun h s f g hf hg ↦ ?_⟩
  let e : ULift.{w} (Fin s) ≃ Fin s := Equiv.ulift
  have hunit := h (ULift.{w} (Fin s)) (f ∘ e) (g ∘ e) (hf.comp e.injective) (hg.comp e.injective)
  have hdet : (A.submatrix (f ∘ e) (g ∘ e)).det = (A.submatrix f g).det :=
    Matrix.det_submatrix_equiv_self e (A.submatrix f g)
  rwa [Matrix.isUnit_iff_isUnit_det, hdet] at hunit

/-- The transpose of a superregular matrix is superregular. -/
theorem IsSuperregular.transpose {A : Matrix m n R} (hA : A.IsSuperregular) :
    Aᵀ.IsSuperregular := fun s f g hf hg ↦ by
  change IsUnit ((A.submatrix g f)ᵀ).det; rw [Matrix.det_transpose]; exact hA s g f hg hf

@[simp]
theorem isSuperregular_transpose_iff {A : Matrix m n R} :
    Aᵀ.IsSuperregular ↔ A.IsSuperregular := ⟨IsSuperregular.transpose, IsSuperregular.transpose⟩

/-- Restricting a superregular matrix along injective row and column maps preserves
superregularity. -/
theorem IsSuperregular.submatrix {m' n' : Type*} {A : Matrix m n R} (hA : A.IsSuperregular)
    {φ : m' → m} {ψ : n' → n} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    (A.submatrix φ ψ).IsSuperregular :=
  fun s f g hf hg ↦ hA s (φ ∘ f) (ψ ∘ g) (hφ.comp hf) (hψ.comp hg)

/-- Every entry of a superregular matrix over a commutative ring is a unit. -/
theorem IsSuperregular.isUnit_entry {A : Matrix m n R} (hA : A.IsSuperregular) (i : m) (j : n) :
    IsUnit (A i j) := by
  simpa [Matrix.det_fin_one] using hA 1 (fun _ ↦ i) (fun _ ↦ j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)

/-- Right-multiplying a superregular matrix by a unit-entry diagonal matrix preserves
superregularity. -/
theorem IsSuperregular.mul_diagonal [Fintype n] [DecidableEq n] {A : Matrix m n R}
    (hA : A.IsSuperregular) {d : n → R} (hd : ∀ j, IsUnit (d j)) :
    (A * Matrix.diagonal d).IsSuperregular := fun s f g hf hg ↦ by
  have hsub : (A * Matrix.diagonal d).submatrix f g = A.submatrix f g * Matrix.diagonal (d ∘ g) :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  exact (hA s f g hf hg).mul
    (Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun v _ ↦ hd (g v))

/-- Left-multiplying a superregular matrix by a unit-entry diagonal matrix preserves
superregularity. -/
theorem IsSuperregular.diagonal_mul [Fintype m] [DecidableEq m] {A : Matrix m n R}
    (hA : A.IsSuperregular) {c : m → R} (hc : ∀ i, IsUnit (c i)) :
    (Matrix.diagonal c * A).IsSuperregular := by
  rw [← isSuperregular_transpose_iff, Matrix.transpose_mul, Matrix.diagonal_transpose]
  exact hA.transpose.mul_diagonal hc

end CommRing

section Field

variable {F m n : Type*} [Field F]

/-- Over a field `F`, `A : Matrix m n F` is superregular iff every square submatrix along injective
maps has nonzero determinant. -/
@[grind =]
theorem isSuperregular_iff_det_ne_zero (A : Matrix m n F) :
    A.IsSuperregular ↔ ∀ (s : ℕ) (f : Fin s → m) (g : Fin s → n),
      Function.Injective f → Function.Injective g → (A.submatrix f g).det ≠ 0 := by
  simp only [isSuperregular_def, isUnit_iff_ne_zero]

/-- Over a field, every finite square submatrix of a superregular matrix along injective maps has
nonzero determinant. -/
theorem IsSuperregular.det_submatrix_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix m n F} (hA : A.IsSuperregular)
    {f : σ → m} {g : σ → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    (A.submatrix f g).det ≠ 0 := (hA.isUnit_det_submatrix hf hg).ne_zero

/-- Every entry of a superregular matrix over a field is nonzero. -/
theorem IsSuperregular.entry_ne_zero {A : Matrix m n F} (hA : A.IsSuperregular) (i : m) (j : n) :
    A i j ≠ 0 := (hA.isUnit_entry i j).ne_zero

/-- Over a nonempty row set `m`, every column of a superregular matrix over a field is nonzero. -/
theorem IsSuperregular.col_ne_zero [Nonempty m] {A : Matrix m n F} (hA : A.IsSuperregular)
    (j : n) : A.col j ≠ 0 :=
  let ⟨i₀⟩ := ‹Nonempty m›; fun h0 ↦ hA.entry_ne_zero i₀ j (congrFun h0 i₀)

/-- Over a field, if `2 ≤ Fintype.card m`, no column of a superregular matrix `A` is a scalar
multiple of a distinct column (`c • A.col j₁ ≠ A.col j₂` for `j₁ ≠ j₂`). -/
theorem IsSuperregular.not_smul_col_eq [Fintype m] {A : Matrix m n F} (hA : A.IsSuperregular)
    (hm : 2 ≤ Fintype.card m) {j₁ j₂ : n} (hj : j₁ ≠ j₂) (c : F) :
    c • A.col j₁ ≠ A.col j₂ := by
  obtain ⟨i₁, i₂, hi⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card m)
  have hf : Function.Injective ![i₁, i₂] := fun a b _ ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hi.symm]
  have hg : Function.Injective ![j₁, j₂] := fun a b _ ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hj.symm]
  have hdet := (isSuperregular_iff_det_ne_zero A).mp hA 2 ![i₁, i₂] ![j₁, j₂] hf hg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdet
  intro hcol
  have h1 : c * A i₁ j₁ = A i₁ j₂ := by simpa [Matrix.col_apply] using congrFun hcol i₁
  have h2 : c * A i₂ j₁ = A i₂ j₂ := by simpa [Matrix.col_apply] using congrFun hcol i₂
  exact hdet (by rw [← h1, ← h2]; ring)

/-- Over a field, if `2 ≤ Fintype.card m`, any two distinct columns `j₁ ≠ j₂` of a superregular
matrix `A` are `F`-linearly independent. -/
theorem IsSuperregular.linearIndependent_pair_cols [Fintype m] {A : Matrix m n F}
    (hA : A.IsSuperregular) (hm : 2 ≤ Fintype.card m) {j₁ j₂ : n} (hj : j₁ ≠ j₂) :
    LinearIndependent F ![A.col j₁, A.col j₂] := by
  have _ : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  exact (LinearIndependent.pair_iff' (hA.col_ne_zero j₁)).mpr fun c ↦ hA.not_smul_col_eq hm hj c

end Field

end Matrix

/-! ### 2. Roth–Lempel / MacWilliams–Sloane systematic MDS criterion -/

namespace Coding

open TauCeti

private def sumSubsetEquiv {α β : Type*} (s : Set (α ⊕ β)) :
    s ≃ ↥(Sum.inl ⁻¹' s) ⊕ ↥(Sum.inr ⁻¹' s) where
  toFun := fun ⟨u, hu⟩ ↦ match u, hu with
    | Sum.inl a, ha => Sum.inl ⟨a, ha⟩
    | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
  invFun := fun
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv := fun ⟨u, _⟩ ↦ by cases u <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private lemma ker_one_fromCols_compl_iff {F ρ τ : Type*} [Field F] [Fintype ρ]
    (P : Matrix ρ τ F) (A : Set ρ) (B : Set τ) [Fintype A] :
    (∀ w : ρ → F, (∀ i ∉ A, w i = 0) → (∀ j ∈ B, (w ᵥ* P) j = 0) → w = 0) ↔
      (∀ z : A → F, z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ) = 0 → z = 0) := by
  classical
  have hinst : ‹Fintype A› = Subtype.fintype (· ∈ A) := Subsingleton.elim _ _
  subst hinst
  constructor
  · intro h z hz
    let w : ρ → F := fun i ↦ if hi : i ∈ A then z ⟨i, hi⟩ else 0
    have hw_out : ∀ i ∉ A, w i = 0 := fun i hi ↦ by simp [w, hi]
    have hw_B : ∀ j ∈ B, (w ᵥ* P) j = 0 := fun j hj ↦ by
      have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ A) (fun i ↦ w i * P i j)
      have hout : (∑ x : {i : ρ // i ∉ A}, w x.val * P x.val j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hw_out x.val x.property, zero_mul]
      have hin : (∑ x : {i : ρ // i ∈ A}, w x.val * P x.val j) =
          (z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ)) ⟨j, hj⟩ :=
        Finset.sum_congr rfl fun x _ ↦ by simp [w, x.property]
      rw [hout, add_zero, hin, congrFun hz ⟨j, hj⟩] at hsplit
      exact hsplit.symm
    have hw0 := h w hw_out hw_B
    exact funext fun x ↦ by simpa [w, x.property] using congrFun hw0 x.val
  · intro h w hw_out hw_B
    let z : A → F := fun x ↦ w x.val
    have hz : z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ) = 0 := funext fun ⟨j, hj⟩ ↦ by
      have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ A) (fun i ↦ w i * P i j)
      have hout : (∑ x : {i : ρ // i ∉ A}, w x.val * P x.val j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hw_out x.val x.property, zero_mul]
      rw [hout, add_zero] at hsplit
      exact hsplit.trans (hw_B j hj)
    have hz0 := h z hz
    exact funext fun i ↦ if hi : i ∈ A then congrFun hz0 ⟨i, hi⟩ else hw_out i hi

section SystematicMDS

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Roth–Lempel / MacWilliams–Sloane systematic MDS criterion**: for finite index types `ρ` and
`τ` and a parity matrix `P : Matrix ρ τ F`, the systematic code generated by `[1 | P]` is Maximum
Distance Separable if and only if `ρ` is nonempty and `P` is superregular. -/
theorem isMDS_generatedBy_one_fromCols_iff {ρ τ : Type*} [Fintype ρ] [Fintype τ] [DecidableEq ρ]
    (P : Matrix ρ τ F) :
    IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy ↔
      Nonempty ρ ∧ P.IsSuperregular := by
  classical
  rcases isEmpty_or_nonempty ρ with hEmpty | hNe
  · have hbot : (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy = ⊥ := eq_bot_iff.mpr
      fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
        simp [Subsingleton.elim a 0]
    rw [hbot]; exact ⟨fun h ↦ (not_isMDS_bot h).elim, fun ⟨hne, _⟩ ↦ (hEmpty.false hne.some).elim⟩
  · rw [and_iff_right hNe]
    set G := Matrix.fromCols (1 : Matrix ρ ρ F) P
    have hli : LinearIndependent F G.row := Matrix.linearIndependent_row_one_fromCols P
    have hG : G.generatedBy.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
    have hdim : Module.finrank F G.generatedBy = Fintype.card ρ :=
      (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
    have hpos : 0 < Fintype.card ρ := Fintype.card_pos
    have hne_bot : G.generatedBy ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
    rw [isMDS_iff_forall_isInformationSet hne_bot]
    have hinfo_iff : ∀ (s : Set (ρ ⊕ τ)), s.ncard = Fintype.card ρ →
        (IsInformationSet G.generatedBy s ↔
          ∀ w : ρ → F, (∀ i, Sum.inl i ∈ s → w i = 0) →
            (∀ j, Sum.inr j ∈ s → (w ᵥ* P) j = 0) → w = 0) := by
      intro s hs
      let enc : (ρ → F) ≃ₗ[F] G.generatedBy := hG.encodingEquiv hli
      let M : Matrix ρ s F := G.submatrix id Subtype.val
      have hcomp : ((fun x : G.generatedBy ↦ fun i : s ↦ (x : ρ ⊕ τ → F) i) ∘ enc) =
          M.vecMulLinear := by ext a i; simp [enc, M, Matrix.vecMul_apply, dotProduct]
      rw [isInformationSet_def, ← Function.Bijective.of_comp_iff _ enc.bijective, hcomp]
      have hfin : Module.finrank F (ρ → F) = Module.finrank F (s → F) := by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
          Set.fintypeCard_eq_ncard, hs]
      have hker_eq : (∀ w : ρ → F, w ᵥ* M = 0 → w = 0) ↔
          (∀ w : ρ → F, (∀ i, Sum.inl i ∈ s → w i = 0) →
            (∀ j, Sum.inr j ∈ s → (w ᵥ* P) j = 0) → w = 0) := by
        refine forall_congr' fun w ↦ ⟨fun hw h1 h2 ↦ hw (funext fun ⟨u, hu⟩ ↦ ?_), fun hw hM ↦ ?_⟩
        · rcases u with i | j
          · have h1i := h1 i hu
            have hv1 : (w ᵥ* (1 : Matrix ρ ρ F)) i = w i := congrFun (Matrix.vecMul_one w) i
            simpa [M, G, Matrix.vecMul, dotProduct] using hv1.trans h1i
          · exact h2 j hu
        · refine hw (fun i hi ↦ ?_) (fun j hj ↦ congrFun hM ⟨Sum.inr j, hj⟩)
          have hMi := congrFun hM ⟨Sum.inl i, hi⟩
          have hv1 : (w ᵥ* (1 : Matrix ρ ρ F)) i = w i := congrFun (Matrix.vecMul_one w) i
          simpa [M, G, Matrix.vecMul, dotProduct] using hv1.symm.trans hMi
      rw [← hker_eq]
      refine ⟨fun hbij w hw ↦ hbij.1 (by change w ᵥ* M = 0 ᵥ* M; rw [Matrix.zero_vecMul]; exact hw),
        fun hker ↦ ?_⟩
      have hinj : Function.Injective M.vecMulLinear := fun x y hxy ↦
        sub_eq_zero.mp (hker (x - y) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr hxy))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    constructor
    · intro hmds k f g hf hg
      let A : Set ρ := Set.range f
      let B : Set τ := Set.range g
      let s : Set (ρ ⊕ τ) := {u | Sum.rec (· ∉ A) (· ∈ B) u}
      have hA_card : A.ncard = k := by rw [Set.ncard_range_of_injective hf, Nat.card_fin]
      have hB_card : B.ncard = k := by rw [Set.ncard_range_of_injective hg, Nat.card_fin]
      have hk_le : k ≤ Fintype.card ρ := by
        rw [← hA_card]; exact (Set.ncard_le_ncard (Set.subset_univ A)).trans (by simp)
      have hs_card : s.ncard = Fintype.card ρ := by
        have hc := Fintype.card_congr (sumSubsetEquiv s)
        rw [Fintype.card_sum, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard,
          Set.fintypeCard_eq_ncard] at hc
        have hcompl := Set.ncard_add_ncard_compl A
        rw [Nat.card_eq_fintype_card, hA_card] at hcompl
        change _ = (Aᶜ : Set ρ).ncard + B.ncard at hc; omega
      have hinfo := (hinfo_iff s hs_card).mp (hmds s (hs_card.trans hdim.symm))
      have hkerP := (ker_one_fromCols_compl_iff P A B).mp hinfo
      rw [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_vecMul_eq_zero]
      intro u hu
      let ef : Fin k ≃ A := Equiv.ofInjective f hf
      let z : A → F := u ∘ ef.symm
      have hz0 : z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ) = 0 := funext fun ⟨j, hj⟩ ↦ by
        obtain ⟨v, rfl⟩ : ∃ v : Fin k, g v = j := hj
        have huv := congrFun hu v
        simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at huv ⊢
        refine (Fintype.sum_equiv ef.symm _ _ fun x ↦ ?_).trans huv
        have hfx : f (ef.symm x) = x.val := congrArg Subtype.val (ef.apply_symm_apply x)
        simp [z, hfx]
      have hz_eq := hkerP z hz0
      exact funext fun r ↦ by simpa [z] using congrFun hz_eq (ef r)
    · intro hP s hs
      rw [hdim] at hs
      set s₁ : Set ρ := Sum.inl ⁻¹' s
      set s₂ : Set τ := Sum.inr ⁻¹' s
      set A : Set ρ := s₁ᶜ
      have hcard_s : Fintype.card s₁ + Fintype.card s₂ = Fintype.card ρ := by
        have hc := Fintype.card_congr (sumSubsetEquiv s)
        rw [Fintype.card_sum, Set.fintypeCard_eq_ncard, hs] at hc; exact hc.symm
      have hcard_eq : Fintype.card A = Fintype.card s₂ := by
        have hcompl := Set.ncard_add_ncard_compl s₁
        rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
          at hcompl
        change Fintype.card ↥s₁ᶜ = _
        omega
      let e : s₂ ≃ A := (Fintype.equivOfCardEq hcard_eq).symm
      have hkerA : ∀ z : A → F, z ᵥ* P.submatrix Subtype.val (Subtype.val : s₂ → τ) = 0 → z = 0 :=
        fun z hz ↦ by
          have hunit := hP.isUnit_submatrix (Subtype.val_injective.comp e.injective)
            Subtype.val_injective
          have hze0 : (z ∘ e) ᵥ* P.submatrix (Subtype.val ∘ e) (Subtype.val : s₂ → τ) = 0 :=
            funext fun j ↦ (e.sum_comp (fun x : A ↦ z x * P x.val j.val)).trans (congrFun hz j)
          have hze := (Matrix.isUnit_iff_vecMul_eq_zero _).mp hunit (z ∘ e) hze0
          exact funext fun x ↦ by simpa using congrFun hze (e.symm x)
      have hkerW := (ker_one_fromCols_compl_iff P A s₂).mpr hkerA
      rw [hinfo_iff s hs]
      exact fun w h1 h2 ↦ hkerW w (fun i hi ↦ h1 i (not_not.mp hi)) h2

/-- Over a nonempty row type `ρ`, the systematic code generated by `[1 | P]` is Maximum Distance
Separable if and only if `P` is superregular. -/
theorem isMDS_generatedBy_one_fromCols_iff_isSuperregular {ρ τ : Type*}
    [Fintype ρ] [Fintype τ] [DecidableEq ρ] [Nonempty ρ] (P : Matrix ρ τ F) :
    IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy ↔ P.IsSuperregular := by
  rw [isMDS_generatedBy_one_fromCols_iff, and_iff_right ‹Nonempty ρ›]

/-- **Information-set systematic MDS criterion**: for a linear code `C ≤ ι → F` on a finite
coordinate set `ι` and an information set `h : IsInformationSet C s`, `C` is Maximum Distance
Separable if and only if `s` is nonempty and the complementary parity block of `h.generatorMatrix`
is superregular. -/
theorem isMDS_iff_isSuperregular_of_isInformationSet {ι : Type*} [Fintype ι]
    {C : LinearCode F ι} {s : Set ι} (h : IsInformationSet C s) :
    IsMDS C ↔
      Nonempty s ∧ (h.generatorMatrix.submatrix id (Subtype.val : ↥sᶜ → ι)).IsSuperregular := by
  classical
  let e : s ⊕ ↥sᶜ ≃ ι := Equiv.Set.sumCompl s
  let P : Matrix s ↥sᶜ F := h.generatorMatrix.submatrix id (Subtype.val : ↥sᶜ → ι)
  have hsub : h.generatorMatrix.submatrix id e = Matrix.fromCols (1 : Matrix s s F) P := by
    ext r (i | i)
    · simpa [e] using congrFun (congrFun h.generatorMatrix_submatrix r) i
    · rfl
  have hre : TauCeti.reindex C e = (Matrix.fromCols (1 : Matrix s s F) P).generatedBy := by
    rw [← hsub, Matrix.generatedBy_submatrix_equiv, h.generatedBy_generatorMatrix, reindex_def]
  rw [← isMDS_reindex_iff C e, hre, isMDS_generatedBy_one_fromCols_iff]

end SystematicMDS

end Coding

/-! ### 3. Superregularity of rectangular and extended Cauchy matrices -/

namespace Matrix

section CauchySuperregular

variable {F m n : Type*} [Field F]

/-- The rectangular difference-denominator **Cauchy matrix** `rectCauchySub x y : Matrix m n F`
with `(i, j)`-entry `(x i - y j)⁻¹`. -/
def rectCauchySub (x : m → F) (y : n → F) : Matrix m n F :=
  Matrix.of fun i j ↦ (x i - y j)⁻¹

/-- Definitional unfolding of `Matrix.rectCauchySub`. -/
theorem rectCauchySub_def (x : m → F) (y : n → F) :
    rectCauchySub x y = Matrix.of fun i j ↦ (x i - y j)⁻¹ := by rfl

@[simp, grind =]
theorem rectCauchySub_apply (x : m → F) (y : n → F) (i : m) (j : n) :
    rectCauchySub x y i j = (x i - y j)⁻¹ := by rfl

/-- Restricting rows and columns of `rectCauchySub x y` composes the node maps `x` and `y`. -/
theorem rectCauchySub_submatrix {m' n' : Type*} (x : m → F) (y : n → F)
    (f : m' → m) (g : n' → n) :
    (rectCauchySub x y).submatrix f g = rectCauchySub (x ∘ f) (y ∘ g) := by rfl

/-- On `Fin s × Fin s`, `rectCauchySub` agrees with `Matrix.cauchySubMatrix`. -/
theorem rectCauchySub_eq_cauchySubMatrix {s : ℕ} (x y : Fin s → F) :
    rectCauchySub x y = cauchySubMatrix x y := by rfl

/-- **Superregularity of rectangular Cauchy matrices**: if `x : m → F` and `y : n → F` are
injective with disjoint images (`∀ i j, x i ≠ y j`), then `rectCauchySub x y` is superregular. -/
theorem isSuperregular_rectCauchySub {x : m → F} {y : n → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (rectCauchySub x y).IsSuperregular := by
  rw [isSuperregular_iff_det_ne_zero]
  intro s f g hf hg
  rw [rectCauchySub_submatrix, rectCauchySub_eq_cauchySubMatrix]
  exact det_cauchySubMatrix_ne_zero
    (fun u v ↦ sub_ne_zero.mpr (hxy (f u) (g v))) (hx.comp hf) (hy.comp hg)

/-- The **Roth–Seroussi extended Cauchy matrix** `extendedCauchySub x y : Matrix m (n ⊕ Unit) F`,
obtained by adjoining an all-ones column to `rectCauchySub x y`. -/
def extendedCauchySub (x : m → F) (y : n → F) : Matrix m (n ⊕ Unit) F :=
  Matrix.fromCols (rectCauchySub x y) (Matrix.of fun _ _ ↦ 1)

/-- Definitional unfolding of `Matrix.extendedCauchySub`. -/
theorem extendedCauchySub_def (x : m → F) (y : n → F) :
    extendedCauchySub x y = Matrix.fromCols (rectCauchySub x y) (Matrix.of fun _ _ ↦ 1) := by rfl

@[simp, grind =]
theorem extendedCauchySub_apply_inl (x : m → F) (y : n → F) (i : m) (j : n) :
    extendedCauchySub x y i (Sum.inl j) = (x i - y j)⁻¹ := by rfl

@[simp, grind =]
theorem extendedCauchySub_apply_inr (x : m → F) (y : n → F) (i : m) (u : Unit) :
    extendedCauchySub x y i (Sum.inr u) = 1 := by rfl

/-- **Roth–Seroussi superregularity of extended Cauchy matrices**: if `x : m → F` and `y : n → F`
are injective with disjoint images (`∀ i j, x i ≠ y j`), then `extendedCauchySub x y` is
superregular. -/
theorem isSuperregular_extendedCauchySub {x : m → F} {y : n → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (extendedCauchySub x y).IsSuperregular := by
  intro s f g hf hg
  rw [← Matrix.isUnit_iff_isUnit_det, isUnit_iff_mulVec_eq_zero]
  intro c hc
  by_cases hinr : ∃ v₀ : Fin s, g v₀ = Sum.inr ()
  · obtain ⟨v₀, hv₀⟩ := hinr
    let T : Finset (Fin s) := Finset.univ.erase v₀
    have hg_inl : ∀ v ∈ T, ∃ j : n, g v = Sum.inl j := fun v hv ↦ by
      rcases hv_eq : g v with j | ⟨⟩
      · exact ⟨j, rfl⟩
      · exact ((Finset.mem_erase.mp hv).1 (hg (hv_eq.trans hv₀.symm))).elim
    let y' : Fin s → F := fun v ↦ match g v with | Sum.inl j => y j | Sum.inr _ => 0
    have hy'_eq : ∀ v (j : n), g v = Sum.inl j → y' v = y j := fun v j hgv ↦ by simp [y', hgv]
    have hy'_inj : Set.InjOn y' T := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      obtain ⟨j₁, hj₁⟩ := hg_inl v₁ hv₁; obtain ⟨j₂, hj₂⟩ := hg_inl v₂ hv₂
      rw [hy'_eq v₁ j₁ hj₁, hy'_eq v₂ j₂ hj₂] at heq
      exact hg (hj₁.trans (congrArg Sum.inl (hy heq) |>.trans hj₂.symm))
    have hxy' : ∀ (u v : Fin s), v ∈ T → x (f u) ≠ y' v := fun u v hv ↦ by
      obtain ⟨j, hj⟩ := hg_inl v hv; rw [hy'_eq v j hj]; exact hxy (f u) j
    let P_all : F[X] := ∏ t ∈ T, (X - C (y' t))
    let R : F[X] := C (c v₀) * P_all + ∑ v ∈ T, C (c v) * (∏ t ∈ T.erase v, (X - C (y' t)))
    have hT_card : T.card + 1 = s := by
      simpa [T] using Finset.card_erase_add_one (Finset.mem_univ v₀)
    have hdeg_prod : ∀ S : Finset (Fin s),
        (∏ t ∈ S, (X - C (y' t))).degree = (S.card : WithBot ℕ) := fun S ↦ by
      rw [Polynomial.degree_prod, Finset.sum_congr rfl fun t _ ↦ Polynomial.degree_X_sub_C (y' t),
        Finset.sum_const, nsmul_one]
    have hdeg_R : R.degree < (s : WithBot ℕ) := by
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
          le_rfl).trans_lt ?_)
        rw [zero_add, hdeg_prod]; exact Nat.cast_lt.mpr (by omega)
      · refine (Polynomial.degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe s)).mpr fun v _ ↦ ?_)
        refine (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
          le_rfl).trans_lt ?_)
        rw [zero_add, hdeg_prod]
        have hle : (T.erase v).card ≤ T.card := Finset.card_erase_le
        exact Nat.cast_lt.mpr (by omega)
    have heval_sum : ∀ a : F, (∑ w ∈ T, C (c w) * ∏ t ∈ T.erase w, (X - C (y' t))).eval a =
        ∑ w ∈ T, c w * ∏ t ∈ T.erase w, (a - y' t) := fun a ↦ by
      change Polynomial.evalRingHom a _ = _
      simp only [map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
    have heval_x : ∀ u : Fin s, R.eval (x (f u)) = 0 := fun u ↦ by
      have hcu := congrFun hc u
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hcu
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hcu
      have hsum_zero : c v₀ + ∑ v ∈ T, c v * (x (f u) - y' v)⁻¹ = 0 := by
        rw [← hcu, hv₀, extendedCauchySub_apply_inr, one_mul]
        refine congrArg (c v₀ + ·) (Finset.sum_congr rfl fun v hv ↦ ?_)
        obtain ⟨j, hj⟩ := hg_inl v hv
        rw [hj, extendedCauchySub_apply_inl, hy'_eq v j hj, mul_comm]
      calc R.eval (x (f u))
          = c v₀ * (∏ t ∈ T, (x (f u) - y' t)) +
              ∑ v ∈ T, c v * (∏ t ∈ T.erase v, (x (f u) - y' t)) := by
            simp only [R, P_all, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, heval_sum]
        _ = (∏ t ∈ T, (x (f u) - y' t)) * (c v₀ + ∑ v ∈ T, c v * (x (f u) - y' v)⁻¹) := by
            rw [mul_add, mul_comm _ (c v₀), Finset.mul_sum]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun v hv ↦ ?_)
            have hne : x (f u) - y' v ≠ 0 := sub_ne_zero.mpr (hxy' u v hv)
            have hmul := Finset.mul_prod_erase T (fun t ↦ x (f u) - y' t) hv
            calc c v * ∏ t ∈ T.erase v, (x (f u) - y' t)
                = c v * ((x (f u) - y' v)⁻¹ *
                    ((x (f u) - y' v) * ∏ t ∈ T.erase v, (x (f u) - y' t))) := by
                  rw [inv_mul_cancel_left₀ hne]
              _ = (∏ t ∈ T, (x (f u) - y' t)) * (c v * (x (f u) - y' v)⁻¹) := by rw [hmul]; ring
        _ = 0 := by rw [hsum_zero, mul_zero]
    have hR0 : R = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
      (hx.comp hf).injOn (by simpa using hdeg_R) fun u _ ↦ heval_x u
    have hcT : ∀ v ∈ T, c v = 0 := fun v hv ↦ by
      have hev : R.eval (y' v) = 0 := by rw [hR0, Polynomial.eval_zero]
      have hP0 : P_all.eval (y' v) = 0 := by
        rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hv (by simp)
      have hsum_ev : (∑ w ∈ T, C (c w) * ∏ t ∈ T.erase w, (X - C (y' t))).eval (y' v) =
          c v * ∏ t ∈ T.erase v, (y' v - y' t) := by
        rw [heval_sum]
        refine Finset.sum_eq_single v (fun w _ hwv ↦ ?_) fun hnv ↦ (hnv hv).elim
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwv.symm, hv⟩) (sub_self _), mul_zero]
      have hev' : c v * ∏ t ∈ T.erase v, (y' v - y' t) = 0 := by simpa [R, hP0, hsum_ev] using hev
      refine (mul_eq_zero.mp hev').resolve_right (Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_)
      exact sub_ne_zero.mpr fun heq ↦
        (Finset.mem_erase.mp ht).1 (hy'_inj hv (Finset.mem_of_mem_erase ht) heq).symm
    have hsum0 : (∑ v ∈ T, C (c v) * ∏ t ∈ T.erase v, (X - C (y' t))) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [hcT v hv, C_0, zero_mul]
    have hc_v₀_poly : C (c v₀) * P_all = 0 := by simpa [R, hsum0] using hR0
    have hP_ne : P_all ≠ 0 :=
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    have hc_v₀ : c v₀ = 0 := by simpa using (mul_eq_zero.mp hc_v₀_poly).resolve_right hP_ne
    ext v; exact if hvv₀ : v = v₀ then hvv₀ ▸ hc_v₀ else hcT v (Finset.mem_erase.mpr ⟨hvv₀,
      Finset.mem_univ v⟩)
  · push Not at hinr
    have hg_inl : ∀ v : Fin s, ∃ j : n, g v = Sum.inl j := fun v ↦ by
      rcases hv : g v with j | ⟨⟩
      · exact ⟨j, rfl⟩
      · exact (hinr v hv).elim
    choose g₀ hg₀ using hg_inl
    have hg₀_inj : Function.Injective g₀ := fun _ _ h12 ↦ hg (by rw [hg₀, hg₀, h12])
    have hsub_eq : (extendedCauchySub x y).submatrix f g = (rectCauchySub x y).submatrix f g₀ :=
      Matrix.ext fun _ v ↦ by simp [hg₀ v]
    have hunit := (isSuperregular_rectCauchySub hx hy hxy).isUnit_submatrix hf hg₀_inj
    rw [← hsub_eq] at hunit; exact (isUnit_iff_mulVec_eq_zero _).mp hunit c hc

end CauchySuperregular

end Matrix

/-! ### 4. Doubly-extended and triply-extended Generalized Reed–Solomon codes -/

namespace Coding

open TauCeti

section ExtendedGRSDefs

variable {F ι : Type*} [Semiring F]

/-- The rectangular `r × ι` **Vandermonde parity matrix** with `(i, j)`-entry `α j ^ (i : ℕ)`. -/
def vandermondeParity (α : ι → F) (r : ℕ) : Matrix (Fin r) ι F :=
  Matrix.of fun i j ↦ α j ^ (i : ℕ)

/-- Definitional unfolding of `TauCeti.vandermondeParity`. -/
theorem vandermondeParity_def (α : ι → F) (r : ℕ) :
    vandermondeParity α r = Matrix.of fun (i : Fin r) j ↦ α j ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem vandermondeParity_apply (α : ι → F) (r : ℕ) (i : Fin r) (j : ι) :
    vandermondeParity α r i j = α j ^ (i : ℕ) := by rfl

/-- Column restriction of `vandermondeParity α r` composes the evaluation locus `α`. -/
theorem vandermondeParity_submatrix {κ : Type*} (α : ι → F) (r : ℕ) (g : κ → ι) :
    (vandermondeParity α r).submatrix id g = vandermondeParity (α ∘ g) r := by rfl

/-- The **doubly-extended Vandermonde matrix** `doublyExtVandermonde α r`, adjoining the
point-at-infinity column `e_{r - 1}` to `vandermondeParity α r`. -/
def doublyExtVandermonde (α : ι → F) (r : ℕ) : Matrix (Fin r) (ι ⊕ Unit) F :=
  Matrix.fromCols (vandermondeParity α r)
    (Matrix.of fun i _ ↦ if (i : ℕ) + 1 = r then 1 else 0)

/-- Definitional unfolding of `TauCeti.doublyExtVandermonde`. -/
theorem doublyExtVandermonde_def (α : ι → F) (r : ℕ) :
    doublyExtVandermonde α r = Matrix.fromCols (vandermondeParity α r)
      (Matrix.of fun (i : Fin r) (_ : Unit) ↦ if (i : ℕ) + 1 = r then 1 else 0) := by rfl

@[simp, grind =]
theorem doublyExtVandermonde_apply_inl (α : ι → F) (r : ℕ) (i : Fin r) (j : ι) :
    doublyExtVandermonde α r i (Sum.inl j) = α j ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem doublyExtVandermonde_apply_inr (α : ι → F) (r : ℕ) (i : Fin r) (u : Unit) :
    doublyExtVandermonde α r i (Sum.inr u) = if (i : ℕ) + 1 = r then 1 else 0 := by rfl

/-- The column-scaled **doubly-extended Vandermonde parity-check matrix** with `(i, j)`-entry
`doublyExtVandermonde α r i j * (v j : F)` for unit multipliers `v : ι ⊕ Unit → Fˣ`. -/
def doublyExtVandermondeScaled (α : ι → F) (v : ι ⊕ Unit → Fˣ) (r : ℕ) :
    Matrix (Fin r) (ι ⊕ Unit) F :=
  Matrix.of fun i j ↦ doublyExtVandermonde α r i j * (v j : F)

/-- Definitional unfolding of `TauCeti.doublyExtVandermondeScaled`. -/
theorem doublyExtVandermondeScaled_def (α : ι → F) (v : ι ⊕ Unit → Fˣ) (r : ℕ) :
    doublyExtVandermondeScaled α v r =
      Matrix.of fun i j ↦ doublyExtVandermonde α r i j * (v j : F) := by rfl

@[simp, grind =]
theorem doublyExtVandermondeScaled_apply (α : ι → F) (v : ι ⊕ Unit → Fˣ) (r : ℕ)
    (i : Fin r) (j : ι ⊕ Unit) :
    doublyExtVandermondeScaled α v r i j = doublyExtVandermonde α r i j * (v j : F) := by rfl

/-- Matrix product bridge identifying `doublyExtVandermondeScaled α v r` with
`doublyExtVandermonde α r * Matrix.diagonal (fun j ↦ (v j : F))`. -/
theorem doublyExtVandermondeScaled_eq_mul_diagonal [Fintype ι] [DecidableEq (ι ⊕ Unit)]
    (α : ι → F) (v : ι ⊕ Unit → Fˣ) (r : ℕ) :
    doublyExtVandermondeScaled α v r =
      doublyExtVandermonde α r * Matrix.diagonal (fun j ↦ (v j : F)) :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_diagonal]

/-- The **triply-extended Vandermonde matrix** `triplyExtVandermonde α`, adjoining the two columns
`e_1 = (0, 1, 0)ᵀ` and `e_2 = (0, 0, 1)ᵀ` to `vandermondeParity α 3`. -/
def triplyExtVandermonde (α : ι → F) : Matrix (Fin 3) (ι ⊕ Fin 2) F :=
  Matrix.fromCols (vandermondeParity α 3)
    (Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)

/-- Definitional unfolding of `TauCeti.triplyExtVandermonde`. -/
theorem triplyExtVandermonde_def (α : ι → F) :
    triplyExtVandermonde α = Matrix.fromCols (vandermondeParity α 3)
      (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) := by rfl

@[simp, grind =]
theorem triplyExtVandermonde_apply_inl (α : ι → F) (i : Fin 3) (j : ι) :
    triplyExtVandermonde α i (Sum.inl j) = α j ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem triplyExtVandermonde_apply_inr (α : ι → F) (i : Fin 3) (j : Fin 2) :
    triplyExtVandermonde α i (Sum.inr j) = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- The column-scaled **triply-extended Vandermonde parity-check matrix** with `(i, j)`-entry
`triplyExtVandermonde α i j * (v j : F)` for unit multipliers `v : ι ⊕ Fin 2 → Fˣ`. -/
def triplyExtVandermondeScaled (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ) :
    Matrix (Fin 3) (ι ⊕ Fin 2) F :=
  Matrix.of fun i j ↦ triplyExtVandermonde α i j * (v j : F)

/-- Definitional unfolding of `TauCeti.triplyExtVandermondeScaled`. -/
theorem triplyExtVandermondeScaled_def (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ) :
    triplyExtVandermondeScaled α v =
      Matrix.of fun i j ↦ triplyExtVandermonde α i j * (v j : F) := by rfl

@[simp, grind =]
theorem triplyExtVandermondeScaled_apply (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ)
    (i : Fin 3) (j : ι ⊕ Fin 2) :
    triplyExtVandermondeScaled α v i j = triplyExtVandermonde α i j * (v j : F) := by rfl

/-- Matrix product bridge identifying `triplyExtVandermondeScaled α v` with
`triplyExtVandermonde α * Matrix.diagonal (fun j ↦ (v j : F))`. -/
theorem triplyExtVandermondeScaled_eq_mul_diagonal [Fintype ι] [DecidableEq (ι ⊕ Fin 2)]
    (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ) :
    triplyExtVandermondeScaled α v =
      triplyExtVandermonde α * Matrix.diagonal (fun j ↦ (v j : F)) :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_diagonal]

end ExtendedGRSDefs

section ExtendedGRSCodes

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The **doubly-extended Generalized Reed–Solomon code** checked by
`doublyExtVandermondeScaled α v r`. -/
def doublyExtendedGRS (α : ι → F) (v : ι ⊕ Unit → Fˣ) (r : ℕ) : LinearCode F (ι ⊕ Unit) :=
  (doublyExtVandermondeScaled α v r).checkedBy

/-- Definitional unfolding of `TauCeti.doublyExtendedGRS`. -/
theorem doublyExtendedGRS_def (α : ι → F) (v : ι ⊕ Unit → Fˣ) (r : ℕ) :
    doublyExtendedGRS α v r = (doublyExtVandermondeScaled α v r).checkedBy := by rfl

@[simp, grind =]
theorem mem_doublyExtendedGRS {α : ι → F} {v : ι ⊕ Unit → Fˣ} {r : ℕ} {x : ι ⊕ Unit → F} :
    x ∈ doublyExtendedGRS α v r ↔ doublyExtVandermondeScaled α v r *ᵥ x = 0 :=
  Matrix.mem_checkedBy_iff

/-- The **triply-extended Generalized Reed–Solomon code** checked by
`triplyExtVandermondeScaled α v`. -/
def triplyExtendedGRS (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ) : LinearCode F (ι ⊕ Fin 2) :=
  (triplyExtVandermondeScaled α v).checkedBy

/-- Definitional unfolding of `TauCeti.triplyExtendedGRS`. -/
theorem triplyExtendedGRS_def (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ) :
    triplyExtendedGRS α v = (triplyExtVandermondeScaled α v).checkedBy := by rfl

@[simp, grind =]
theorem mem_triplyExtendedGRS {α : ι → F} {v : ι ⊕ Fin 2 → Fˣ} {x : ι ⊕ Fin 2 → F} :
    x ∈ triplyExtendedGRS α v ↔ triplyExtVandermondeScaled α v *ᵥ x = 0 :=
  Matrix.mem_checkedBy_iff

private lemma vecMul_vandermondeParity_eq_zero {α : ι → F} (hα : Function.Injective α)
    {r : ℕ} (hr : r ≤ Fintype.card ι) {w : Fin r → F}
    (hw : w ᵥ* vandermondeParity α r = 0) : w = 0 := by
  let p := (Polynomial.degreeLTEquiv F r).symm w
  have hp_deg : p.val.degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]; exact (Polynomial.mem_degreeLT.mp p.property).trans_le
        (Nat.cast_le.mpr hr)
  have hp_eval : ∀ j ∈ (Finset.univ : Finset ι), p.val.eval (α j) = 0 := fun j _ ↦ by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv p.property, LinearEquiv.apply_symm_apply]
    simpa [Matrix.vecMul, dotProduct] using congrFun hw j
  have hp0 : p = 0 := Subtype.ext <|
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hp_deg hp_eval
  simpa [p] using congrArg (Polynomial.degreeLTEquiv F r) hp0

private lemma vecMul_doublyExtVandermonde_eq_zero {α : ι → F} (hα : Function.Injective α)
    {r : ℕ} (hr : r ≤ Fintype.card ι + 1) {w : Fin r → F}
    (hw : w ᵥ* doublyExtVandermonde α r = 0) : w = 0 := by
  by_cases hle : r ≤ Fintype.card ι
  · exact vecMul_vandermondeParity_eq_zero hα hle
      (funext fun j ↦ by simpa [Matrix.vecMul, dotProduct] using congrFun hw (Sum.inl j))
  · cases r with
    | zero => omega
    | succ m =>
      have hw_last : w (Fin.last m) = 0 := by
        have hinr := congrFun hw (Sum.inr ())
        simp only [Matrix.vecMul, dotProduct, doublyExtVandermonde_apply_inr, mul_ite, mul_one,
          mul_zero, Pi.zero_apply] at hinr
        rw [Finset.sum_eq_single (Fin.last m) (fun i _ hne ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Fin.val_lt_last hne; omega) (by simp)] at hinr
        simpa using hinr
      let w' : Fin m → F := w ∘ Fin.castSucc
      have hw' : w' ᵥ* vandermondeParity α m = 0 := funext fun j ↦ by
        have hinl := congrFun hw (Sum.inl j)
        simp only [Matrix.vecMul, dotProduct, doublyExtVandermonde_apply_inl] at hinl
        rw [Fin.sum_univ_castSucc, hw_last, zero_mul, add_zero] at hinl
        simpa [Matrix.vecMul, dotProduct, w'] using hinl
      have hw'0 := vecMul_vandermondeParity_eq_zero hα (by omega) hw'
      exact funext (Fin.lastCases hw_last fun k ↦ congrFun hw'0 k)

/-- When `α : ι → F` is injective and `Fintype.card ι + 1 = r`, left multiplication by
`doublyExtVandermonde α r` is a linear bijection `(Fin r → F) → (ι ⊕ Unit → F)`. -/
theorem bijective_vecMulLinear_doublyExtVandermonde {α : ι → F} (hα : Function.Injective α)
    {r : ℕ} (hr : Fintype.card ι + 1 = r) :
    Function.Bijective (doublyExtVandermonde α r).vecMulLinear := by
  have hinj : Function.Injective (doublyExtVandermonde α r).vecMulLinear := fun x y hxy ↦
    sub_eq_zero.mp (vecMul_doublyExtVandermonde_eq_zero hα (by omega)
      (by change (x - y) ᵥ* _ = 0; rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr hxy))
  have hfin : Module.finrank F (Fin r → F) = Module.finrank F (ι ⊕ Unit → F) := by simp [← hr]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- **Invertibility of the square doubly-extended Vandermonde matrix**: when `α : ι → F` is
injective and `e : ι ⊕ Unit ≃ Fin r` identifies the coordinate and row sizes, the square matrix
`(doublyExtVandermonde α r).submatrix e id` is invertible over `F`. -/
theorem isUnit_doublyExtVandermonde [DecidableEq ι] {α : ι → F} {r : ℕ}
    (hα : Function.Injective α) (e : ι ⊕ Unit ≃ Fin r) :
    IsUnit ((doublyExtVandermonde α r).submatrix e id) := by
  have hr : Fintype.card ι + 1 = r := by simpa using Fintype.card_congr e
  rw [Matrix.isUnit_iff_vecMul_eq_zero]
  intro w hw
  have hwe : (w ∘ e.symm) ᵥ* doublyExtVandermonde α r = 0 := funext fun u ↦ by
    have hwu : ∑ x : ι ⊕ Unit, w x * doublyExtVandermonde α r (e x) u = 0 := congrFun hw u
    have hcomp := e.sum_comp (fun y : Fin r ↦ w (e.symm y) * doublyExtVandermonde α r y u)
    simp only [Equiv.symm_apply_apply] at hcomp
    simpa [Matrix.vecMul, dotProduct] using hcomp.symm.trans hwu
  have h0 := vecMul_doublyExtVandermonde_eq_zero hα (by omega) hwe
  exact funext fun x ↦ by simpa using congrFun h0 (e x)

private lemma rank_colScaled_eq {ρ κ : Type*} (H : Matrix ρ κ F) (v : κ → Fˣ) :
    (Matrix.of fun i j ↦ H i j * (v j : F)).rank = H.rank := by
  have hspan : Submodule.span F (Set.range (Matrix.of fun i j ↦ H i j * (v j : F)).col) =
      Submodule.span F (Set.range H.col) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      have hcol : (Matrix.of fun i j ↦ H i j * (v j : F)).col j = (v j : F) • H.col j := by
        ext i; simp [mul_comm]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have hcol : H.col j = (↑(v j)⁻¹ : F) • (Matrix.of fun i j ↦ H i j * (v j : F)).col j := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.of_apply]
        rw [mul_left_comm, Units.inv_mul, mul_one]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, hspan]

private lemma linearIndepOn_col_colScaled_iff {ρ κ : Type*} (H : Matrix ρ κ F) (v : κ → Fˣ)
    (t : Set κ) :
    LinearIndepOn F (Matrix.of fun i j ↦ H i j * (v j : F)).col t ↔
      LinearIndepOn F H.col t := by
  rw [linearIndepOn_iff', linearIndepOn_iff']
  refine ⟨fun h s g hst hsum k hks ↦ ?_, fun h s g hst hsum k hks ↦ ?_⟩
  · have hsum' : (∑ j ∈ s, (g j * (↑(v j)⁻¹ : F)) •
        (Matrix.of fun i j ↦ H i j * (v j : F)).col j) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ funext fun i ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.of_apply]
      calc g j * ↑(v j)⁻¹ * (H i j * ↑(v j)) = g j * H i j * ((v j : F) * ↑(v j)⁻¹) := by ring
        _ = g j * H i j := by rw [Units.mul_inv, mul_one]
    exact (mul_eq_zero.mp (h s _ hst hsum' k hks)).resolve_right (Units.ne_zero _)
  · have hsum' : ∑ j ∈ s, (g j * (v j : F)) • H.col j = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun j _ ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.of_apply]; ring
    exact (mul_eq_zero.mp (h s _ hst hsum' k hks)).resolve_right (Units.ne_zero _)

private lemma linearIndependent_col_of_vecMul_eq_zero {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (M : Matrix ρ κ F) (hcard : Fintype.card κ = Fintype.card ρ)
    (hker : ∀ w : ρ → F, w ᵥ* M = 0 → w = 0) :
    LinearIndependent F M.col := by
  have hli_row : LinearIndependent F M.row := Fintype.linearIndependent_iff.mpr fun w hw i ↦
    congrFun (hker w (by rw [Matrix.vecMul_eq_sum]; simpa [Matrix.row_apply'] using hw)) i
  have hrk : M.rank = Fintype.card κ := by rw [hli_row.rank_matrix, hcard]
  rw [← Matrix.finrank_span_range_col] at hrk
  exact linearIndependent_iff_card_eq_finrank_span.mpr hrk.symm

/-- **Exact dimension of doubly-extended GRS codes**: when `α : ι → F` is injective and
`r ≤ Fintype.card ι + 1`, `doublyExtendedGRS α v r` has dimension `Fintype.card ι + 1 - r`. -/
@[simp]
theorem finrank_doublyExtendedGRS {α : ι → F} (hα : Function.Injective α) (v : ι ⊕ Unit → Fˣ)
    {r : ℕ} (hr : r ≤ Fintype.card ι + 1) :
    Module.finrank F (doublyExtendedGRS α v r) = Fintype.card ι + 1 - r := by
  rw [doublyExtendedGRS_def, Matrix.finrank_checkedBy, Fintype.card_sum, Fintype.card_unit,
    doublyExtVandermondeScaled_def, rank_colScaled_eq]
  have hli : LinearIndependent F (doublyExtVandermonde α r).row :=
    Fintype.linearIndependent_iff.mpr fun w hw i ↦ congrFun
      (vecMul_doublyExtVandermonde_eq_zero hα hr
        (by rw [Matrix.vecMul_eq_sum]; simpa [Matrix.row_apply'] using hw)) i
  rw [hli.rank_matrix, Fintype.card_fin]

/-- **Doubly-extended GRS codes are MDS**: when `α : ι → F` is injective and `r ≤ Fintype.card ι`,
`doublyExtendedGRS α v r` is Maximum Distance Separable over `F`. -/
theorem isMDS_doublyExtendedGRS [DecidableEq F] {α : ι → F} (hα : Function.Injective α)
    (v : ι ⊕ Unit → Fˣ) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    IsMDS (doublyExtendedGRS α v r) := by
  have hdim := finrank_doublyExtendedGRS hα v (by omega : r ≤ Fintype.card ι + 1)
  have hne : doublyExtendedGRS α v r ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hH : (doublyExtendedGRS α v r).IsParityCheckMatrix (doublyExtVandermondeScaled α v r) :=
    Matrix.isParityCheckMatrix_checkedBy _
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne hH]
  intro t ht
  rw [Fintype.card_sum, Fintype.card_unit, hdim] at ht
  rw [doublyExtVandermondeScaled_def, linearIndepOn_col_colScaled_iff]
  classical
  set t₁ : Set ι := Sum.inl ⁻¹' t
  have ht_card : Fintype.card t = r := by rw [Set.fintypeCard_eq_ncard]; omega
  by_cases hinr : Sum.inr () ∈ t
  · let e : t ≃ t₁ ⊕ Unit :=
      (sumSubsetEquiv t).trans (Equiv.sumCongr (Equiv.refl _)
        ⟨fun _ ↦ (), fun _ ↦ ⟨(), hinr⟩, fun ⟨⟨⟩, _⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩)
    have ht₁_card : Fintype.card t₁ + 1 = r := by
      have hc := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unit, ht_card] at hc; exact hc.symm
    have hli_ext := linearIndependent_col_of_vecMul_eq_zero
      (doublyExtVandermonde (α ∘ (Subtype.val : t₁ → ι)) r)
      (by rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; exact ht₁_card)
      fun w hw ↦ vecMul_doublyExtVandermonde_eq_zero (hα.comp Subtype.val_injective)
        (le_of_eq ht₁_card.symm) hw
    have hcomp : (fun u : t ↦ (doublyExtVandermonde α r).col u.val) =
        (doublyExtVandermonde (α ∘ (Subtype.val : t₁ → ι)) r).col ∘ e :=
      funext fun ⟨u, _⟩ ↦ funext fun _ ↦ by rcases u with _ | ⟨⟩ <;> rfl
    change LinearIndependent F (fun u : t ↦ (doublyExtVandermonde α r).col u.val)
    rw [hcomp]; exact hli_ext.comp e e.injective
  · let e : t ≃ t₁ :=
      { toFun := fun ⟨u, hu⟩ ↦ match u, hu with
          | Sum.inl j, hj => ⟨j, hj⟩ | Sum.inr (), h => (hinr h).elim
        invFun := fun ⟨j, hj⟩ ↦ ⟨Sum.inl j, hj⟩
        left_inv := fun ⟨u, hu⟩ ↦ match u, hu with
          | Sum.inl _, _ => rfl | Sum.inr (), h => (hinr h).elim
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have ht₁_card : Fintype.card t₁ = r := (Fintype.card_congr e).symm.trans ht_card
    have hli_van := linearIndependent_col_of_vecMul_eq_zero
      (vandermondeParity (α ∘ (Subtype.val : t₁ → ι)) r)
      (by rw [Fintype.card_fin]; exact ht₁_card)
      fun w hw ↦ vecMul_vandermondeParity_eq_zero (hα.comp Subtype.val_injective)
        (le_of_eq ht₁_card.symm) hw
    have hcomp : (fun u : t ↦ (doublyExtVandermonde α r).col u.val) =
        (vandermondeParity (α ∘ (Subtype.val : t₁ → ι)) r).col ∘ e :=
      funext fun ⟨u, hu⟩ ↦ funext fun _ ↦ match u, hu with
        | Sum.inl _, _ => rfl | Sum.inr (), h => (hinr h).elim
    change LinearIndependent F (fun u : t ↦ (doublyExtVandermonde α r).col u.val)
    rw [hcomp]; exact hli_van.comp e e.injective

/-- **Exact dimension of triply-extended GRS codes**: over any field `F`, `triplyExtendedGRS α v`
has dimension `Fintype.card ι - 1` (equal to `0` when `ι` is empty). -/
@[simp]
theorem finrank_triplyExtendedGRS (α : ι → F) (v : ι ⊕ Fin 2 → Fˣ) :
    Module.finrank F (triplyExtendedGRS α v) = Fintype.card ι - 1 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hbot : triplyExtendedGRS α v = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rw [mem_triplyExtendedGRS] at hx
      have h1 : x (Sum.inr 0) * (v (Sum.inr 0) : F) = 0 := by
        have hx1 := congrFun hx 1
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_eq_empty,
          Finset.sum_empty, zero_add, Fin.sum_univ_two, triplyExtVandermondeScaled_apply,
          triplyExtVandermonde_apply_inr, Pi.zero_apply] at hx1
        simpa [mul_comm] using hx1
      have h2 : x (Sum.inr 1) * (v (Sum.inr 1) : F) = 0 := by
        have hx2 := congrFun hx 2
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_eq_empty,
          Finset.sum_empty, zero_add, Fin.sum_univ_two, triplyExtVandermondeScaled_apply,
          triplyExtVandermonde_apply_inr, Pi.zero_apply] at hx2
        simpa [mul_comm] using hx2
      ext (j | b)
      · exact hEmpty.elim j
      · fin_cases b
        · exact (mul_eq_zero.mp h1).resolve_right (Units.ne_zero _)
        · exact (mul_eq_zero.mp h2).resolve_right (Units.ne_zero _)
    rw [hbot, finrank_bot, Fintype.card_eq_zero]
  · obtain ⟨j₀⟩ := hNe
    rw [triplyExtendedGRS_def, Matrix.finrank_checkedBy, Fintype.card_sum, Fintype.card_fin,
      triplyExtVandermondeScaled_def, rank_colScaled_eq]
    have hli : LinearIndependent F (triplyExtVandermonde α).row :=
      Fintype.linearIndependent_iff.mpr fun w hw ↦ by
        have hvec : w ᵥ* triplyExtVandermonde α = 0 := by
          rw [Matrix.vecMul_eq_sum]; simpa [Matrix.row_apply'] using hw
        have hw1 : w 1 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hvec (Sum.inr 0)
        have hw2 : w 2 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hvec (Sum.inr 1)
        have hw0 : w 0 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hw1, hw2] using
            congrFun hvec (Sum.inl j₀)
        intro i; fin_cases i
        · exact hw0
        · exact hw1
        · exact hw2
    rw [hli.rank_matrix, Fintype.card_fin]
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j₀⟩
    omega

/-- **Triply-extended GRS codes are MDS in characteristic `2`**: when `CharP F 2`, `α : ι → F` is
injective, and `2 ≤ Fintype.card ι`, `triplyExtendedGRS α v` is Maximum Distance Separable. -/
theorem isMDS_triplyExtendedGRS [DecidableEq F] [CharP F 2] {α : ι → F}
    (hα : Function.Injective α) (v : ι ⊕ Fin 2 → Fˣ) (hcard : 2 ≤ Fintype.card ι) :
    IsMDS (triplyExtendedGRS α v) := by
  have hdim := finrank_triplyExtendedGRS α v
  have hne : triplyExtendedGRS α v ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hH : (triplyExtendedGRS α v).IsParityCheckMatrix (triplyExtVandermondeScaled α v) :=
    Matrix.isParityCheckMatrix_checkedBy _
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne hH]
  intro t ht
  rw [Fintype.card_sum, Fintype.card_fin, hdim] at ht
  rw [triplyExtVandermondeScaled_def, linearIndepOn_col_colScaled_iff]
  classical
  have ht_card : Fintype.card t = 3 := by rw [Set.fintypeCard_eq_ncard]; omega
  change LinearIndependent F ((triplyExtVandermonde α).submatrix id (Subtype.val : t → _)).col
  refine linearIndependent_col_of_vecMul_eq_zero _ (by simp [ht_card]) fun w hw ↦ ?_
  have hw_mem : ∀ u ∈ t, (w ᵥ* triplyExtVandermonde α) u = 0 := fun u hu ↦ congrFun hw ⟨u, hu⟩
  set t₁ : Set ι := Sum.inl ⁻¹' t
  set t₂ : Set (Fin 2) := Sum.inr ⁻¹' t
  have hsum_card : Fintype.card t₁ + Fintype.card t₂ = 3 := by
    have hc := Fintype.card_congr (sumSubsetEquiv t)
    rw [Fintype.card_sum, ht_card] at hc; exact hc.symm
  by_cases hb0 : Sum.inr (0 : Fin 2) ∈ t
  · have hw1 : w 1 = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hw_mem (Sum.inr 0) hb0
    by_cases hb1 : Sum.inr (1 : Fin 2) ∈ t
    · have hw2 : w 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hw_mem (Sum.inr 1) hb1
      have ht₂_card : Fintype.card t₂ = 2 := by
        have huniv : t₂ = Set.univ := by ext b; fin_cases b <;> simp [t₂, hb0, hb1]
        rw [Set.fintypeCard_eq_ncard, huniv, Set.ncard_univ, Nat.card_fin]
      obtain ⟨⟨j₀, hj₀⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card t₁)
      have hw0 : w 0 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hw1, hw2] using
          hw_mem (Sum.inl j₀) hj₀
      exact funext fun | 0 => hw0 | 1 => hw1 | 2 => hw2
    · have ht₂_card : Fintype.card t₂ = 1 := by
        have hsing : t₂ = {0} := by ext b; fin_cases b <;> simp [t₂, hb0, hb1]
        rw [Set.fintypeCard_eq_ncard, hsing, Set.ncard_singleton]
      obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hne12⟩ :=
        Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card t₁)
      have heq1 : w 0 + w 2 * α j₁ ^ 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hw1] using hw_mem (Sum.inl j₁) hj₁
      have heq2 : w 0 + w 2 * α j₂ ^ 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hw1] using hw_mem (Sum.inl j₂) hj₂
      have hdiff : w 2 * (α j₁ ^ 2 - α j₂ ^ 2) = 0 := by linear_combination heq1 - heq2
      have hsq_ne : α j₁ ^ 2 - α j₂ ^ 2 ≠ 0 := fun hsq ↦ by
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have hpow : (α j₁ - α j₂) ^ 2 = 0 := by
          calc (α j₁ - α j₂) ^ 2 = (α j₁ ^ 2 - α j₂ ^ 2) - 2 * α j₁ * α j₂ + 2 * α j₂ ^ 2 := by ring
            _ = 0 := by simp [hsq, h2]
        exact hne12 (Subtype.ext (hα (sub_eq_zero.mp (sq_eq_zero_iff.mp hpow))))
      have hw2 : w 2 = 0 := (mul_eq_zero.mp hdiff).resolve_right hsq_ne
      have hw0 : w 0 = 0 := by simpa [hw2] using heq1
      exact funext fun | 0 => hw0 | 1 => hw1 | 2 => hw2
  · by_cases hb1 : Sum.inr (1 : Fin 2) ∈ t
    · have hw2 : w 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hw_mem (Sum.inr 1) hb1
      have ht₂_card : Fintype.card t₂ = 1 := by
        have hsing : t₂ = {1} := by ext b; fin_cases b <;> simp [t₂, hb0, hb1]
        rw [Set.fintypeCard_eq_ncard, hsing, Set.ncard_singleton]
      have ht₁_card : 2 ≤ Fintype.card t₁ := by omega
      let w' : Fin 2 → F := ![w 0, w 1]
      have hw' : w' ᵥ* vandermondeParity (α ∘ (Subtype.val : t₁ → ι)) 2 = 0 :=
        funext fun ⟨j, hj⟩ ↦ by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hw2, w'] using
            hw_mem (Sum.inl j) hj
      have hw'0 := vecMul_vandermondeParity_eq_zero (hα.comp Subtype.val_injective) ht₁_card hw'
      exact funext fun | 0 => congrFun hw'0 0 | 1 => congrFun hw'0 1 | 2 => hw2
    · have ht₂_card : Fintype.card t₂ = 0 := by
        have hemp : t₂ = ∅ := by ext b; fin_cases b <;> simp [t₂, hb0, hb1]
        rw [Set.fintypeCard_eq_ncard, hemp, Set.ncard_empty]
      have ht₁_card : 3 ≤ Fintype.card t₁ := by omega
      exact vecMul_vandermondeParity_eq_zero (hα.comp Subtype.val_injective) ht₁_card
        (funext fun ⟨j, hj⟩ ↦ hw_mem (Sum.inl j) hj)

end ExtendedGRSCodes

section OddCharCounterexample

/-- Local primality fact for `5`, synthesizing `Field (ZMod 5)` locally without global instance
export. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Odd-characteristic failure of triply-extended GRS MDS optimality**: over `ZMod 5`
(characteristic `5`), the triply-extended GRS code on `![-1, 1] : Fin 2 → ZMod 5` with unit
multipliers `1` has dimension `1` and length `4`, yet fails to be MDS. -/
theorem not_isMDS_triplyExtendedGRS_zmod_five :
    ¬ IsMDS (triplyExtendedGRS (![-1, 1] : Fin 2 → ZMod 5) 1) := by
  intro hmds
  have hdist := hmds.hammingMinDist_eq
  simp only [finrank_triplyExtendedGRS, Fintype.card_sum, Fintype.card_fin] at hdist
  let x : Fin 2 ⊕ Fin 2 → ZMod 5 := Sum.elim ![1, -1] ![2, 0]
  have hx_mem : x ∈ triplyExtendedGRS (![-1, 1] : Fin 2 → ZMod 5) 1 := by
    rw [mem_triplyExtendedGRS]; ext i
    fin_cases i <;>
      simp only [x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, triplyExtVandermondeScaled_apply, triplyExtVandermonde_apply_inl,
        triplyExtVandermonde_apply_inr, Pi.one_apply, Units.val_one, Pi.zero_apply] <;> decide
  have hx_ne : x ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl 0))
  have hwt : hammingNorm x ≤ 3 := by
    have hsub : (Finset.univ.filter fun u : Fin 2 ⊕ Fin 2 ↦ x u ≠ 0) ⊆
        Finset.univ.erase (Sum.inr 1) := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hu).2 (h ▸ rfl), Finset.mem_univ u⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  have hle := Set.hammingMinDist_le_hammingNorm
    (triplyExtendedGRS (![-1, 1] : Fin 2 → ZMod 5) 1).zero_mem hx_mem hx_ne
  omega

end OddCharCounterexample

/-! ### 5. Segre's MDS Conjecture, unconditional existence, base cases, and `𝔽_4` sharpness -/

section MDSConjecture

/-- **Segre's MDS Conjecture for `(F, n, k)`** (1955), stated as a canonical open-conjecture `Prop`
predicate: if `2 ≤ k`, `k + 2 ≤ n`, and an `[n, k]` Maximum Distance Separable linear code over the
finite field `F` exists, then either `n - 1 ≤ Fintype.card F`, or `ringChar F = 2`,
`k = 3 ∨ k + 3 = n`, and `n - 2 ≤ Fintype.card F`. -/
def MDSConjectureFor (F : Type*) [Field F] [Fintype F] (n k : ℕ) : Prop :=
  let _ := Classical.decEq F
  2 ≤ k → k + 2 ≤ n →
    (∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C) →
    n - 1 ≤ Fintype.card F ∨
      (ringChar F = 2 ∧ (k = 3 ∨ k + 3 = n) ∧ n - 2 ≤ Fintype.card F)

/-- Definitional unfolding of `TauCeti.MDSConjectureFor`. -/
theorem mdsConjectureFor_def (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    MDSConjectureFor F n k ↔
      (let _ := Classical.decEq F
      2 ≤ k → k + 2 ≤ n →
        (∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C) →
        n - 1 ≤ Fintype.card F ∨
          (ringChar F = 2 ∧ (k = 3 ∨ k + 3 = n) ∧ n - 2 ≤ Fintype.card F)) := Iff.rfl

/-- Unfolding characterization of `TauCeti.MDSConjectureFor` using an ambient `[DecidableEq F]`
instance. -/
@[simp, grind =]
theorem mdsConjectureFor_iff (F : Type*) [Field F] [DecidableEq F] [Fintype F] (n k : ℕ) :
    MDSConjectureFor F n k ↔
      (2 ≤ k → k + 2 ≤ n →
        (∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C) →
        n - 1 ≤ Fintype.card F ∨
          (ringChar F = 2 ∧ (k = 3 ∨ k + 3 = n) ∧ n - 2 ≤ Fintype.card F)) := by
  rw [mdsConjectureFor_def, show Classical.decEq F = ‹DecidableEq F› from Subsingleton.elim _ _]

/-- **Segre's Global MDS Conjecture** (1955), quantified over all prime powers `p ^ m` (`1 ≤ m`) on
`GaloisField p m` (and transferring to arbitrary finite fields in any universe via
`MDSConjecture.mdsConjectureFor`). -/
def MDSConjecture : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (_ : 1 ≤ m) (n k : ℕ),
    let _ := Fintype.ofFinite (GaloisField p m)
    MDSConjectureFor (GaloisField p m) n k

/-- Definitional unfolding of `TauCeti.MDSConjecture`. -/
theorem mdsConjecture_def :
    MDSConjecture ↔ ∀ (p m : ℕ) [Fact p.Prime] (_ : 1 ≤ m) (n k : ℕ),
      let _ := Fintype.ofFinite (GaloisField p m)
      MDSConjectureFor (GaloisField p m) n k := Iff.rfl

private def mapLinearCodeRingEquiv {F₁ F₂ ι : Type*} [Field F₁] [Field F₂]
    (σ : F₁ ≃+* F₂) (C : LinearCode F₁ ι) : LinearCode F₂ ι where
  carrier := (fun x i ↦ σ (x i)) '' (C : Set (ι → F₁))
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, C.add_mem hx hy, by ext i; simp⟩
  zero_mem' := ⟨0, C.zero_mem, by ext i; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩; exact ⟨σ.symm c • x, C.smul_mem _ hx, by ext i; simp⟩

private lemma finrank_mapLinearCodeRingEquiv {F₁ F₂ ι : Type*} [Field F₁] [Field F₂] [Finite ι]
    (σ : F₁ ≃+* F₂) (C : LinearCode F₁ ι) :
    Module.finrank F₂ (mapLinearCodeRingEquiv σ C) = Module.finrank F₁ C := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let b := Module.finBasis F₁ C
  let v : Fin (Module.finrank F₁ C) → mapLinearCodeRingEquiv σ C :=
    fun r ↦ ⟨fun i ↦ σ ((b r : ι → F₁) i), ⟨b r, (b r).property, rfl⟩⟩
  have hli : LinearIndependent F₂ v := Fintype.linearIndependent_iff.mpr fun c hc r ↦ by
    have hsum : ∑ s, σ.symm (c s) • b s = 0 := Subtype.ext <| funext fun i ↦ by
      have hci := congrFun (congrArg Subtype.val hc) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v] at hci ⊢
      exact σ.injective (by rw [map_zero, map_sum]; exact (Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_mul, RingEquiv.apply_symm_apply]).trans hci)
    have hr0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum r
    exact σ.symm.injective (by simpa using hr0)
  have hspan : ⊤ ≤ Submodule.span F₂ (Set.range v) := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩ _
    let xC : C := ⟨x, hx⟩
    have hv_eq : (⟨fun i ↦ σ (x i), ⟨x, hx, rfl⟩⟩ : mapLinearCodeRingEquiv σ C) =
        ∑ r, σ (b.repr xC r) • v r := Subtype.ext <| funext fun i ↦ by
      have hi := congrFun (congrArg Subtype.val (b.sum_repr xC)) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, xC] at hi
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, v, xC, ← hi, map_sum, map_mul]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Fintype.card_fin]

private lemma isMDS_mapLinearCodeRingEquiv {F₁ F₂ ι : Type*}
    [Field F₁] [DecidableEq F₁] [Field F₂] [DecidableEq F₂] [Fintype ι]
    (σ : F₁ ≃+* F₂) {C : LinearCode F₁ ι} (hC : IsMDS C) :
    IsMDS (mapLinearCodeRingEquiv σ C) := by
  have hne : mapLinearCodeRingEquiv σ C ≠ ⊥ := fun h0 ↦ hC.ne_bot <| eq_bot_iff.mpr fun x hx ↦ by
    have hmem : (fun i ↦ σ (x i)) ∈ mapLinearCodeRingEquiv σ C := ⟨x, hx, rfl⟩
    rw [h0, Submodule.mem_bot] at hmem
    exact funext fun i ↦ σ.injective (by simpa using congrFun hmem i)
  have hdist : ((mapLinearCodeRingEquiv σ C : Set (ι → F₂))).hammingMinDist =
      (C : Set (ι → F₁)).hammingMinDist :=
    Set.hammingMinDist_image (fun x i ↦ σ (x i)) fun x _ y _ _ ↦ by
      simp only [hammingDist]; congr 1; ext i; simp [σ.injective.eq_iff]
  rw [isMDS_iff_of_ne_bot hne, finrank_mapLinearCodeRingEquiv, hdist]
  exact hC.finrank_add_hammingMinDist

/-- Field-isomorphism invariance of `MDSConjectureFor` across arbitrary universes. -/
theorem mdsConjectureFor_congr {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (σ : F₁ ≃+* F₂) (n k : ℕ) :
    MDSConjectureFor F₁ n k ↔ MDSConjectureFor F₂ n k := by
  classical
  rw [mdsConjectureFor_iff, mdsConjectureFor_iff]
  have hcard : Fintype.card F₁ = Fintype.card F₂ := Fintype.card_congr σ.toEquiv
  have hchar : ringChar F₁ = ringChar F₂ := Nat.dvd_antisymm
    ((ringChar.spec F₁ (ringChar F₂)).mp (by
      have h0 : σ.symm (ringChar F₂ : F₂) = 0 := by rw [ringChar.Nat.cast_ringChar, map_zero]
      rwa [map_natCast] at h0))
    ((ringChar.spec F₂ (ringChar F₁)).mp (by
      have h0 : σ (ringChar F₁ : F₁) = 0 := by rw [ringChar.Nat.cast_ringChar, map_zero]
      rwa [map_natCast] at h0))
  have hex : (∃ C : LinearCode F₁ (Fin n), Module.finrank F₁ C = k ∧ IsMDS C) ↔
      (∃ C : LinearCode F₂ (Fin n), Module.finrank F₂ C = k ∧ IsMDS C) :=
    ⟨fun ⟨C, hdim, hmds⟩ ↦ ⟨mapLinearCodeRingEquiv σ C,
      (finrank_mapLinearCodeRingEquiv σ C).trans hdim, isMDS_mapLinearCodeRingEquiv σ hmds⟩,
     fun ⟨C, hdim, hmds⟩ ↦ ⟨mapLinearCodeRingEquiv σ.symm C,
      (finrank_mapLinearCodeRingEquiv σ.symm C).trans hdim,
      isMDS_mapLinearCodeRingEquiv σ.symm hmds⟩⟩
  rw [hex, hcard, hchar]

/-- **Universe-polymorphic transfer for Segre's MDS Conjecture**: `MDSConjecture` implies
`MDSConjectureFor F n k` for every finite field `F` in every universe. -/
theorem MDSConjecture.mdsConjectureFor (h : MDSConjecture)
    (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    MDSConjectureFor F n k := by
  obtain ⟨p, hchar, m, hp, hcard⟩ := FiniteField.card' F
  have _ : CharP F p := hchar
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Fintype (GaloisField p (m : ℕ)) := Fintype.ofFinite (GaloisField p (m : ℕ))
  let σ : F ≃+* GaloisField p (m : ℕ) :=
    (GaloisField.algEquivGaloisFieldOfFintype p (m : ℕ) hcard).toRingEquiv
  exact (mdsConjectureFor_congr σ n k).mpr (h p (m : ℕ) m.pos n k)

/-- Global equivalence between `MDSConjecture` and `MDSConjectureFor F n k` over all finite fields
`F : Type`. -/
theorem mdsConjecture_iff_forall_fintype :
    MDSConjecture ↔ ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ), MDSConjectureFor F n k :=
  ⟨fun h F _ _ n k ↦ h.mdsConjectureFor F n k,
   fun h p m _ _ n k ↦ by
     let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
     exact h (GaloisField p m) n k⟩

/-- Arbitrary finite coordinate-set formulation of `MDSConjectureFor F (Fintype.card ι) k`. -/
theorem mdsConjectureFor_iff_fintype (F : Type*) [Field F] [DecidableEq F] [Fintype F]
    (ι : Type*) [Fintype ι] (k : ℕ) :
    MDSConjectureFor F (Fintype.card ι) k ↔
      (2 ≤ k → k + 2 ≤ Fintype.card ι →
        (∃ C : LinearCode F ι, Module.finrank F C = k ∧ IsMDS C) →
        Fintype.card ι - 1 ≤ Fintype.card F ∨
          (ringChar F = 2 ∧ (k = 3 ∨ k + 3 = Fintype.card ι) ∧
            Fintype.card ι - 2 ≤ Fintype.card F)) := by
  rw [mdsConjectureFor_iff]
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hex : (∃ C : LinearCode F (Fin (Fintype.card ι)), Module.finrank F C = k ∧ IsMDS C) ↔
      (∃ C : LinearCode F ι, Module.finrank F C = k ∧ IsMDS C) :=
    ⟨fun ⟨C, hdim, hmds⟩ ↦ ⟨reindex C e, (finrank_reindex C e).trans hdim,
      (isMDS_reindex_iff C e).mpr hmds⟩,
     fun ⟨C, hdim, hmds⟩ ↦ ⟨reindex C e.symm, (finrank_reindex C e.symm).trans hdim,
      (isMDS_reindex_iff C e.symm).mpr hmds⟩⟩
  rw [hex]

/-- **Unconditional MDS existence for `n ≤ Fintype.card F + 1`**: over any finite field `F`, for
all `1 ≤ k ≤ n` with `n ≤ Fintype.card F + 1`, there exists an `[n, k]` MDS linear code over `F`
(constructed via `doublyExtendedGRS` for `k < n` and `⊤` for `k = n`). -/
theorem exists_isMDS_fin_of_le_card_add_one {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card F + 1) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C := by
  by_cases hkeq : k = n
  · subst hkeq; have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩; exact ⟨⊤, by simp, isMDS_top⟩
  · obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (n - 1)) ≤ Fintype.card F by rw [Fintype.card_fin]; omega)
    let D := doublyExtendedGRS α 1 (n - k)
    have hdimD : Module.finrank F D = k := by
      rw [finrank_doublyExtendedGRS α.injective 1 (by rw [Fintype.card_fin]; omega),
        Fintype.card_fin]; omega
    have hmdsD : IsMDS D := isMDS_doublyExtendedGRS α.injective 1 (by rw [Fintype.card_fin]; omega)
    let e : Fin n ≃ Fin (n - 1) ⊕ Unit := Fintype.equivOfCardEq
      (by simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit]; omega)
    exact ⟨reindex D e, (finrank_reindex D e).trans hdimD, (isMDS_reindex_iff D e).mpr hmdsD⟩

/-- **Unconditional MDS existence in characteristic `2` up to length `q + 2` for `k ∈ {3, n - 3}`**:
over a finite field `F` of characteristic `2`, if `k ≤ n`, `k = 3 ∨ (3 < n ∧ k = n - 3)`, and
`n ≤ Fintype.card F + 2`, there exists an `[n, k]` MDS linear code over `F`. -/
theorem exists_isMDS_fin_char_two {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) (hk : k = 3 ∨ (3 < n ∧ k = n - 3))
    (hn : n ≤ Fintype.card F + 2) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C := by
  by_cases hn1 : n ≤ Fintype.card F + 1
  · exact exists_isMDS_fin_of_le_card_add_one (by omega) hkn hn1
  · have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (n - 2)) ≤ Fintype.card F by rw [Fintype.card_fin]; omega)
    let D₀ := triplyExtendedGRS α 1
    have hmdsD₀ : IsMDS D₀ :=
      isMDS_triplyExtendedGRS α.injective 1 (by rw [Fintype.card_fin]; omega)
    let e : Fin n ≃ Fin (n - 2) ⊕ Fin 2 := Fintype.equivOfCardEq
      (by simp only [Fintype.card_fin, Fintype.card_sum]; omega)
    let D : LinearCode F (Fin n) := reindex D₀ e
    have hdimD : Module.finrank F D = n - 3 := by
      rw [finrank_reindex, finrank_triplyExtendedGRS, Fintype.card_fin]; omega
    have hmdsD : IsMDS D := (isMDS_reindex_iff D₀ e).mpr hmdsD₀
    rcases hk with rfl | ⟨_, rfl⟩
    · have hD_top : D ≠ ⊤ := fun htop ↦ by
        rw [htop, finrank_top, Module.finrank_fin_fun] at hdimD; omega
      have hdim_dual := Submodule.finrank_add_finrank_euclideanDual D
      rw [hdimD, Fintype.card_fin] at hdim_dual
      exact ⟨D.euclideanDual, by omega, hmdsD.euclideanDual hD_top⟩
    · exact ⟨D, hdimD, hmdsD⟩

/-- **Unified MDS existence theorem across all conjectured parameter regimes**: over any finite
field `F`, for all `1 ≤ k ≤ n`, an `[n, k]` MDS linear code over `F` exists whenever
`k ∈ {1, n - 1, n}`, or `n ≤ Fintype.card F + 1`, or `ringChar F = 2`, `k = 3 ∨ k + 3 = n`, and
`n ≤ Fintype.card F + 2`. -/
theorem exists_isMDS_fin {F : Type*} [Field F] [DecidableEq F] [Fintype F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hreg : k = 1 ∨ k + 1 = n ∨ k = n ∨ n ≤ Fintype.card F + 1 ∨
      (ringChar F = 2 ∧ (k = 3 ∨ k + 3 = n) ∧ n ≤ Fintype.card F + 2)) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases hreg with rfl | hspc | rfl | hq1 | ⟨hchar, hk3, hq2⟩
  · exact ⟨repetitionCode F (Fin n), finrank_repetitionCode, isMDS_repetitionCode⟩
  · exact ⟨singleParityCheckCode F (Fin n),
      by rw [finrank_singleParityCheckCode, Fintype.card_fin]; omega,
      isMDS_singleParityCheckCode (by rw [Fintype.card_fin]; omega)⟩
  · exact ⟨⊤, by simp, isMDS_top⟩
  · exact exists_isMDS_fin_of_le_card_add_one hk1 hkn hq1
  · have _ : CharP F 2 := hchar ▸ (inferInstance : CharP F (ringChar F))
    refine exists_isMDS_fin_char_two hkn ?_ hq2
    rcases hk3 with rfl | hsum
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- **Projective-line upper bound for `2`-dimensional MDS codes**: if `4 ≤ n` and `C ≤ Fin n → F`
is a `2`-dimensional MDS code over a finite field `F`, then `n - 1 ≤ Fintype.card F`. -/
theorem sub_one_le_card_of_isMDS_finrank_two {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n : ℕ} (hn : 4 ≤ n) {C : LinearCode F (Fin n)}
    (hdim : Module.finrank F C = 2) (hmds : IsMDS C) :
    n - 1 ≤ Fintype.card F := by
  have hC_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hdim; omega
  have hmdsD : IsMDS C.euclideanDual := hmds.euclideanDual hC_top
  have hdimD : Module.finrank F C.euclideanDual = n - 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hdim, Fintype.card_fin] at hsum; omega
  have hd3 : 3 ≤ (C.euclideanDual : Set (Fin n → F)).hammingMinDist := by
    have hd := hmdsD.hammingMinDist_eq; rw [Fintype.card_fin, hdimD] at hd; omega
  obtain ⟨G, hG, -⟩ := LinearCode.exists_isGeneratorMatrix C
  have hHD : LinearCode.IsParityCheckMatrix C.euclideanDual G := by
    rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      Submodule.euclideanDual_euclideanDual]; exact hG
  obtain ⟨_, hinj⟩ :=
    (LinearCode.three_le_hammingMinDist_iff_projectivization_injective hmdsD.ne_bot hHD).mp hd3
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, Projectivization.card_of_finrank_two F _ (by simp [hdim]),
    Nat.card_eq_fintype_card] at hle
  omega

/-- **Projective-line upper bound for `(n - 2)`-dimensional MDS codes**: if `4 ≤ n` and
`C ≤ Fin n → F` is an `(n - 2)`-dimensional MDS code over a finite field `F`, then
`n - 1 ≤ Fintype.card F`. -/
theorem sub_one_le_card_of_isMDS_finrank_sub_two {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n : ℕ} (hn : 4 ≤ n) {C : LinearCode F (Fin n)}
    (hdim : Module.finrank F C = n - 2) (hmds : IsMDS C) :
    n - 1 ≤ Fintype.card F := by
  have hC_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hdim; omega
  have hdimD : Module.finrank F C.euclideanDual = 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hdim, Fintype.card_fin] at hsum; omega
  exact sub_one_le_card_of_isMDS_finrank_two hn hdimD (hmds.euclideanDual hC_top)

/-- **Segre's MDS Conjecture holds unconditionally at dimension `k = 2`**. -/
theorem mdsConjectureFor_two (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    MDSConjectureFor F n 2 := by
  classical
  rw [mdsConjectureFor_iff]
  rintro _ hn ⟨C, hdim, hmds⟩
  exact Or.inl (sub_one_le_card_of_isMDS_finrank_two hn hdim hmds)

/-- **Segre's MDS Conjecture holds unconditionally at codimension `2` (`k = n - 2`, `4 ≤ n`)**. -/
theorem mdsConjectureFor_sub_two (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 4 ≤ n) :
    MDSConjectureFor F n (n - 2) := by
  classical
  rw [mdsConjectureFor_iff]
  rintro _ _ ⟨C, hdim, hmds⟩
  exact Or.inl (sub_one_le_card_of_isMDS_finrank_sub_two hn hdim hmds)

end MDSConjecture

section GaloisFieldFourWitness

/-- Local `Fintype` instance on `GaloisField 2 2` (`𝔽_4`) for the `[6, 3]_4` witness. -/
local instance instFintypeGaloisFieldTwoTwo : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

/-- Local `DecidableEq` instance on `GaloisField 2 2` (`𝔽_4`) for the `[6, 3]_4` witness. -/
local instance instDecidableEqGaloisFieldTwoTwo : DecidableEq (GaloisField 2 2) :=
  Classical.decEq (GaloisField 2 2)

/-- **`[6, 3]_4` sharpness witness over `GaloisField 2 2` (`𝔽_4`)**: there exists a `3`-dimensional
MDS linear code of length `6` over `GaloisField 2 2`, while
`Fintype.card (GaloisField 2 2) = 4 < 6 - 1`, witnessing the necessity of the characteristic-`2`,
`k ∈ {3, n - 3}` exception in Segre's MDS Conjecture. -/
theorem exists_isMDS_galoisField_two_two_fin_six :
    (∃ C : LinearCode (GaloisField 2 2) (Fin 6),
      Module.finrank (GaloisField 2 2) C = 3 ∧ IsMDS C) ∧
    Fintype.card (GaloisField 2 2) = 4 ∧
    Fintype.card (GaloisField 2 2) < 6 - 1 := by
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]; norm_num
  exact ⟨exists_isMDS_fin_char_two (by omega) (Or.inl rfl) (by omega), hcard, by omega⟩

end GaloisFieldFourWitness

end Coding
