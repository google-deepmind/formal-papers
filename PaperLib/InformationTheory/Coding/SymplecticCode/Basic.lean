/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import PaperLib.InformationTheory.Coding.Hull
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Symplectic Forms, Symplectic Duality, and Symplectic Weight

Foundational theory of symplectic linear and additive codes on paired coordinate spaces
`ι ⊕ ι → R` and `Fin (2 * n) → R`, built on `TauCeti.LinearCode`, `Submodule.euclideanDual`,
`TauCeti.hammingNorm`, and `TauCeti.reindex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Canonical coordinate equivalences `PaperLib.Coding.fin2MulEquivSum` and
   `PaperLib.Coding.fin2MulLinearEquivSum` identifying `Fin (2 * n)` with `Fin n ⊕ Fin n`.
2. Standard symplectic pairing `PaperLib.Coding.symplecticForm`, alternating bilinear form
   `PaperLib.Coding.symplecticBilinForm`, and the isometric swap involution
   `PaperLib.Coding.symplecticSwapEquiv` linking the symplectic pairing to `dotProduct` via
   `PaperLib.Coding.dotProduct_symplecticSwapEquiv`.
3. Symplectic dual `PaperLib.Submodule.symplecticDual`, predicates
   `PaperLib.Submodule.IsSymplecticSelfOrthogonal` and `PaperLib.Submodule.IsSymplecticSelfDual`,
   dimension-sum and double-dual theorems via `Submodule.euclideanDual`, and the `Fin (2 * n)`
   specializations (`PaperLib.Coding.finSymplecticForm`,
   `PaperLib.Submodule.finSymplecticDual`, `PaperLib.Submodule.IsFinSymplecticSelfOrthogonal`,
   `PaperLib.Submodule.IsFinSymplecticSelfDual`).
4. Symplectic weight `PaperLib.Coding.symplecticWeight`, symplectic distance
   `PaperLib.Coding.symplecticDist`, and the Ling–Solé weight identity
   `PaperLib.Coding.card_mul_symplecticWeight_sumElim` over every finite field `F`.

## Main definitions

* `PaperLib.Coding.fin2MulEquivSum`, `PaperLib.Coding.fin2MulLinearEquivSum`.
* `PaperLib.Coding.symplecticForm`, `PaperLib.Coding.symplecticSwapEquiv`,
  `PaperLib.Coding.symplecticBilinForm`.
* `PaperLib.Submodule.symplecticDual`, `PaperLib.Submodule.IsSymplecticSelfOrthogonal`,
  `PaperLib.Submodule.IsSymplecticSelfDual`.
* `PaperLib.Coding.finSymplecticForm`, `PaperLib.Coding.finSymplecticBilinForm`,
  `PaperLib.Submodule.finSymplecticDual`, `PaperLib.Submodule.IsFinSymplecticSelfOrthogonal`,
  `PaperLib.Submodule.IsFinSymplecticSelfDual`.
* `PaperLib.Coding.symplecticWeight`, `PaperLib.Coding.symplecticDist`.

## Main results

* `PaperLib.Coding.dotProduct_symplecticSwapEquiv`, `PaperLib.Coding.isAlt_symplecticBilinForm`,
  `PaperLib.Coding.isPerfPair_symplecticBilinForm`.
* `PaperLib.Submodule.symplecticDual_eq_map_euclideanDual`,
  `PaperLib.Submodule.symplecticDual_symplecticDual`,
  `PaperLib.Submodule.finrank_add_finrank_symplecticDual`,
  `PaperLib.Submodule.IsSymplecticSelfOrthogonal.finrank_le_card`,
  `PaperLib.Submodule.IsSymplecticSelfDual.finrank_eq_card`,
  `PaperLib.Coding.reindex_finSymplecticDual`.
* `PaperLib.Coding.card_mul_symplecticWeight_sumElim`,
  `PaperLib.Coding.two_mul_symplecticWeight_zmod_two`.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, *Quantum Error Correction and
  Orthogonal Geometry*, Phys. Rev. Lett. **78** (1997), 405–408, `doi:10.1103/physrevlett.78.405`.
* S. Ling and P. Solé, *On the algebraic structure of quasi-cyclic codes I: Finite fields*,
  IEEE Trans. Inform. Theory **47** (2001), 2751–2760, `doi:10.1109/18.959257`.
* A. Ketkar, A. Klappenecker, S. Kumar, and P. K. Sarvepalli, *Nonbinary Stabilizer Codes Over
  Finite Fields*, IEEE Trans. Inform. Theory **52** (2006), 4892–4914,
  `doi:10.1109/tit.2006.883612`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, symplectic code, symplectic dual, symplectic weight, Ling-Sole identity
-/

public section

open Finset Matrix Module

namespace PaperLib.Coding

open TauCeti

/-! ### Canonical half-length coordinate splitting `Fin (2 * n) ≃ Fin n ⊕ Fin n` -/

section FinSplit

/-- Canonical splitting `Fin (2 * n) ≃ Fin n ⊕ Fin n` sending the first `n` indices to `.inl`
and the remaining `n` indices to `.inr`. -/
@[expose] def fin2MulEquivSum (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

/-- Defining equation for `fin2MulEquivSum`. -/
theorem fin2MulEquivSum_def (n : ℕ) :
    fin2MulEquivSum n = (finCongr (two_mul n)).trans finSumFinEquiv.symm := by rfl

@[simp, grind =]
theorem fin2MulEquivSum_symm_inl (n : ℕ) (i : Fin n) :
    (fin2MulEquivSum n).symm (.inl i) = ⟨i.val, by omega⟩ := by rfl

@[simp, grind =]
theorem fin2MulEquivSum_symm_inr (n : ℕ) (i : Fin n) :
    (fin2MulEquivSum n).symm (.inr i) = ⟨n + i.val, by omega⟩ := by rfl

@[simp]
theorem fin2MulEquivSum_castAdd (n : ℕ) (i : Fin n) :
    fin2MulEquivSum n ⟨i.val, by omega⟩ = .inl i := by
  rw [← fin2MulEquivSum_symm_inl]
  exact (fin2MulEquivSum n).apply_symm_apply _

@[simp]
theorem fin2MulEquivSum_natAdd (n : ℕ) (i : Fin n) :
    fin2MulEquivSum n ⟨n + i.val, by omega⟩ = .inr i := by
  rw [← fin2MulEquivSum_symm_inr]
  exact (fin2MulEquivSum n).apply_symm_apply _

/-- The `R`-linear coordinate transport `(Fin (2 * n) → R) ≃ₗ[R] (Fin n ⊕ Fin n → R)`
induced by `fin2MulEquivSum n`. -/
@[expose] def fin2MulLinearEquivSum (R : Type*) [Semiring R] (n : ℕ) :
    (Fin (2 * n) → R) ≃ₗ[R] (Fin n ⊕ Fin n → R) :=
  LinearEquiv.funCongrLeft R R (fin2MulEquivSum n).symm

/-- Defining equation for `fin2MulLinearEquivSum`. -/
theorem fin2MulLinearEquivSum_def (R : Type*) [Semiring R] (n : ℕ) :
    fin2MulLinearEquivSum R n = LinearEquiv.funCongrLeft R R (fin2MulEquivSum n).symm := by rfl

@[simp, grind =]
theorem fin2MulLinearEquivSum_apply_inl {R : Type*} [Semiring R] {n : ℕ}
    (x : Fin (2 * n) → R) (i : Fin n) :
    fin2MulLinearEquivSum R n x (.inl i) = x ⟨i.val, by omega⟩ := by rfl

@[simp, grind =]
theorem fin2MulLinearEquivSum_apply_inr {R : Type*} [Semiring R] {n : ℕ}
    (x : Fin (2 * n) → R) (i : Fin n) :
    fin2MulLinearEquivSum R n x (.inr i) = x ⟨n + i.val, by omega⟩ := by rfl

@[simp, grind =]
theorem fin2MulLinearEquivSum_symm_apply {R : Type*} [Semiring R] {n : ℕ}
    (y : Fin n ⊕ Fin n → R) (k : Fin (2 * n)) :
    (fin2MulLinearEquivSum R n).symm y k = y (fin2MulEquivSum n k) := by rfl

/-- Over a field `F`, mapping a linear code under `fin2MulLinearEquivSum F n` coincides with
`TauCeti.reindex C (fin2MulEquivSum n).symm`. -/
theorem map_fin2MulLinearEquivSum_eq_reindex {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin (2 * n))) :
    C.map (fin2MulLinearEquivSum F n).toLinearMap =
      TauCeti.reindex C (fin2MulEquivSum n).symm := by
  rw [TauCeti.reindex_def, fin2MulLinearEquivSum_def]

end FinSplit

/-! ### Symplectic bilinear form and isometric swap involution -/

section SymplecticForm

variable {R ι : Type*}

/-- The standard symplectic pairing `∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))` on
paired coordinates `ι ⊕ ι → R`, factored onto `TauCeti.symplecticPairing`. -/
@[expose] def symplecticForm [Ring R] [Fintype ι] (x y : ι ⊕ ι → R) : R :=
  TauCeti.symplecticPairing (x ∘ Sum.inl, x ∘ Sum.inr) (y ∘ Sum.inl, y ∘ Sum.inr)

/-- Defining equation for `symplecticForm`. -/
theorem symplecticForm_def [Ring R] [Fintype ι] (x y : ι ⊕ ι → R) :
    symplecticForm x y = ∑ i : ι, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := by
  simp only [symplecticForm, TauCeti.symplecticPairing, dotProduct, Function.comp_apply,
    sum_sub_distrib]

/-- Identification of `PaperLib.Coding.symplecticForm` with `TauCeti.symplecticForm`. -/
theorem symplecticForm_eq_tauCeti [CommRing R] [Fintype ι] (x y : ι ⊕ ι → R) :
    symplecticForm x y =
      TauCeti.symplecticForm (x ∘ Sum.inl, x ∘ Sum.inr) (y ∘ Sum.inl, y ∘ Sum.inr) := by
  rw [TauCeti.symplecticForm_eq_symplecticPairing]
  rfl

@[simp]
theorem symplecticForm_sumElim [Ring R] [Fintype ι] (u₁ v₁ u₂ v₂ : ι → R) :
    symplecticForm (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) =
      u₁ ⬝ᵥ v₂ - v₁ ⬝ᵥ u₂ := by
  rfl

section RingProps

variable [Ring R] [Fintype ι]

@[simp]
theorem symplecticForm_zero_left (y : ι ⊕ ι → R) : symplecticForm 0 y = 0 := by
  simp [symplecticForm_def]

@[simp]
theorem symplecticForm_zero_right (x : ι ⊕ ι → R) : symplecticForm x 0 = 0 := by
  simp [symplecticForm_def]

theorem symplecticForm_add_left (x₁ x₂ y : ι ⊕ ι → R) :
    symplecticForm (x₁ + x₂) y = symplecticForm x₁ y + symplecticForm x₂ y := by
  simp only [symplecticForm_def, Pi.add_apply, add_mul, sub_eq_add_neg, neg_add, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by abel

theorem symplecticForm_add_right (x y₁ y₂ : ι ⊕ ι → R) :
    symplecticForm x (y₁ + y₂) = symplecticForm x y₁ + symplecticForm x y₂ := by
  simp only [symplecticForm_def, Pi.add_apply, mul_add, sub_eq_add_neg, neg_add, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by abel

theorem symplecticForm_neg_left (x y : ι ⊕ ι → R) :
    symplecticForm (-x) y = -symplecticForm x y := by
  simp only [symplecticForm_def, Pi.neg_apply, neg_mul, sub_eq_add_neg, neg_neg, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by abel

theorem symplecticForm_neg_right (x y : ι ⊕ ι → R) :
    symplecticForm x (-y) = -symplecticForm x y := by
  simp only [symplecticForm_def, Pi.neg_apply, mul_neg, sub_eq_add_neg, neg_neg, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by abel

theorem symplecticForm_smul_left (c : R) (x y : ι ⊕ ι → R) :
    symplecticForm (c • x) y = c * symplecticForm x y := by
  simp only [symplecticForm_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_sub, mul_assoc]

end RingProps

section CommRingProps

variable [CommRing R] [Fintype ι]

theorem symplecticForm_smul_right (c : R) (x y : ι ⊕ ι → R) :
    symplecticForm x (c • y) = c * symplecticForm x y := by
  simp only [symplecticForm_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_sub]
  refine sum_congr rfl fun _ _ ↦ ?_; ring

@[simp]
theorem symplecticForm_self (x : ι ⊕ ι → R) : symplecticForm x x = 0 := by
  simp only [symplecticForm_def]
  exact sum_eq_zero fun i _ ↦ by rw [mul_comm (x (.inr i)) (x (.inl i)), sub_self]

theorem symplecticForm_comm (x y : ι ⊕ ι → R) :
    symplecticForm x y = -symplecticForm y x := by
  simp only [symplecticForm_def, ← sum_neg_distrib]
  refine sum_congr rfl fun _ _ ↦ ?_; ring

end CommRingProps

/-- The `R`-linear symplectic swap `(u, v) ↦ (v, -u)` on `ι ⊕ ι → R`. -/
@[expose] def symplecticSwapEquiv (R ι : Type*) [Ring R] :
    (ι ⊕ ι → R) ≃ₗ[R] (ι ⊕ ι → R) where
  toFun y := Sum.elim (fun i ↦ y (.inr i)) (fun i ↦ -y (.inl i))
  invFun y := Sum.elim (fun i ↦ -y (.inr i)) (fun i ↦ y (.inl i))
  left_inv := fun _ ↦ funext fun | .inl _ => neg_neg _ | .inr _ => rfl
  right_inv := fun _ ↦ funext fun | .inl _ => rfl | .inr _ => neg_neg _
  map_add' := fun _ _ ↦ funext fun | .inl _ => rfl | .inr _ => neg_add _ _
  map_smul' := fun _ _ ↦ funext fun | .inl _ => rfl | .inr _ => by simp

/-- Defining equation for `symplecticSwapEquiv`. -/
theorem symplecticSwapEquiv_def (R ι : Type*) [Ring R] (y : ι ⊕ ι → R) :
    symplecticSwapEquiv R ι y = Sum.elim (fun i ↦ y (.inr i)) (fun i ↦ -y (.inl i)) := by rfl

@[simp, grind =]
theorem symplecticSwapEquiv_apply_inl (R ι : Type*) [Ring R] (y : ι ⊕ ι → R) (i : ι) :
    symplecticSwapEquiv R ι y (.inl i) = y (.inr i) := by rfl

@[simp, grind =]
theorem symplecticSwapEquiv_apply_inr (R ι : Type*) [Ring R] (y : ι ⊕ ι → R) (i : ι) :
    symplecticSwapEquiv R ι y (.inr i) = -y (.inl i) := by rfl

@[simp, grind =]
theorem symplecticSwapEquiv_symm_apply_inl (R ι : Type*) [Ring R] (y : ι ⊕ ι → R) (i : ι) :
    (symplecticSwapEquiv R ι).symm y (.inl i) = -y (.inr i) := by rfl

@[simp, grind =]
theorem symplecticSwapEquiv_symm_apply_inr (R ι : Type*) [Ring R] (y : ι ⊕ ι → R) (i : ι) :
    (symplecticSwapEquiv R ι).symm y (.inr i) = y (.inl i) := by rfl

@[simp]
theorem symplecticSwapEquiv_apply_apply (R ι : Type*) [Ring R] (y : ι ⊕ ι → R) :
    symplecticSwapEquiv R ι (symplecticSwapEquiv R ι y) = -y :=
  funext fun j ↦ match j with | .inl _ => rfl | .inr _ => rfl

/-- Symplectic pairing agrees with the Euclidean dot product against `symplecticSwapEquiv`. -/
theorem dotProduct_symplecticSwapEquiv [Ring R] [Fintype ι] (x y : ι ⊕ ι → R) :
    x ⬝ᵥ symplecticSwapEquiv R ι y = symplecticForm x y := by
  simp only [dotProduct, Fintype.sum_sum_type, symplecticSwapEquiv_apply_inl,
    symplecticSwapEquiv_apply_inr, mul_neg, symplecticForm_def, sub_eq_add_neg, sum_add_distrib]

/-- Euclidean dot product recovers symplectic pairing via `(symplecticSwapEquiv R ι).symm`. -/
theorem dotProduct_symplecticSwapEquiv_symm [Ring R] [Fintype ι] (x y : ι ⊕ ι → R) :
    x ⬝ᵥ (symplecticSwapEquiv R ι).symm y = -symplecticForm x y := by
  have hneg : (symplecticSwapEquiv R ι).symm y = -(symplecticSwapEquiv R ι y) :=
    funext fun j ↦ match j with | .inl _ => rfl | .inr _ => (neg_neg _).symm
  rw [hneg, dotProduct_neg, dotProduct_symplecticSwapEquiv]

/-- The standard symplectic form on `ι ⊕ ι → R` packaged as a `LinearMap.BilinForm`,
factored onto `TauCeti.symplecticForm`. -/
@[expose] def symplecticBilinForm (R ι : Type*) [CommRing R] [Fintype ι] :
    LinearMap.BilinForm R (ι ⊕ ι → R) :=
  (TauCeti.symplecticForm (F := R) (ι := ι)).comp
    (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap
    (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap

@[simp, grind =]
theorem symplecticBilinForm_apply [CommRing R] [Fintype ι] (x y : ι ⊕ ι → R) :
    symplecticBilinForm R ι x y = symplecticForm x y := by
  rw [symplecticForm_eq_tauCeti]
  rfl

theorem isAlt_symplecticBilinForm (R ι : Type*) [CommRing R] [Fintype ι] :
    (symplecticBilinForm R ι).IsAlt := fun x ↦ by
  rw [symplecticBilinForm_apply, symplecticForm_self]

theorem symplecticBilinForm_swap (R ι : Type*) [CommRing R] [Fintype ι]
    (x y : ι ⊕ ι → R) :
    symplecticBilinForm R ι x y = -symplecticBilinForm R ι y x := by
  rw [symplecticBilinForm_apply, symplecticBilinForm_apply, symplecticForm_comm]

theorem isRefl_symplecticBilinForm (R ι : Type*) [CommRing R] [Fintype ι] :
    (symplecticBilinForm R ι).IsRefl :=
  (isAlt_symplecticBilinForm R ι).isRefl

/-- The standard symplectic bilinear form on `ι ⊕ ι → R` is a perfect pairing. -/
@[expose] instance isPerfPair_symplecticBilinForm (R ι : Type*) [CommRing R] [Fintype ι] :
    (symplecticBilinForm R ι : (ι ⊕ ι → R) →ₗ[R] (ι ⊕ ι → R) →ₗ[R] R).IsPerfPair := by
  have heq : (symplecticBilinForm R ι : (ι ⊕ ι → R) →ₗ[R] (ι ⊕ ι → R) →ₗ[R] R) =
      (dotProductBilin R R : (ι ⊕ ι → R) →ₗ[R] (ι ⊕ ι → R) →ₗ[R] R).compl₁₂
        (LinearEquiv.refl R (ι ⊕ ι → R)) (symplecticSwapEquiv R ι) := by
    ext x y
    simp [dotProduct_symplecticSwapEquiv]
  rw [heq]
  infer_instance

/-- The standard symplectic bilinear form on `ι ⊕ ι → R` is nondegenerate. -/
theorem nondegenerate_symplecticBilinForm (R ι : Type*) [CommRing R] [Fintype ι] :
    (symplecticBilinForm R ι).Nondegenerate :=
  (isPerfPair_symplecticBilinForm R ι).nondegenerate

end SymplecticForm

end PaperLib.Coding

/-! ### Symplectic duals, self-orthogonality, and self-duality -/

namespace PaperLib.Submodule

open PaperLib.Coding Matrix Module TauCeti

section CommRingDual

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The **symplectic dual** of a linear code `C ≤ ι ⊕ ι → R`, factored onto
`TauCeti.symplecticDual`. -/
@[expose] def symplecticDual (C : _root_.Submodule R (ι ⊕ ι → R)) :
    _root_.Submodule R (ι ⊕ ι → R) :=
  (TauCeti.symplecticDual
    (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap)).comap
    (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap

private lemma symplecticDual_eq_orthogonalBilin (C : _root_.Submodule R (ι ⊕ ι → R)) :
    symplecticDual C = LinearMap.BilinForm.orthogonal (symplecticBilinForm R ι) C := by
  ext y
  simp only [symplecticDual, _root_.Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    TauCeti.mem_symplecticDual, _root_.Submodule.mem_map, LinearMap.BilinForm.mem_orthogonal_iff,
    symplecticBilinForm_apply, symplecticForm_eq_tauCeti]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hxe⟩ ↦ hxe ▸ h x hx⟩

/-- Membership in `symplecticDual C` means vanishing symplectic inner product against all codewords.
-/
@[simp]
theorem mem_symplecticDual {C : _root_.Submodule R (ι ⊕ ι → R)} {y : ι ⊕ ι → R} :
    y ∈ symplecticDual C ↔ ∀ x ∈ C, symplecticForm x y = 0 := by
  rw [symplecticDual_eq_orthogonalBilin]
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, symplecticBilinForm_apply]

/-- Equivalent membership test putting the codeword on the right. -/
theorem mem_symplecticDual' {C : _root_.Submodule R (ι ⊕ ι → R)} {y : ι ⊕ ι → R} :
    y ∈ symplecticDual C ↔ ∀ x ∈ C, symplecticForm y x = 0 := by
  rw [mem_symplecticDual]
  constructor <;> intro h x hx
  · rw [symplecticForm_comm, h x hx, neg_zero]
  · rw [symplecticForm_comm, h x hx, neg_zero]

/-- A word lies in `symplecticDual (span R s)` iff it is symplectically orthogonal to `s`. -/
@[simp high]
theorem mem_symplecticDual_span {s : _root_.Set (ι ⊕ ι → R)} {y : ι ⊕ ι → R} :
    y ∈ symplecticDual (_root_.Submodule.span R s) ↔
      ∀ ⦃x⦄, x ∈ s → symplecticForm x y = 0 := by
  rw [symplecticDual_eq_orthogonalBilin]
  simp only [LinearMap.BilinForm.orthogonal, _root_.Submodule.mem_orthogonalBilin_span,
    symplecticBilinForm_apply]

/-- Membership in the symplectic dual reduces to membership in the Euclidean dual via
`symplecticSwapEquiv`. -/
theorem mem_symplecticDual_iff_mem_euclideanDual_symplecticSwapEquiv
    {C : _root_.Submodule R (ι ⊕ ι → R)} {y : ι ⊕ ι → R} :
    y ∈ symplecticDual C ↔ symplecticSwapEquiv R ι y ∈ _root_.Submodule.euclideanDual C := by
  simp only [mem_symplecticDual, _root_.Submodule.mem_euclideanDual, dotProduct_symplecticSwapEquiv]

/-- The symplectic dual is the image of `euclideanDual C` under `symplecticSwapEquiv`. -/
theorem symplecticDual_eq_map_euclideanDual (C : _root_.Submodule R (ι ⊕ ι → R)) :
    symplecticDual C =
      (_root_.Submodule.euclideanDual C).map (symplecticSwapEquiv R ι).toLinearMap := by
  ext y
  rw [_root_.Submodule.mem_map_equiv, mem_symplecticDual_iff_mem_euclideanDual_symplecticSwapEquiv]
  have hsw : symplecticSwapEquiv R ι y = -((symplecticSwapEquiv R ι).symm y) :=
    funext fun j ↦ match j with | .inl _ => (neg_neg _).symm | .inr _ => rfl
  constructor <;> intro hy
  · simpa [hsw] using (_root_.Submodule.euclideanDual C).neg_mem hy
  · rw [hsw]
    exact (_root_.Submodule.euclideanDual C).neg_mem hy

/-- Conversely, `euclideanDual C` is the image of `symplecticDual C` under `symplecticSwapEquiv`.
-/
theorem euclideanDual_eq_map_symplecticDual (C : _root_.Submodule R (ι ⊕ ι → R)) :
    _root_.Submodule.euclideanDual C =
      (symplecticDual C).map (symplecticSwapEquiv R ι).toLinearMap := by
  rw [symplecticDual_eq_map_euclideanDual, ← _root_.Submodule.map_comp]
  ext z
  rw [_root_.Submodule.mem_map]
  constructor
  · intro hz
    refine ⟨-z, (_root_.Submodule.euclideanDual C).neg_mem hz, ?_⟩
    change symplecticSwapEquiv R ι (symplecticSwapEquiv R ι (-z)) = z
    rw [symplecticSwapEquiv_apply_apply, neg_neg]
  · rintro ⟨x, hx, rfl⟩
    change symplecticSwapEquiv R ι (symplecticSwapEquiv R ι x) ∈
      _root_.Submodule.euclideanDual C
    rw [symplecticSwapEquiv_apply_apply]
    exact (_root_.Submodule.euclideanDual C).neg_mem hx

@[simp]
theorem symplecticDual_bot_eq_top :
    symplecticDual (⊥ : _root_.Submodule R (ι ⊕ ι → R)) = ⊤ := by
  simp [symplecticDual_eq_map_euclideanDual]

@[simp]
theorem symplecticDual_top_eq_bot :
    symplecticDual (⊤ : _root_.Submodule R (ι ⊕ ι → R)) = ⊥ := by
  simp [symplecticDual_eq_map_euclideanDual]

theorem symplecticDual_antitone : Antitone (symplecticDual (R := R) (ι := ι)) := fun _ _ h ↦ by
  rw [symplecticDual_eq_orthogonalBilin, symplecticDual_eq_orthogonalBilin]
  exact LinearMap.BilinForm.orthogonal_le h

theorem le_symplecticDual_comm {C D : _root_.Submodule R (ι ⊕ ι → R)} :
    C ≤ symplecticDual D ↔ D ≤ symplecticDual C := by
  refine ⟨fun h y hy ↦ mem_symplecticDual.mpr fun x hx ↦ ?_,
    fun h y hy ↦ mem_symplecticDual.mpr fun x hx ↦ ?_⟩
  · exact mem_symplecticDual'.mp (h hx) y hy
  · exact mem_symplecticDual'.mp (h hx) y hy

@[simp]
theorem symplecticDual_sup (C D : _root_.Submodule R (ι ⊕ ι → R)) :
    symplecticDual (C ⊔ D) = symplecticDual C ⊓ symplecticDual D := by
  simp only [symplecticDual_eq_orthogonalBilin, LinearMap.BilinForm.orthogonal]
  exact _root_.Submodule.orthogonalBilin_sup (B := symplecticBilinForm R ι) C D

/-- A linear code `C ≤ ι ⊕ ι → R` is **symplectic self-orthogonal** if `C ≤ symplecticDual C`,
factored onto `TauCeti.IsSymplecticSelfOrthogonal`. -/
@[expose] def IsSymplecticSelfOrthogonal (C : _root_.Submodule R (ι ⊕ ι → R)) : Prop :=
  TauCeti.IsSymplecticSelfOrthogonal
    (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap)

/-- A linear code `C ≤ ι ⊕ ι → R` is **symplectic self-dual** if `C = symplecticDual C`, factored
onto `TauCeti.IsSymplecticSelfDual`. -/
@[expose] def IsSymplecticSelfDual (C : _root_.Submodule R (ι ⊕ ι → R)) : Prop :=
  TauCeti.IsSymplecticSelfDual
    (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap)

variable {C D : _root_.Submodule R (ι ⊕ ι → R)}

theorem isSymplecticSelfOrthogonal_iff_le :
    IsSymplecticSelfOrthogonal C ↔ C ≤ symplecticDual C := by
  simp only [IsSymplecticSelfOrthogonal, TauCeti.isSymplecticSelfOrthogonal_def, symplecticDual,
    _root_.Submodule.map_le_iff_le_comap]

/-- A code is symplectic self-orthogonal iff all pairs of codewords have zero symplectic pairing. -/
theorem isSymplecticSelfOrthogonal_iff :
    IsSymplecticSelfOrthogonal C ↔ ∀ x ∈ C, ∀ y ∈ C, symplecticForm x y = 0 := by
  rw [isSymplecticSelfOrthogonal_iff_le]
  refine ⟨fun h x hx y hy ↦ mem_symplecticDual.mp (h hy) x hx,
    fun h y hy ↦ mem_symplecticDual.mpr fun x hx ↦ h x hx y hy⟩

theorem isSymplecticSelfDual_iff : IsSymplecticSelfDual C ↔ C = symplecticDual C := by
  simp only [IsSymplecticSelfDual, TauCeti.isSymplecticSelfDual_def, symplecticDual]
  constructor
  · intro h
    calc C = (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap).comap
            (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap :=
          (_root_.Submodule.comap_map_eq_of_injective
            (LinearEquiv.sumArrowLequivProdArrow ι ι R R).injective C).symm
      _ = (TauCeti.symplecticDual
            (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap)).comap
            (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap :=
          congrArg (·.comap (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap) h
  · intro h
    calc C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap
        = ((TauCeti.symplecticDual
            (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap)).comap
            (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap).map
            (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap :=
          congrArg (·.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap) h
      _ = TauCeti.symplecticDual
            (C.map (LinearEquiv.sumArrowLequivProdArrow ι ι R R).toLinearMap) :=
          _root_.Submodule.map_comap_eq_of_surjective
            (LinearEquiv.sumArrowLequivProdArrow ι ι R R).surjective _

theorem IsSymplecticSelfOrthogonal.le_symplecticDual (hC : IsSymplecticSelfOrthogonal C) :
    C ≤ symplecticDual C :=
  isSymplecticSelfOrthogonal_iff_le.mp hC

theorem IsSymplecticSelfDual.symplecticDual_eq (hC : IsSymplecticSelfDual C) :
    symplecticDual C = C :=
  (isSymplecticSelfDual_iff.mp hC).symm

theorem IsSymplecticSelfDual.isSymplecticSelfOrthogonal (hC : IsSymplecticSelfDual C) :
    IsSymplecticSelfOrthogonal C :=
  isSymplecticSelfOrthogonal_iff_le.mpr (isSymplecticSelfDual_iff.mp hC).le

theorem IsSymplecticSelfOrthogonal.mono (hD : IsSymplecticSelfOrthogonal D) (hCD : C ≤ D) :
    IsSymplecticSelfOrthogonal C :=
  isSymplecticSelfOrthogonal_iff_le.mpr
    (hCD.trans (hD.le_symplecticDual.trans (symplecticDual_antitone hCD)))

@[simp]
theorem isSymplecticSelfOrthogonal_bot :
    IsSymplecticSelfOrthogonal (⊥ : _root_.Submodule R (ι ⊕ ι → R)) :=
  isSymplecticSelfOrthogonal_iff_le.mpr bot_le

end CommRingDual

section FieldDual

variable {K ι : Type*} [Field K] [Fintype ι]

@[simp]
theorem symplecticDual_symplecticDual (C : _root_.Submodule K (ι ⊕ ι → K)) :
    symplecticDual (symplecticDual C) = C := by
  simpa only [symplecticDual_eq_orthogonalBilin] using
    LinearMap.BilinForm.orthogonal_orthogonal (B := symplecticBilinForm K ι)
      (nondegenerate_symplecticBilinForm K ι) (isRefl_symplecticBilinForm K ι) C

theorem symplecticDual_le_symplecticDual_iff {C D : _root_.Submodule K (ι ⊕ ι → K)} :
    symplecticDual C ≤ symplecticDual D ↔ D ≤ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ symplecticDual_antitone h⟩
  simpa only [symplecticDual_symplecticDual] using symplecticDual_antitone h

theorem symplecticDual_injective :
    Function.Injective (symplecticDual (R := K) (ι := ι)) := by
  intro C D h
  simpa only [symplecticDual_symplecticDual] using congrArg symplecticDual h

@[simp]
theorem symplecticDual_inf (C D : _root_.Submodule K (ι ⊕ ι → K)) :
    symplecticDual (C ⊓ D) = symplecticDual C ⊔ symplecticDual D := by
  apply symplecticDual_injective
  simp only [symplecticDual_symplecticDual, symplecticDual_sup]

/-- The symplectic dual and Euclidean dual of a code over a field have equal dimension. -/
theorem finrank_symplecticDual_eq (C : _root_.Submodule K (ι ⊕ ι → K)) :
    finrank K (symplecticDual C) = finrank K (_root_.Submodule.euclideanDual C) := by
  rw [symplecticDual_eq_map_euclideanDual]
  exact LinearEquiv.finrank_map_eq _ _

/-- Dimension conservation: `dim C + dim C^{⊥_s} = 2 * |ι|`. -/
theorem finrank_add_finrank_symplecticDual (C : _root_.Submodule K (ι ⊕ ι → K)) :
    finrank K C + finrank K (symplecticDual C) = 2 * Fintype.card ι := by
  rw [finrank_symplecticDual_eq, _root_.Submodule.finrank_add_finrank_euclideanDual,
    Fintype.card_sum, two_mul]

/-- A symplectic self-orthogonal code over a field has dimension at most `|ι|`. -/
theorem IsSymplecticSelfOrthogonal.finrank_le_card {C : _root_.Submodule K (ι ⊕ ι → K)}
    (hC : IsSymplecticSelfOrthogonal C) : finrank K C ≤ Fintype.card ι := by
  have h1 := finrank_add_finrank_symplecticDual C
  have h2 := _root_.Submodule.finrank_mono hC.le_symplecticDual
  omega

/-- A symplectic self-dual code over a field has dimension `|ι|`. -/
theorem IsSymplecticSelfDual.finrank_eq_card {C : _root_.Submodule K (ι ⊕ ι → K)}
    (hC : IsSymplecticSelfDual C) : finrank K C = Fintype.card ι := by
  have h1 := finrank_add_finrank_symplecticDual C
  rw [hC.symplecticDual_eq] at h1
  omega

/-- A symplectic self-orthogonal code of dimension `≥ |ι|` is symplectic self-dual. -/
theorem IsSymplecticSelfOrthogonal.isSymplecticSelfDual_of_card_le_finrank
    {C : _root_.Submodule K (ι ⊕ ι → K)} (hC : IsSymplecticSelfOrthogonal C)
    (hdim : Fintype.card ι ≤ finrank K C) : IsSymplecticSelfDual C := by
  rw [isSymplecticSelfDual_iff]
  apply _root_.Submodule.eq_of_le_of_finrank_le hC.le_symplecticDual
  have h1 := finrank_add_finrank_symplecticDual C
  omega

theorem isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_finrank_eq
    {C : _root_.Submodule K (ι ⊕ ι → K)} :
    IsSymplecticSelfDual C ↔ IsSymplecticSelfOrthogonal C ∧ finrank K C = Fintype.card ι :=
  ⟨fun hC ↦ ⟨hC.isSymplecticSelfOrthogonal, hC.finrank_eq_card⟩,
   fun ⟨hC, hdim⟩ ↦ hC.isSymplecticSelfDual_of_card_le_finrank hdim.symm.le⟩

theorem natCard_mul_natCard_symplecticDual (C : _root_.Submodule K (ι ⊕ ι → K)) :
    Nat.card C * Nat.card (symplecticDual C) = Nat.card K ^ (2 * Fintype.card ι) := by
  calc
    Nat.card C * Nat.card (symplecticDual C) =
        Nat.card K ^ finrank K C * Nat.card K ^ finrank K (symplecticDual C) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := C),
        Module.natCard_eq_pow_finrank (K := K) (V := symplecticDual C)]
    _ = Nat.card K ^ (2 * Fintype.card ι) := by
      rw [← pow_add, finrank_add_finrank_symplecticDual]

end FieldDual

end PaperLib.Submodule

/-! ### `Fin (2 * n)`-indexed symplectic pairing and duality -/

namespace PaperLib.Coding

section FinSymplectic

variable {R : Type*}

/-- Standard symplectic pairing on `Fin (2 * n) → R`, pairing coordinate `i` with `n + i`. -/
@[expose] def finSymplecticForm [Ring R] {n : ℕ} (x y : Fin (2 * n) → R) : R :=
  symplecticForm (fin2MulLinearEquivSum R n x) (fin2MulLinearEquivSum R n y)

/-- Defining equation for `finSymplecticForm`. -/
theorem finSymplecticForm_def [Ring R] {n : ℕ} (x y : Fin (2 * n) → R) :
    finSymplecticForm x y =
      symplecticForm (fin2MulLinearEquivSum R n x) (fin2MulLinearEquivSum R n y) := by rfl

/-- Coordinate expansion of `finSymplecticForm`. -/
theorem finSymplecticForm_eq_sum [Ring R] {n : ℕ} (x y : Fin (2 * n) → R) :
    finSymplecticForm x y =
      ∑ i : Fin n, (x ⟨i.val, by omega⟩ * y ⟨n + i.val, by omega⟩ -
        x ⟨n + i.val, by omega⟩ * y ⟨i.val, by omega⟩) := by
  simp [finSymplecticForm_def, symplecticForm_def]

/-- The standard symplectic bilinear form on `Fin (2 * n) → R`. -/
@[expose] def finSymplecticBilinForm (R : Type*) [CommRing R] (n : ℕ) :
    LinearMap.BilinForm R (Fin (2 * n) → R) :=
  (symplecticBilinForm R (Fin n)).comp (fin2MulLinearEquivSum R n).toLinearMap
    (fin2MulLinearEquivSum R n).toLinearMap

@[simp, grind =]
theorem finSymplecticBilinForm_apply [CommRing R] {n : ℕ} (x y : Fin (2 * n) → R) :
    finSymplecticBilinForm R n x y = finSymplecticForm x y := by
  simp [finSymplecticBilinForm, finSymplecticForm]

end FinSymplectic

end PaperLib.Coding

namespace PaperLib.Submodule

open PaperLib.Coding Module TauCeti

section FinSymplecticDual

variable {R : Type*} [CommRing R]

/-- The symplectic dual of a linear code `C ≤ Fin (2 * n) → R`. -/
@[expose] def finSymplecticDual {n : ℕ} (C : _root_.Submodule R (Fin (2 * n) → R)) :
    _root_.Submodule R (Fin (2 * n) → R) :=
  LinearMap.BilinForm.orthogonal (finSymplecticBilinForm R n) C

@[simp]
theorem mem_finSymplecticDual {n : ℕ} {C : _root_.Submodule R (Fin (2 * n) → R)}
    {y : Fin (2 * n) → R} :
    y ∈ finSymplecticDual C ↔ ∀ x ∈ C, finSymplecticForm x y = 0 := by
  simp only [finSymplecticDual, LinearMap.BilinForm.mem_orthogonal_iff,
    finSymplecticBilinForm_apply]

/-- Transporting along `fin2MulLinearEquivSum` intertwines `finSymplecticDual` and
`symplecticDual`. -/
theorem map_finSymplecticDual_eq_symplecticDual {n : ℕ}
    (C : _root_.Submodule R (Fin (2 * n) → R)) :
    (finSymplecticDual C).map (fin2MulLinearEquivSum R n).toLinearMap =
      symplecticDual (C.map (fin2MulLinearEquivSum R n).toLinearMap) := by
  ext y
  rw [_root_.Submodule.mem_map_equiv, mem_finSymplecticDual, mem_symplecticDual]
  constructor
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := _root_.Submodule.mem_map.mp hz
    have hxy := h x hx
    simpa only [finSymplecticForm_def, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        using hxy
  · intro h x hx
    have hxy := h (fin2MulLinearEquivSum R n x) (_root_.Submodule.mem_map_of_mem hx)
    simpa only [finSymplecticForm_def, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        using hxy

theorem finSymplecticDual_eq_comap_symplecticDual {n : ℕ}
    (C : _root_.Submodule R (Fin (2 * n) → R)) :
    finSymplecticDual C =
      (symplecticDual (C.map (fin2MulLinearEquivSum R n).toLinearMap)).comap
        (fin2MulLinearEquivSum R n).toLinearMap := by
  ext y
  rw [_root_.Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ←
      map_finSymplecticDual_eq_symplecticDual,
    _root_.Submodule.mem_map_equiv]
  simp

/-- `C ≤ Fin (2 * n) → R` is **symplectic self-orthogonal** if `C ≤ finSymplecticDual C`. -/
@[expose] def IsFinSymplecticSelfOrthogonal {n : ℕ}
    (C : _root_.Submodule R (Fin (2 * n) → R)) : Prop :=
  C ≤ finSymplecticDual C

/-- `C ≤ Fin (2 * n) → R` is **symplectic self-dual** if `C = finSymplecticDual C`. -/
@[expose] def IsFinSymplecticSelfDual {n : ℕ}
    (C : _root_.Submodule R (Fin (2 * n) → R)) : Prop :=
  C = finSymplecticDual C

theorem isFinSymplecticSelfOrthogonal_iff {n : ℕ}
    {C : _root_.Submodule R (Fin (2 * n) → R)} :
    IsFinSymplecticSelfOrthogonal C ↔ ∀ x ∈ C, ∀ y ∈ C, finSymplecticForm x y = 0 := by
  refine ⟨fun h x hx y hy ↦ mem_finSymplecticDual.mp (h hy) x hx,
    fun h y hy ↦ mem_finSymplecticDual.mpr fun x hx ↦ h x hx y hy⟩

@[simp]
theorem isFinSymplecticSelfOrthogonal_map_fin2MulLinearEquivSum_iff {n : ℕ}
    {C : _root_.Submodule R (Fin (2 * n) → R)} :
    IsSymplecticSelfOrthogonal (C.map (fin2MulLinearEquivSum R n).toLinearMap) ↔
      IsFinSymplecticSelfOrthogonal C := by
  rw [isSymplecticSelfOrthogonal_iff_le, ← map_finSymplecticDual_eq_symplecticDual,
    _root_.Submodule.map_le_map_iff_of_injective (fin2MulLinearEquivSum R n).injective]
  rfl

@[simp]
theorem isFinSymplecticSelfDual_map_fin2MulLinearEquivSum_iff {n : ℕ}
    {C : _root_.Submodule R (Fin (2 * n) → R)} :
    IsSymplecticSelfDual (C.map (fin2MulLinearEquivSum R n).toLinearMap) ↔
      IsFinSymplecticSelfDual C := by
  rw [isSymplecticSelfDual_iff, ← map_finSymplecticDual_eq_symplecticDual,
    (_root_.Submodule.map_injective_of_injective (fin2MulLinearEquivSum R n).injective).eq_iff]
  rfl

variable {K : Type*} [Field K]

@[simp]
theorem finSymplecticDual_finSymplecticDual {n : ℕ} (C : _root_.Submodule K (Fin (2 * n) → K)) :
    finSymplecticDual (finSymplecticDual C) = C := by
  apply _root_.Submodule.map_injective_of_injective (fin2MulLinearEquivSum K n).injective
  rw [map_finSymplecticDual_eq_symplecticDual, map_finSymplecticDual_eq_symplecticDual,
    symplecticDual_symplecticDual]

theorem finrank_add_finrank_finSymplecticDual {n : ℕ}
    (C : _root_.Submodule K (Fin (2 * n) → K)) :
    finrank K C + finrank K (finSymplecticDual C) = 2 * n := by
  have h := finrank_add_finrank_symplecticDual (C.map (fin2MulLinearEquivSum K n).toLinearMap)
  rw [← map_finSymplecticDual_eq_symplecticDual, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq, Fintype.card_fin] at h
  exact h

theorem IsFinSymplecticSelfOrthogonal.finrank_le {n : ℕ}
    {C : _root_.Submodule K (Fin (2 * n) → K)}
    (hC : IsFinSymplecticSelfOrthogonal C) : finrank K C ≤ n := by
  simpa only [LinearEquiv.finrank_map_eq, Fintype.card_fin] using
    (isFinSymplecticSelfOrthogonal_map_fin2MulLinearEquivSum_iff.mpr hC).finrank_le_card

end FinSymplecticDual

end PaperLib.Submodule

namespace PaperLib.Coding

open TauCeti

/-- Reindexing along `(fin2MulEquivSum n).symm` transports `finSymplecticDual` to
`symplecticDual`. -/
theorem reindex_finSymplecticDual {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin (2 * n))) :
    TauCeti.reindex (PaperLib.Submodule.finSymplecticDual C) (fin2MulEquivSum n).symm =
      PaperLib.Submodule.symplecticDual (TauCeti.reindex C (fin2MulEquivSum n).symm) := by
  rw [← map_fin2MulLinearEquivSum_eq_reindex, ← map_fin2MulLinearEquivSum_eq_reindex,
    PaperLib.Submodule.map_finSymplecticDual_eq_symplecticDual]

end PaperLib.Coding

/-! ### Symplectic weight, symplectic distance, and the Ling–Solé identity -/

namespace PaperLib.Coding

section SymplecticWeight

variable {β ι : Type*}

/-- The **symplectic weight** of `x : ι ⊕ ι → β`: the number of paired positions `i : ι` where
`(x (.inl i), x (.inr i)) ≠ (0, 0)`, factored onto `TauCeti.symplecticWeight`. -/
@[expose] def symplecticWeight [Zero β] [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) : ℕ :=
  TauCeti.symplecticWeight (x ∘ Sum.inl, x ∘ Sum.inr)

/-- Defining equation for `symplecticWeight`. -/
theorem symplecticWeight_def [Zero β] [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) :
    symplecticWeight x = #{i : ι | x (.inl i) ≠ 0 ∨ x (.inr i) ≠ 0} := by
  rw [symplecticWeight, TauCeti.symplecticWeight_def, hammingNorm]
  congr 1; ext i; by_cases hx : x (.inl i) = 0 <;> simp [Prod.ext_iff, hx]

@[simp]
theorem symplecticWeight_sumElim [Zero β] [DecidableEq β] [Fintype ι] (u v : ι → β) :
    symplecticWeight (Sum.elim u v) = #{i : ι | u i ≠ 0 ∨ v i ≠ 0} := by
  rw [symplecticWeight_def]
  congr 1

/-- The **symplectic distance** between `x y : ι ⊕ ι → β`: the number of paired positions `i : ι`
where `(x (.inl i), x (.inr i)) ≠ (y (.inl i), y (.inr i))`. -/
@[expose] def symplecticDist [DecidableEq β] [Fintype ι] (x y : ι ⊕ ι → β) : ℕ :=
  #{i : ι | x (.inl i) ≠ y (.inl i) ∨ x (.inr i) ≠ y (.inr i)}

/-- Defining equation for `symplecticDist`. -/
theorem symplecticDist_def [DecidableEq β] [Fintype ι] (x y : ι ⊕ ι → β) :
    symplecticDist x y = #{i : ι | x (.inl i) ≠ y (.inl i) ∨ x (.inr i) ≠ y (.inr i)} := by rfl

@[simp]
theorem symplecticDist_self [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) :
    symplecticDist x x = 0 := by
  simp [symplecticDist_def]

theorem symplecticDist_comm [DecidableEq β] [Fintype ι] (x y : ι ⊕ ι → β) :
    symplecticDist x y = symplecticDist y x := by
  simp only [symplecticDist_def]; congr 2; ext i; exact or_congr ne_comm ne_comm

@[simp]
theorem symplecticDist_eq_zero [DecidableEq β] [Fintype ι] {x y : ι ⊕ ι → β} :
    symplecticDist x y = 0 ↔ x = y := by
  rw [symplecticDist_def, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun j ↦ match j with
    | .inl i => by_contra fun hne ↦ h (mem_univ i) (.inl hne)
    | .inr i => by_contra fun hne ↦ h (mem_univ i) (.inr hne),
    fun h i _ ↦ by subst h; simp⟩

theorem symplecticDist_pos [DecidableEq β] [Fintype ι] {x y : ι ⊕ ι → β} :
    0 < symplecticDist x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, symplecticDist_eq_zero]

@[simp]
theorem symplecticDist_zero_left [Zero β] [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) :
    symplecticDist 0 x = symplecticWeight x := by
  simp only [symplecticDist_def, symplecticWeight_def, Pi.zero_apply]; congr 2; ext i
  exact or_congr ne_comm ne_comm

theorem symplecticDist_eq_symplecticWeight_sub [AddGroup β] [DecidableEq β] [Fintype ι]
    (x y : ι ⊕ ι → β) :
    symplecticDist x y = symplecticWeight (x - y) := by
  simp only [symplecticDist_def, symplecticWeight_def, Pi.sub_apply, sub_ne_zero]

@[simp]
theorem symplecticWeight_zero [Zero β] [DecidableEq β] [Fintype ι] :
    symplecticWeight (0 : ι ⊕ ι → β) = 0 := by
  simp [symplecticWeight_def]

@[simp]
theorem symplecticWeight_eq_zero_iff [Zero β] [DecidableEq β] [Fintype ι] {x : ι ⊕ ι → β} :
    symplecticWeight x = 0 ↔ x = 0 := by
  rw [← symplecticDist_zero_left, symplecticDist_eq_zero, eq_comm]

theorem symplecticWeight_pos_iff [Zero β] [DecidableEq β] [Fintype ι] {x : ι ⊕ ι → β} :
    0 < symplecticWeight x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, symplecticWeight_eq_zero_iff]

theorem symplecticWeight_le_card [Zero β] [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) :
    symplecticWeight x ≤ Fintype.card ι := by
  rw [symplecticWeight_def]
  simpa only [card_univ] using card_filter_le (univ : Finset ι) _

theorem symplecticDist_le_card [DecidableEq β] [Fintype ι] (x y : ι ⊕ ι → β) :
    symplecticDist x y ≤ Fintype.card ι := by
  rw [symplecticDist_def]
  simpa only [card_univ] using card_filter_le (univ : Finset ι) _

theorem symplecticWeight_le_hammingNorm [Zero β] [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) :
    symplecticWeight x ≤ hammingNorm x := by
  classical
  rw [symplecticWeight_def, hammingNorm]
  have hsub : (univ.filter fun i : ι ↦ x (.inl i) ≠ 0 ∨ x (.inr i) ≠ 0) ⊆
      (univ.filter fun i : ι ↦ x (.inl i) ≠ 0) ∪
        (univ.filter fun i : ι ↦ x (.inr i) ≠ 0) := by
    intro i hi
    simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi
  calc
    #(univ.filter fun i : ι ↦ x (.inl i) ≠ 0 ∨ x (.inr i) ≠ 0)
        ≤ #((univ.filter fun i : ι ↦ x (.inl i) ≠ 0) ∪
            (univ.filter fun i : ι ↦ x (.inr i) ≠ 0)) := card_le_card hsub
    _ ≤ #(univ.filter fun i : ι ↦ x (.inl i) ≠ 0) +
          #(univ.filter fun i : ι ↦ x (.inr i) ≠ 0) := card_union_le _ _
    _ = #(univ.filter fun j : ι ⊕ ι ↦ x j ≠ 0) := by
      have hdisj : Disjoint
          ((univ.filter fun i : ι ↦ x (.inl i) ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((univ.filter fun i : ι ↦ x (.inr i) ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [disjoint_left]; simp
      rw [← card_map (f := ⟨Sum.inl, Sum.inl_injective⟩)
          (s := univ.filter fun i : ι ↦ x (.inl i) ≠ 0),
        ← card_map (f := ⟨Sum.inr, Sum.inr_injective⟩)
          (s := univ.filter fun i : ι ↦ x (.inr i) ≠ 0),
        ← Finset.card_union_of_disjoint hdisj]
      congr 1; ext (i | i) <;> simp

theorem symplecticWeight_neg [AddGroup β] [DecidableEq β] [Fintype ι] (x : ι ⊕ ι → β) :
    symplecticWeight (-x) = symplecticWeight x := by
  simp [symplecticWeight_def]

theorem symplecticWeight_smul_of_ne_zero [DivisionRing β] [DecidableEq β] [Fintype ι] {c : β}
    (hc : c ≠ 0) (x : ι ⊕ ι → β) :
    symplecticWeight (c • x) = symplecticWeight x := by
  simp [symplecticWeight_def, hc]

/-- **Ling–Solé Weight Identity** over any finite field `F`:
`|F| * symplecticWeight (Sum.elim u v) = wt_H(u) + wt_H(v) + ∑ α : Fˣ, wt_H(u + α • v)`. -/
theorem card_mul_symplecticWeight_sumElim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (u v : ι → F) :
    Fintype.card F * symplecticWeight (Sum.elim u v) =
      hammingNorm u + hammingNorm v + ∑ α : Fˣ, hammingNorm (u + (α : F) • v) := by
  have hind (x : ι → F) : hammingNorm x = ∑ i : ι, (if x i ≠ 0 then 1 else 0) := by
    rw [hammingNorm, card_filter]
  have hsind : symplecticWeight (Sum.elim u v) =
      ∑ i : ι, (if u i ≠ 0 ∨ v i ≠ 0 then 1 else 0) := by
    rw [symplecticWeight_sumElim, card_filter]
  rw [hsind, mul_sum, hind u, hind v]
  simp_rw [hind]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hcard : #{α : Fˣ | u i + (α : F) * v i ≠ 0} =
      ∑ α : Fˣ, (if u i + (α : F) * v i ≠ 0 then 1 else 0) := by rw [card_filter]
  have hsum_eq : ∑ α : Fˣ, (if (u + (α : F) • v) i ≠ 0 then 1 else 0) =
      #{α : Fˣ | u i + (α : F) * v i ≠ 0} := by
    rw [hcard]; refine sum_congr rfl fun α _ ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum_eq]
  have hF : Fintype.card Fˣ + 1 = Fintype.card F := by
    rw [Fintype.card_units]
    exact Nat.sub_add_cancel Fintype.card_pos
  by_cases hui : u i = 0 <;> by_cases hvi : v i = 0
  · simp [hui, hvi]
  · have hall : (univ.filter fun α : Fˣ ↦ u i + (α : F) * v i ≠ 0) = univ := by
      ext α; simp [hui, hvi]
    rw [hall, card_univ]
    simp only [hui, hvi, ne_eq, not_true_eq_false, false_or, ite_true, ite_false,
      not_false_eq_true]
    omega
  · have hall : (univ.filter fun α : Fˣ ↦ u i + (α : F) * v i ≠ 0) = univ := by
      ext α; simp [hui, hvi]
    rw [hall, card_univ]
    simp only [hui, hvi, ne_eq, not_false_eq_true, true_or, ite_true, not_true_eq_false,
      ite_false]
    omega
  · let α₀ : Fˣ := Units.mk0 (-u i / v i) (div_ne_zero (neg_ne_zero.mpr hui) hvi)
    have huniq : (univ.filter fun α : Fˣ ↦ u i + (α : F) * v i ≠ 0) = univ \ {α₀} := by
      ext α
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton, ne_eq,
        not_iff_not, Units.ext_iff, α₀, Units.val_mk0]
      constructor
      · intro h
        have hm : (α : F) * v i = -u i := eq_neg_of_add_eq_zero_right h
        exact eq_div_of_mul_eq hvi hm
      · intro h
        rw [h, div_mul_cancel₀ _ hvi, add_neg_cancel]
    have hsub : {α₀} ⊆ (univ : Finset Fˣ) := subset_univ _
    simp only [hui, hvi, ne_eq, not_false_eq_true, or_self, ite_true, huniq,
      card_sdiff_of_subset hsub, card_univ, card_singleton]
    have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos
    omega

/-- Specialization of the Ling–Solé identity to `x : ι ⊕ ι → F`. -/
theorem card_mul_symplecticWeight {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (x : ι ⊕ ι → F) :
    Fintype.card F * symplecticWeight x =
      hammingNorm (x ∘ Sum.inl) + hammingNorm (x ∘ Sum.inr) +
        ∑ α : Fˣ, hammingNorm (x ∘ Sum.inl + (α : F) • (x ∘ Sum.inr)) := by
  have hsum : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := Sum.elim_comp_inl_inr x
  simpa only [hsum] using card_mul_symplecticWeight_sumElim (x ∘ Sum.inl) (x ∘ Sum.inr)

private local instance instFactPrimeTwoSymp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Over `F₂` (`ZMod 2`), `2 * w_s(u, v) = wt_H(u) + wt_H(v) + wt_H(u + v)`. -/
theorem two_mul_symplecticWeight_zmod_two [Fintype ι] (u v : ι → ZMod 2) :
    2 * symplecticWeight (Sum.elim u v) =
      hammingNorm u + hammingNorm v + hammingNorm (u + v) := by
  have h := card_mul_symplecticWeight_sumElim u v
  rw [ZMod.card, Fintype.sum_subsingleton _ (1 : (ZMod 2)ˣ)] at h
  simpa using h

end SymplecticWeight

end PaperLib.Coding
