module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Involutions in Incidence Algebras and Upper-Triangular Matrix Algebras

This module develops the structural and enumerative theory of involutions (`g ^ 2 = 1`) in
incidence algebras of finite posets and upper-triangular matrix algebras over fields of
characteristic different from `2` (Slowik's theorem and general poset involution enumeration).

## Main declarations

* `IncidenceAlgebra.chainRingEquiv`, `IncidenceAlgebra.chainRingEquiv_def`,
  `IncidenceAlgebra.chainRingEquiv_apply`, `IncidenceAlgebra.chainRingEquiv_symm_apply`:
  canonical ring isomorphism
  `IncidenceAlgebra R (Fin n) ≃+* Matrix.upperTriangularSubring (Fin n) R` over any unital ring `R`.
* `IncidenceAlgebra.chainUnitsMulEquiv`, `IncidenceAlgebra.chainUnitsMulEquiv_def`,
  `IncidenceAlgebra.chainUnitsMulEquiv_apply`, `IncidenceAlgebra.chainUnitsMulEquiv_symm_apply`:
  canonical group isomorphism
  `(IncidenceAlgebra R (Fin n))ˣ ≃* TauCeti.upperTriangularGroup (Fin n) R` over any commutative
  ring `R`.
* `IncidenceAlgebra.posetEmbedMatrix`, `IncidenceAlgebra.posetToUpperTriangularRingHom`,
  `IncidenceAlgebra.posetToUpperTriangularRingHom_def`,
  `IncidenceAlgebra.posetToUpperTriangularRingHom_apply_embedding`,
  `IncidenceAlgebra.posetToUpperTriangularRingHom_injective`,
  `IncidenceAlgebra.posetIsoToUpperTriangularRingHom`,
  `IncidenceAlgebra.posetIsoToUpperTriangularRingHom_apply`,
  `IncidenceAlgebra.posetIsoToUpperTriangularRingHom_injective`: injective unital ring
  homomorphisms embedding the incidence algebra of a locally finite poset `α` into
  `Matrix.upperTriangularSubring (Fin N) R` along an order embedding `e : α ↪o Fin N` (when `α`
  is nonempty) or order isomorphism `e : α ≃o Fin N`.
* `IncidenceAlgebra.sq_eq_one_iff`, `IncidenceAlgebra.superdiag_eq_zero_of_sq_eq_one`,
  `IncidenceAlgebra.superdiag_castSucc_eq_zero_of_sq_eq_one`:
  characterization of involutions `g ^ 2 = 1` in `IncidenceAlgebra K α` over a field `K` with
  `(2 : K) ≠ 0`, showing diagonal entries lie in `{1, -1}`, equal-sign pairs `x < y` satisfy the
  interval recurrence `g x y = -(2 * g x x)⁻¹ * ∑ z ∈ Finset.Ioo x y, g x z * g z y`, and
  superdiagonal entries between equal signs vanish.
* `IncidenceAlgebra.signDiag`, `IncidenceAlgebra.oppositeSignPairs`,
  `IncidenceAlgebra.involutionFiberFun`, `IncidenceAlgebra.involutionFiber`,
  `IncidenceAlgebra.involutionFiberEquiv`, `IncidenceAlgebra.card_involution_fiber`,
  `IncidenceAlgebra.card_involution_eq_sum_bool`: explicit bijection between the involution fiber
  over a Boolean diagonal sign assignment `d : α → Bool` and arbitrary `K`-valuations on
  `oppositeSignPairs α d`, yielding the general poset involution count
  `∑ d : α → Bool, (Fintype.card K) ^ #(oppositeSignPairs α d)`.
* `Nat.sum_bool_weight_eq_parity_sum`, `IncidenceAlgebra.card_oppositeSignPairs_fin`,
  `Matrix.slowikInvolutionCount`, `Matrix.upperTriangular_sq_eq_one_iff`,
  `Matrix.isUpperTriangular_sq_eq_one_iff`, `Matrix.card_upperTriangular_sq_eq_one`,
  `Matrix.card_upperTriangularGroup_sq_eq_one`: parity-binomial grouping and Slowik's closed-form
  enumeration of involutions in `T_n(K)` and `B_n(K)`, together with concrete witnesses for `n = 2`
  and `n = 3` chains and the four-element diamond poset `Bool × Bool` over `ZMod 3`.

## References

* Ivan Gargate, Michael Gargate, *Involutions on Incidence Algebras of Finite Posets*,
  arXiv:1907.06805 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace IncidenceInvolution
end IncidenceInvolution

open Finset
open scoped IncidenceInvolution

/-! ### 1. Chain incidence algebra and upper-triangular matrix isomorphisms -/

namespace IncidenceAlgebra

section ChainEquiv

/-- Canonical ring isomorphism between the incidence algebra `IncidenceAlgebra R (Fin n)` of the
`n`-element chain and the upper-triangular matrix subring `Matrix.upperTriangularSubring (Fin n) R`.
-/
def chainRingEquiv (n : ℕ) (R : Type*) [Ring R] :
    IncidenceAlgebra R (Fin n) ≃+* Matrix.upperTriangularSubring (Fin n) R where
  toFun f := ⟨Matrix.of f, Matrix.mem_upperTriangularSubring.mpr
    fun _ _ hji ↦ f.eq_zero_of_not_le' (not_le.mpr hji)⟩
  invFun M := ⟨M.val, fun _ _ hab ↦ (Matrix.mem_upperTriangularSubring.mp M.property)
      (not_le.mp hab)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    ext i j
    change (∑ x ∈ Icc i j, f i x * g x j) = ∑ x : Fin n, f i x * g x j
    rw [← sum_subset (subset_univ (Icc i j))]
    intro x _ hx
    rw [mem_Icc, not_and_or] at hx
    rcases hx with hix | hxj
    · rw [apply_eq_zero_of_not_le hix f, zero_mul]
    · rw [apply_eq_zero_of_not_le hxj g, mul_zero]
  map_add' _ _ := rfl

/-- Definitional unfolding of `IncidenceAlgebra.chainRingEquiv`. -/
theorem chainRingEquiv_def (n : ℕ) (R : Type*) [Ring R] (f : IncidenceAlgebra R (Fin n)) :
    (chainRingEquiv n R f : Matrix (Fin n) (Fin n) R) = Matrix.of f := rfl

/-- Entrywise evaluation of `IncidenceAlgebra.chainRingEquiv`. -/
@[simp, grind =]
theorem chainRingEquiv_apply (n : ℕ) (R : Type*) [Ring R] (f : IncidenceAlgebra R (Fin n))
    (i j : Fin n) :
    (chainRingEquiv n R f : Matrix (Fin n) (Fin n) R) i j = f i j := rfl

/-- Entrywise evaluation of the inverse of `IncidenceAlgebra.chainRingEquiv`. -/
@[simp, grind =]
theorem chainRingEquiv_symm_apply (n : ℕ) (R : Type*) [Ring R]
    (M : Matrix.upperTriangularSubring (Fin n) R) (i j : Fin n) :
    ((chainRingEquiv n R).symm M : IncidenceAlgebra R (Fin n)) i j =
      (M : Matrix (Fin n) (Fin n) R) i j := rfl

/-- Canonical group isomorphism between the unit group `(IncidenceAlgebra R (Fin n))ˣ` and the
upper-triangular general linear group `TauCeti.upperTriangularGroup (Fin n) R`. -/
def chainUnitsMulEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (IncidenceAlgebra R (Fin n))ˣ ≃* TauCeti.upperTriangularGroup (Fin n) R where
  toFun u :=
    ⟨{ val := (chainRingEquiv n R u.val : Matrix (Fin n) (Fin n) R)
       inv := (chainRingEquiv n R u⁻¹.val : Matrix (Fin n) (Fin n) R)
       val_inv := by
         have h := congrArg Subtype.val ((chainRingEquiv n R).map_mul u.val u⁻¹.val)
         simpa [u.mul_inv] using h.symm
       inv_val := by
         have h := congrArg Subtype.val ((chainRingEquiv n R).map_mul u⁻¹.val u.val)
         simpa [u.inv_mul] using h.symm },
      TauCeti.UpperTriangularGroup.mem_iff.mpr
        (Matrix.mem_upperTriangularSubring.mp (chainRingEquiv n R u.val).property)⟩
  invFun g :=
    { val := (chainRingEquiv n R).symm
        ⟨((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R),
          Matrix.mem_upperTriangularSubring.mpr
              (TauCeti.UpperTriangularGroup.mem_iff.mp g.property)⟩
      inv := (chainRingEquiv n R).symm
        ⟨(((g⁻¹ : TauCeti.upperTriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R),
          Matrix.mem_upperTriangularSubring.mpr
            (TauCeti.UpperTriangularGroup.mem_iff.mp (g⁻¹).property)⟩
      val_inv := by
        rw [← (chainRingEquiv n R).symm.map_mul]
        convert (chainRingEquiv n R).symm.map_one
        ext i j
        simp
      inv_val := by
        rw [← (chainRingEquiv n R).symm.map_mul]
        convert (chainRingEquiv n R).symm.map_one
        ext i j
        simp }
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' u v := by
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val ((chainRingEquiv n R).map_mul u.val v.val)

/-- Definitional matrix form of `IncidenceAlgebra.chainUnitsMulEquiv`. -/
theorem chainUnitsMulEquiv_def (n : ℕ) (R : Type*) [CommRing R]
    (u : (IncidenceAlgebra R (Fin n))ˣ) :
    ((chainUnitsMulEquiv n R u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      Matrix.of (u : IncidenceAlgebra R (Fin n)) := rfl

/-- Entrywise evaluation of `IncidenceAlgebra.chainUnitsMulEquiv`. -/
@[simp, grind =]
theorem chainUnitsMulEquiv_apply (n : ℕ) (R : Type*) [CommRing R]
    (u : (IncidenceAlgebra R (Fin n))ˣ) (i j : Fin n) :
    (chainUnitsMulEquiv n R u : GL (Fin n) R) i j = (u : IncidenceAlgebra R (Fin n)) i j := rfl

/-- Entrywise evaluation of the inverse of `IncidenceAlgebra.chainUnitsMulEquiv`. -/
@[simp, grind =]
theorem chainUnitsMulEquiv_symm_apply (n : ℕ) (R : Type*) [CommRing R]
    (g : TauCeti.upperTriangularGroup (Fin n) R) (i j : Fin n) :
    ((chainUnitsMulEquiv n R).symm g : IncidenceAlgebra R (Fin n)) i j =
      (g : GL (Fin n) R) i j := rfl

end ChainEquiv

section PosetEmbedding

/-- Matrix realization of `f : IncidenceAlgebra R α` along an order embedding `e : α ↪o Fin N`
for a nonempty poset `α`, placing `f a b` at `(e a, e b)`, `f a₀ a₀` at diagonal entries
outside `Set.range e`, and `0` elsewhere. -/
noncomputable def posetEmbedMatrix {α : Type*} {N : ℕ} [PartialOrder α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Zero R] (f : IncidenceAlgebra R α) :
    Matrix (Fin N) (Fin N) R := by
  classical
  exact Matrix.of fun i j ↦
    if hi : ∃ a : α, e a = i then
      if hj : ∃ b : α, e b = j then
        f (Classical.choose hi) (Classical.choose hj)
      else 0
    else if i = j then f (Classical.arbitrary α) (Classical.arbitrary α)
    else 0

/-- Definitional unfolding of `IncidenceAlgebra.posetEmbedMatrix`. -/
theorem posetEmbedMatrix_def {α : Type*} {N : ℕ} [PartialOrder α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Zero R] (f : IncidenceAlgebra R α) :
    posetEmbedMatrix e R f = by
      classical
      exact Matrix.of fun i j ↦
        if hi : ∃ a : α, e a = i then
          if hj : ∃ b : α, e b = j then
            f (Classical.choose hi) (Classical.choose hj)
          else 0
        else if i = j then f (Classical.arbitrary α) (Classical.arbitrary α)
        else 0 := rfl

/-- Entry of `IncidenceAlgebra.posetEmbedMatrix` at embedded indices `(e a, e b)`. -/
@[simp, grind =]
theorem posetEmbedMatrix_apply_embedding {α : Type*} {N : ℕ} [PartialOrder α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Zero R] (f : IncidenceAlgebra R α) (a b : α) :
    posetEmbedMatrix e R f (e a) (e b) = f a b := by
  classical
  have ha : ∃ x : α, e x = e a := ⟨a, rfl⟩
  have hb : ∃ y : α, e y = e b := ⟨b, rfl⟩
  change (if hi : ∃ x : α, e x = e a then
      if hj : ∃ y : α, e y = e b then
        f (Classical.choose hi) (Classical.choose hj)
      else 0
    else if e a = e b then f (Classical.arbitrary α) (Classical.arbitrary α)
    else 0) = f a b
  rw [dite_eq_left ha, dite_eq_left hb, e.injective (Classical.choose_spec ha),
    e.injective (Classical.choose_spec hb)]

private lemma posetEmbedMatrix_apply_eq_zero_of_not_mem_left {α : Type*} {N : ℕ}
    [PartialOrder α] [Nonempty α] (e : α ↪o Fin N) (R : Type*) [Zero R]
    (f : IncidenceAlgebra R α) {i j : Fin N} (hi : ¬ ∃ a : α, e a = i) (hij : i ≠ j) :
    posetEmbedMatrix e R f i j = 0 := by
  classical
  change (if hi' : ∃ a : α, e a = i then
      if hj' : ∃ b : α, e b = j then
        f (Classical.choose hi') (Classical.choose hj')
      else 0
    else if i = j then f (Classical.arbitrary α) (Classical.arbitrary α)
    else 0) = 0
  rw [dite_eq_right hi, ite_eq_right hij]

private lemma posetEmbedMatrix_apply_eq_zero_of_not_mem_right {α : Type*} {N : ℕ}
    [PartialOrder α] [Nonempty α] (e : α ↪o Fin N) (R : Type*) [Zero R]
    (f : IncidenceAlgebra R α) {i j : Fin N} (hj : ¬ ∃ b : α, e b = j) (hij : i ≠ j) :
    posetEmbedMatrix e R f i j = 0 := by
  classical
  change (if hi' : ∃ a : α, e a = i then
      if hj' : ∃ b : α, e b = j then
        f (Classical.choose hi') (Classical.choose hj')
      else 0
    else if i = j then f (Classical.arbitrary α) (Classical.arbitrary α)
    else 0) = 0
  by_cases hi' : ∃ a : α, e a = i
  · rw [dite_eq_left hi', dite_eq_right hj]
  · rw [dite_eq_right hi', ite_eq_right hij]

private lemma posetEmbedMatrix_apply_diag_of_not_mem {α : Type*} {N : ℕ}
    [PartialOrder α] [Nonempty α] (e : α ↪o Fin N) (R : Type*) [Zero R]
    (f : IncidenceAlgebra R α) {i : Fin N} (hi : ¬ ∃ a : α, e a = i) :
    posetEmbedMatrix e R f i i = f (Classical.arbitrary α) (Classical.arbitrary α) := by
  classical
  change (if hi' : ∃ a : α, e a = i then
      if hj' : ∃ b : α, e b = i then
        f (Classical.choose hi') (Classical.choose hj')
      else 0
    else if i = i then f (Classical.arbitrary α) (Classical.arbitrary α)
    else 0) = _
  rw [dite_eq_right hi, ite_eq_left rfl]

/-- `IncidenceAlgebra.posetEmbedMatrix` is upper triangular. -/
theorem posetEmbedMatrix_isUpperTriangular {α : Type*} {N : ℕ} [PartialOrder α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Zero R] (f : IncidenceAlgebra R α) :
    (posetEmbedMatrix e R f).IsUpperTriangular := by
  classical
  intro i j hji
  change (if hi : ∃ a : α, e a = i then
      if hj : ∃ b : α, e b = j then
        f (Classical.choose hi) (Classical.choose hj)
      else 0
    else if i = j then f (Classical.arbitrary α) (Classical.arbitrary α)
    else 0) = 0
  split_ifs with hi hj hij
  · apply f.eq_zero_of_not_le'
    intro hab
    have hieq : e (Classical.choose hi) = i := Classical.choose_spec hi
    have hjeq : e (Classical.choose hj) = j := Classical.choose_spec hj
    have hle : i ≤ j := hieq ▸ hjeq ▸ e.monotone hab
    exact (not_le.mpr hji) hle
  · rfl
  · exact False.elim (hji.ne hij.symm)
  · rfl

/-- Unital ring homomorphism embedding `IncidenceAlgebra R α` into
`Matrix.upperTriangularSubring (Fin N) R` along an order embedding `e : α ↪o Fin N` for a
nonempty locally finite poset `α`. -/
noncomputable def posetToUpperTriangularRingHom {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Ring R] :
    IncidenceAlgebra R α →+* Matrix.upperTriangularSubring (Fin N) R where
  toFun f := ⟨posetEmbedMatrix e R f,
    Matrix.mem_upperTriangularSubring.mpr (posetEmbedMatrix_isUpperTriangular e R f)⟩
  map_one' := by
    classical
    ext i j
    change (if hi : ∃ a : α, e a = i then
        if hj : ∃ b : α, e b = j then
          (1 : IncidenceAlgebra R α) (Classical.choose hi) (Classical.choose hj)
        else 0
      else if i = j then (1 : IncidenceAlgebra R α) (Classical.arbitrary α) (Classical.arbitrary α)
      else 0) = (1 : Matrix (Fin N) (Fin N) R) i j
    split_ifs with hi hj hij
    · have ha : e (Classical.choose hi) = i := Classical.choose_spec hi
      have hb : e (Classical.choose hj) = j := Classical.choose_spec hj
      have heq : Classical.choose hi = Classical.choose hj ↔ i = j := by
        rw [← e.injective.eq_iff, ha, hb]
      simp [Matrix.one_apply, heq]
    · have hij' : i ≠ j := by
        rintro rfl
        exact hj hi
      rw [Matrix.one_apply_ne hij']
    · subst hij
      simp
    · rw [Matrix.one_apply_ne hij]
  map_mul' f g := by
    classical
    ext i j
    change posetEmbedMatrix e R (f * g) i j =
      ∑ k : Fin N, posetEmbedMatrix e R f i k * posetEmbedMatrix e R g k j
    by_cases hi : ∃ a : α, e a = i
    · obtain ⟨a, rfl⟩ := hi
      by_cases hj : ∃ b : α, e b = j
      · obtain ⟨b, rfl⟩ := hj
        rw [posetEmbedMatrix_apply_embedding, mul_apply]
        have himg : ∑ x ∈ Icc a b, f a x * g x b =
            ∑ k ∈ (Icc a b).image e,
              posetEmbedMatrix e R f (e a) k * posetEmbedMatrix e R g k (e b) := by
          rw [sum_image (fun _ _ _ _ h ↦ e.injective h)]
          simp
        rw [himg]
        refine sum_subset (subset_univ _) fun k _ hk ↦ ?_
        by_cases hke : ∃ y : α, e y = k
        · obtain ⟨y, rfl⟩ := hke
          rw [posetEmbedMatrix_apply_embedding, posetEmbedMatrix_apply_embedding]
          have hnot : ¬ (a ≤ y ∧ y ≤ b) := fun h ↦ hk (mem_image.mpr ⟨y, mem_Icc.mpr h, rfl⟩)
          rcases not_and_or.mp hnot with hay | hyb
          · rw [apply_eq_zero_of_not_le hay f, zero_mul]
          · rw [apply_eq_zero_of_not_le hyb g, mul_zero]
        · have hne : e a ≠ k := fun h ↦ hke ⟨a, h⟩
          rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_right e R f hke hne, zero_mul]
      · have hne : e a ≠ j := fun h ↦ hj ⟨a, h⟩
        rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_right e R (f * g) hj hne]
        symm
        refine sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne k j with rfl | hkj
        · rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_right e R f hj hne, zero_mul]
        · rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_right e R g hj hkj, mul_zero]
    · rcases eq_or_ne i j with rfl | hij
      · rw [posetEmbedMatrix_apply_diag_of_not_mem e R (f * g) hi, mul_apply, Icc_self,
          sum_singleton]
        symm
        rw [sum_eq_single i]
        · rw [posetEmbedMatrix_apply_diag_of_not_mem e R f hi,
            posetEmbedMatrix_apply_diag_of_not_mem e R g hi]
        · intro k _ hki
          rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_left e R f hi hki.symm, zero_mul]
        · intro hmem
          exact False.elim (hmem (mem_univ i))
      · rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_left e R (f * g) hi hij]
        symm
        refine sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne i k with rfl | hik
        · rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_left e R g hi hij, mul_zero]
        · rw [posetEmbedMatrix_apply_eq_zero_of_not_mem_left e R f hi hik, zero_mul]
  map_zero' := by
    classical
    ext i j
    change (if hi : ∃ a : α, e a = i then
        if hj : ∃ b : α, e b = j then
          (0 : IncidenceAlgebra R α) (Classical.choose hi) (Classical.choose hj)
        else 0
      else if i = j then (0 : IncidenceAlgebra R α) (Classical.arbitrary α) (Classical.arbitrary α)
      else 0) = 0
    split_ifs <;> rfl
  map_add' f g := by
    classical
    ext i j
    change (if hi : ∃ a : α, e a = i then
        if hj : ∃ b : α, e b = j then
          (f + g) (Classical.choose hi) (Classical.choose hj)
        else 0
      else if i = j then (f + g) (Classical.arbitrary α) (Classical.arbitrary α)
      else 0) =
      (if hi : ∃ a : α, e a = i then
        if hj : ∃ b : α, e b = j then
          f (Classical.choose hi) (Classical.choose hj)
        else 0
      else if i = j then f (Classical.arbitrary α) (Classical.arbitrary α)
      else 0) +
      (if hi : ∃ a : α, e a = i then
        if hj : ∃ b : α, e b = j then
          g (Classical.choose hi) (Classical.choose hj)
        else 0
      else if i = j then g (Classical.arbitrary α) (Classical.arbitrary α)
      else 0)
    split_ifs <;> simp

/-- Definitional matrix form of `IncidenceAlgebra.posetToUpperTriangularRingHom`. -/
theorem posetToUpperTriangularRingHom_def {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Ring R] (f : IncidenceAlgebra R α) :
    (posetToUpperTriangularRingHom e R f : Matrix (Fin N) (Fin N) R) =
      posetEmbedMatrix e R f := rfl

/-- Entrywise evaluation of `IncidenceAlgebra.posetToUpperTriangularRingHom` at embedded indices
`(e a, e b)`. -/
@[simp, grind =]
theorem posetToUpperTriangularRingHom_apply_embedding {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Ring R] (f : IncidenceAlgebra R α) (a b : α) :
    (posetToUpperTriangularRingHom e R f : Matrix (Fin N) (Fin N) R) (e a) (e b) = f a b :=
  posetEmbedMatrix_apply_embedding e R f a b

/-- `IncidenceAlgebra.posetToUpperTriangularRingHom` is injective. -/
theorem posetToUpperTriangularRingHom_injective {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Nonempty α]
    (e : α ↪o Fin N) (R : Type*) [Ring R] :
    Function.Injective (posetToUpperTriangularRingHom e R) := by
  intro f g hfg
  ext a b _
  have h := congrFun (congrFun (congrArg Subtype.val hfg) (e a)) (e b)
  simpa using h

/-- Unital ring homomorphism embedding `IncidenceAlgebra R α` into
`Matrix.upperTriangularSubring (Fin N) R` along an order isomorphism `e : α ≃o Fin N`. -/
def posetIsoToUpperTriangularRingHom {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃o Fin N) (R : Type*) [Ring R] :
    IncidenceAlgebra R α →+* Matrix.upperTriangularSubring (Fin N) R where
  toFun f :=
    ⟨Matrix.of fun i j ↦ f (e.symm i) (e.symm j),
      Matrix.mem_upperTriangularSubring.mpr fun _ _ hji ↦
        f.eq_zero_of_not_le' fun h ↦ (not_le.mpr hji) (e.symm.le_iff_le.mp h)⟩
  map_one' := by
    ext i j
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  map_mul' f g := by
    apply Subtype.ext
    ext i j
    change (∑ x ∈ Icc (e.symm i) (e.symm j), f (e.symm i) x * g x (e.symm j)) =
      ∑ k : Fin N, f (e.symm i) (e.symm k) * g (e.symm k) (e.symm j)
    have himg : (∑ x ∈ Icc (e.symm i) (e.symm j), f (e.symm i) x * g x (e.symm j)) =
        ∑ k ∈ Finset.image (⇑e) (Icc (e.symm i) (e.symm j)),
          f (e.symm i) (e.symm k) * g (e.symm k) (e.symm j) := by
      rw [sum_image (g := ⇑e) (fun _ _ _ _ h ↦ e.injective h)]
      simp
    rw [himg]
    refine sum_subset (subset_univ _) fun k _ hk ↦ ?_
    have hnot : ¬ (e.symm i ≤ e.symm k ∧ e.symm k ≤ e.symm j) := by
      intro h
      have hmem := mem_image_of_mem (⇑e) (mem_Icc.mpr h)
      rw [e.apply_symm_apply] at hmem
      exact hk hmem
    rcases not_and_or.mp hnot with hik | hkj
    · rw [apply_eq_zero_of_not_le hik f, zero_mul]
    · rw [apply_eq_zero_of_not_le hkj g, mul_zero]
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional matrix form of `IncidenceAlgebra.posetIsoToUpperTriangularRingHom`. -/
theorem posetIsoToUpperTriangularRingHom_def {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃o Fin N) (R : Type*) [Ring R] (f : IncidenceAlgebra R α) :
    (posetIsoToUpperTriangularRingHom e R f : Matrix (Fin N) (Fin N) R) =
      Matrix.of fun i j ↦ f (e.symm i) (e.symm j) := rfl

/-- Entrywise evaluation of `IncidenceAlgebra.posetIsoToUpperTriangularRingHom`. -/
@[simp, grind =]
theorem posetIsoToUpperTriangularRingHom_apply {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃o Fin N) (R : Type*) [Ring R] (f : IncidenceAlgebra R α) (i j : Fin N) :
    (posetIsoToUpperTriangularRingHom e R f : Matrix (Fin N) (Fin N) R) i j =
      f (e.symm i) (e.symm j) := rfl

/-- `IncidenceAlgebra.posetIsoToUpperTriangularRingHom` is injective. -/
theorem posetIsoToUpperTriangularRingHom_injective {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃o Fin N) (R : Type*) [Ring R] :
    Function.Injective (posetIsoToUpperTriangularRingHom e R) := by
  intro f g hfg
  ext a b _
  have h := congrFun (congrFun (congrArg Subtype.val hfg) (e a)) (e b)
  simpa using h

end PosetEmbedding

/-! ### 2. General characterization of involutions in `IncidenceAlgebra K α` -/

section Characterization

private lemma sum_Icc_eq_add_sum_Ioo_add {M : Type*} [AddCommMonoid M] {α : Type*}
    [PartialOrder α] [LocallyFiniteOrder α] {x y : α} (hxy : x < y) (f : α → M) :
    ∑ z ∈ Icc x y, f z = f x + (∑ z ∈ Ioo x y, f z) + f y := by
  classical
  have h1 : Icc x y = insert y (Ico x y) := by
    ext z
    simp only [mem_Icc, mem_insert, mem_Ico]
    exact ⟨fun ⟨hxz, hzy⟩ ↦ (eq_or_lt_of_le hzy).elim (fun h ↦ Or.inl h)
      (fun h ↦ Or.inr ⟨hxz, h⟩),
      fun h ↦ h.elim (fun h ↦ ⟨h ▸ hxy.le, h ▸ le_rfl⟩) (fun ⟨hxz, hzy⟩ ↦ ⟨hxz, hzy.le⟩)⟩
  have h2 : Ico x y = insert x (Ioo x y) := by
    ext z
    simp only [mem_Ico, mem_insert, mem_Ioo]
    exact ⟨fun ⟨hxz, hzy⟩ ↦ (eq_or_lt_of_le hxz).elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr ⟨h, hzy⟩),
      fun h ↦ h.elim (fun h ↦ ⟨h ▸ le_rfl, h ▸ hxy⟩) (fun ⟨hxz, hzy⟩ ↦ ⟨hxz.le, hzy⟩)⟩
  rw [h1, sum_insert (by simp), h2, sum_insert (by simp)]
  abel

private lemma sq_apply_of_lt {K α : Type*} [CommRing K] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] (g : IncidenceAlgebra K α) {x y : α} (hxy : x < y) :
    (g ^ 2) x y = (g x x + g y y) * g x y + ∑ z ∈ Ioo x y, g x z * g z y := by
  rw [sq, mul_apply, sum_Icc_eq_add_sum_Ioo_add hxy]
  ring

/-- Characterization of involutions (`g ^ 2 = 1`) in `IncidenceAlgebra K α` over a field `K` with
`(2 : K) ≠ 0`: every diagonal entry `g x x` is `1` or `-1`, and whenever `x < y` with
`g x x = g y y`, the entry `g x y` is uniquely determined by the strictly intermediate interval
`Finset.Ioo x y`. -/
theorem sq_eq_one_iff {K α : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (g : IncidenceAlgebra K α) :
    g ^ 2 = 1 ↔ (∀ x, g x x = 1 ∨ g x x = -1) ∧
      ∀ x y, x < y → g x x = g y y →
        g x y = -(2 * g x x)⁻¹ * ∑ z ∈ Ioo x y, g x z * g z y := by
  constructor
  · intro hg
    have hdiag : ∀ x, g x x = 1 ∨ g x x = -1 := by
      intro x
      have hxx := congrFun (DFunLike.congr_fun hg x) x
      rw [sq, mul_apply, Icc_self, sum_singleton, one_apply, ite_eq_left rfl] at hxx
      exact mul_self_eq_one_iff.mp hxx
    refine ⟨hdiag, fun x y hxy heq ↦ ?_⟩
    have hxy0 := congrFun (DFunLike.congr_fun hg x) y
    rw [sq_apply_of_lt g hxy, one_apply, ite_eq_right hxy.ne, ← heq, ← two_mul] at hxy0
    have hgx : g x x ≠ 0 := by rcases hdiag x with h | h <;> simp [h]
    have h2gx : 2 * g x x ≠ 0 := mul_ne_zero h2 hgx
    calc
      g x y = (2 * g x x)⁻¹ * ((2 * g x x) * g x y) := by rw [inv_mul_cancel_left₀ h2gx]
      _ = (2 * g x x)⁻¹ * (-∑ z ∈ Ioo x y, g x z * g z y) := by
          rw [add_eq_zero_iff_eq_neg.mp hxy0]
      _ = -(2 * g x x)⁻¹ * ∑ z ∈ Ioo x y, g x z * g z y := by ring
  · rintro ⟨hdiag, hoff⟩
    let h : IncidenceAlgebra K α := g ^ 2 - 1
    have hzero : ∀ n : ℕ, ∀ x y : α, x ≤ y → #(Icc x y) = n → h x y = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y hxy hn
        rcases eq_or_lt_of_le hxy with rfl | hxy
        · change (g ^ 2) x x - (1 : IncidenceAlgebra K α) x x = 0
          rw [sq, mul_apply, Icc_self, sum_singleton, one_apply, ite_eq_left rfl]
          rcases hdiag x with hx | hx <;> simp [hx]
        · by_cases hd : g x x = g y y
          · change (g ^ 2) x y - (1 : IncidenceAlgebra K α) x y = 0
            rw [sq_apply_of_lt g hxy, one_apply, ite_eq_right hxy.ne, sub_zero, ← hd, ← two_mul,
              hoff x y hxy hd]
            have hgx : g x x ≠ 0 := by rcases hdiag x with hx | hx <;> simp [hx]
            have h2gx : 2 * g x x ≠ 0 := mul_ne_zero h2 hgx
            calc
              2 * g x x * (-(2 * g x x)⁻¹ * ∑ z ∈ Ioo x y, g x z * g z y) +
                  ∑ z ∈ Ioo x y, g x z * g z y
                = -(2 * g x x * (2 * g x x)⁻¹) * (∑ z ∈ Ioo x y, g x z * g z y) +
                    ∑ z ∈ Ioo x y, g x z * g z y := by ring
              _ = 0 := by rw [mul_inv_cancel₀ h2gx]; ring
          · have hcomm : g * h = h * g := by
              change g * (g ^ 2 - 1) = (g ^ 2 - 1) * g
              noncomm_ring
            have hxy' := congrFun (DFunLike.congr_fun hcomm x) y
            rw [mul_apply, mul_apply, sum_Icc_eq_add_sum_Ioo_add hxy,
              sum_Icc_eq_add_sum_Ioo_add hxy] at hxy'
            have hxx : h x x = 0 :=
              ih #(Icc x x) (hn ▸ card_lt_card (Icc_ssubset_Icc_right hxy.le le_rfl hxy))
                x x le_rfl rfl
            have hyy : h y y = 0 :=
              ih #(Icc y y) (hn ▸ card_lt_card (Icc_ssubset_Icc_left hxy.le hxy le_rfl))
                y y le_rfl rfl
            have hsum1 : ∑ z ∈ Ioo x y, g x z * h z y = 0 := by
              refine sum_eq_zero fun z hz ↦ ?_
              have hz' := mem_Ioo.mp hz
              have hlt : #(Icc z y) < n :=
                hn ▸ card_lt_card (Icc_ssubset_Icc_left (hz'.1.trans hz'.2).le hz'.1 le_rfl)
              rw [ih #(Icc z y) hlt z y hz'.2.le rfl, mul_zero]
            have hsum2 : ∑ z ∈ Ioo x y, h x z * g z y = 0 := by
              refine sum_eq_zero fun z hz ↦ ?_
              have hz' := mem_Ioo.mp hz
              have hlt : #(Icc x z) < n :=
                hn ▸ card_lt_card (Icc_ssubset_Icc_right (hz'.1.trans hz'.2).le le_rfl hz'.2)
              rw [ih #(Icc x z) hlt x z hz'.1.le rfl, zero_mul]
            simp only [hxx, hyy, hsum1, hsum2, add_zero, zero_mul, mul_zero, zero_add] at hxy'
            have hmul0 : (g x x - g y y) * h x y = 0 := by
              calc
                (g x x - g y y) * h x y = g x x * h x y - h x y * g y y := by ring
                _ = 0 := sub_eq_zero.mpr hxy'
            exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hd)
    exact sub_eq_zero.mp (ext fun x y hxy ↦ hzero #(Icc x y) x y hxy rfl)

/-- In `Fin n`, the open interval `Finset.Ioo` between consecutive indices `i` and `i + 1` is
empty. -/
theorem Ioo_nat_succ_eq_empty {n i : ℕ} (hi : i + 1 < n) :
    Ioo (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩ = ∅ := by
  ext z
  simp only [mem_Ioo, Fin.lt_def, notMem_empty, iff_false]
  omega

scoped[IncidenceInvolution] attribute [simp] IncidenceAlgebra.Ioo_nat_succ_eq_empty

/-- Superdiagonal specialization of `IncidenceAlgebra.sq_eq_one_iff` on `Fin n`: if `g ^ 2 = 1`
and `g i i = g (i + 1) (i + 1)`, then the superdiagonal entry `g i (i + 1)` vanishes. -/
theorem superdiag_eq_zero_of_sq_eq_one {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {g : IncidenceAlgebra K (Fin n)} (hg : g ^ 2 = 1) {i : ℕ} (hi : i + 1 < n)
    (hdiag : g ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ =
      g ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) :
    g ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 0 := by
  have hlt : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) < ⟨i + 1, hi⟩ :=
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
  rw [((sq_eq_one_iff h2 g).mp hg).2 _ _ hlt hdiag, Ioo_nat_succ_eq_empty hi, sum_empty, mul_zero]

/-- In `Fin (n + 1)`, the open interval `Finset.Ioo i.castSucc i.succ` is empty. -/
theorem Ioo_castSucc_succ_eq_empty {n : ℕ} (i : Fin n) :
    Ioo i.castSucc i.succ = ∅ := by
  ext z
  simp only [mem_Ioo, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, notMem_empty, iff_false]
  omega

scoped[IncidenceInvolution] attribute [simp] IncidenceAlgebra.Ioo_castSucc_succ_eq_empty

/-- Superdiagonal specialization of `IncidenceAlgebra.sq_eq_one_iff` on `Fin (n + 1)` in
`Fin.castSucc` / `Fin.succ` form. -/
theorem superdiag_castSucc_eq_zero_of_sq_eq_one {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {g : IncidenceAlgebra K (Fin (n + 1))} (hg : g ^ 2 = 1) (i : Fin n)
    (hdiag : g i.castSucc i.castSucc = g i.succ i.succ) :
    g i.castSucc i.succ = 0 := by
  rw [((sq_eq_one_iff h2 g).mp hg).2 _ _ Fin.castSucc_lt_succ hdiag, Ioo_castSucc_succ_eq_empty i,
    sum_empty, mul_zero]

end Characterization

/-! ### 3. Explicit fiber bijection and general sign-partition counting formula -/

section FiberBijection

/-- Map a Boolean sign assignment `d : α → Bool` to `{1, -1} ⊆ K`. -/
def signDiag (K : Type*) [Ring K] {α : Type*} (d : α → Bool) (x : α) : K :=
  if d x then 1 else -1

/-- Definitional unfolding of `IncidenceAlgebra.signDiag`. -/
theorem signDiag_def (K : Type*) [Ring K] {α : Type*} (d : α → Bool) (x : α) :
    signDiag K d x = if d x then 1 else -1 := rfl

/-- Evaluation of `IncidenceAlgebra.signDiag`. -/
@[simp, grind =]
theorem signDiag_apply (K : Type*) [Ring K] {α : Type*} (d : α → Bool) (x : α) :
    signDiag K d x = if d x then 1 else -1 := rfl

/-- Every value of `IncidenceAlgebra.signDiag` squares to `1`. -/
theorem signDiag_mul_self (K : Type*) [Ring K] {α : Type*} (d : α → Bool) (x : α) :
    signDiag K d x * signDiag K d x = 1 := by
  cases h : d x <;> simp [signDiag_apply, h]

/-- Every value of `IncidenceAlgebra.signDiag` is `1` or `-1`. -/
theorem signDiag_eq_one_or_neg_one (K : Type*) [Ring K] {α : Type*} (d : α → Bool) (x : α) :
    signDiag K d x = 1 ∨ signDiag K d x = -1 := by
  cases h : d x <;> simp [signDiag_apply, h]

/-- Over a ring with `(2 : K) ≠ 0`, `IncidenceAlgebra.signDiag K d` is injective in `d x`. -/
theorem signDiag_eq_iff {K : Type*} [Ring K] (h2 : (2 : K) ≠ 0) {α : Type*}
    (d : α → Bool) {x y : α} :
    signDiag K d x = signDiag K d y ↔ d x = d y := by
  have htwo : (2 : K) = 1 + 1 := (one_add_one_eq_two : (1 : K) + 1 = 2).symm
  cases hx : d x <;> cases hy : d y <;>
    simp only [signDiag_apply, hx, hy, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      iff_false, ne_eq]
  · intro h
    have h0 : (-1 : K) + 1 = 0 := neg_add_cancel 1
    rw [h] at h0
    exact h2 (htwo ▸ h0)
  · intro h
    have h0 : (-1 : K) + 1 = 0 := neg_add_cancel 1
    rw [← h] at h0
    exact h2 (htwo ▸ h0)

/-- The finset of strictly ordered pairs `(x, y)` in `α × α` whose Boolean signs `d x` and `d y`
differ. -/
def oppositeSignPairs (α : Type*) [Fintype α] [Preorder α] [DecidableLT α]
    (d : α → Bool) : Finset (α × α) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ d p.1 ≠ d p.2

/-- Definitional unfolding of `IncidenceAlgebra.oppositeSignPairs`. -/
theorem oppositeSignPairs_def (α : Type*) [Fintype α] [Preorder α] [DecidableLT α]
    (d : α → Bool) :
    oppositeSignPairs α d = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ d p.1 ≠ d p.2 := rfl

/-- Membership characterization for `IncidenceAlgebra.oppositeSignPairs`. -/
@[simp, grind =]
theorem mem_oppositeSignPairs {α : Type*} [Fintype α] [Preorder α] [DecidableLT α]
    {d : α → Bool} {p : α × α} :
    p ∈ oppositeSignPairs α d ↔ p.1 < p.2 ∧ d p.1 ≠ d p.2 := by
  simp [oppositeSignPairs]

/-- Recursive entry reconstruction for involutions in `IncidenceAlgebra K α` with prescribed
diagonal signs `d : α → Bool` and free entries `c` on `oppositeSignPairs α d`. -/
noncomputable def involutionFiberFun (K α : Type*) [Field K] [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) : α → α → K
  | x, y =>
    if x = y then signDiag K d x
    else if hxy : x < y then
      if hd : d x = d y then
        -(2 * signDiag K d x)⁻¹ *
          ∑ z ∈ (Finset.Ioo x y).attach,
            let hz := Finset.mem_Ioo.1 z.property
            have : #(Finset.Icc x z.val) < #(Finset.Icc x y) :=
              Finset.card_lt_card
                (Finset.Icc_ssubset_Icc_right (hz.1.le.trans hz.2.le) le_rfl hz.2)
            have : #(Finset.Icc z.val y) < #(Finset.Icc x y) :=
              Finset.card_lt_card
                (Finset.Icc_ssubset_Icc_left (hz.1.le.trans hz.2.le) hz.1 le_rfl)
            involutionFiberFun K α d c x z.val * involutionFiberFun K α d c z.val y
      else
        c ⟨(x, y), mem_oppositeSignPairs.2 ⟨hxy, hd⟩⟩
    else 0
termination_by x y => #(Finset.Icc x y)

/-- Unfolding equation for `IncidenceAlgebra.involutionFiberFun`. -/
theorem involutionFiberFun_apply (K α : Type*) [Field K] [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) (x y : α) :
    involutionFiberFun K α d c x y =
      if x = y then signDiag K d x
      else if hxy : x < y then
        if hd : d x = d y then
          -(2 * signDiag K d x)⁻¹ *
            ∑ z ∈ Finset.Ioo x y,
              involutionFiberFun K α d c x z * involutionFiberFun K α d c z y
        else
          c ⟨(x, y), mem_oppositeSignPairs.2 ⟨hxy, hd⟩⟩
      else 0 := by
  rw [involutionFiberFun]
  have hsum :
      (∑ z ∈ (Finset.Ioo x y).attach,
        involutionFiberFun K α d c x z.val * involutionFiberFun K α d c z.val y) =
      ∑ z ∈ Finset.Ioo x y,
        involutionFiberFun K α d c x z * involutionFiberFun K α d c z y :=
    Finset.sum_attach (Finset.Ioo x y)
      (fun z ↦ involutionFiberFun K α d c x z * involutionFiberFun K α d c z y)
  rw [hsum]

/-- Diagonal evaluation of `IncidenceAlgebra.involutionFiberFun`. -/
@[simp]
theorem involutionFiberFun_self (K α : Type*) [Field K] [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) (x : α) :
    involutionFiberFun K α d c x x = signDiag K d x := by
  rw [involutionFiberFun_apply, ite_eq_left rfl]

/-- Reconstructed element of `IncidenceAlgebra K α` with diagonal signs `d : α → Bool` and free
off-diagonal entries `c : oppositeSignPairs α d → K`. -/
noncomputable def involutionFiber (K α : Type*) [Field K] [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) : IncidenceAlgebra K α where
  toFun := involutionFiberFun K α d c
  eq_zero_of_not_le' a b hab := by
    rw [involutionFiberFun_apply]
    have hne : a ≠ b := fun h ↦ hab (h ▸ le_rfl)
    have hlt : ¬ a < b := fun h ↦ hab h.le
    rw [ite_eq_right hne, dite_eq_right hlt]

/-- Definitional underlying function of `IncidenceAlgebra.involutionFiber`. -/
theorem involutionFiber_def (K α : Type*) [Field K] [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) :
    ⇑(involutionFiber K α d c) = involutionFiberFun K α d c := rfl

/-- Entrywise evaluation of `IncidenceAlgebra.involutionFiber`. -/
@[simp, grind =]
theorem involutionFiber_apply (K α : Type*) [Field K] [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) (x y : α) :
    involutionFiber K α d c x y = involutionFiberFun K α d c x y := rfl

/-- When `(2 : K) ≠ 0`, every reconstructed element `IncidenceAlgebra.involutionFiber K α d c`
is an involution (`g ^ 2 = 1`). -/
theorem involutionFiber_sq_eq_one (K α : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) :
    involutionFiber K α d c ^ 2 = 1 := by
  rw [sq_eq_one_iff h2]
  refine ⟨fun x ↦ ?_, fun x y hxy hdiag ↦ ?_⟩
  · simp only [involutionFiber_apply, involutionFiberFun_self]
    exact signDiag_eq_one_or_neg_one K d x
  · simp only [involutionFiber_apply, involutionFiberFun_self] at hdiag ⊢
    have hd : d x = d y := (signDiag_eq_iff h2 d).mp hdiag
    rw [involutionFiberFun_apply, ite_eq_right hxy.ne, dite_eq_left hxy, dite_eq_left hd]

/-- Explicit bijection between the fiber of involutions in `IncidenceAlgebra K α` with diagonal
signs `d : α → Bool` and arbitrary `K`-valuations on `oppositeSignPairs α d`. -/
noncomputable def involutionFiberEquiv (K α : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) :
    {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = signDiag K d x} ≃
      (oppositeSignPairs α d → K) where
  toFun g p := g.val p.val.1 p.val.2
  invFun c :=
    ⟨involutionFiber K α d c,
      involutionFiber_sq_eq_one K α h2 d c,
      fun x ↦ by simp⟩
  left_inv g := by
    ext x y _
    change involutionFiberFun K α d (fun p ↦ g.val p.val.1 p.val.2) x y = g.val x y
    suffices h : ∀ n : ℕ, ∀ u v : α, #(Icc u v) = n →
        involutionFiberFun K α d (fun p ↦ g.val p.val.1 p.val.2) u v = g.val u v from
      h #(Icc x y) x y rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v hn
      rw [involutionFiberFun_apply]
      split_ifs with huv hlt hd
      · subst huv
        exact (g.property.2 u).symm
      · have hdiag : g.val u u = g.val v v := by
          simp only [g.property.2 u, g.property.2 v, signDiag_apply, hd]
        rw [((sq_eq_one_iff h2 g.val).mp g.property.1).2 u v hlt hdiag, g.property.2 u]
        congr 1
        refine sum_congr rfl fun z hz ↦ ?_
        have hz' := mem_Ioo.mp hz
        have hlt1 : #(Icc u z) < n :=
          hn ▸ card_lt_card (Icc_ssubset_Icc_right (hz'.1.trans hz'.2).le le_rfl hz'.2)
        have hlt2 : #(Icc z v) < n :=
          hn ▸ card_lt_card (Icc_ssubset_Icc_left (hz'.1.trans hz'.2).le hz'.1 le_rfl)
        rw [ih #(Icc u z) hlt1 u z rfl, ih #(Icc z v) hlt2 z v rfl]
      · rfl
      · have hle : ¬ u ≤ v := fun h ↦ (eq_or_lt_of_le h).elim huv hlt
        exact (apply_eq_zero_of_not_le hle g.val).symm
  right_inv c := by
    ext ⟨⟨x, y⟩, hp⟩
    obtain ⟨hxy, hd⟩ := mem_oppositeSignPairs.mp hp
    change involutionFiberFun K α d c x y = c ⟨(x, y), hp⟩
    rw [involutionFiberFun_apply, ite_eq_right hxy.ne, dite_eq_left hxy, dite_eq_right hd]

/-- Definitional forward map of `IncidenceAlgebra.involutionFiberEquiv`. -/
theorem involutionFiberEquiv_def (K α : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool)
    (g : {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = signDiag K d x}) :
    (involutionFiberEquiv K α h2 d g : oppositeSignPairs α d → K) =
      fun p ↦ g.val p.val.1 p.val.2 := rfl

/-- Entrywise evaluation of `IncidenceAlgebra.involutionFiberEquiv`. -/
theorem involutionFiberEquiv_apply (K α : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool)
    (g : {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = signDiag K d x})
    (p : oppositeSignPairs α d) :
    involutionFiberEquiv K α h2 d g p = g.val p.val.1 p.val.2 := rfl

/-- Entrywise evaluation of the inverse of `IncidenceAlgebra.involutionFiberEquiv`. -/
theorem involutionFiberEquiv_symm_apply (K α : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) (c : oppositeSignPairs α d → K) (x y : α) :
    ((involutionFiberEquiv K α h2 d).symm c).val x y = involutionFiberFun K α d c x y := rfl

/-- Decidable equality on `IncidenceAlgebra K α` when `α` is finite and `K` has decidable
equality. -/
@[instance_reducible]
def instIncidenceInvolutionDecidableEq (K α : Type*) [Zero K] [LE α] [Fintype α]
    [DecidableEq K] :
    DecidableEq (IncidenceAlgebra K α) :=
  fun f g ↦ decidable_of_iff (∀ a b, f a b = g a b)
    ⟨fun h ↦ ext fun a b _ ↦ h a b, fun h _ _ ↦ h ▸ rfl⟩

scoped[IncidenceInvolution]
attribute [instance] IncidenceAlgebra.instIncidenceInvolutionDecidableEq

/-- Finiteness of `IncidenceAlgebra K α` over a finite poset `α` and finite type `K`. -/
@[instance_reducible]
def instIncidenceInvolutionFintype (K α : Type*) [Zero K] [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLT α] [Fintype K] [DecidableEq K] :
    Fintype (IncidenceAlgebra K α) :=
  Fintype.ofEquiv {f : α → α → K // ∀ a b, (a < b ∨ a = b) ∨ f a b = 0}
    { toFun := fun f ↦ ⟨f.val, fun a b hab ↦
        (f.property a b).resolve_left (fun h ↦ hab (le_iff_lt_or_eq.mpr h))⟩
      invFun := fun f ↦ ⟨f.toFun, fun a b ↦
        if h : a < b then Or.inl (Or.inl h)
        else if h' : a = b then Or.inl (Or.inr h')
        else Or.inr (f.eq_zero_of_not_le' (fun hab ↦ (le_iff_lt_or_eq.mp hab).elim h h'))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

scoped[IncidenceInvolution]
attribute [instance] IncidenceAlgebra.instIncidenceInvolutionFintype

/-- Exact cardinality of the involution fiber over a Boolean diagonal sign assignment `d`. -/
theorem card_involution_fiber (K α : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (d : α → Bool) :
    Fintype.card {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = signDiag K d x} =
      (Fintype.card K) ^ #(oppositeSignPairs α d) := by
  rw [Fintype.card_congr (involutionFiberEquiv K α h2 d), Fintype.card_fun, Fintype.card_coe]

/-- Total number of involutions in `IncidenceAlgebra K α` for any finite poset `α` and finite
field `K` with `(2 : K) ≠ 0`. -/
theorem card_involution_eq_sum_bool (K α : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] :
    Fintype.card {g : IncidenceAlgebra K α // g ^ 2 = 1} =
      ∑ d : α → Bool, (Fintype.card K) ^ #(oppositeSignPairs α d) := by
  have h1neq : (-1 : K) ≠ 1 := by
    have htwo : (2 : K) = 1 + 1 := (one_add_one_eq_two : (1 : K) + 1 = 2).symm
    intro h
    have h0 : (-1 : K) + 1 = 0 := neg_add_cancel 1
    rw [h] at h0
    exact h2 (htwo ▸ h0)
  let e : {g : IncidenceAlgebra K α // g ^ 2 = 1} ≃
      Σ d : α → Bool, {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = signDiag K d x} :=
    { toFun := fun g ↦
        ⟨fun x ↦ decide (g.val x x = 1),
          ⟨g.val, g.property, fun x ↦ by
            rcases ((sq_eq_one_iff h2 g.val).mp g.property).1 x with hx | hx
            · simp [signDiag_apply, hx]
            · simp [signDiag_apply, hx, h1neq]⟩⟩
      invFun := fun ⟨_, g⟩ ↦ ⟨g.val, g.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨d, g⟩ ↦ by
        have hd : (fun x ↦ decide (g.val x x = 1)) = d := by
          funext x
          rw [g.property.2 x]
          cases h : d x <;> simp [signDiag_apply, h, h1neq]
        refine Sigma.ext hd ?_
        refine (Subtype.heq_iff_coe_eq (fun f ↦ ?_)).mpr rfl
        change (f ^ 2 = 1 ∧ ∀ x, f x x = signDiag K (fun y ↦ decide (g.val y y = 1)) x) ↔
          (f ^ 2 = 1 ∧ ∀ x, f x x = signDiag K d x)
        rw [hd] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine sum_congr rfl fun d _ ↦ card_involution_fiber K α h2 d

end FiberBijection

end IncidenceAlgebra

/-! ### 4. Parity-binomial grouping and Slowik's Theorem -/

namespace Nat

private lemma sum_bool_weight_eq_binomial_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ d : Fin n → Bool, f #(Finset.univ.filter fun i ↦ d i = false)) =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k * f k := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun d ↦ Finset.univ.filter fun i ↦ d i = false
      invFun := fun s i ↦ !(decide (i ∈ s))
      left_inv := fun d ↦ by funext i; cases h : d i <;> simp [h]
      right_inv := fun s ↦ by ext i; simp }
  change (∑ d : Fin n → Bool, f #(e d)) = _
  rw [Fintype.sum_equiv e _ (fun s ↦ f #s) (fun _ ↦ rfl)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ s).trans_eq (Finset.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ #s = k) =
      Finset.powersetCard k Finset.univ := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]),
    Finset.sum_const, smul_eq_mul, hsub, Finset.card_powersetCard, Finset.card_fin]

/-- Parity-binomial grouping identity: summing a cardinality-dependent weight over all Boolean
vectors of length `n` pairs complementary binomial coefficients `(n choose k)` and
`(n choose (n - k))` indexed by `p = |n - 2k|`. -/
theorem sum_bool_weight_eq_parity_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ d : Fin n → Bool, f #(Finset.univ.filter fun i ↦ d i = false)) =
      (if Even n then Nat.choose n (n / 2) * f (n / 2) else 0) +
        ∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ Even (n - p)),
          Nat.choose n ((n - p) / 2) * (f ((n - p) / 2) + f ((n + p) / 2)) := by
  rw [sum_bool_weight_eq_binomial_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k ↦ 2 * k = n)]
  congr 1
  · by_cases hn : Even n
    · obtain ⟨m, rfl⟩ := hn
      have hm2 : (m + m) / 2 = m := by omega
      have hset : (Finset.range (m + m + 1)).filter (fun k ↦ 2 * k = m + m) = {m} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [ite_eq_left ⟨m, rfl⟩, hset, Finset.sum_singleton, hm2]
    · have hset : (Finset.range (n + 1)).filter (fun k ↦ 2 * k = n) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _ hk
        exact hn ⟨k, by omega⟩
      rw [ite_eq_right hn, hset, Finset.sum_empty]
  · rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range (n + 1)).filter (fun k ↦ ¬ 2 * k = n)) (fun k ↦ 2 * k < n)]
    have hlow : ((Finset.range (n + 1)).filter (fun k ↦ ¬ 2 * k = n)).filter (fun k ↦ 2 * k < n) =
        (Finset.range (n + 1)).filter (fun k ↦ 2 * k < n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hhigh :
        ((Finset.range (n + 1)).filter (fun k ↦ ¬ 2 * k = n)).filter (fun k ↦ ¬ 2 * k < n) =
          (Finset.range (n + 1)).filter (fun k ↦ n < 2 * k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hlow, hhigh]
    have hswap : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ n < 2 * k),
        Nat.choose n k * f k =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ 2 * k < n),
          Nat.choose n k * f (n - k) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun m hm ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
        omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨n - m, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hk
        rw [Nat.choose_symm (by omega)]
    rw [hswap, ← Finset.sum_add_distrib]
    have hcomb : ∀ k, Nat.choose n k * f k + Nat.choose n k * f (n - k) =
        Nat.choose n k * (f k + f (n - k)) := fun k ↦ (mul_add _ _ _).symm
    simp_rw [hcomb]
    refine Finset.sum_bij (fun k _ ↦ n - 2 * k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun p hp ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp1, hpn⟩, ⟨m, hm⟩⟩ := hp
      refine ⟨m, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      have h1 : (n - (n - 2 * k)) / 2 = k := by omega
      have h2 : (n + (n - 2 * k)) / 2 = n - k := by omega
      rw [h1, h2]

end Nat

namespace IncidenceAlgebra

/-- On `Fin n`, the number of strictly ordered opposite-sign pairs `(i, j)` for `d : Fin n → Bool`
equals `k * (n - k)`, where `k` is the number of indices `i` with `d i = false`. -/
theorem card_oppositeSignPairs_fin (n : ℕ) (d : Fin n → Bool) :
    #(oppositeSignPairs (Fin n) d) =
      #(Finset.univ.filter fun i ↦ d i = false) *
        (n - #(Finset.univ.filter fun i ↦ d i = false)) := by
  let F := Finset.univ.filter fun i : Fin n ↦ d i = false
  let T := Finset.univ.filter fun i : Fin n ↦ d i = true
  have hFT : F ×ˢ T ≃ oppositeSignPairs (Fin n) d :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        let ha := (mem_filter.mp (mem_product.mp hab).1).2
        let hb := (mem_filter.mp (mem_product.mp hab).2).2
        if h : a < b then
          ⟨(a, b), mem_oppositeSignPairs.mpr ⟨h, by simp [ha, hb]⟩⟩
        else
          have hne : a ≠ b := fun h' ↦ by subst h'; simp [ha] at hb
          ⟨(b, a), mem_oppositeSignPairs.mpr
            ⟨lt_of_le_of_ne (not_lt.mp h) hne.symm, by simp [ha, hb]⟩⟩
      invFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        let h := mem_oppositeSignPairs.mp hij
        if hi : d i = false then
          have hj : d j = true := Bool.eq_true_of_not_eq_false (fun h' ↦ h.2 (hi.trans h'.symm))
          ⟨(i, j), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩,
            mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩
        else
          have hi' : d i = true := Bool.eq_true_of_not_eq_false hi
          have hj : d j = false := Bool.eq_false_of_not_eq_true (fun h' ↦ h.2 (hi'.trans h'.symm))
          ⟨(j, i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩,
            mem_filter.mpr ⟨mem_univ _, hi'⟩⟩⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        have ha : d a = false := (mem_filter.mp (mem_product.mp hab).1).2
        have hb : d b = true := (mem_filter.mp (mem_product.mp hab).2).2
        by_cases hlt : a < b
        · simp [hlt, ha]
        · have hbne : d b ≠ false := by simp [hb]
          simp [hlt, hbne]
      right_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
        have hij' := mem_oppositeSignPairs.mp hij
        by_cases hi : d i = false
        · simp [hi, hij'.1]
        · have hji : ¬ j < i := not_lt_of_gt hij'.1
          simp [hi, hji] }
  have hcard : #F + #T = n := by
    have hpart : F ∪ T = Finset.univ := by
      ext i
      simp [F, T]
    have hdisj : Disjoint F T :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by simp [h1] at h2
    rw [← card_union_of_disjoint hdisj, hpart, card_fin]
  have hT : #T = n - #F := by omega
  rw [← Fintype.card_coe (oppositeSignPairs (Fin n) d), ← Fintype.card_congr hFT,
    Fintype.card_coe, card_product, hT]

end IncidenceAlgebra

namespace Matrix

/-- Decidability of `Matrix.IsUpperTriangular` on finite linearly ordered index types over rings
with decidable equality. -/
@[instance_reducible]
def instDecidablePredIsUpperTriangular {m R : Type*} [Fintype m] [LinearOrder m]
    [Zero R] [DecidableEq R] :
    DecidablePred (fun M : Matrix m m R ↦ M.IsUpperTriangular) :=
  fun M ↦
    @Fintype.decidableForallFintype m (fun i ↦ ∀ j : m, j < i → M i j = 0)
      (fun i ↦ @Fintype.decidableForallFintype m (fun j ↦ j < i → M i j = 0)
        (fun j ↦ inferInstance) ‹Fintype m›)
      ‹Fintype m›

scoped[IncidenceInvolution]
attribute [instance] Matrix.instDecidablePredIsUpperTriangular

/-- Finiteness of `Matrix.upperTriangularSubring n R` over finite `n` and `R`. -/
@[instance_reducible]
def instFintypeUpperTriangularSubring (n R : Type*) [Fintype n] [LinearOrder n] [Ring R]
    [Fintype R] [DecidableEq R] :
    Fintype (upperTriangularSubring n R) :=
  let decMem : DecidablePred (fun M : Matrix n n R ↦ M ∈ upperTriangularSubring n R) :=
    fun M ↦ decidable_of_iff M.IsUpperTriangular mem_upperTriangularSubring.symm
  @Subtype.fintype (Matrix n n R) (fun M ↦ M ∈ upperTriangularSubring n R) decMem inferInstance

scoped[IncidenceInvolution]
attribute [instance] Matrix.instFintypeUpperTriangularSubring

/-- Slowik's closed-form count of involutions (`M ^ 2 = 1`) in the upper-triangular matrix algebra
`T_n(K)` over a finite field `K` of odd characteristic with `#K = q`. -/
def slowikInvolutionCount (n q : ℕ) : ℕ :=
  (if Even n then Nat.choose n (n / 2) else 0) * q ^ (n ^ 2 / 4) +
    2 * ∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ Even (n - p)),
      Nat.choose n ((n - p) / 2) * q ^ ((n ^ 2 - p ^ 2) / 4)

/-- Definitional unfolding of `Matrix.slowikInvolutionCount`. -/
theorem slowikInvolutionCount_def (n q : ℕ) :
    slowikInvolutionCount n q =
      (if Even n then Nat.choose n (n / 2) else 0) * q ^ (n ^ 2 / 4) +
        2 * ∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ Even (n - p)),
          Nat.choose n ((n - p) / 2) * q ^ ((n ^ 2 - p ^ 2) / 4) := rfl

/-- For `n = 0`, `Matrix.slowikInvolutionCount 0 q = 1`. -/
@[simp, grind =]
theorem slowikInvolutionCount_zero (q : ℕ) : slowikInvolutionCount 0 q = 1 := by
  simp [slowikInvolutionCount]

/-- For `n = 1`, `Matrix.slowikInvolutionCount 1 q = 2`. -/
@[simp, grind =]
theorem slowikInvolutionCount_one (q : ℕ) : slowikInvolutionCount 1 q = 2 := by
  have hset : (Finset.Icc 1 1).filter (fun p ↦ Even (1 - p)) = {1} := by decide
  rw [slowikInvolutionCount_def, hset]
  simp

/-- Characterization of involutions (`M ^ 2 = 1`) in `Matrix.upperTriangularSubring (Fin n) K`
over a field `K` with `(2 : K) ≠ 0`. -/
theorem upperTriangular_sq_eq_one_iff {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (M : upperTriangularSubring (Fin n) K) :
    M ^ 2 = 1 ↔
      (∀ i, (M : Matrix (Fin n) (Fin n) K) i i = 1 ∨
        (M : Matrix (Fin n) (Fin n) K) i i = -1) ∧
      ∀ i j, i < j →
        (M : Matrix (Fin n) (Fin n) K) i i = (M : Matrix (Fin n) (Fin n) K) j j →
        (M : Matrix (Fin n) (Fin n) K) i j =
          -(2 * (M : Matrix (Fin n) (Fin n) K) i i)⁻¹ *
            ∑ k ∈ Finset.Ioo i j,
              (M : Matrix (Fin n) (Fin n) K) i k * (M : Matrix (Fin n) (Fin n) K) k j := by
  have hsq : M ^ 2 = 1 ↔ ((IncidenceAlgebra.chainRingEquiv n K).symm M) ^ 2 = 1 := by
    rw [← map_pow, ← map_one (IncidenceAlgebra.chainRingEquiv n K).symm,
      (IncidenceAlgebra.chainRingEquiv n K).symm.injective.eq_iff]
  rw [hsq, IncidenceAlgebra.sq_eq_one_iff h2]
  simp

/-- Characterization of involutions (`M ^ 2 = 1`) among upper-triangular matrices
`M : Matrix (Fin n) (Fin n) K` over a field `K` with `(2 : K) ≠ 0`. -/
theorem isUpperTriangular_sq_eq_one_iff {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin n) (Fin n) K} (hM : M.IsUpperTriangular) :
    M ^ 2 = 1 ↔
      (∀ i, M i i = 1 ∨ M i i = -1) ∧
      ∀ i j, i < j → M i i = M j j →
        M i j = -(2 * M i i)⁻¹ * ∑ k ∈ Finset.Ioo i j, M i k * M k j := by
  have hsub : M ^ 2 = 1 ↔
      (⟨M, mem_upperTriangularSubring.mpr hM⟩ : upperTriangularSubring (Fin n) K) ^ 2 = 1 := by
    rw [Subtype.ext_iff]
    rfl
  rw [hsub]
  exact upperTriangular_sq_eq_one_iff h2 ⟨M, mem_upperTriangularSubring.mpr hM⟩

private lemma even_half_mul_sub (n : ℕ) (hn : Even n) :
    (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  obtain ⟨m, rfl⟩ := hn
  have h1 : (m + m) / 2 = m := by omega
  have h2 : (m + m) ^ 2 = 4 * (m * m) := by ring
  rw [h1, Nat.add_sub_cancel, h2, Nat.mul_div_right _ (by decide)]

private lemma parity_pair_exp_eq (n p : ℕ) (hpn : p ≤ n) (heven : Even (n - p)) :
    ((n - p) / 2) * (n - (n - p) / 2) = (n ^ 2 - p ^ 2) / 4 ∧
      ((n + p) / 2) * (n - (n + p) / 2) = (n ^ 2 - p ^ 2) / 4 := by
  obtain ⟨m, hm⟩ := heven
  have hn : n = p + 2 * m := by omega
  have h1 : (n - p) / 2 = m := by omega
  have h2 : (n + p) / 2 = p + m := by omega
  have h3 : n ^ 2 - p ^ 2 = 4 * (m * (p + m)) := by
    rw [hn]
    ring_nf
    omega
  rw [h1, h2, h3, Nat.mul_div_right _ (by decide)]
  refine ⟨by congr 1; omega, by rw [Nat.mul_comm]; congr 1; omega⟩

/-- **Slowik's Theorem for `T_n(K)`**: over any finite field `K` with `(2 : K) ≠ 0`, the number of
involutions (`M ^ 2 = 1`) in `Matrix.upperTriangularSubring (Fin n) K` equals
`Matrix.slowikInvolutionCount n (Fintype.card K)`. -/
theorem card_upperTriangular_sq_eq_one (n : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    Fintype.card {M : upperTriangularSubring (Fin n) K // M ^ 2 = 1} =
      slowikInvolutionCount n (Fintype.card K) := by
  let q := Fintype.card K
  let e : {g : IncidenceAlgebra K (Fin n) // g ^ 2 = 1} ≃
      {M : upperTriangularSubring (Fin n) K // M ^ 2 = 1} :=
    { toFun := fun g ↦ ⟨IncidenceAlgebra.chainRingEquiv n K g.val, by
        rw [← map_pow, g.property, map_one]⟩
      invFun := fun M ↦ ⟨(IncidenceAlgebra.chainRingEquiv n K).symm M.val, by
        rw [← map_pow, M.property, map_one]⟩
      left_inv := fun g ↦ Subtype.ext ((IncidenceAlgebra.chainRingEquiv n K).symm_apply_apply g.val)
      right_inv := fun M ↦
        Subtype.ext ((IncidenceAlgebra.chainRingEquiv n K).apply_symm_apply M.val) }
  rw [← Fintype.card_congr e, IncidenceAlgebra.card_involution_eq_sum_bool K (Fin n) h2]
  simp_rw [IncidenceAlgebra.card_oppositeSignPairs_fin]
  rw [Nat.sum_bool_weight_eq_parity_sum n (fun k ↦ q ^ (k * (n - k))), slowikInvolutionCount_def]
  congr 1
  · by_cases hn : Even n
    · rw [ite_eq_left hn, ite_eq_left hn, even_half_mul_sub n hn]
    · rw [ite_eq_right hn, ite_eq_right hn, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpIcc, heven⟩ := Finset.mem_filter.mp hp
    have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
    obtain ⟨hexp1, hexp2⟩ := parity_pair_exp_eq n p hpn heven
    rw [hexp1, hexp2]
    ring

/-- Finiteness of `TauCeti.upperTriangularGroup m R` over finite `m` and commutative `R`. -/
@[instance_reducible]
def instFintypeUpperTriangularGroup (m R : Type*) [Fintype m] [LinearOrder m] [CommRing R]
    [Fintype R] [DecidableEq R] :
    Fintype (TauCeti.upperTriangularGroup m R) :=
  let decMem : DecidablePred (fun g : GL m R ↦ g ∈ TauCeti.upperTriangularGroup m R) := fun g ↦
    decidable_of_iff (g : Matrix m m R).IsUpperTriangular
      TauCeti.UpperTriangularGroup.mem_iff.symm
  @Subtype.fintype (GL m R) (fun g ↦ g ∈ TauCeti.upperTriangularGroup m R) decMem inferInstance

scoped[IncidenceInvolution]
attribute [instance] Matrix.instFintypeUpperTriangularGroup

/-- **Slowik's Theorem for `B_n(K)`**: over any finite field `K` with `(2 : K) ≠ 0`, the number of
involutions (`g ^ 2 = 1`) in `TauCeti.upperTriangularGroup (Fin n) K` equals
`Matrix.slowikInvolutionCount n (Fintype.card K)`. -/
theorem card_upperTriangularGroup_sq_eq_one (n : ℕ) (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    Fintype.card {g : TauCeti.upperTriangularGroup (Fin n) K // g ^ 2 = 1} =
      slowikInvolutionCount n (Fintype.card K) := by
  let e : {g : IncidenceAlgebra K (Fin n) // g ^ 2 = 1} ≃
      {g : TauCeti.upperTriangularGroup (Fin n) K // g ^ 2 = 1} :=
    { toFun := fun g ↦
        ⟨IncidenceAlgebra.chainUnitsMulEquiv n K
          ⟨g.val, g.val, by rw [← sq, g.property], by rw [← sq, g.property]⟩,
          by
            rw [← map_pow]
            apply (IncidenceAlgebra.chainUnitsMulEquiv n K).map_eq_one_iff.mpr
            ext1
            exact g.property⟩
      invFun := fun g ↦
        ⟨((IncidenceAlgebra.chainUnitsMulEquiv n K).symm g.val : IncidenceAlgebra K (Fin n)),
          by
            have h := congrArg Units.val
              (congrArg (IncidenceAlgebra.chainUnitsMulEquiv n K).symm g.property)
            simpa using h⟩
      left_inv := fun g ↦ by
        ext1
        exact congrArg Units.val
          ((IncidenceAlgebra.chainUnitsMulEquiv n K).symm_apply_apply
            ⟨g.val, g.val, by rw [← sq, g.property], by rw [← sq, g.property]⟩)
      right_inv := fun g ↦ by
        apply Subtype.ext
        apply Subtype.ext
        apply Units.ext
        rfl }
  rw [← Fintype.card_congr e]
  let e' : {g : IncidenceAlgebra K (Fin n) // g ^ 2 = 1} ≃
      {M : upperTriangularSubring (Fin n) K // M ^ 2 = 1} :=
    { toFun := fun g ↦ ⟨IncidenceAlgebra.chainRingEquiv n K g.val, by rw [← map_pow, g.property,
        map_one]⟩
      invFun := fun M ↦ ⟨(IncidenceAlgebra.chainRingEquiv n K).symm M.val, by
        rw [← map_pow, M.property, map_one]⟩
      left_inv := fun g ↦ Subtype.ext ((IncidenceAlgebra.chainRingEquiv n K).symm_apply_apply g.val)
      right_inv := fun M ↦
        Subtype.ext ((IncidenceAlgebra.chainRingEquiv n K).apply_symm_apply M.val) }
  rw [Fintype.card_congr e']
  exact card_upperTriangular_sq_eq_one n K h2

end Matrix

/-! ### 5. Concrete non-vacuity witnesses -/

namespace Matrix

/-- Slowik involution count for `n = 2` over `𝔽_3` (`q = 3`) is `8`. -/
theorem slowikInvolutionCount_two_three : slowikInvolutionCount 2 3 = 8 := by decide

/-- Slowik involution count for `n = 3` over `𝔽_3` (`q = 3`) is `56`. -/
theorem slowikInvolutionCount_three_three : slowikInvolutionCount 3 3 = 56 := by decide

/-- Exact involution count `8` in `T_2(𝔽_3)`. -/
theorem card_upperTriangular_sq_eq_one_two_zmod3 :
    Fintype.card {M : upperTriangularSubring (Fin 2) (ZMod 3) // M ^ 2 = 1} = 8 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_upperTriangular_sq_eq_one 2 (ZMod 3) h2, ZMod.card 3]
  exact slowikInvolutionCount_two_three

/-- Exact involution count `56` in `T_3(𝔽_3)`. -/
theorem card_upperTriangular_sq_eq_one_three_zmod3 :
    Fintype.card {M : upperTriangularSubring (Fin 3) (ZMod 3) // M ^ 2 = 1} = 56 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_upperTriangular_sq_eq_one 3 (ZMod 3) h2, ZMod.card 3]
  exact slowikInvolutionCount_three_three

/-- Explicit non-diagonal upper-triangular involution in `T_3(𝔽_3)` with nonzero `(0, 2)` entry
despite equal `(0, 0)` and `(2, 2)` diagonal entries (`1`), witnessing the non-trivial interval
recurrence over `Finset.Ioo 0 2 = {1}`. -/
theorem exists_nonDiag_upperTriangular_sq_eq_one_three_zmod3 :
    ∃ M : upperTriangularSubring (Fin 3) (ZMod 3),
      M ^ 2 = 1 ∧ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 2 ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = j then (if i = 1 then 2 else 1) else if i < j then 1 else 0
  have hA : A.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp only [A, Matrix.of_apply, ite_eq_right hji.ne', ite_eq_right (not_lt_of_gt hji)]
  have hsq : A ^ 2 = 1 := by decide
  have h02 : A 0 2 ≠ 0 := by decide
  exact ⟨⟨A, mem_upperTriangularSubring.mpr hA⟩, Subtype.ext hsq, h02⟩

/-- Exact involution count `8` in `B_2(𝔽_3)`. -/
theorem card_upperTriangularGroup_sq_eq_one_two_zmod3 :
    Fintype.card {g : TauCeti.upperTriangularGroup (Fin 2) (ZMod 3) // g ^ 2 = 1} = 8 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_upperTriangularGroup_sq_eq_one 2 (ZMod 3) h2, ZMod.card 3]
  exact slowikInvolutionCount_two_three

/-- Exact involution count `56` in `B_3(𝔽_3)`. -/
theorem card_upperTriangularGroup_sq_eq_one_three_zmod3 :
    Fintype.card {g : TauCeti.upperTriangularGroup (Fin 3) (ZMod 3) // g ^ 2 = 1} = 56 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_upperTriangularGroup_sq_eq_one 3 (ZMod 3) h2, ZMod.card 3]
  exact slowikInvolutionCount_three_three

end Matrix

namespace IncidenceAlgebra

/-- Exact involution count `416` for the incidence algebra of the four-element Boolean diamond
poset `Finset (Fin 2)` over `𝔽_3`, witnessing `IncidenceAlgebra.card_involution_eq_sum_bool` on a
non-chain poset. -/
theorem card_involution_diamond_zmod3 :
    Fintype.card {g : IncidenceAlgebra (ZMod 3) (Finset (Fin 2)) // g ^ 2 = 1} = 416 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_involution_eq_sum_bool (ZMod 3) (Finset (Fin 2)) h2, ZMod.card 3]
  decide

end IncidenceAlgebra
