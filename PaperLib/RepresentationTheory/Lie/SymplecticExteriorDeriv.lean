module

public import PaperLib.RepresentationTheory.Lie.SymplecticContraction
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.OfEnd

import Mathlib.Algebra.Lie.Matrix
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior Algebra Symplectic Derivations and Bivector-Center Action

This module develops matrix-unit derivations on `ExteriorAlgebra R (stdSpace n R)`, the action of
`LieAlgebra.Symplectic.sp (Fin n) R` in the lexicographic exterior-algebra monomial basis via
`ExteriorAlgebra.derivationOfEnd`, the central symplectic pair elements `pairCenter`, and the
combinatorial Lefschetz-exchange identity used to classify highest weight vectors in symplectic
contraction kernels.

## Main declarations

* `LieAlgebra.Symplectic.lexBasis`, `LieAlgebra.Symplectic.extBasis`,
  `LieAlgebra.Symplectic.repr_extBasis_eq_zero_of_card_ne`: lexicographic basis of `stdSpace n R`
  and the induced monomial basis of `ExteriorAlgebra R (stdSpace n R)`.
* `LieAlgebra.Symplectic.unitExtDeriv`, `LieAlgebra.Symplectic.derivationOfEnd_single_mulVecLin`,
  `LieAlgebra.Symplectic.unitExtDeriv_offDiag_extBasis`,
  `LieAlgebra.Symplectic.unitExtDeriv_diag_extBasis`,
  `LieAlgebra.Symplectic.repr_unitExtDeriv_offDiag`: elementary matrix-unit derivations on
  `ExteriorAlgebra R (stdSpace n R)` matching `ExteriorAlgebra.derivationOfEnd` on matrix units,
  together with explicit matrix-entry basis actions.
* `LieAlgebra.Symplectic.pairCenter`, `LieAlgebra.Symplectic.setAB`,
  `LieAlgebra.Symplectic.pureLeftWedge`, `LieAlgebra.Symplectic.lefschetzMap_pow_pureLeftWedge`,
  `LieAlgebra.Symplectic.extAlgContract_pureLeftWedge`,
  `LieAlgebra.Symplectic.coeff_pairCenter_eq_const_exchange`: central pair elements
  `e_{inl i} ∧ e_{inr i}`, isotropic-plus-paired index sets `setAB`, and constant-coefficient
  propagation under annihilation by `X_{ε_a + ε_b}`.

## References

* Vyacheslav Futorny, Santanu Tantubay, *Representations of Hamiltonian Lie algebras*,
  arXiv:2503.00749 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix LieAlgebra LieModule Module

namespace LieAlgebra.Symplectic

open scoped LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## 1. Lexicographic Exterior Basis and Matrix Derivations -/

section ExteriorDerivations

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The lexicographically ordered standard basis of `stdSpace n R` (`Fin n ⊕ₗ Fin n`). -/
noncomputable def lexBasis : Module.Basis (Fin n ⊕ₗ Fin n) R (stdSpace n R) :=
  (Pi.basisFun R (Fin n ⊕ Fin n)).reindex toLex

@[simp]
theorem lexBasis_apply (p : Fin n ⊕ Fin n) :
    lexBasis n R (toLex p) = Pi.single p 1 := by
  simp [lexBasis]

theorem lexBasis_coord (p : Fin n ⊕ Fin n) :
    (lexBasis n R).coord (toLex p) = (Pi.basisFun R (Fin n ⊕ Fin n)).coord p := by
  ext v; simp [lexBasis]

/-- The ordered monomial basis of `ExteriorAlgebra R (stdSpace n R)` induced by `lexBasis n R`. -/
noncomputable abbrev extBasis :
    Module.Basis (Finset (Fin n ⊕ₗ Fin n)) R (ExteriorAlgebra R (stdSpace n R)) :=
  (lexBasis n R).ExteriorAlgebra

/-- Any degree-`k` exterior-power element has vanishing `extBasis` coefficient on subsets of
cardinality different from `k`. -/
theorem repr_extBasis_eq_zero_of_card_ne {k : ℕ} (y : ⋀[R]^k (stdSpace n R))
    {S : Finset (Fin n ⊕ₗ Fin n)} (hcard : S.card ≠ k) :
    (extBasis n R).repr (y : ExteriorAlgebra R (stdSpace n R)) S = 0 := by
  rw [← Basis.coord_apply]
  have hy := ((lexBasis n R).exteriorPower k).sum_repr y
  have hcoe :=
    congrArg (fun z : ⋀[R]^k (stdSpace n R) ↦ (z : ExteriorAlgebra R (stdSpace n R))) hy
  rw [Submodule.coe_sum] at hcoe
  simp_rw [Submodule.coe_smul_of_tower, ← ExteriorAlgebra.basis_eq_coe_basis] at hcoe
  rw [← hcoe, map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hne : S ≠ t.val := fun heq ↦ hcard (heq ▸ t.prop)
  rw [map_smul, Basis.coord_apply, extBasis, Basis.repr_self, Finsupp.single_eq_of_ne hne,
    smul_zero]

/-- Elementary degree-zero derivation `e_p ∧ ι_q^*` on `ExteriorAlgebra R (stdSpace n R)`
corresponding to the matrix unit `E_{p, q}`. -/
noncomputable def unitExtDeriv (p q : Fin n ⊕ Fin n) :
    Module.End R (ExteriorAlgebra R (stdSpace n R)) :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single p 1)) ∘ₗ
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
      ((Pi.basisFun R (Fin n ⊕ Fin n)).coord q)

theorem unitExtDeriv_apply (p q : Fin n ⊕ Fin n) (z : ExteriorAlgebra R (stdSpace n R)) :
    unitExtDeriv n R p q z =
      ExteriorAlgebra.ι R (Pi.single p 1) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
          ((Pi.basisFun R (Fin n ⊕ Fin n)).coord q) z := by
  rfl

@[simp]
theorem unitExtDeriv_one (p q : Fin n ⊕ Fin n) : unitExtDeriv n R p q 1 = 0 := by
  rw [unitExtDeriv_apply, CliffordAlgebra.contractLeft_one, mul_zero]

@[simp]
theorem unitExtDeriv_ι (p q : Fin n ⊕ Fin n) (v : stdSpace n R) :
    unitExtDeriv n R p q (ExteriorAlgebra.ι R v) = v q • ExteriorAlgebra.ι R (Pi.single p 1) := by
  have hι : ExteriorAlgebra.ι R v = CliffordAlgebra.ι (0 : QuadraticForm R (stdSpace n R)) v := rfl
  rw [unitExtDeriv_apply, hι, CliffordAlgebra.contractLeft_ι, ← Algebra.commutes,
    ← Algebra.smul_def]
  simp

theorem unitExtDeriv_mul (p q : Fin n ⊕ Fin n) (x y : ExteriorAlgebra R (stdSpace n R)) :
    unitExtDeriv n R p q (x * y) =
      unitExtDeriv n R p q x * y + x * unitExtDeriv n R p q y := by
  rw [unitExtDeriv_apply, unitExtDeriv_apply, unitExtDeriv_apply,
    CliffordAlgebra.contractLeft_mul, mul_add, ← mul_assoc, ← mul_assoc]
  congr 1
  have h := ExteriorAlgebra.ι_mul_eq_involute_mul (Pi.single p (1 : R))
    (CliffordAlgebra.involute (Q := (0 : QuadraticForm R (stdSpace n R))) x)
  rw [CliffordAlgebra.involute_involute] at h
  rw [h, mul_assoc]

/-- On a matrix unit `E_{p, q}`, `ExteriorAlgebra.derivationOfEnd` agrees with `unitExtDeriv`. -/
@[simp]
theorem derivationOfEnd_single_mulVecLin (p q : Fin n ⊕ Fin n) :
    (ExteriorAlgebra.derivationOfEnd R (stdSpace n R)
        (Matrix.single p q (1 : R)).mulVecLin :
      Module.End R (ExteriorAlgebra R (stdSpace n R))) = unitExtDeriv n R p q := by
  have h :
      (⟨unitExtDeriv n R p q,
          TauCeti.mem_derivationLieAlgebra.mpr (unitExtDeriv_mul n R p q)⟩ :
        TauCeti.derivationLieAlgebra R (ExteriorAlgebra R (stdSpace n R))) =
        ExteriorAlgebra.derivationOfEnd R (stdSpace n R)
          (Matrix.single p q (1 : R)).mulVecLin := by
    apply ExteriorAlgebra.eq_derivationOfEnd
    intro v
    change unitExtDeriv n R p q (ExteriorAlgebra.ι R v) =
      ExteriorAlgebra.ι R ((Matrix.single p q (1 : R)).mulVecLin v)
    rw [unitExtDeriv_ι, ← map_smul]
    congr 1
    ext r
    by_cases hrp : r = p
    · subst hrp
      simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · simp [Matrix.mulVec, dotProduct, hrp, Ne.symm hrp]
  exact (congrArg Subtype.val h).symm

/-- Action of a diagonal matrix unit derivation `unitExtDeriv n R p p` on an exterior basis
monomial `extBasis n R S`. -/
theorem unitExtDeriv_diag_extBasis (p : Fin n ⊕ Fin n) (S : Finset (Fin n ⊕ₗ Fin n)) :
    unitExtDeriv n R p p (extBasis n R S) = if toLex p ∈ S then extBasis n R S else 0 := by
  rw [unitExtDeriv_apply, ← lexBasis_apply, ← lexBasis_coord]
  exact TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis (lexBasis n R) (toLex p) S

/-- Action of an off-diagonal matrix unit derivation `unitExtDeriv n R p q` (`p ≠ q`) on an
exterior basis monomial `extBasis n R S`. -/
theorem unitExtDeriv_offDiag_extBasis {p q : Fin n ⊕ Fin n} (hpq : p ≠ q)
    (S : Finset (Fin n ⊕ₗ Fin n)) :
    unitExtDeriv n R p q (extBasis n R S) =
      if toLex q ∈ S ∧ toLex p ∉ S then
        (TauCeti.ExteriorAlgebra.basisEraseSign (toLex q) S *
          TauCeti.ExteriorAlgebra.basisEraseSign (toLex p)
            (insert (toLex p) (S.erase (toLex q)))) •
          extBasis n R (insert (toLex p) (S.erase (toLex q)))
      else 0 := by
  rw [unitExtDeriv_apply, ← lexBasis_apply n R p, ← lexBasis_coord n R q]
  by_cases hq : toLex q ∈ S
  · by_cases hp : toLex p ∈ S
    · rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
      simp only [hq, ↓reduceIte]
      rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
      simp [hp, toLex.injective.ne hpq]
    · rw [TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis_of_not_mem_of_mem
        (lexBasis n R) (toLex p) (toLex q) S hp hq]
      simp only [hq, hp, not_false_eq_true, and_self, ↓reduceIte]
      rfl
  · rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
    simp only [hq, ↓reduceIte, mul_zero, false_and]

/-- Coordinate extraction in `extBasis n R` after applying an off-diagonal unit derivation
`unitExtDeriv n R p q` (`p ≠ q`). -/
theorem repr_unitExtDeriv_offDiag {p q : Fin n ⊕ Fin n} (hpq : p ≠ q)
    (z : ExteriorAlgebra R (stdSpace n R)) {S : Finset (Fin n ⊕ₗ Fin n)}
    (hq : toLex q ∈ S) (hp : toLex p ∉ S) :
    (extBasis n R).repr (unitExtDeriv n R p q z) (insert (toLex p) (S.erase (toLex q))) =
      (TauCeti.ExteriorAlgebra.basisEraseSign (toLex q) S *
        TauCeti.ExteriorAlgebra.basisEraseSign (toLex p) (insert (toLex p) (S.erase (toLex q)))) •
        (extBasis n R).repr z S := by
  let T := insert (toLex p) (S.erase (toLex q))
  rw [← Basis.coord_apply]
  conv_lhs => rw [← (extBasis n R).sum_repr z]
  rw [map_sum, map_sum, Fintype.sum_eq_single S]
  · rw [map_smul, unitExtDeriv_offDiag_extBasis n R hpq S]
    split_ifs with hcond
    · rw [Units.smul_def, map_smul, map_zsmul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same, zsmul_one, smul_eq_mul, Units.smul_def, zsmul_eq_mul, mul_comm]
    · exact absurd ⟨hq, hp⟩ hcond
  · intro S' hS'
    rw [map_smul, unitExtDeriv_offDiag_extBasis n R hpq S']
    split_ifs with hcond
    · have hne : T ≠ insert (toLex p) (S'.erase (toLex q)) := by
        intro heq; apply hS'; ext x
        by_cases hxp : x = toLex p
        · rw [hxp]; exact iff_of_false hcond.2 hp
        · by_cases hxq : x = toLex q
          · rw [hxq]; exact iff_of_true hcond.1 hq
          · simpa [T, hxp, hxq] using Finset.ext_iff.mp heq.symm x
      rw [Units.smul_def, map_smul, map_zsmul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne hne, smul_zero, smul_zero]
    · simp

theorem rootVecPosSum_eq_sum_unitExtDeriv (a b : Fin n) :
    (ExteriorAlgebra.derivationOfEnd R (stdSpace n R)
        (rootVecPosSum n R a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).mulVecLin :
      Module.End R (ExteriorAlgebra R (stdSpace n R))) =
      unitExtDeriv n R (.inl a) (.inr b) + unitExtDeriv n R (.inl b) (.inr a) := by
  rw [val_rootVecPosSum, Matrix.mulVecLin_add, map_add, AddMemClass.coe_add,
    derivationOfEnd_single_mulVecLin, derivationOfEnd_single_mulVecLin]

theorem rootVecPosLong_eq_unitExtDeriv (b : Fin n) :
    (ExteriorAlgebra.derivationOfEnd R (stdSpace n R)
        (rootVecPosLong n R b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).mulVecLin :
      Module.End R (ExteriorAlgebra R (stdSpace n R))) =
      unitExtDeriv n R (.inl b) (.inr b) := by
  rw [val_rootVecPosLong, derivationOfEnd_single_mulVecLin]

/-- Diagonal Cartan generator action on an exterior monomial basis element. -/
theorem cartanGenDiag_action_extBasis (m : Fin n) (S : Finset (Fin n ⊕ₗ Fin n)) :
    (ExteriorAlgebra.derivationOfEnd R (stdSpace n R)
        ((cartanGenDiag n R m : sp (Fin n) R) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).mulVecLin :
      Module.End R (ExteriorAlgebra R (stdSpace n R))) (extBasis n R S) =
    ((if toLex (Sum.inl m) ∈ S then (1 : R) else 0) -
      if toLex (Sum.inr m) ∈ S then (1 : R) else 0) • extBasis n R S := by
  have hsub (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
      (A - B).mulVecLin = A.mulVecLin - B.mulVecLin :=
    map_sub (Matrix.mulVecBilin R R) A B
  rw [coe_cartanGenDiag, val_cartanGen, hsub, map_sub,
    AddSubgroupClass.coe_sub, LinearMap.sub_apply, derivationOfEnd_single_mulVecLin,
    derivationOfEnd_single_mulVecLin, unitExtDeriv_diag_extBasis, unitExtDeriv_diag_extBasis]
  by_cases h1 : toLex (Sum.inl m) ∈ S <;> by_cases h2 : toLex (Sum.inr m) ∈ S <;>
    simp [h1, h2]

end ExteriorDerivations

/-! ## 2. Central Symplectic Pair Elements and Lefschetz Exchange -/

section PairCenterAndExchange

variable (n : ℕ) (R : Type*) [CommRing R]

private lemma pow_sum_eq_factorial_smul_powersetCard {S α : Type*} [CommRing S]
    (T : Finset α) (f : α → S) (hsq : ∀ i ∈ T, f i * f i = 0) :
    ∀ r : ℕ, (∑ i ∈ T, f i) ^ r = r.factorial • ∑ B ∈ T.powersetCard r, ∏ b ∈ B, f b := by
  classical
  induction T using Finset.induction with
  | empty =>
    intro r; rcases r with _ | r
    · simp
    · have hempty : Finset.powersetCard (r + 1) (∅ : Finset α) = ∅ := by
        ext B
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; simp
      simp [hempty, zero_pow (Nat.succ_ne_zero r)]
  | insert a T ha ih =>
    intro r; rcases r with _ | r
    · simp
    · have ha0 : f a * f a = 0 := hsq a (Finset.mem_insert_self a T)
      have hT : ∀ i ∈ T, f i * f i = 0 := fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
      have hhigh :
          ∑ k ∈ Finset.range r, f a ^ (k + 1 + 1) * (∑ x ∈ T, f x) ^ (r + 1 - (k + 1 + 1)) *
            ((r + 1).choose (k + 1 + 1) : S) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [pow_succ, pow_succ, mul_assoc (f a ^ k), ha0, mul_zero, zero_mul, zero_mul]
      rw [hhigh, zero_add]
      simp only [zero_add, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, pow_zero,
        one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [ih hT r, ih hT (r + 1), Finset.powersetCard_succ_insert ha r]
      have hdisj :
          Disjoint (T.powersetCard (r + 1)) (Finset.image (insert a) (T.powersetCard r)) := by
        rw [Finset.disjoint_left]; intro B hB1 hB2
        obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB2
        exact ha ((Finset.mem_powersetCard.mp hB1).1 (Finset.mem_insert_self a B'))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · simp only [Nat.cast_add, Nat.cast_one]
        have hprod : ∀ B ∈ T.powersetCard r,
            ∏ b ∈ insert a B, f b = f a * ∏ b ∈ B, f b := fun B hB ↦
          Finset.prod_insert (fun haB ↦ ha ((Finset.mem_powersetCard.mp hB).1 haB))
        have hterm1 :
            f a * (r.factorial • ∑ B ∈ T.powersetCard r, ∏ b ∈ B, f b) * ((r : S) + 1) =
              (r + 1).factorial • ∑ B ∈ T.powersetCard r, ∏ b ∈ insert a B, f b := by
          rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, mul_smul_comm,
            ← Nat.cast_smul_eq_nsmul S, ← Nat.cast_smul_eq_nsmul S, Nat.factorial_succ]
          set u := ∑ B ∈ T.powersetCard r, ∏ b ∈ B, f b
          rw [Algebra.smul_def, Algebra.smul_def]; push_cast; ring
        rw [hterm1, smul_add, add_comm]
      · intro B₁ hB₁ B₂ hB₂ heq
        have ha₁ : a ∉ B₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hB₁).1 h)
        have ha₂ : a ∉ B₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hB₂).1 h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun C : Finset α ↦ C.erase a) heq

private lemma ι_mul_ι_eq_neg_swap (u v : stdSpace n R) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (u + v)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The central degree-two symplectic pair element `e_{inl i} ∧ e_{inr i}` in
`ExteriorAlgebra R (stdSpace n R)`. -/
noncomputable def pairCenter (i : Fin n) :
    Subalgebra.center R (ExteriorAlgebra R (stdSpace n R)) :=
  ⟨ExteriorAlgebra.ι R (Pi.single (.inl i) 1) * ExteriorAlgebra.ι R (Pi.single (.inr i) 1),
    TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even
      (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _) even_two⟩

@[simp]
theorem coe_pairCenter (i : Fin n) :
    (pairCenter n R i : ExteriorAlgebra R (stdSpace n R)) =
      ExteriorAlgebra.ι R (Pi.single (.inl i) 1) * ExteriorAlgebra.ι R (Pi.single (.inr i) 1) := by
  rfl

@[simp]
theorem pairCenter_mul_self (i : Fin n) :
    pairCenter n R i * pairCenter n R i = 0 := by
  apply Subtype.ext
  let e₁ : stdSpace n R := Pi.single (Sum.inl i) 1
  let e₂ : stdSpace n R := Pi.single (Sum.inr i) 1
  change (ExteriorAlgebra.ι R e₁ * ExteriorAlgebra.ι R e₂) *
    (ExteriorAlgebra.ι R e₁ * ExteriorAlgebra.ι R e₂) = 0
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R e₂), ι_mul_ι_eq_neg_swap n R e₂ e₁,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul,
    neg_zero]

/-- Monomial index set `ι₁(A ∪ B) ∪ ι₂(B)` in `Fin n ⊕ₗ Fin n` associated to an unmatched set `A`
and a symplectic-pair set `B`. -/
def setAB (A B : Finset (Fin n)) : Finset (Fin n ⊕ₗ Fin n) :=
  (A ∪ B).image (fun m ↦ toLex (Sum.inl m)) ∪ B.image (fun m ↦ toLex (Sum.inr m))

@[simp]
theorem mem_setAB_inl {A B : Finset (Fin n)} {m : Fin n} :
    toLex (Sum.inl m) ∈ setAB n A B ↔ m ∈ A ∨ m ∈ B := by
  simp [setAB]

@[simp]
theorem mem_setAB_inr {A B : Finset (Fin n)} {m : Fin n} :
    toLex (Sum.inr m) ∈ setAB n A B ↔ m ∈ B := by
  simp [setAB]

theorem setAB_inj_right {A B₁ B₂ : Finset (Fin n)} :
    setAB n A B₁ = setAB n A B₂ ↔ B₁ = B₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext m; simpa [mem_setAB_inr] using Finset.ext_iff.mp h (toLex (Sum.inr m))

theorem card_setAB {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (setAB n A B).card = A.card + 2 * B.card := by
  have hdisj :
      Disjoint ((A ∪ B).image (fun m ↦ toLex (Sum.inl m : Fin n ⊕ Fin n)))
        (B.image (fun m ↦ toLex (Sum.inr m : Fin n ⊕ Fin n))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hx2
    exact absurd (toLex.injective hab) (by simp)
  rw [setAB, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (toLex.injective h)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (toLex.injective h)),
    Finset.card_union_of_disjoint hAB]
  omega

theorem setAB_insert_right {A B : Finset (Fin n)} (b : Fin n) :
    setAB n A (insert b B) =
      insert (toLex (Sum.inl b)) (insert (toLex (Sum.inr b)) (setAB n A B)) := by
  ext x; obtain ⟨p, rfl⟩ := toLex.surjective x
  rcases p with m | m
  · simp only [Finset.mem_insert, toLex.injective.eq_iff, Sum.inl.injEq, reduceCtorEq, false_or,
      mem_setAB_inl]; tauto
  · simp [mem_setAB_inr]

/-- Ordered pure left basis wedge `extBasis n R (setAB n A ∅)` over indices `A`. -/
noncomputable def pureLeftWedge (A : Finset (Fin n)) :
    ExteriorAlgebra R (stdSpace n R) :=
  extBasis n R (setAB n A ∅)

theorem pureLeftWedge_def (A : Finset (Fin n)) :
    pureLeftWedge n R A = extBasis n R (setAB n A ∅) := by
  rfl

theorem pureLeftWedge_mem_exteriorPower (A : Finset (Fin n)) :
    pureLeftWedge n R A ∈ ⋀[R]^A.card (stdSpace n R) := by
  have hcard : (setAB n A ∅).card = A.card := by
    simpa using card_setAB n (Finset.disjoint_empty_right A)
  rw [pureLeftWedge, extBasis]
  have h := ExteriorAlgebra.basis_eq_coe_basis (lexBasis n R)
    (⟨setAB n A ∅, hcard⟩ : Set.powersetCard (Fin n ⊕ₗ Fin n) A.card)
  change (lexBasis n R).ExteriorAlgebra (setAB n A ∅) ∈ _
  rw [h]; exact ((lexBasis n R).exteriorPower A.card ⟨setAB n A ∅, hcard⟩).property

/-- Multiplying `pureLeftWedge n R A` by `∏ b ∈ B, pairCenter n R b` (with `Disjoint A B`)
recovers `extBasis n R (setAB n A B)` up to a sign unit `u : ℤˣ`. -/
theorem prod_pairCenter_mul_pureLeftWedge {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    ∃ u : ℤˣ,
      (((∏ b ∈ B, pairCenter n R b : Subalgebra.center R (ExteriorAlgebra R (stdSpace n R))) :
          ExteriorAlgebra R (stdSpace n R)) *
        pureLeftWedge n R A) = u • extBasis n R (setAB n A B) := by
  induction B using Finset.induction with
  | empty => exact ⟨1, by simp [pureLeftWedge]⟩
  | insert b B hb ih =>
    have hbA : b ∉ A := Finset.disjoint_right.mp hAB (Finset.mem_insert_self b B)
    obtain ⟨u, hu⟩ := ih (hAB.mono_right (Finset.subset_insert b B))
    have hinr : toLex (Sum.inr b) ∉ setAB n A B := by simp [mem_setAB_inr, hb]
    rw [Finset.prod_insert hb, Subalgebra.coe_mul, mul_assoc, hu, coe_pairCenter, mul_assoc,
      ← lexBasis_apply n R (.inr b), ← lexBasis_apply n R (.inl b), mul_smul_comm]
    rw [TauCeti.ExteriorAlgebra.ι_mul_basis]
    simp only [hinr, ↓reduceIte]
    rw [mul_smul_comm, mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
    simp only [Finset.mem_insert, mem_setAB_inl, toLex.injective.eq_iff, reduceCtorEq, hbA, hb,
      or_self, ↓reduceIte]
    rw [smul_smul, smul_smul]
    refine ⟨_, congrArg (_ • extBasis n R ·) (Finset.ext fun x ↦ ?_)⟩
    obtain ⟨p, rfl⟩ := toLex.surjective x
    rcases p with m | m
    · simp only [Finset.mem_insert, toLex.injective.eq_iff, Sum.inl.injEq, reduceCtorEq, false_or,
        mem_setAB_inl]
      tauto
    · simp [mem_setAB_inr]

theorem pairCenter_mul_pureLeftWedge_of_mem {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    (pairCenter n R a : ExteriorAlgebra R (stdSpace n R)) * pureLeftWedge n R A = 0 := by
  have hinr : toLex (Sum.inr a) ∉ setAB n A ∅ := by simp [mem_setAB_inr]
  rw [coe_pairCenter, pureLeftWedge, mul_assoc, ← lexBasis_apply n R (.inr a),
    ← lexBasis_apply n R (.inl a)]
  rw [TauCeti.ExteriorAlgebra.ι_mul_basis]
  simp only [hinr, ↓reduceIte]
  rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
  simp only [Finset.mem_insert, mem_setAB_inl, ha, Finset.notMem_empty, or_false, or_true,
    ↓reduceIte, smul_zero]

/-- Expansion of `lefschetzMap n R ^ r` applied to `pureLeftWedge n R A` as `r!` times the sum
over `r`-element subsets `B ⊆ Aᶜ`. -/
theorem lefschetzMap_pow_pureLeftWedge (A : Finset (Fin n)) (r : ℕ) :
    (lefschetzMap n R ^ r) (pureLeftWedge n R A) =
      r.factorial • ∑ B ∈ Aᶜ.powersetCard r,
        (((∏ b ∈ B, pairCenter n R b : Subalgebra.center R (ExteriorAlgebra R (stdSpace n R))) :
            ExteriorAlgebra R (stdSpace n R)) * pureLeftWedge n R A) := by
  have hpow : ∀ m : ℕ, (lefschetzMap n R ^ m) (pureLeftWedge n R A) =
      ((((∑ i ∈ Aᶜ, pairCenter n R i) ^ m : Subalgebra.center R _) : ExteriorAlgebra R _) *
        pureLeftWedge n R A) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, lefschetzMap_apply, ih]
      have hbiv : symplecticBivector n R =
          (∑ i ∈ A, (pairCenter n R i : ExteriorAlgebra R (stdSpace n R))) +
            ∑ i ∈ Aᶜ, (pairCenter n R i : ExteriorAlgebra R (stdSpace n R)) := by
        rw [symplecticBivector_def, ← Finset.sum_add_sum_compl A]; rfl
      set Z : Subalgebra.center R (ExteriorAlgebra R (stdSpace n R)) :=
        (∑ i ∈ Aᶜ, pairCenter n R i) ^ m
      have hkill : (∑ i ∈ A, (pairCenter n R i : ExteriorAlgebra R (stdSpace n R))) *
          ((Z : ExteriorAlgebra R (stdSpace n R)) * pureLeftWedge n R A) = 0 := by
        rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hcomm : (pairCenter n R i : ExteriorAlgebra R (stdSpace n R)) * Z =
            (Z : ExteriorAlgebra R (stdSpace n R)) * pairCenter n R i :=
          Subalgebra.mem_center_iff.mp Z.property _
        rw [← mul_assoc, hcomm, mul_assoc, pairCenter_mul_pureLeftWedge_of_mem n R hi, mul_zero]
      have hsum_coe :
          (∑ i ∈ Aᶜ, (pairCenter n R i : ExteriorAlgebra R (stdSpace n R))) =
            ((∑ i ∈ Aᶜ, pairCenter n R i : Subalgebra.center R _) : ExteriorAlgebra R _) := by
        push_cast; rfl
      rw [hbiv, add_mul, hkill, zero_add, ← mul_assoc, hsum_coe, ← Subalgebra.coe_mul,
        ← pow_succ']
  rw [hpow r, pow_sum_eq_factorial_smul_powersetCard Aᶜ (pairCenter n R)
    (fun i _ ↦ pairCenter_mul_self n R i) r]
  have hcoe :
      ((r.factorial • ∑ B ∈ Aᶜ.powersetCard r, ∏ b ∈ B, pairCenter n R b :
          Subalgebra.center R (ExteriorAlgebra R (stdSpace n R))) :
        ExteriorAlgebra R (stdSpace n R)) =
      r.factorial • ∑ B ∈ Aᶜ.powersetCard r,
        ((∏ b ∈ B, pairCenter n R b : Subalgebra.center R (ExteriorAlgebra R (stdSpace n R))) :
          ExteriorAlgebra R (stdSpace n R)) := by
    push_cast; rfl
  rw [hcoe, smul_mul_assoc, Finset.sum_mul]

/-- Every pure left wedge `pureLeftWedge n R A` is annihilated by `extAlgContract n R`. -/
theorem extAlgContract_pureLeftWedge (A : Finset (Fin n)) :
    extAlgContract n R (pureLeftWedge n R A) = 0 := by
  rw [extAlgContract_apply, pureLeftWedge]
  refine neg_eq_zero.mpr (Finset.sum_eq_zero fun i _ ↦ ?_)
  have hinr : toLex (Sum.inr i) ∉ setAB n A ∅ := by simp [mem_setAB_inr]
  rw [← lexBasis_coord n R (Sum.inr i), TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  simp only [hinr, ↓reduceIte, map_zero]

/-- For `k ≤ n`, `pureLeftWedge n R {i | i.val < k}` coincides with the ordered wedge
`e₀ ∧ ⋯ ∧ e_{k-1}` in `ExteriorAlgebra R (stdSpace n R)`. -/
theorem pureLeftWedge_filter_lt_eq_ιMulti {k : ℕ} (hkn : k ≤ n) :
    pureLeftWedge n R (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) =
      ExteriorAlgebra.ιMulti R k (fun r : Fin k ↦ Pi.single (.inl (Fin.castLE hkn r)) 1) := by
  let A₀ := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  let S₀ := setAB n A₀ ∅
  let f : Fin k → Fin n ⊕ₗ Fin n := fun r ↦ toLex (Sum.inl (Fin.castLE hkn r))
  have hS₀_eq : S₀ = Finset.univ.image f := by
    ext x; obtain ⟨p, rfl⟩ := toLex.surjective x
    rcases p with m | m
    · simp only [S₀, A₀, f, mem_setAB_inl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, or_false, Finset.mem_image]
      exact ⟨fun hm ↦ ⟨⟨m.val, hm⟩, congrArg toLex (congrArg Sum.inl (Fin.ext rfl))⟩,
        fun ⟨r, hr⟩ ↦ by rw [← Sum.inl.inj (toLex.injective hr)]; exact r.isLt⟩
    · simp [S₀, f, mem_setAB_inr]
  have hf_inj : Function.Injective f := fun _ _ h ↦
    (Fin.castLE_injective hkn) (Sum.inl.inj (toLex.injective h))
  have hcard : S₀.card = k := by
    rw [hS₀_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hemb : f = ⇑(S₀.orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun r ↦ hS₀_eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))
      (fun _ _ hr ↦ Sum.Lex.inl_lt_inl_iff.mpr hr)
  change (lexBasis n R).ExteriorAlgebra S₀ = _
  rw [ExteriorAlgebra.basis_apply_ofCard (lexBasis n R) hcard, ExteriorAlgebra.ιMulti_family]
  congr 1; funext r
  rw [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.ofCard,
    ← hemb]
  simp only [f, lexBasis_apply]

theorem repr_unitExtDeriv_posSum_entry {x y : Fin n} (hxy : x ≠ y)
    (A : Finset (Fin n)) (hxA : x ∉ A) (hyA : y ∉ A) {B₀ : Finset (Fin n)}
    (hx₀ : x ∉ B₀) (hy₀ : y ∉ B₀) (z : ExteriorAlgebra R (stdSpace n R)) :
    (extBasis n R).repr
      (unitExtDeriv n R (.inl x) (.inr y) z) (setAB n (insert x (insert y A)) B₀) =
    (TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr y)) (setAB n A (insert y B₀)) *
      TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl x))
        (setAB n (insert x (insert y A)) B₀)) •
      (extBasis n R).repr z (setAB n A (insert y B₀)) := by
  let T := setAB n (insert x (insert y A)) B₀
  let S₀ := setAB n A (insert y B₀)
  have hT_eq : T = insert (toLex (Sum.inl x)) (S₀.erase (toLex (Sum.inr y))) := by
    ext w; obtain ⟨p, rfl⟩ := toLex.surjective w
    rcases p with m | m
    · simp only [T, S₀, Finset.mem_insert, Finset.mem_erase, ne_eq, toLex.injective.eq_iff,
        Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, mem_setAB_inl]
      constructor
      · rintro ((rfl | rfl | hmA) | hmB) <;> tauto
      · rintro (rfl | hmA | rfl | hmB) <;> tauto
    · by_cases hmy : m = y
      · subst hmy; simp [T, S₀, mem_setAB_inr, hy₀]
      · simp [T, S₀, mem_setAB_inr, hmy]
  have hyS₀ : toLex (Sum.inr y) ∈ S₀ := by simp [S₀, mem_setAB_inr]
  have hxS₀ : toLex (Sum.inl x) ∉ S₀ := by simp [S₀, mem_setAB_inl, hxA, hxy, hx₀]
  simpa [← hT_eq] using repr_unitExtDeriv_offDiag n R
    (by simp : (Sum.inl x : Fin n ⊕ Fin n) ≠ .inr y) z hyS₀ hxS₀

/-- **Single-element exchange constancy for bivector-pair expansions**: if a homogeneous
sum `v_ext` over `B ∈ Aᶜ.powersetCard (B₀.card + 1)` is annihilated by `rootVecPosSum n R a b`,
then `d (insert b B₀) = d (insert a B₀)`. -/
theorem coeff_pairCenter_eq_const_exchange {K : Type*} [Field K] [CharZero K]
    {A B₀ : Finset (Fin n)} (hB₀ : B₀ ⊆ Aᶜ) {a b : Fin n} (ha : a ∉ A) (hb : b ∉ A)
    (hab : a ≠ b) (ha₀ : a ∉ B₀) (hb₀ : b ∉ B₀) (d : Finset (Fin n) → K)
    (v_ext : ExteriorAlgebra K (stdSpace n K))
    (hv_eq : v_ext = ∑ B ∈ Aᶜ.powersetCard (B₀.card + 1), d B •
      (((∏ x ∈ B, pairCenter n K x :
          Subalgebra.center K (ExteriorAlgebra K (stdSpace n K))) :
        ExteriorAlgebra K (stdSpace n K)) * pureLeftWedge n K A))
    (hv_kill : (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
        (rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
      Module.End K (ExteriorAlgebra K (stdSpace n K))) v_ext = 0) :
    d (insert b B₀) = d (insert a B₀) := by
  let D : TauCeti.derivationLieAlgebra K (ExteriorAlgebra K (stdSpace n K)) :=
    ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
      (rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin
  let T := setAB n (insert a (insert b A)) B₀
  have hAB₀ : Disjoint A B₀ :=
    Finset.disjoint_left.mpr fun m hmA hmB ↦ Finset.mem_compl.mp (hB₀ hmB) hmA
  have hv_basis (B : Finset (Fin n)) (hBA : B ⊆ Aᶜ) :
      ∃ u : ℤˣ,
        (((∏ x ∈ B, pairCenter n K x : Subalgebra.center K _) : ExteriorAlgebra K _) *
          pureLeftWedge n K A) = u • extBasis n K (setAB n A B) :=
    prod_pairCenter_mul_pureLeftWedge n K
      (Finset.disjoint_left.mpr fun x hxA hxB ↦ Finset.mem_compl.mp (hBA hxB) hxA)
  have hv_repr (B : Finset (Fin n)) (hBA : B ⊆ Aᶜ) (hcard : B.card = B₀.card + 1) :
      (extBasis n K).repr v_ext (setAB n A B) =
        d B • (extBasis n K).repr
          (((∏ x ∈ B, pairCenter n K x : Subalgebra.center K _) : ExteriorAlgebra K _) *
            pureLeftWedge n K A) (setAB n A B) := by
    rw [hv_eq, ← Basis.coord_apply, map_sum, Finset.sum_eq_single B]
    · rw [map_smul, Basis.coord_apply]
    · intro B' hB' hne
      obtain ⟨u', hu'⟩ := hv_basis B' (Finset.mem_powersetCard.mp hB').1
      have hset : setAB n A B ≠ setAB n A B' := fun h ↦ hne ((setAB_inj_right n).mp h).symm
      rw [map_smul, hu', Units.smul_def, map_zsmul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne hset, zsmul_zero, smul_zero]
    · intro hnotMem; exact absurd (Finset.mem_powersetCard.mpr ⟨hBA, hcard⟩) hnotMem
  have hTcomm : setAB n (insert b (insert a A)) B₀ = T := by
    ext x; obtain ⟨p, rfl⟩ := toLex.surjective x
    rcases p with m | m
    · simp only [T, mem_setAB_inl, Finset.mem_insert]; tauto
    · simp [T, mem_setAB_inr]
  set s₁ : ℤˣ := TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr b))
    (setAB n A (insert b B₀)) * TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl a)) T
  set s₂ : ℤˣ := TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr a))
    (setAB n A (insert a B₀)) * TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl b)) T
  set P₀ : ExteriorAlgebra K (stdSpace n K) :=
    ((∏ x ∈ B₀, pairCenter n K x : Subalgebra.center K _) : ExteriorAlgebra K _) *
      pureLeftWedge n K A
  set Pb : ExteriorAlgebra K (stdSpace n K) :=
    ((∏ x ∈ insert b B₀, pairCenter n K x : Subalgebra.center K _) : ExteriorAlgebra K _) *
      pureLeftWedge n K A
  set Pa : ExteriorAlgebra K (stdSpace n K) :=
    ((∏ x ∈ insert a B₀, pairCenter n K x : Subalgebra.center K _) : ExteriorAlgebra K _) *
      pureLeftWedge n K A
  have hb_sub : insert b B₀ ⊆ Aᶜ := Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr hb, hB₀⟩
  have ha_sub : insert a B₀ ⊆ Aᶜ := Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr ha, hB₀⟩
  have hv₁ := repr_unitExtDeriv_posSum_entry n K hab A ha hb ha₀ hb₀ v_ext
  have hv₂ := repr_unitExtDeriv_posSum_entry n K hab.symm A hb ha hb₀ ha₀ v_ext
  rw [hTcomm] at hv₂
  have hp₁ := repr_unitExtDeriv_posSum_entry n K hab A ha hb ha₀ hb₀ Pb
  have hp₂ := repr_unitExtDeriv_posSum_entry n K hab.symm A hb ha hb₀ ha₀ Pa
  rw [hTcomm] at hp₂
  have hsum :
      (extBasis n K).repr (unitExtDeriv n K (.inl a) (.inr b) v_ext) T +
      (extBasis n K).repr (unitExtDeriv n K (.inl b) (.inr a) v_ext) T = 0 := by
    have h0 := congrArg (fun w ↦ (extBasis n K).repr w T) hv_kill
    rwa [rootVecPosSum_eq_sum_unitExtDeriv, LinearMap.add_apply, map_add, add_apply,
      map_zero, zero_apply] at h0
  rw [hv₁, hv₂, hv_repr (insert b B₀) hb_sub (Finset.card_insert_of_notMem hb₀),
    hv_repr (insert a B₀) ha_sub (Finset.card_insert_of_notMem ha₀)] at hsum
  have hD_pair (x : Fin n) :
      (D : Module.End K (ExteriorAlgebra K (stdSpace n K)))
        (pairCenter n K x : ExteriorAlgebra K (stdSpace n K)) =
      if x = a then ExteriorAlgebra.ι K (Pi.single (.inl a) 1) *
          ExteriorAlgebra.ι K (Pi.single (.inl b) 1)
      else if x = b then ExteriorAlgebra.ι K (Pi.single (.inl b) 1) *
          ExteriorAlgebra.ι K (Pi.single (.inl a) 1)
      else 0 := by
    rw [coe_pairCenter, TauCeti.derivationLieAlgebra.leibniz D]
    simp only [D, ExteriorAlgebra.derivationOfEnd_ι, Matrix.mulVecLin_apply]
    have hl : (rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
        Pi.single (.inl x) 1 = 0 := by
      rw [val_rootVecPosSum, Matrix.add_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      ext p; simp
    have hr : (rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
        Pi.single (.inr x) 1 =
        (if b = x then Pi.single (.inl a) 1 else 0) +
        (if a = x then Pi.single (.inl b) 1 else 0) := by
      rw [val_rootVecPosSum, Matrix.add_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      ext p
      by_cases hbx : b = x <;> by_cases hax : a = x <;>
        simp [Matrix.single_apply, Pi.single_apply, hbx, hax, eq_comm]
    rw [hl, map_zero, zero_mul, zero_add, hr]
    by_cases hxa : x = a
    · subst hxa; simp [hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, hab]
      · simp [hxa, hxb, Ne.symm hxa, Ne.symm hxb]
  have hD_ab :
      (D : Module.End K (ExteriorAlgebra K (stdSpace n K)))
        ((pairCenter n K a + pairCenter n K b : Subalgebra.center K _) : ExteriorAlgebra K _) =
        0 := by
    rw [Subalgebra.coe_add, map_add, hD_pair a, hD_pair b]
    simp only [↓reduceIte, hab.symm]
    rw [ι_mul_ι_eq_neg_swap, neg_add_cancel]
  have hD_P₀ : (D : Module.End K (ExteriorAlgebra K (stdSpace n K))) P₀ = 0 := by
    obtain ⟨u, hu⟩ := prod_pairCenter_mul_pureLeftWedge n K hAB₀
    dsimp only [D, P₀]; rw [hu, Units.smul_def, map_zsmul, rootVecPosSum_eq_sum_unitExtDeriv,
      LinearMap.add_apply, unitExtDeriv_offDiag_extBasis n K (by simp),
      unitExtDeriv_offDiag_extBasis n K (by simp)]
    have har : toLex (Sum.inr a) ∉ setAB n A B₀ := by simp [mem_setAB_inr, ha₀]
    have hbr : toLex (Sum.inr b) ∉ setAB n A B₀ := by simp [mem_setAB_inr, hb₀]
    simp [har, hbr]
  have hkill : (D : Module.End K (ExteriorAlgebra K (stdSpace n K))) (Pb + Pa) = 0 := by
    have hadd : Pb + Pa = ((pairCenter n K a + pairCenter n K b : Subalgebra.center K _) :
        ExteriorAlgebra K _) * P₀ := by
      dsimp only [Pb, Pa, P₀]
      rw [Finset.prod_insert hb₀, Finset.prod_insert ha₀, Subalgebra.coe_mul, Subalgebra.coe_mul,
        Subalgebra.coe_add, add_mul, mul_assoc, mul_assoc, add_comm]
    rw [hadd, TauCeti.derivationLieAlgebra.leibniz D, hD_ab, hD_P₀, zero_mul, mul_zero, add_zero]
  have hpart1 : unitExtDeriv n K (.inl a) (.inr b) Pa = 0 := by
    obtain ⟨u, hu⟩ := hv_basis (insert a B₀) ha_sub
    dsimp only [Pa]; rw [hu, Units.smul_def, map_zsmul, unitExtDeriv_offDiag_extBasis n K (by simp)]
    have hbr : toLex (Sum.inr b) ∉ setAB n A (insert a B₀) := by simp [mem_setAB_inr, hb₀, hab.symm]
    simp [hbr]
  have hpart2 : unitExtDeriv n K (.inl b) (.inr a) Pb = 0 := by
    obtain ⟨u, hu⟩ := hv_basis (insert b B₀) hb_sub
    dsimp only [Pb]; rw [hu, Units.smul_def, map_zsmul, unitExtDeriv_offDiag_extBasis n K (by simp)]
    have har : toLex (Sum.inr a) ∉ setAB n A (insert b B₀) := by simp [mem_setAB_inr, ha₀, hab]
    simp [har]
  have hsum_val :
      (D : Module.End K (ExteriorAlgebra K (stdSpace n K))) (Pb + Pa) =
      unitExtDeriv n K (.inl a) (.inr b) Pb + unitExtDeriv n K (.inl b) (.inr a) Pa := by
    dsimp only [D]
    rw [map_add, rootVecPosSum_eq_sum_unitExtDeriv]
    simp [LinearMap.add_apply, hpart1, hpart2]
  have hpsign :
      s₁ • (extBasis n K).repr Pb (setAB n A (insert b B₀)) +
      s₂ • (extBasis n K).repr Pa (setAB n A (insert a B₀)) = 0 := by
    rw [hsum_val] at hkill
    have htot := congrArg (fun w ↦ (extBasis n K).repr w T) hkill
    rwa [map_add, add_apply, hp₁, hp₂, map_zero, zero_apply] at htot
  set c₁ : K := s₁ • (extBasis n K).repr Pb (setAB n A (insert b B₀))
  set c₂ : K := s₂ • (extBasis n K).repr Pa (setAB n A (insert a B₀))
  have hc1_ne : c₁ ≠ 0 := by
    obtain ⟨ub, hub⟩ := hv_basis (insert b B₀) hb_sub
    have hrep_pb : (extBasis n K).repr Pb (setAB n A (insert b B₀)) = ((ub : ℤ) : K) := by
      dsimp only [Pb]
      rw [hub, Units.smul_def, map_zsmul, smul_apply, Basis.repr_self,
        Finsupp.single_eq_same, zsmul_one]
    have hmul_ne : ((s₁ * ub : ℤˣ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (s₁ * ub) with h | h <;> rw [h] <;> norm_num
    change s₁ • (extBasis n K).repr Pb (setAB n A (insert b B₀)) ≠ 0
    rwa [hrep_pb, Units.smul_def, zsmul_eq_mul, ← Int.cast_mul, ← Units.val_mul]
  have hmul : d (insert b B₀) * c₁ + d (insert a B₀) * c₂ = 0 := by
    change s₁ • (d (insert b B₀) • (extBasis n K).repr Pb (setAB n A (insert b B₀))) +
      s₂ • (d (insert a B₀) • (extBasis n K).repr Pa (setAB n A (insert a B₀))) = 0 at hsum
    have heq1 (u : ℤˣ) (a x : K) : u • (a * x) = a * (u • x) := by
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
    simpa only [smul_eq_mul, heq1] using hsum
  rw [eq_neg_of_add_eq_zero_right hpsign, mul_neg, ← sub_eq_add_neg, ← sub_mul, mul_eq_zero]
    at hmul
  exact sub_eq_zero.mp (hmul.resolve_right hc1_ne)

end PairCenterAndExchange

end LieAlgebra.Symplectic
