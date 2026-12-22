module

public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
public import TauCeti.Algebra.Lie.Sl2.Standard
public import TauCeti.Algebra.Lie.Sl2.Weyl.Ratio

import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Commutative
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent.Map
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Product.Properties
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.Lie
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.Weyl.Standard
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Solvability of Groups with a Central Maximal Torus and Regular Cocharacter Centralizers

Under standard Lean axioms, this module establishes the central maximal torus solvability
criterion and constructs regular cocharacters with solvable connected dynamic Levi subgroups.

## Main results

* `PaperLib.AlgebraicGroup.weylRatio_sl2Std_apply_basis`: diagonal action of `weylRatio` on
  `V(m)`.
* `PaperLib.AlgebraicGroup.weylRatio_mul`: multiplicativity of `weylRatio` in `c : Aˣ`.
* `PaperLib.AlgebraicGroup.isSolvable_lieAlgebra_of_central_maximalTorus` and
  `PaperLib.AlgebraicGroup.geometricallySolvablePoints_of_central_maximalTorus`: connected
  `CharZero` groups over an algebraically closed field with a central maximal torus are solvable.
* `PaperLib.AlgebraicGroup.exists_regular_cocharacter_of_connected`: existence of a cocharacter
  whose connected centralizer is geometrically solvable.
* `PaperLib.AlgebraicGroup.not_isSolvable_lieAlgebra_sl2`,
  `PaperLib.AlgebraicGroup.exists_regular_cocharacter_sl2`,
  `PaperLib.AlgebraicGroup.isSolvable_lieAlgebra_gm`,
  `PaperLib.AlgebraicGroup.geometricallySolvablePoints_gm`: concrete applications on `SL₂` and `𝔾ₘ`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §11–13.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer, 1975,
  §21–26.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  §6.3, §7.6, and §13.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Chapters 17–21.
-/

public section

namespace PaperLib.AlgebraicGroup

open CategoryTheory WithConv
open scoped CategoryTheory.MonObj TensorProduct

open TauCeti (Sl2Std weylRatio weylUnit scaledWeylUnit nilpotentExpUnit isSl2Triple_single
  slFinTwoBasis weylRatio_def coe_weylUnit coe_scaledWeylUnit coe_inv_weylUnit HopfIdeal
  FiniteTypeCommHopfAlgCat geometricallyConnectedCommHopfAlgProperty torusCommHopfAlgProperty
  geometricallySolvablePointsCommHopfAlgProperty laurentEval laurentEval_T_one derivationComp
  derivationComp_apply derivationComp_adDerivation weylRatio_conj_e weylRatio_one
  coe_nilpotentExpUnit exists_leviComplement exists_isCartanSubalgebra_base
  eq_of_forall_algHom_apply_eq)
open TauCeti.Bialgebra (CounitAlgebra)
open TauCeti.HopfAlgebra TauCeti.GeneralLinear TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat.Hom
  BialgHom
open LieAlgebra.SpecialLinear (sl)
open LaurentPolynomial (genericUnit genericUnit_val)
open _root_.CommHopfAlgCat (mkQuotient mkQuotient_surjective mkQuotient_apply
  mkQuotient_eq_zero_iff quotientGrpObjInclusion)

universe u

section WeylRatio

attribute [local instance 100] LieRing.ofAssociativeRing

section ScaleHelpers

variable {K : Type*} [Field K] (m : ℕ) (c : Kˣ)

private noncomputable def sl2StdScaleEnd : Module.End K (Sl2Std K m) :=
  (Sl2Std.basis K m).constr K fun i => (c : K) ^ (-(i : ℤ)) • Sl2Std.basis K m i

private noncomputable def sl2StdScaleUnit : (Module.End K (Sl2Std K m))ˣ where
  val := sl2StdScaleEnd m c; inv := sl2StdScaleEnd m c⁻¹
  val_inv := (Sl2Std.basis K m).ext fun _ => by simp [sl2StdScaleEnd, smul_smul]
  inv_val := (Sl2Std.basis K m).ext fun _ => by simp [sl2StdScaleEnd, smul_smul]

private theorem sl2StdScaleUnit_apply_basis (i : Fin (m + 1)) :
    (sl2StdScaleUnit m c : Module.End K (Sl2Std K m)) (Sl2Std.basis K m i) =
      (c : K) ^ (-(i : ℤ)) • Sl2Std.basis K m i := by simp [sl2StdScaleUnit, sl2StdScaleEnd]

private theorem inv_sl2StdScaleUnit_apply_basis (i : Fin (m + 1)) :
    (((sl2StdScaleUnit m c)⁻¹ : (Module.End K (Sl2Std K m))ˣ) : Module.End K (Sl2Std K m))
      (Sl2Std.basis K m i) = (c : K) ^ (i : ℤ) • Sl2Std.basis K m i := by
  change sl2StdScaleEnd m c⁻¹ (Sl2Std.basis K m i) = _; simp [sl2StdScaleEnd]

private theorem sl2StdScaleUnit_conj_raise :
    (sl2StdScaleUnit m c : Module.End K (Sl2Std K m)) * Sl2Std.raise K m *
        (((sl2StdScaleUnit m c)⁻¹ : (Module.End K (Sl2Std K m))ˣ) : Module.End K (Sl2Std K m)) =
      (c : K) • Sl2Std.raise K m := (Sl2Std.basis K m).ext fun i => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, inv_sl2StdScaleUnit_apply_basis m c i, map_smul,
    Sl2Std.raise_basis, map_smul, map_smul, sl2StdScaleUnit_apply_basis, LinearMap.smul_apply,
    Sl2Std.raise_basis]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | _; · simp [hi0]
  · rw [show (-(((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 1)) : ℕ) : ℤ)) = 1 - (i : ℤ) by
      simp only; omega, smul_smul, smul_smul, smul_smul]; congr 1
    rw [mul_right_comm, ← zpow_add₀ c.ne_zero, show (i : ℤ) + (1 - (i : ℤ)) = 1 by ring,
      zpow_one]

private theorem sl2StdScaleUnit_conj_lower :
    (sl2StdScaleUnit m c : Module.End K (Sl2Std K m)) * Sl2Std.lower K m *
        (((sl2StdScaleUnit m c)⁻¹ : (Module.End K (Sl2Std K m))ˣ) : Module.End K (Sl2Std K m)) =
      ((c⁻¹ : Kˣ) : K) • Sl2Std.lower K m := (Sl2Std.basis K m).ext fun i => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, inv_sl2StdScaleUnit_apply_basis m c i, map_smul,
    LinearMap.smul_apply]
  rcases lt_or_ge (i : ℕ) m with him | him
  · rw [Sl2Std.lower_basis i him, map_smul, map_smul, sl2StdScaleUnit_apply_basis,
      show (-(((⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) : ℕ) : ℤ)) = -((i : ℤ) + 1) by
        simp only; omega, smul_smul, smul_smul, smul_smul]; congr 1
    rw [mul_right_comm, ← zpow_add₀ c.ne_zero, show (i : ℤ) + -((i : ℤ) + 1) = -1 by ring,
      zpow_neg_one, Units.val_inv_eq_inv_val]
  · obtain rfl : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    simp [Sl2Std.lower_basis_last]

end ScaleHelpers

/-- **Action of the Weyl ratio on the standard `sl₂`-module `V(m)`.**
For any unit `c : Kˣ`, `weylRatio` acts diagonally on `basis K m i` with eigenvalue
`(c : K) ^ ((m : ℤ) - 2 * (i : ℕ))`. -/
theorem weylRatio_sl2Std_apply_basis {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (c : Kˣ) (i : Fin (m + 1)) : (weylRatio (Sl2Std.isNilpotent_raise (K := K) (n := m))
      (Sl2Std.isNilpotent_lower (K := K) (n := m)) c : Module.End K (Sl2Std K m))
      (Sl2Std.basis K m i) = (c : K) ^ ((m : ℤ) - 2 * (i : ℕ)) • Sl2Std.basis K m i := by
  let hE := Sl2Std.isNilpotent_raise (K := K) (n := m)
  let hF := Sl2Std.isNilpotent_lower (K := K) (n := m)
  have hw : weylUnit hE hF = Sl2Std.weylUnit K m :=
    Units.ext (by rw [coe_weylUnit, Sl2Std.coe_weylUnit])
  have hscaled : sl2StdScaleUnit m c * weylUnit hE hF * (sl2StdScaleUnit m c)⁻¹ =
      scaledWeylUnit hE hF c := Units.ext <| by
    simpa [coe_scaledWeylUnit, coe_weylUnit] using congrArg Units.val
      (TauCeti.conj_weylUnit_eq_of_conj_eq hE hF (hE.smul (c : K)) (hF.smul ((c⁻¹ : Kˣ) : K))
        (sl2StdScaleUnit_conj_raise m c) (sl2StdScaleUnit_conj_lower m c))
  rw [show weylRatio hE hF c = sl2StdScaleUnit m c * Sl2Std.weylUnit K m *
      (sl2StdScaleUnit m c)⁻¹ * (Sl2Std.weylUnit K m)⁻¹ by rw [weylRatio_def, ← hscaled, hw],
    Units.val_mul, Units.val_mul, Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, Sl2Std.coe_inv_weylUnit, LinearMap.smul_apply]
  simp only [map_smul, Sl2Std.weylUnit_apply_basis, inv_sl2StdScaleUnit_apply_basis,
    sl2StdScaleUnit_apply_basis, Fin.rev_rev, smul_smul]
  have hile : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
  rw [show (i.rev : ℕ) = m - (i : ℕ) by simp only [Fin.val_rev]; omega, Nat.sub_sub_self hile]
  congr 1; have hsign : (-1 : K) ^ m * (-1 : K) ^ (m - (i : ℕ)) * (-1 : K) ^ (i : ℕ) = 1 := by
    rw [← pow_add, ← pow_add, show m + (m - (i : ℕ)) + (i : ℕ) = 2 * m by omega, pow_mul,
      neg_one_sq, one_pow]
  have hpow : (c : K) ^ (((m - (i : ℕ) : ℕ) : ℤ)) * (c : K) ^ (-(i : ℤ)) =
      (c : K) ^ ((m : ℤ) - 2 * (i : ℕ)) := by
    rw [← zpow_add₀ c.ne_zero, Nat.cast_sub hile]; congr 1; ring
  linear_combination (norm := ring_nf)
    (c : K) ^ ((m - (i : ℕ) : ℕ) : ℤ) * (c : K) ^ (-(i : ℤ)) * hsign + hpow

private theorem map_weylRatio_of_smul {R S A B : Type*} [CommRing R] [CommRing S]
    [Ring A] [Ring B] [Algebra R A] [Algebra S B] [Algebra ℚ A] [Algebra ℚ B]
    {E F : A} (hE : IsNilpotent E) (hF : IsNilpotent F) {E' F' : B} (hE' : IsNilpotent E')
    (hF' : IsNilpotent F') (f : A →+* B) (hEf : f E = E') (hFf : f F = F')
    (c : Rˣ) (d : Sˣ) (hc : f ((c : R) • E) = (d : S) • E')
    (hci : f (((c⁻¹ : Rˣ) : R) • F) = ((d⁻¹ : Sˣ) : S) • F') :
    Units.map f.toMonoidHom (weylRatio hE hF c) = weylRatio hE' hF' d := Units.ext <| by
  change f ((weylRatio hE hF c : Aˣ) : A) = (weylRatio hE' hF' d : B)
  rw [weylRatio_def, weylRatio_def, Units.val_mul, Units.val_mul, coe_scaledWeylUnit,
    coe_scaledWeylUnit, coe_inv_weylUnit, coe_inv_weylUnit, map_mul, map_mul, map_mul, map_mul,
    map_mul, IsNilpotent.map_exp (hE.smul (c : R)) f,
    IsNilpotent.map_exp (hF.smul ((c⁻¹ : Rˣ) : R)).neg f, IsNilpotent.map_exp hE.neg f,
    IsNilpotent.map_exp hF f, map_neg, map_neg, hEf, hFf, hc, hci]

private theorem mapMatrix_weylRatio {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] {n : ℕ} {E F : Matrix (Fin n) (Fin n) R}
    (hE : IsNilpotent E) (hF : IsNilpotent F) (f : R →+* S) (c : Rˣ) :
    Matrix.GeneralLinearGroup.map f (weylRatio hE hF c) =
      weylRatio (hE.map f.mapMatrix) (hF.map f.mapMatrix) (Units.map f.toMonoidHom c) :=
  map_weylRatio_of_smul hE hF (hE.map f.mapMatrix) (hF.map f.mapMatrix) f.mapMatrix rfl rfl c
    (Units.map f.toMonoidHom c) (by ext i j; simp [Matrix.smul_apply])
    (by ext i j; simp [Matrix.smul_apply])

private noncomputable def slFinTwoWeylRatio {C : Type*} [Field C] [CharZero C]
    (M : Type*) [AddCommGroup M] [Module C M] [LieRingModule (sl (Fin 2) C) M]
    [LieModule C (sl (Fin 2) C) M] [FiniteDimensional C M] [Algebra ℚ (Module.End C M)]
    (c : Cˣ) : (Module.End C M)ˣ :=
  let t := isSl2Triple_single (R := C) (zero_ne_one : (0 : Fin 2) ≠ 1)
  weylRatio (show IsNilpotent (LieModule.toEnd C _ M (slFinTwoBasis C 0)) by
      rw [TauCeti.slFinTwoBasis_zero]; exact t.isNilpotent_toEnd_e)
    (show IsNilpotent (LieModule.toEnd C _ M (slFinTwoBasis C 1)) by
      rw [TauCeti.slFinTwoBasis_one]; exact t.isNilpotent_toEnd_f) c

private theorem exp_restrict_lieSubmodule {C : Type*} [Field C] {M : Type*} [AddCommGroup M]
    [Module C M] [LieRingModule (sl (Fin 2) C) M] [LieModule C (sl (Fin 2) C) M]
    [Module ℚ M] (N : LieSubmodule C (sl (Fin 2) C) M) [Module ℚ N]
    (hsmul : ∀ (q : ℚ) (w : N), ((q • w : N) : M) = q • (w : M)) (x : sl (Fin 2) C)
    (hM : IsNilpotent (LieModule.toEnd C (sl (Fin 2) C) M x))
    (hN : IsNilpotent (LieModule.toEnd C (sl (Fin 2) C) N x)) (v : N) :
    ((IsNilpotent.exp (LieModule.toEnd C (sl (Fin 2) C) N x) v : N) : M) =
      IsNilpotent.exp (LieModule.toEnd C (sl (Fin 2) C) M x) (v : M) := by
  obtain ⟨k₁, hk₁⟩ := hM; obtain ⟨k₂, hk₂⟩ := hN
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂),
    LinearMap.sum_apply, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  have hpow (j : ℕ) : (((LieModule.toEnd C (sl (Fin 2) C) N x ^ j) v : N) : M) =
      (LieModule.toEnd C (sl (Fin 2) C) M x ^ j) (v : M) := by
    induction j with | zero => rfl | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
        LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, ← ih]; rfl
  exact Finset.sum_congr rfl fun i _ => by simp only [LinearMap.smul_apply]; rw [hsmul, hpow i]

section SlFinTwoRestrict

variable {C : Type*} [Field C] [CharZero C] {M : Type*} [AddCommGroup M] [Module C M]
  [LieRingModule (sl (Fin 2) C) M] [LieModule C (sl (Fin 2) C) M] [FiniteDimensional C M]
  [Module ℚ M] [IsScalarTower ℚ C M]
  (N : LieSubmodule C (sl (Fin 2) C) M) [Module ℚ N] [IsScalarTower ℚ C N]
  (hsmul : ∀ (q : ℚ) (w : N), ((q • w : N) : M) = q • (w : M))
include hsmul

private theorem slFinTwoWeylRatio_restrict (c : Cˣ) (v : N) :
    ((slFinTwoWeylRatio N c : Module.End C N) v : M) =
      (slFinTwoWeylRatio M c : Module.End C M) (v : M) := by
  let L := sl (Fin 2) C; let t := isSl2Triple_single (R := C) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let E := LieModule.toEnd C L
  have heM : IsNilpotent (E M (slFinTwoBasis C 0)) := by
    rw [TauCeti.slFinTwoBasis_zero]; exact t.isNilpotent_toEnd_e
  have hfM : IsNilpotent (E M (slFinTwoBasis C 1)) := by
    rw [TauCeti.slFinTwoBasis_one]; exact t.isNilpotent_toEnd_f
  have heN : IsNilpotent (E N (slFinTwoBasis C 0)) := by
    rw [TauCeti.slFinTwoBasis_zero]; exact t.isNilpotent_toEnd_e
  have hfN : IsNilpotent (E N (slFinTwoBasis C 1)) := by
    rw [TauCeti.slFinTwoBasis_one]; exact t.isNilpotent_toEnd_f
  have hsmulR (a : C) (x : L) (hM : IsNilpotent (E M x)) (hN : IsNilpotent (E N x)) (w : N) :
      ((IsNilpotent.exp (a • E N x) w : N) : M) = IsNilpotent.exp (a • E M x) (w : M) := by
    simpa only [map_smul] using exp_restrict_lieSubmodule N hsmul (a • x)
      (by rw [map_smul]; exact hM.smul a) (by rw [map_smul]; exact hN.smul a) w
  have hneg_smul (a : C) (x : L) (hM : IsNilpotent (E M x)) (hN : IsNilpotent (E N x))
      (w : N) : ((IsNilpotent.exp (-(a • E N x)) w : N) : M) =
        IsNilpotent.exp (-(a • E M x)) (w : M) := by
    simpa only [map_neg, map_smul] using exp_restrict_lieSubmodule N hsmul (-(a • x))
      (by rw [map_neg, map_smul]; exact (hM.smul a).neg)
      (by rw [map_neg, map_smul]; exact (hN.smul a).neg) w
  have hnE (w : N) : ((IsNilpotent.exp (-(E N (slFinTwoBasis C 0))) w : N) : M) =
      IsNilpotent.exp (-(E M (slFinTwoBasis C 0))) (w : M) := by
    simpa only [map_neg] using exp_restrict_lieSubmodule N hsmul (-(slFinTwoBasis C 0))
      (by rw [map_neg]; exact heM.neg) (by rw [map_neg]; exact heN.neg) w
  change ((weylRatio heN hfN c : Module.End C N) v : M) =
    (weylRatio heM hfM c : Module.End C M) (v : M)
  rw [weylRatio_def, weylRatio_def, Units.val_mul, Units.val_mul, coe_scaledWeylUnit,
    coe_scaledWeylUnit, coe_inv_weylUnit, coe_inv_weylUnit]; simp only [mul_apply_eq_comp]
  rw [hsmulR (c : C) _ heM heN, hneg_smul ((c⁻¹ : Cˣ) : C) _ hfM hfN,
    hsmulR (c : C) _ heM heN, hnE, exp_restrict_lieSubmodule N hsmul _ hfM hfN, hnE]

end SlFinTwoRestrict

private theorem slFinTwoWeylRatio_mul_of_isIrreducible {C : Type*} [Field C] [CharZero C]
    [IsAlgClosed C] (M : Type*) [AddCommGroup M] [Module C M] [LieRingModule (sl (Fin 2) C) M]
    [LieModule C (sl (Fin 2) C) M] [FiniteDimensional C M] [Algebra ℚ (Module.End C M)]
    [LieModule.IsIrreducible C (sl (Fin 2) C) M] (c₁ c₂ : Cˣ) :
    slFinTwoWeylRatio M (c₁ * c₂) = slFinTwoWeylRatio M c₁ * slFinTwoWeylRatio M c₂ := by
  obtain ⟨m, ⟨e⟩, -⟩ := Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := C) M
  let φ := e.toLinearEquiv.conjAlgEquiv C
  have hbas (x : sl (Fin 2) C) (T : Module.End C (Sl2Std C m))
      (hx : ∀ w : Sl2Std C m, ⁅x, w⁆ = T w) : φ (LieModule.toEnd C _ M x) = T :=
    LinearMap.ext fun v => by
      change e.toLieModuleHom ⁅x, e.symm v⁆ = T v; rw [e.toLieModuleHom.map_lie,
        LieModuleEquiv.coe_toLieModuleHom, hx, LieModuleEquiv.apply_symm_apply]
  have h0 := hbas (slFinTwoBasis C 0) (Sl2Std.raise C m) Sl2Std.lie_slFinTwoBasis_zero
  have h1 := hbas (slFinTwoBasis C 1) (Sl2Std.lower C m) Sl2Std.lie_slFinTwoBasis_one
  have hconj (c : Cˣ) : Units.map φ.toRingHom.toMonoidHom (slFinTwoWeylRatio M c) =
      weylRatio (Sl2Std.isNilpotent_raise (K := C) (n := m))
        (Sl2Std.isNilpotent_lower (K := C) (n := m)) c :=
    map_weylRatio_of_smul _ _ _ _ φ.toRingHom h0 h1 c c
      (by change φ ((c : C) • LieModule.toEnd C _ _ _) = _; rw [map_smul, h0])
      (by change φ (((c⁻¹ : Cˣ) : C) • LieModule.toEnd C _ _ _) = _; rw [map_smul, h1])
  have hinj : Function.Injective φ.toRingHom.toMonoidHom := φ.injective
  apply (Units.map_injective hinj).eq_iff.mp; rw [map_mul, hconj, hconj, hconj]
  refine Units.ext <| (Sl2Std.basis C m).ext fun i => ?_
  rw [Units.val_mul, mul_apply_eq_comp, weylRatio_sl2Std_apply_basis,
    weylRatio_sl2Std_apply_basis, map_smul, weylRatio_sl2Std_apply_basis, smul_smul]
  congr 1; push_cast; rw [mul_zpow, mul_comm]

private theorem slFinTwoWeylRatio_mul_aux {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
    (k : ℕ) : ∀ (M : Type*) [AddCommGroup M] [Module C M] [LieRingModule (sl (Fin 2) C) M]
      [LieModule C (sl (Fin 2) C) M] [FiniteDimensional C M] [Module ℚ M] [IsScalarTower ℚ C M],
      Module.finrank C M ≤ k → ∀ c₁ c₂ : Cˣ,
        slFinTwoWeylRatio M (c₁ * c₂) = slFinTwoWeylRatio M c₁ * slFinTwoWeylRatio M c₂ := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro M _ _ _ _ _ _ _ hfin c₁ c₂
  rcases Nat.eq_zero_or_pos (Module.finrank C M) with h0 | hpos
  · have : Subsingleton M := Module.finrank_zero_iff.mp h0; exact Subsingleton.elim _ _
  · have : Nontrivial M := Module.nontrivial_of_finrank_pos hpos
    by_cases hirr : LieModule.IsIrreducible C (sl (Fin 2) C) M
    · exact slFinTwoWeylRatio_mul_of_isIrreducible M c₁ c₂
    · obtain ⟨N, hNbot, hNtop⟩ : ∃ N : LieSubmodule C (sl (Fin 2) C) M, N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! hall; exact hirr (LieModule.IsIrreducible.mk hall)
      obtain ⟨N', hcompl⟩ := TauCeti.exists_isCompl_sl_fin_two N
      have hN'bot : N' ≠ ⊥ := fun hbot => hNtop (by simpa [hbot] using hcompl.sup_eq_top)
      have hNpos : 0 < Module.finrank C N :=
        have := (LieSubmodule.nontrivial_iff_ne_bot C _ M).2 hNbot; Module.finrank_pos
      have hN'pos : 0 < Module.finrank C N' :=
        have := (LieSubmodule.nontrivial_iff_ne_bot C _ M).2 hN'bot; Module.finrank_pos
      have hsum : Module.finrank C N + Module.finrank C N' = Module.finrank C M :=
        Submodule.finrank_add_eq_of_isCompl ⟨by rw [disjoint_iff, ← LieSubmodule.inf_toSubmodule,
            hcompl.inf_eq_bot, LieSubmodule.bot_toSubmodule],
          by rw [codisjoint_iff, ← LieSubmodule.sup_toSubmodule, hcompl.sup_eq_top,
            LieSubmodule.top_toSubmodule]⟩
      let _ : Module ℚ N := Module.compHom N (algebraMap ℚ C)
      let _ : IsScalarTower ℚ C N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      let _ : Module ℚ N' := Module.compHom N' (algebraMap ℚ C)
      let _ : IsScalarTower ℚ C N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      have h_sub (K : LieSubmodule C (sl (Fin 2) C) M) [Module ℚ K] [IsScalarTower ℚ C K]
          (ihK : slFinTwoWeylRatio K (c₁ * c₂) =
            slFinTwoWeylRatio K c₁ * slFinTwoWeylRatio K c₂) (x : M) (hx : x ∈ K) :
          (slFinTwoWeylRatio M (c₁ * c₂) : Module.End C M) x =
            (slFinTwoWeylRatio M c₁ : Module.End C M)
              ((slFinTwoWeylRatio M c₂ : Module.End C M) x) := by
        have hsmulK (q : ℚ) (w : K) : ((q • w : K) : M) = q • (w : M) := by
          rw [← algebraMap_smul C q w, LieSubmodule.coe_smul, algebraMap_smul]
        rw [← slFinTwoWeylRatio_restrict K hsmulK (c₁ * c₂) ⟨x, hx⟩, ihK, Units.val_mul,
          mul_apply_eq_comp, slFinTwoWeylRatio_restrict K hsmulK c₁,
          slFinTwoWeylRatio_restrict K hsmulK c₂]
      refine Units.ext <| LinearMap.ext fun v => ?_; obtain ⟨a, ha, b, hb, rfl⟩ :=
        Submodule.mem_sup.mp (show v ∈ N.toSubmodule ⊔ N'.toSubmodule by
          rw [← LieSubmodule.sup_toSubmodule, hcompl.sup_eq_top]; trivial)
      rw [Units.val_mul, mul_apply_eq_comp, map_add, map_add, map_add,
        h_sub N (ih _ (by omega) N le_rfl c₁ c₂) a ha,
        h_sub N' (ih _ (by omega) N' le_rfl c₁ c₂) b hb]

private theorem weylRatio_mul_field {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} {H₀ E₀ F₀ : Matrix (Fin n) (Fin n) C}
    (ht : IsSl2Triple H₀ E₀ F₀) (hE₀ : IsNilpotent E₀) (hF₀ : IsNilpotent F₀) (c₁ c₂ : Cˣ) :
    weylRatio hE₀ hF₀ (c₁ * c₂) = weylRatio hE₀ hF₀ c₁ * weylRatio hE₀ hF₀ c₂ := by
  let _ : LieAlgebra C (Matrix (Fin n) (Fin n) C) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieAlgebra C (Module.End C (Fin n → C)) := LieAlgebra.ofAssociativeAlgebra
  let ρMatrix := TauCeti.lieHomOfSl2Basis (slFinTwoBasis C)
    (TauCeti.lie_slFinTwoBasis_zero_one C) (TauCeti.lie_slFinTwoBasis_two_zero C)
    (TauCeti.lie_slFinTwoBasis_two_one C) E₀ F₀ H₀ ht.lie_e_f (ht.lie_h_e_smul C)
    (ht.lie_lie_smul_f C)
  let toEndEquiv : Matrix (Fin n) (Fin n) C ≃ₐ[C] Module.End C (Fin n → C) :=
    Matrix.toLinAlgEquiv'
  let toEndLieHom : Matrix (Fin n) (Fin n) C →ₗ⁅C⁆ Module.End C (Fin n → C) :=
    { toLinearMap := toEndEquiv.toLinearMap, map_lie' := fun {_ _} => by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, AlgEquiv.toLinearMap_apply,
          LieRing.of_associative_ring_bracket, map_sub, map_mul] }
  let ρ := toEndLieHom.comp ρMatrix
  let _ : LieRingModule (sl (Fin 2) C) (Fin n → C) := LieRingModule.compLieHom (Fin n → C) ρ
  let _ : LieModule C (sl (Fin 2) C) (Fin n → C) := LieModule.compLieHom (Fin n → C) ρ
  have heq (i : Fin 3) (X : Matrix (Fin n) (Fin n) C) (hX : ρMatrix (slFinTwoBasis C i) = X) :
      toEndEquiv.toRingHom X =
        LieModule.toEnd C (sl (Fin 2) C) (Fin n → C) (slFinTwoBasis C i) :=
    LinearMap.ext fun _ => by rw [LieModule.toEnd_apply_apply, ← hX]; rfl
  have hEeq := heq 0 E₀ (TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 0)
  have hFeq := heq 1 F₀ (TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 1)
  have hmap (c : Cˣ) : Units.map toEndEquiv.toRingHom.toMonoidHom (weylRatio hE₀ hF₀ c) =
      slFinTwoWeylRatio (Fin n → C) c := by
    unfold slFinTwoWeylRatio
    refine map_weylRatio_of_smul hE₀ hF₀ _ _ toEndEquiv.toRingHom hEeq hFeq c c ?_ ?_
    · change toEndEquiv ((c : C) • E₀) = _; rw [map_smul]; exact congrArg ((c : C) • ·) hEeq
    · change toEndEquiv (((c⁻¹ : Cˣ) : C) • F₀) = _; rw [map_smul]; exact congrArg _ hFeq
  have hinj : Function.Injective toEndEquiv.toRingHom.toMonoidHom := toEndEquiv.injective
  apply (Units.map_injective hinj).eq_iff.mp; rw [map_mul, hmap, hmap, hmap]
  exact slFinTwoWeylRatio_mul_aux (Module.finrank C (Fin n → C)) (Fin n → C) le_rfl c₁ c₂

private theorem laurentPolynomial_eq_zero_of_forall_laurentEval_eq_zero
    {K : Type*} [Field K] [Infinite K] {p : LaurentPolynomial K}
    (hp : ∀ u : Kˣ, laurentEval u p = 0) : p = 0 := by
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow p
  have hf0 : f' = 0 := Polynomial.eq_zero_of_infinite_isRoot f'
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun x hx => by
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]; have h1 : Polynomial.eval x f' =
          laurentEval (Units.mk0 x hx.2) (Polynomial.toLaurent f') := by
        change Polynomial.eval₂ (algebraMap K K) x f' = _
        rw [TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_toLaurent]; rfl
      rw [h1, hf', map_mul, hp (Units.mk0 x hx.2), zero_mul])
  rw [hf0, map_zero] at hf'; have hmul := congrArg (· * LaurentPolynomial.T (-(n : ℤ))) hf'.symm
  rwa [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one] at hmul

private noncomputable def bivarLaurentEval {C B : Type*} [CommRing C] [CommRing B] [Algebra C B]
    (b₁ b₂ : Bˣ) : LaurentPolynomial (LaurentPolynomial C) →ₐ[C] B :=
  ((laurentEval (R := B) b₂).restrictScalars C).comp
    (AddMonoidAlgebra.mapAlgHom ℤ (laurentEval (R := C) b₁))

private theorem bivarLaurentEval_u₁ {C B : Type*} [CommRing C] [CommRing B] [Algebra C B]
    (b₁ b₂ : Bˣ) : Units.map (bivarLaurentEval (C := C) b₁ b₂).toRingHom.toMonoidHom
      (Units.map (algebraMap (LaurentPolynomial C)
        (LaurentPolynomial (LaurentPolynomial C))).toMonoidHom (genericUnit C)) = b₁ :=
  Units.ext <| by
    change (bivarLaurentEval (C := C) b₁ b₂) (algebraMap (LaurentPolynomial C) _
      ((genericUnit C : (LaurentPolynomial C)ˣ) : LaurentPolynomial C)) = (b₁ : B)
    rw [genericUnit_val C, bivarLaurentEval, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.mapAlgHom_C, laurentEval_T_one,
      LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self]; rfl

private theorem bivarLaurentEval_u₂ {C B : Type*} [CommRing C] [CommRing B] [Algebra C B]
    (b₁ b₂ : Bˣ) : Units.map (bivarLaurentEval (C := C) b₁ b₂).toRingHom.toMonoidHom
      (genericUnit (LaurentPolynomial C)) = b₂ := Units.ext <| by
  change (bivarLaurentEval (C := C) b₁ b₂) ((genericUnit (LaurentPolynomial C) :
    (LaurentPolynomial (LaurentPolynomial C))ˣ) : LaurentPolynomial (LaurentPolynomial C)) =
      (b₂ : B); rw [genericUnit_val (LaurentPolynomial C), bivarLaurentEval, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, LaurentPolynomial.mapAlgHom_T, laurentEval_T_one]

private theorem mapMatrix_weylRatio_algHom {C A B : Type*} [Field C]
    [CommRing A] [Algebra C A] [Algebra ℚ A] [CommRing B] [Algebra C B] [Algebra ℚ B]
    {n : ℕ} {E₀ F₀ : Matrix (Fin n) (Fin n) C} (hE₀ : IsNilpotent E₀) (hF₀ : IsNilpotent F₀)
    (f : A →ₐ[C] B) (u : Aˣ) : Matrix.GeneralLinearGroup.map f.toRingHom
      (weylRatio (hE₀.map (algebraMap C A).mapMatrix) (hF₀.map (algebraMap C A).mapMatrix) u) =
      weylRatio (hE₀.map (algebraMap C B).mapMatrix) (hF₀.map (algebraMap C B).mapMatrix)
        (Units.map f.toRingHom.toMonoidHom u) := by
  rw [mapMatrix_weylRatio]
  have hcomp : f.toRingHom.comp (algebraMap C A) = algebraMap C B := f.comp_algebraMap
  have hE : f.toRingHom.mapMatrix (E₀.map (algebraMap C A)) = E₀.map (algebraMap C B) :=
    Matrix.ext fun i j => RingHom.congr_fun hcomp (E₀ i j)
  have hF : f.toRingHom.mapMatrix (F₀.map (algebraMap C A)) = F₀.map (algebraMap C B) :=
    Matrix.ext fun i j => RingHom.congr_fun hcomp (F₀ i j)
  refine map_weylRatio_of_smul _ _ _ _ (RingHom.id _) hE hF _ _ ?_ ?_ <;>
    exact Matrix.ext fun i j => by
      simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1; exact RingHom.congr_fun hcomp _

private theorem map_bivarLaurentEval_weylRatio {C B : Type*} [Field C] [CharZero C] [CommRing B]
    [Algebra C B] [Algebra ℚ B] {n : ℕ} {E₀ F₀ : Matrix (Fin n) (Fin n) C}
    (hE₀ : IsNilpotent E₀) (hF₀ : IsNilpotent F₀) (b₁ b₂ : Bˣ) :
    let L₁ := LaurentPolynomial C; let L₂ := LaurentPolynomial L₁
    let u₁ : L₂ˣ := Units.map (algebraMap L₁ L₂).toMonoidHom (genericUnit C)
    let ev := (bivarLaurentEval (C := C) b₁ b₂).toRingHom
    let w := weylRatio (hE₀.map (algebraMap C L₂).mapMatrix)
      (hF₀.map (algebraMap C L₂).mapMatrix)
    let wB := weylRatio (hE₀.map (algebraMap C B).mapMatrix)
      (hF₀.map (algebraMap C B).mapMatrix)
    Matrix.GeneralLinearGroup.map ev (w (u₁ * genericUnit L₁)) = wB (b₁ * b₂) ∧
      Matrix.GeneralLinearGroup.map ev (w u₁) = wB b₁ ∧
      Matrix.GeneralLinearGroup.map ev (w (genericUnit L₁)) = wB b₂ := by
  intro L₁ L₂ u₁ ev w wB; refine ⟨?_, ?_, ?_⟩
  · rw [mapMatrix_weylRatio_algHom hE₀ hF₀, map_mul, bivarLaurentEval_u₁, bivarLaurentEval_u₂]
  · rw [mapMatrix_weylRatio_algHom hE₀ hF₀, bivarLaurentEval_u₁]
  · rw [mapMatrix_weylRatio_algHom hE₀ hF₀, bivarLaurentEval_u₂]

private theorem weylRatio_mul_bivar {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} {H₀ E₀ F₀ : Matrix (Fin n) (Fin n) C}
    (ht : IsSl2Triple H₀ E₀ F₀) (hE₀ : IsNilpotent E₀) (hF₀ : IsNilpotent F₀) :
    let L₁ := LaurentPolynomial C; let L₂ := LaurentPolynomial L₁
    let u₁ : L₂ˣ := Units.map (algebraMap L₁ L₂).toMonoidHom (genericUnit C)
    let w := weylRatio (hE₀.map (algebraMap C L₂).mapMatrix)
      (hF₀.map (algebraMap C L₂).mapMatrix)
    w (u₁ * genericUnit L₁) = w u₁ * w (genericUnit L₁) := by
  intro L₁ L₂ u₁ w; refine Units.ext <| Matrix.ext fun i j => sub_eq_zero.mp ?_
  set p := (w (u₁ * genericUnit L₁) : Matrix (Fin n) (Fin n) L₂) i j -
    ((w u₁ * w (genericUnit L₁) : Matrix.GeneralLinearGroup (Fin n) L₂) :
      Matrix (Fin n) (Fin n) L₂) i j
  have hzero (b₁ b₂ : Cˣ) : bivarLaurentEval b₁ b₂ p = 0 := by
    dsimp only [p]; rw [map_sub, sub_eq_zero]
    obtain ⟨hL, hR₁, hR₂⟩ := map_bivarLaurentEval_weylRatio hE₀ hF₀ b₁ b₂
    simp only [Algebra.algebraMap_self, RingHom.mapMatrix_id] at hL hR₁ hR₂
    have hC' := weylRatio_mul_field ht hE₀ hF₀ b₁ b₂; rw [← hL, ← hR₁, ← hR₂, ← map_mul] at hC'
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) C =>
      (M : Matrix (Fin n) (Fin n) C) i j) hC'
  exact LaurentPolynomial.ext fun k =>
    laurentPolynomial_eq_zero_of_forall_laurentEval_eq_zero fun b₁ => by
      simpa using congrArg (fun q : LaurentPolynomial C => q.coeff k)
        (laurentPolynomial_eq_zero_of_forall_laurentEval_eq_zero fun b₂ => hzero b₁ b₂)

/-- **Multiplicativity of the Weyl ratio.**
For any `sl₂`-triple `(H₀, E₀, F₀)` in matrices over an algebraically closed characteristic-zero
field `C` and any commutative `C`-algebra `A` (carrying its `ℚ`-algebra structure), the Weyl ratio
gives a group homomorphism `Aˣ →* GLₙ(A)`. -/
theorem weylRatio_mul {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {A : Type*} [CommRing A] [Algebra C A] [Algebra ℚ A]
    {n : ℕ} {H₀ E₀ F₀ : Matrix (Fin n) (Fin n) C}
    (ht : IsSl2Triple H₀ E₀ F₀) (hE₀ : IsNilpotent E₀) (hF₀ : IsNilpotent F₀) (c₁ c₂ : Aˣ) :
    weylRatio (hE₀.map (algebraMap C A).mapMatrix)
        (hF₀.map (algebraMap C A).mapMatrix) (c₁ * c₂) =
      weylRatio (hE₀.map (algebraMap C A).mapMatrix) (hF₀.map (algebraMap C A).mapMatrix) c₁ *
        weylRatio (hE₀.map (algebraMap C A).mapMatrix)
          (hF₀.map (algebraMap C A).mapMatrix) c₂ := by
  obtain ⟨hL, hR₁, hR₂⟩ := map_bivarLaurentEval_weylRatio hE₀ hF₀ c₁ c₂
  have hb := congrArg (Matrix.GeneralLinearGroup.map (bivarLaurentEval (C := C) c₁ c₂).toRingHom)
    (weylRatio_mul_bivar ht hE₀ hF₀); rwa [map_mul, hL, hR₁, hR₂] at hb

end WeylRatio

section CentralMaximalTorus

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_isSl2Triple_of_not_isSolvable {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] {L : Type*} [LieRing L] [LieAlgebra C L] [FiniteDimensional C L]
    (hnsolv : ¬ LieAlgebra.IsSolvable L) : ∃ h e f : L, IsSl2Triple h e f := by
  obtain ⟨S, hS⟩ := exists_leviComplement C L; have hSnt : Nontrivial S := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hrad : LieAlgebra.radical C L = ⊤ := eq_top_iff.mpr fun x _ => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ (LieAlgebra.radical C L).toSubmodule ⊔ S.toSubmodule by
          rw [hS.sup_eq_top]; trivial)
      have hb0 : b = 0 := congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : S) 0)
      simpa [hb0] using ha
    let f : L →ₗ⁅C⁆ LieAlgebra.radical C L :=
      { toFun := fun x => ⟨x, hrad.symm ▸ trivial⟩, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, map_lie' := fun {_ _} => rfl }
    have hf : Function.Injective f := fun _ _ h => congrArg Subtype.val h
    exact hnsolv hf.lieAlgebra_isSolvable
  let _ : LieAlgebra.IsKilling C S :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical C L).quotientEquivOfIsCompl S hS)
  obtain ⟨K_lie, hK_cartan, -⟩ := exists_isCartanSubalgebra_base C S
  have hroot : ∃ α : LieModule.Weight C K_lie S, α.IsNonZero := by
    by_contra! hnone; have hKbot : K_lie.toLieSubmodule = ⊥ := by
      rw [← LieAlgebra.IsKilling.biSup_corootSubmodule_eq_cartan (K := C) (L := S) K_lie]
      simp [hnone]
    have hKsub : K_lie = ⊥ := LieSubalgebra.toSubmodule_injective
      (by rw [← LieSubalgebra.coe_toLieSubmodule, hKbot]; rfl)
    have hnorm : K_lie.normalizer = ⊤ := by
      rw [hKsub]; ext x; simp [LieSubalgebra.mem_normalizer_iff]
    rw [hK_cartan.self_normalizing] at hnorm
    have hzero (z : S) : z = 0 := (Submodule.mem_bot C).mp
      (by rw [← LieSubalgebra.bot_toSubmodule, ← hKsub, hnorm]; trivial)
    exact not_subsingleton S ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  obtain ⟨α, hα⟩ := hroot; obtain ⟨h₀, e₀, f₀, ht₀, -, -⟩ :=
    LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  exact ⟨S.incl h₀, S.incl e₀, S.incl f₀,
    IsSl2Triple.map (K := C) ht₀ S.incl fun h => ht₀.h_ne_zero (Subtype.ext h)⟩

private theorem weylRatio_mem_hopfIdealPointsSubgroup {C : Type u} [Field C] [CharZero C]
    {n : ℕ} (I : HopfIdeal C (coordinateHopfAlgebra C n))
    {E F : Matrix (Fin n) (Fin n) C} (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hEI : E ∈ (I.lieSubalgebra (B := C)).map
      (tangentLieEquivMatrix (R := C) (B := C) n).toLieHom)
    (hFI : F ∈ (I.lieSubalgebra (B := C)).map
      (tangentLieEquivMatrix (R := C) (B := C) n).toLieHom)
    (c : Cˣ) : weylRatio hE hF c ∈ hopfIdealPointsSubgroup n I C := by
  let S := (I.lieSubalgebra (B := C)).map (tangentLieEquivMatrix (R := C) (B := C) n).toLieHom
  let P := hopfIdealPointsSubgroup n I C
  have h1 := nilpotentExpUnit_mem_hopfIdealPointsSubgroup n I (hE.smul (c : C)) (S.smul_mem _ hEI)
  have h2 := nilpotentExpUnit_mem_hopfIdealPointsSubgroup n I (hF.smul ((c⁻¹ : Cˣ) : C)).neg
    (S.neg_mem (S.smul_mem _ hFI))
  have h3 := nilpotentExpUnit_mem_hopfIdealPointsSubgroup n I hE.neg (S.neg_mem hEI)
  have h4 := nilpotentExpUnit_mem_hopfIdealPointsSubgroup n I hF hFI
  rw [show weylRatio hE hF c = nilpotentExpUnit (hE.smul (c : C)) *
      nilpotentExpUnit (hF.smul ((c⁻¹ : Cˣ) : C)).neg * nilpotentExpUnit (hE.smul (c : C)) *
      nilpotentExpUnit hE.neg * nilpotentExpUnit hF * nilpotentExpUnit hE.neg by
    apply Units.ext; rw [weylRatio_def, Units.val_mul, Units.val_mul, coe_scaledWeylUnit,
      coe_inv_weylUnit]; simp only [Units.val_mul, coe_nilpotentExpUnit, mul_assoc]]
  exact P.mul_mem (P.mul_mem (P.mul_mem (P.mul_mem (P.mul_mem h1 h2) h1) h3) h4) h3

private theorem unitsMap_laurentEval_genericUnit {C : Type*} [CommRing C] (c : Cˣ) :
    Units.map (laurentEval c).toRingHom.toMonoidHom (genericUnit C) = c := Units.ext <| by
  change laurentEval c ((genericUnit C : (LaurentPolynomial C)ˣ) : LaurentPolynomial C) = _
  rw [genericUnit_val C, laurentEval_T_one]

private theorem bialgHomOfWeylRatio {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {H : FiniteTypeCommHopfAlgCat.{u, u} C} {n : ℕ}
    (q : coordinateHopfAlgebra C n →ₐc[C] H.obj) (hq : Function.Surjective q)
    {H₀ E₀ F₀ : Matrix (Fin n) (Fin n) C} (ht : IsSl2Triple H₀ E₀ F₀)
    (hE₀ : IsNilpotent E₀) (hF₀ : IsNilpotent F₀)
    (hE₀_mem : E₀ ∈ ((HopfIdeal.kerOfSurjective q hq).lieSubalgebra (B := C)).map
      (tangentLieEquivMatrix (R := C) (B := C) n).toLieHom)
    (hF₀_mem : F₀ ∈ ((HopfIdeal.kerOfSurjective q hq).lieSubalgebra (B := C)).map
      (tangentLieEquivMatrix (R := C) (B := C) n).toLieHom) :
    ∃ lam : H.obj ⟶ _root_.CommHopfAlgCat.of C (LaurentPolynomial C), ∀ c : Cˣ,
      pointToGeneralLinear n
          (toConv (((laurentEval c).comp lam.hom.toAlgHom).comp q.toAlgHom)) =
        weylRatio hE₀ hF₀ c := by
  let L := LaurentPolynomial C; let Y : Matrix (Fin n) (Fin n) L := (weylRatio
    (hE₀.map (algebraMap C L).mapMatrix) (hF₀.map (algebraMap C L).mapMatrix) (genericUnit C) : _)
  have hcounit : Y.map (Bialgebra.counitAlgHom C L) = 1 := by
    have hmap := congrArg Units.val
      (mapMatrix_weylRatio_algHom hE₀ hF₀ (Bialgebra.counitAlgHom C L) (genericUnit C))
    have hu : Units.map (Bialgebra.counitAlgHom C L).toRingHom.toMonoidHom (genericUnit C) = 1 :=
      Units.ext <| by
        rw [TauCeti.MultiplicativeGroup.counitAlgHom_eq_laurentEval_one]
        exact congrArg Units.val (unitsMap_laurentEval_genericUnit (1 : Cˣ))
    rw [hu, weylRatio_one _ _] at hmap; simpa [Y] using hmap
  have hcomul : Y.map (Bialgebra.comulAlgHom C L) =
      Y.map (Algebra.TensorProduct.includeLeft (R := C) (S := C)) *
        Y.map (Algebra.TensorProduct.includeRight (R := C) (A := L) (B := L)) := by
    let _ : Algebra ℚ (L ⊗[C] L) := Algebra.compHom (L ⊗[C] L) (algebraMap ℚ C)
    let cL := Bialgebra.comulAlgHom C L
    let iL : L →ₐ[C] L ⊗[C] L := Algebra.TensorProduct.includeLeft
    let iR : L →ₐ[C] L ⊗[C] L := Algebra.TensorProduct.includeRight
    have hΔu : Units.map cL.toRingHom.toMonoidHom (genericUnit C) =
        Units.map iL.toRingHom.toMonoidHom (genericUnit C) *
          Units.map iR.toRingHom.toMonoidHom (genericUnit C) := Units.ext <| by
      change cL ((genericUnit C : Lˣ) : L) = iL _ * iR _; rw [genericUnit_val C]
      change Bialgebra.comulAlgHom C L (LaurentPolynomial.T 1) = _
      rw [Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T]; simp [iL, iR]
    have hL := mapMatrix_weylRatio_algHom hE₀ hF₀ cL (genericUnit C)
    rw [hΔu, weylRatio_mul (A := L ⊗[C] L) ht hE₀ hF₀,
      ← mapMatrix_weylRatio_algHom hE₀ hF₀ iL (genericUnit C),
      ← mapMatrix_weylRatio_algHom hE₀ hF₀ iR (genericUnit C)] at hL
    exact (congrArg Units.val hL).trans (Units.val_mul _ _)
  let φ₀ := coordinateBialgHomOfMultiplicative C n Y hcomul hcounit
  have hev (c : Cˣ) : pointToGeneralLinear n
      (toConv ((laurentEval c).comp (φ₀ : coordinateHopfAlgebra C n →ₐ[C] L))) =
      weylRatio hE₀ hF₀ c := Units.ext <| by
    rw [← map_genericMatrix_eq_coe_pointToGeneralLinear,
      show (genericMatrix C n).map
          ⇑((laurentEval c).comp (φ₀ : coordinateHopfAlgebra C n →ₐ[C] L)) =
        ((genericMatrix C n).map ⇑φ₀).map (laurentEval c) from Matrix.ext fun _ _ => rfl,
      map_genericMatrix_coordinateBialgHomOfMultiplicative]
    have hL_eq : Matrix.GeneralLinearGroup.map (laurentEval c).toRingHom
        (weylRatio (hE₀.map (algebraMap C L).mapMatrix)
          (hF₀.map (algebraMap C L).mapMatrix) (genericUnit C)) =
        weylRatio hE₀ hF₀ c := by
      rw [mapMatrix_weylRatio]
      have hcomp : (laurentEval c).toRingHom.comp (algebraMap C L) = RingHom.id C :=
        (laurentEval c).comp_algebraMap.trans Algebra.algebraMap_self
      have hE : (laurentEval c).toRingHom.mapMatrix (E₀.map (algebraMap C L)) = E₀ :=
        Matrix.ext fun i j => RingHom.congr_fun hcomp (E₀ i j)
      have hF : (laurentEval c).toRingHom.mapMatrix (F₀.map (algebraMap C L)) = F₀ :=
        Matrix.ext fun i j => RingHom.congr_fun hcomp (F₀ i j)
      refine map_weylRatio_of_smul _ _ hE₀ hF₀ (RingHom.id _) hE hF
        (Units.map (laurentEval c).toRingHom.toMonoidHom (genericUnit C)) c ?_ ?_
      · rw [unitsMap_laurentEval_genericUnit c]
        exact Matrix.ext fun i j => by
          simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
          congr 1; exact RingHom.congr_fun hcomp _
      · rw [unitsMap_laurentEval_genericUnit c]
        exact Matrix.ext fun i j => by
          simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
          congr 1; exact RingHom.congr_fun hcomp _
    simpa [Y] using congrArg Units.val hL_eq
  have hker : (HopfIdeal.kerOfSurjective q hq).toIdeal ≤
      RingHom.ker (φ₀ : coordinateHopfAlgebra C n →ₐ[C] L).toRingHom := fun x hx =>
    RingHom.mem_ker.mpr <| laurentPolynomial_eq_zero_of_forall_laurentEval_eq_zero fun c =>
      RingHom.mem_ker.mp <|
        (pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker n _ _ _).mp
          (by rw [hev c]; exact weylRatio_mem_hopfIdealPointsSubgroup _ hE₀ hF₀ hE₀_mem hF₀_mem c)
          hx
  let qCat := _root_.CommHopfAlgCat.ofHom q; let lam : H.obj ⟶ _root_.CommHopfAlgCat.of C L :=
    (quotientKerOfSurjectiveIso qCat hq).inv ≫
      liftQuotient (HopfIdeal.kerOfSurjective q hq) (_root_.CommHopfAlgCat.ofHom φ₀) hker
  refine ⟨lam, fun c => ?_⟩; have hcomp : qCat ≫ lam = _root_.CommHopfAlgCat.ofHom φ₀ := by
    dsimp [lam]; rw [← Category.assoc, comp_quotientKerOfSurjectiveIso_inv qCat hq,
      _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient]
  rw [← hev c]; congr 2
  exact AlgHom.ext fun x => congrArg (laurentEval c) (congrArg (fun f => f.hom x) hcomp)

private theorem isCocomm_of_forall_mul_comm_points {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] (P : _root_.CommHopfAlgCat.{u} C) [Algebra.FiniteType C P]
    (hcomm : ∀ x y : WithConv (P →ₐ[C] C), x * y = y * x) : _root_.Coalgebra.IsCocomm C P := by
  let _ : Algebra.FiniteType C (P ⊗[C] P) :=
    Algebra.FiniteType.trans (R := C) (S := P) (A := P ⊗[C] P) inferInstance inferInstance
  let _ : IsReduced (P ⊗[C] P) := isReduced_of_charZero C (P ⊗[C] P)
  refine _root_.Coalgebra.IsCocomm.mk (LinearMap.ext fun p =>
    eq_of_forall_algHom_apply_eq (k := C) (A := P ⊗[C] P) (K := C) fun f => ?_)
  let x := toConv (f.comp Algebra.TensorProduct.includeLeft)
  let y := toConv (f.comp Algebra.TensorProduct.includeRight)
  let fc := f.comp (Algebra.TensorProduct.comm C P P).toAlgHom
  let ev (g : P ⊗[C] P →ₐ[C] C) := congrArg (fun h : WithConv (P →ₐ[C] C) => h.ofConv p)
    (AlgHom.toConv_comp_comulAlgHom g)
  have hrhs := ev f; have hc := ev fc
  rw [show fc.comp Algebra.TensorProduct.includeLeft = y.ofConv from
        AlgHom.ext fun _ => by simp [fc, y],
      show fc.comp Algebra.TensorProduct.includeRight = x.ofConv from
        AlgHom.ext fun _ => by simp [fc, x]] at hc
  change fc (Coalgebra.comul (R := C) p) = (y * x).ofConv p at hc
  change f (Coalgebra.comul (R := C) p) = (x * y).ofConv p at hrhs
  rw [show ((TensorProduct.comm C P P).comp (Coalgebra.comul (R := C)) p) =
    (TensorProduct.comm C P P) (Coalgebra.comul (R := C) p) from rfl]
  change fc (Coalgebra.comul (R := C) p) = f (Coalgebra.comul (R := C) p)
  rw [hc, hrhs, hcomm y x]

private theorem productOfNormal_point_factorization {C : Type u} [Field C] [IsAlgClosed C]
    (H : _root_.CommHopfAlgCat.{u} C) [Algebra.FiniteType C H]
    (I J : HopfIdeal C H) (hI : I.IsNormal)
    (g : WithConv ((productOfNormal H I J hI : Type u) →ₐ[C] C)) :
    ∃ (t₀ : WithConv ((_root_.CommHopfAlgCat.quotient H I : Type u) →ₐ[C] C))
      (u₀ : WithConv ((_root_.CommHopfAlgCat.quotient H J : Type u) →ₐ[C] C)),
      mapDomain (mkImage (productMapOfNormal H I J hI)).hom g =
        quotientPointsHom H I (CommAlgCat.of C C) t₀ *
          quotientPointsHom H J (CommAlgCat.of C C) u₀ := by
  let f := productMapOfNormal H I J hI; let A := CommAlgCat.of C C
  let _ : Algebra.FiniteType C (TauCeti.CommHopfAlgCat.image f) :=
    inferInstanceAs (Algebra.FiniteType C (H ⧸ (HopfIdeal.ker f.hom).toIdeal))
  obtain ⟨g_src, hg_src⟩ :=
    mapPointsFunctor_app_surjective_of_injective C (imageι f) (imageι_injective f) g
  let iso := normalSemidirectProductIso H I J hI; let conj := quotientNormalConjugation H I J hI
  let g_coord := (mapPointsFunctor iso.inv).app A g_src
  let _ : IsMonHom.Normal (quotientGrpObjInclusion H I) :=
    (quotientGrpObjInclusion_normal_iff H I).2 hI
  let q_pt := (grpObjPointsMulEquiv conj.coordinateHopfAlgebra (Opposite.op A)).symm g_coord
  have hφ : grpObjMap (f ≫ iso.hom) = (TauCeti.GrpObj.Action.normalSemidirectMul
      (quotientGrpObjInclusion H I) (quotientGrpObjInclusion H J)).hom.hom := by
    rw [grpObjMap_comp]; exact grpObjMap_productMapOfNormal H I J hI
  have hprod :=
    mapPointsFunctor_app_grpObjPointsMulEquiv_normalSemidirect H I J hI A (f ≫ iso.hom) hφ q_pt
  rw [(grpObjPointsMulEquiv _ _).apply_symm_apply g_coord] at hprod
  have h1 : (mapPointsFunctor (f ≫ iso.hom)).app A g_coord = (mapPointsFunctor f).app A g_src := by
    simpa [g_coord, Category.assoc, iso.hom_inv_id] using
      (mapPointsFunctor_comp_app_apply (f ≫ iso.hom) iso.inv A g_src).symm
  have h2 : mapDomain (mkImage f).hom g = (mapPointsFunctor f).app A g_src := by
    change (mapPointsFunctor (mkImage f)).app A g = _; rw [← hg_src]
    simpa [mkImage_comp_imageι] using
      (mapPointsFunctor_comp_app_apply (mkImage f) (imageι f) A g_src).symm
  rw [h1, ← h2] at hprod; exact ⟨_, _, hprod⟩

/-- **Central maximal torus criterion (Lie algebra).**
A finite-type affine algebraic group over an algebraically closed field of
characteristic zero that admits a central maximal torus has a solvable Lie algebra. -/
theorem isSolvable_lieAlgebra_of_central_maximalTorus
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : FiniteTypeCommHopfAlgCat.{u, u} C)
    (T : HopfIdeal C H.obj) (hT : HopfIdeal.IsMaximalTorus C H.obj T) (hTc : T.IsCentral) :
    LieAlgebra.IsSolvable (Derivation C H (CounitAlgebra C H C)) := by
  by_contra hnsolv; obtain ⟨hL, eL, fL, htL⟩ := exists_isSl2Triple_of_not_isSolvable (C := C)
    (L := Derivation C H (CounitAlgebra C H C)) hnsolv
  obtain ⟨V, hV⟩ := TauCeti.Comodule.exists_isFaithful (k := C) (H := H.obj)
  let _ : Module.Finite C V := hV.finite; let b := Module.finBasis C V; let n := Module.finrank C V
  let q : coordinateHopfAlgebra C n →ₐc[C] H.obj := TauCeti.Comodule.coordinateBialgHom b
  have hq : Function.Surjective q :=
    (TauCeti.Comodule.coordinateBialgHom_surjective_iff_isFaithful b).mpr hV
  let ρ := tangentMatrixLieHom (B := C) q
  have hρ_inj := tangentMatrixLieHom_injective_of_surjective (B := C) q hq
  let H₀ := ρ hL; let E₀ := ρ eL; let F₀ := ρ fL; have ht₀ : IsSl2Triple H₀ E₀ F₀ :=
    htL.map ρ (fun h => htL.h_ne_zero (hρ_inj (h.trans (map_zero ρ).symm)))
  let _ : LieRing (Module.End C (Fin n → C)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra C (Module.End C (Fin n → C)) := LieAlgebra.ofAssociativeAlgebra
  let toEndEquiv : Matrix (Fin n) (Fin n) C ≃ₐ[C] Module.End C (Fin n → C) :=
    Matrix.toLinAlgEquiv'
  let toEndLieHom : Matrix (Fin n) (Fin n) C →ₗ⁅C⁆ Module.End C (Fin n → C) :=
    { toLinearMap := toEndEquiv.toLinearMap, map_lie' := fun {_ _} => by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, AlgEquiv.toLinearMap_apply,
          LieRing.of_associative_ring_bracket, map_sub, map_mul] }
  let _ : LieRingModule (Matrix (Fin n) (Fin n) C) (Fin n → C) :=
    LieRingModule.compLieHom (Fin n → C) toEndLieHom
  let _ : LieModule C (Matrix (Fin n) (Fin n) C) (Fin n → C) :=
    LieModule.compLieHom (Fin n → C) toEndLieHom
  have hnilp (X : Matrix (Fin n) (Fin n) C)
      (hX : IsNilpotent (LieModule.toEnd C (Matrix (Fin n) (Fin n) C) (Fin n → C) X)) :
      IsNilpotent X := (show toEndEquiv.symm
        (LieModule.toEnd C (Matrix (Fin n) (Fin n) C) (Fin n → C) X) = X from
      (congrArg toEndEquiv.symm (LinearMap.ext fun _ => rfl)).trans
        (toEndEquiv.symm_apply_apply X)) ▸ hX.map toEndEquiv.symm.toRingHom
  have hE₀ := hnilp E₀ ht₀.isNilpotent_toEnd_e; have hF₀ := hnilp F₀ ht₀.isNilpotent_toEnd_f
  let I_H := HopfIdeal.kerOfSurjective q hq
  have hmem_I_H (d : Derivation C H (CounitAlgebra C H C)) : ρ d ∈
      (I_H.lieSubalgebra (B := C)).map (tangentLieEquivMatrix (R := C) (B := C) n).toLieHom :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨derivationComp q d,
      (HopfIdeal.mem_lieSubalgebra_iff _ _).mpr fun x hx => by
        rw [HopfIdeal.kerOfSurjective_toIdeal] at hx
        exact (derivationComp_apply q d x).trans <| by
          have hqx : q.toAlgHom x = 0 := RingHom.mem_ker.mp hx
          rw [hqx, map_zero]; rfl,
      by rw [LieEquiv.coe_toLieHom, tangentLieEquivMatrix_apply, ← tangentMatrixLieHom_apply]⟩
  obtain ⟨lam, hlam⟩ := bialgHomOfWeylRatio q hq ht₀ hE₀ hF₀ (hmem_I_H eL) (hmem_I_H fL)
  let J := HopfIdeal.ker lam.hom; let f := productMapOfNormal H.obj T J hTc.isNormal
  let P := productOfNormal H.obj T J hTc.isNormal; let I_P := HopfIdeal.ker f.hom
  let _ : Algebra.FiniteType C P := inferInstanceAs (Algebra.FiniteType C (H ⧸ I_P.toIdeal))
  let _ : IsReduced P := isReduced_of_charZero C P
  have hT_torus : torusCommHopfAlgProperty C (FiniteTypeCommHopfAlgCat.quotient H T) :=
    ((HopfIdeal.isMaximalTorus_iff C H.obj T).mp hT).1
  let Q := _root_.CommHopfAlgCat.quotient H.obj
  let eLaur := AddMonoidAlgebra.toMultiplicativeBialgEquiv C C ℤ
  have hJ_conn : geometricallyConnectedCommHopfAlgProperty C (Q J) := by
    let eMon := MonoidAlgebra.domCongrBialgEquiv C C (AddEquiv.toMultiplicative
      (Finsupp.uniqueLinearEquiv ℤ ℤ PUnit.unit).toAddEquiv.symm)
    let Gm := TauCeti.DiagonalizableGroup.coordinateRing C
      (TauCeti.SplitTorus.characterGroup PUnit.{1})
    have hT1 : torusCommHopfAlgProperty C Gm :=
      (TauCeti.SplitTorus.splitTorus_coordinateRing C PUnit.{1}).torus C _
    have hPUnit_conn : geometricallyConnectedCommHopfAlgProperty C Gm.obj :=
      torusCommHopfAlgProperty.geometricallyConnected C _ hT1
    have hL_conn : geometricallyConnectedCommHopfAlgProperty C
        (_root_.CommHopfAlgCat.of C (LaurentPolynomial C)) :=
      geometricallyConnectedCommHopfAlgProperty.of_injective
        (eMon.toBialgHom.toAlgHom.comp eLaur.toBialgHom.toAlgHom)
        (eMon.injective.comp eLaur.injective) hPUnit_conn
    exact geometricallyConnectedCommHopfAlgProperty.of_injective
      (imageι lam).hom.toAlgHom (imageι_injective lam) hL_conn
  let _ : ConnectedSpace (PrimeSpectrum P) :=
    (geometricallyConnectedCommHopfAlgProperty.productOfNormal H.obj T J hTc.isNormal
      (torusCommHopfAlgProperty.geometricallyConnected C _ hT_torus) hJ_conn).connectedSpace
  have hT_ss (t₀ : WithConv ((Q T : Type u) →ₐ[C] C)) : IsSemisimplePoint t₀ := by
    let HT := FiniteTypeCommHopfAlgCat.quotient H T
    let _ : Algebra.FiniteType C ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} C)
      (_root_.CommHopfAlgCat.{u} C)).obj HT) := HT.property
    obtain ⟨r, ⟨isoT⟩⟩ := (TauCeti.splitTorusCommHopfAlgProperty_iff C HT).mp
      (torusCommHopfAlgProperty.split C HT hT_torus)
    let _ : Algebra.FiniteType C ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} C)
      (_root_.CommHopfAlgCat.{u} C)).obj (TauCeti.DiagonalizableGroup.coordinateRing C
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))) :=
      (TauCeti.DiagonalizableGroup.coordinateRing C
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).property
    let eTCat :=
      (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} C) (_root_.CommHopfAlgCat.{u} C)).mapIso isoT
    obtain ⟨s₀, hs₀⟩ := mapDomain_surjective_of_injective C eTCat.inv
      (ConcreteCategory.bijective_of_isIso eTCat.inv).1 t₀
    exact hs₀ ▸ ((isSemisimplePoint_mapDomain_iff (_root_.CommHopfAlgCat.ofIso eTCat.symm) s₀).mpr
      (TauCeti.DiagonalizableGroup.isSemisimplePoint s₀))
  let ιJ := imageι lam; have hιJ := imageι_injective lam
  have hJ_ss_comm : (∀ u₀ : WithConv ((Q J : Type u) →ₐ[C] C), IsSemisimplePoint u₀) ∧
      (∀ u₁ u₂ : WithConv ((Q J : Type u) →ₐ[C] C), u₁ * u₂ = u₂ * u₁) :=
    let mdJ := mapDomain_surjective_of_injective C ιJ hιJ
    ⟨fun u₀ => by
      obtain ⟨c₀, hc₀⟩ := mdJ u₀; obtain ⟨m₀, hm₀⟩ := mapDomain_surjective_of_injective C
        (_root_.CommHopfAlgCat.ofHom eLaur.toBialgHom) eLaur.injective c₀
      exact hc₀ ▸ (hm₀ ▸ ((isSemisimplePoint_mapDomain_iff eLaur m₀).mpr
        (TauCeti.DiagonalizableGroup.isSemisimplePoint m₀))).mapDomain ιJ.hom,
    fun u₁ u₂ => by
      obtain ⟨c₁, hc₁⟩ := mdJ u₁; obtain ⟨c₂, hc₂⟩ := mdJ u₂
      rw [← hc₁, ← hc₂, ← map_mul, ← map_mul]; congr 1
      exact (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := C) (A := C)).injective
        (by rw [map_mul, map_mul, mul_comm])⟩
  let A := CommAlgCat.of C C; let QPH := quotientPointsHom H.obj
  let pnf := productOfNormal_point_factorization H.obj T J hTc.isNormal
  have hp_cent (t₀ : WithConv ((Q T : Type u) →ₐ[C] C)) :=
    isCentralPoint_of_mem_quotientPointsSubgroup H.obj T hTc A
      (quotientPointsHom_mem_quotientPointsSubgroup _ _ _ t₀)
  have hP_comm (g₁ g₂ : WithConv (P →ₐ[C] C)) : g₁ * g₂ = g₂ * g₁ := by
    obtain ⟨t₁, u₁, hg₁⟩ := pnf g₁; obtain ⟨t₂, u₂, hg₂⟩ := pnf g₂
    let p₁ := QPH T A t₁; let q₁ := QPH J A u₁; let p₂ := QPH T A t₂; let q₂ := QPH J A u₂
    have hp₁ : IsCentralPoint p₁ := hp_cent t₁; have hp₂ : IsCentralPoint p₂ := hp_cent t₂
    have hq12 : q₁ * q₂ = q₂ * q₁ := by simp only [q₁, q₂, ← map_mul, hJ_ss_comm.2 u₁ u₂]
    apply BialgHom.mapDomain_injective_of_surjective (mkImage f).hom (mkImage_surjective f)
    rw [map_mul, map_mul, hg₁, hg₂]
    change p₁ * q₁ * (p₂ * q₂) = p₂ * q₂ * (p₁ * q₁)
    calc p₁ * q₁ * (p₂ * q₂)
        = p₁ * (q₁ * p₂) * q₂ := by simp only [mul_assoc]
      _ = p₁ * (p₂ * q₁) * q₂ := by rw [(hp₂.commute q₁).symm.eq]
      _ = (p₁ * p₂) * (q₁ * q₂) := by simp only [mul_assoc]
      _ = (p₂ * p₁) * (q₂ * q₁) := by rw [(hp₁.commute p₂).eq, hq12]
      _ = p₂ * (p₁ * q₂) * q₁ := by simp only [mul_assoc]
      _ = p₂ * (q₂ * p₁) * q₁ := by rw [(hp₁.commute q₂).eq]
      _ = p₂ * q₂ * (p₁ * q₁) := by simp only [mul_assoc]
  let _ : _root_.Coalgebra.IsCocomm C P := isCocomm_of_forall_mul_comm_points P hP_comm
  have hP_ss (g : WithConv (P →ₐ[C] C)) : IsSemisimplePoint g := by
    obtain ⟨t₀, u₀, hg⟩ := pnf g; let p := QPH T A t₀; let u := QPH J A u₀
    have hpu_ss : IsSemisimplePoint (p * u) :=
      ((hT_ss t₀).mapDomain (mkQuotient H.obj T).hom).mul_of_commute
        ((hJ_ss_comm.1 u₀).mapDomain (mkQuotient H.obj J).hom) ((hp_cent t₀).commute u)
    rw [← hg, mapDomain_apply] at hpu_ss
    exact (isSemisimplePoint_mapDomain_iff_of_surjective (mkImage f).hom
      (mkImage_surjective f) g).mp hpu_ss
  have hT_le_J : T ≤ J := (((HopfIdeal.isMaximalTorus_iff C H.obj T).mp hT).2 I_P
    (TauCeti.torusCommHopfAlgProperty_of_isSemisimplePoint
      (FiniteTypeCommHopfAlgCat.of C P) hP_ss)
    (ker_productMapOfNormal_le_left H.obj T J hTc.isNormal)).trans
    (ker_productMapOfNormal_le_right H.obj T J hTc.isNormal)
  let c₂ : Cˣ := Units.mk0 (2 : C) two_ne_zero
  let g₂ : WithConv (H.obj →ₐ[C] C) := toConv ((laurentEval c₂).comp lam.hom.toAlgHom)
  have hg₂_mem : g₂ ∈ quotientPointsSubgroup H.obj T A := by
    rw [mem_quotientPointsSubgroup_iff]; intro x hx
    simp [g₂, (HopfIdeal.mem_ker lam.hom).mp (hT_le_J hx)]
  let g₂' := Derivation.pointInCounitAlgebra (H := H.obj) C g₂
  have hg₂'_eq : g₂' = AlgHom.mapValue (H := H.obj)
      (CounitAlgebra.algEquivSelf C H.obj C).symm.toAlgHom g₂ :=
    WithConv.ofConv_injective <| AlgHom.ext fun _ => by
      rw [Derivation.pointInCounitAlgebra_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
        AlgHom.comp_apply]; exact (CounitAlgebra.algEquivSelf_symm_apply C H.obj C _).symm
  have had : Derivation.adDerivation C g₂' eL = eL :=
    Derivation.adDerivation_eq_self_of_isCentralPoint eL
      (hg₂'_eq ▸ (isCentralPoint_of_mem_quotientPointsSubgroup H.obj T hTc A hg₂_mem).mapValue _)
  have hE₀_conj : (weylRatio hE₀ hF₀ c₂ : Matrix (Fin n) (Fin n) C) * E₀ *
      (((weylRatio hE₀ hF₀ c₂)⁻¹ : Matrix.GeneralLinearGroup (Fin n) C) :
        Matrix (Fin n) (Fin n) C) = E₀ := by
    have hρ_ad := congrArg ρ had; rw [tangentMatrixLieHom_apply, derivationComp_adDerivation,
      tangentMatrix_adDerivation] at hρ_ad
    let glC := CounitAlgebra C (coordinateHopfAlgebra C n) C
    let g₂'' : WithConv (H.obj →ₐ[C] glC) := g₂'
    have hg₂'' (z : H.obj) : g₂''.ofConv z = g₂.ofConv z :=
      Derivation.pointInCounitAlgebra_apply C g₂ z
    have hcounit_eq : counitPointsMulEquiv n (mapDomain (A := glC) q g₂') =
        weylRatio hE₀ hF₀ c₂ := Units.ext <| Matrix.ext fun i j => by
      rw [counitPointsMulEquiv_apply, ← hlam c₂, pointToGeneralLinear_apply]
      change CounitAlgebra.algEquivSelf C _ C ((mapDomain (A := glC) q g₂'').ofConv _) = _
      rw [mapDomain_apply_apply, CounitAlgebra.algEquivSelf_apply, hg₂'']; rfl
    rw [hcounit_eq] at hρ_ad; simpa [ρ, E₀, tangentMatrixLieHom_apply] using hρ_ad
  rw [weylRatio_conj_e (R := C) (hE := hE₀) (hF := hF₀) (ht := ht₀) c₂] at hE₀_conj
  have h3E : (3 : C) • E₀ = 0 := by
    have hsub : ((c₂ : C) ^ 2 - 1) • E₀ = 0 := by rw [sub_smul, one_smul, hE₀_conj, sub_self]
    rwa [show (c₂ : C) ^ 2 - 1 = 3 by have hc2 : (c₂ : C) = 2 := rfl; rw [hc2]; norm_num] at hsub
  exact ht₀.e_ne_zero ((smul_eq_zero.mp h3E).resolve_left (by norm_num))

/-- **Central maximal torus criterion (geometric solvability).**
A connected finite-type affine algebraic group over an algebraically closed field of
characteristic zero that admits a central maximal torus is geometrically solvable. -/
theorem geometricallySolvablePoints_of_central_maximalTorus
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : FiniteTypeCommHopfAlgCat.{u, u} C) [ConnectedSpace (PrimeSpectrum H)]
    (T : HopfIdeal C H.obj) (hT : HopfIdeal.IsMaximalTorus C H.obj T) (hTc : T.IsCentral) :
    geometricallySolvablePointsCommHopfAlgProperty C H.obj :=
  let _ : LieAlgebra.IsSolvable (Derivation C H (CounitAlgebra C H C)) :=
    isSolvable_lieAlgebra_of_central_maximalTorus H T hT hTc
  geometricallySolvablePointsCommHopfAlgProperty.of_isSolvable_lie

end CentralMaximalTorus

section RegularCocharacter

private theorem exists_cochar_avoiding_finite {r : ℕ}
    (S : Finset (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) (hS : ∀ χ ∈ S, χ ≠ 1) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ, ∀ χ ∈ S, ψ χ ≠ 1 := by
  let M : ℕ := S.sup fun χ => Finset.univ.sup fun i : Fin r => (χ.toAdd ⟨i⟩).natAbs
  let B : ℕ := M + 2; let ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ :=
    (TauCeti.SplitTorus.cocharEquiv).symm fun i : ULift.{u} (Fin r) => (B : ℤ) ^ (i.down : ℕ)
  refine ⟨ψ, fun χ hχ h1 => ?_⟩; have hne : ∃ i : Fin r, χ.toAdd ⟨i⟩ ≠ 0 := by
    by_contra! hall; exact hS χ hχ (Multiplicative.toAdd.injective (Finsupp.ext fun ⟨i⟩ => hall i))
  let nz := Finset.univ.filter fun i : Fin r => χ.toAdd ⟨i⟩ ≠ 0
  have hnz : nz.Nonempty := let ⟨i, hi⟩ := hne; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin r := nz.max' hnz
  have hk_ne : χ.toAdd ⟨k⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz)).2
  have hpair0 : (∑ i : Fin r, χ.toAdd ⟨i⟩ * (B : ℤ) ^ (i : ℕ)) = 0 := by
    have hp : TauCeti.DiagonalizableGroup.pairing χ ψ = 0 := by
      rw [TauCeti.DiagonalizableGroup.pairing_def, h1, toAdd_one]
    rw [show χ = Multiplicative.ofAdd χ.toAdd from rfl, TauCeti.SplitTorus.pairing_ofAdd_eq,
      Equiv.apply_symm_apply, Finsupp.sum_fintype _ _ fun _ => zero_mul _] at hp
    rw [← hp]; exact Fintype.sum_bijective (fun i : Fin r => ULift.up.{u} i)
      ⟨fun _ _ h => congrArg ULift.down h, fun ⟨i⟩ => ⟨i, rfl⟩⟩ _ _ fun _ => rfl
  have hbound (i : Fin r) : |χ.toAdd ⟨i⟩| ≤ (B : ℤ) - 1 := by
    have h1le : (χ.toAdd ⟨i⟩).natAbs ≤ M :=
      (Finset.le_sup (f := fun j : Fin r => (χ.toAdd ⟨j⟩).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun χ => Finset.univ.sup fun j : Fin r => (χ.toAdd ⟨j⟩).natAbs) hχ)
    have h2 : |χ.toAdd ⟨i⟩| = ((χ.toAdd ⟨i⟩).natAbs : ℤ) := (Int.natCast_natAbs _).symm; omega
  let F := Finset.univ.filter (· < k)
  have hsplit : (∑ i : Fin r, χ.toAdd ⟨i⟩ * (B : ℤ) ^ (i : ℕ)) =
      χ.toAdd ⟨k⟩ * (B : ℤ) ^ (k : ℕ) + ∑ i ∈ F, χ.toAdd ⟨i⟩ * (B : ℤ) ^ (i : ℕ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; congr 1
    refine (Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
      ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩) fun i hi hni => ?_).symm
    have hgt : k < i := lt_of_le_of_ne (not_lt.mp fun hlt =>
      hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) (Finset.mem_erase.mp hi).1.symm
    have h0 : χ.toAdd ⟨i⟩ = 0 := by_contra fun hci => absurd
      (Finset.le_max' nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) (not_le_of_gt hgt)
    simp [h0]
  have heq_neg := eq_neg_of_add_eq_zero_left (hsplit ▸ hpair0)
  have hBnn : (0 : ℤ) ≤ B := Int.natCast_nonneg B
  have habs_lhs : (B : ℤ) ^ (k : ℕ) ≤ |χ.toAdd ⟨k⟩ * (B : ℤ) ^ (k : ℕ)| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hBnn _)]
    exact le_mul_of_one_le_left (pow_nonneg hBnn _) (Int.one_le_abs hk_ne)
  have habs_rhs : |∑ i ∈ F, χ.toAdd ⟨i⟩ * (B : ℤ) ^ (i : ℕ)| ≤ (B : ℤ) ^ (k : ℕ) - 1 := calc
    _ ≤ ∑ i ∈ F, |χ.toAdd ⟨i⟩ * (B : ℤ) ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ F, ((B : ℤ) - 1) * (B : ℤ) ^ (i : ℕ) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hBnn _)]
      exact mul_le_mul_of_nonneg_right (hbound i) (pow_nonneg hBnn _)
    _ = ∑ j ∈ F.image Fin.val, ((B : ℤ) - 1) * (B : ℤ) ^ j := by
      rw [Finset.sum_image fun _ _ _ _ h => Fin.ext h]
    _ ≤ ∑ j ∈ Finset.range (k : ℕ), ((B : ℤ) - 1) * (B : ℤ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hi =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) fun _ _ _ =>
        mul_nonneg (sub_nonneg.mpr (by omega)) (pow_nonneg hBnn _)
    _ = (B : ℤ) ^ (k : ℕ) - 1 := by
      simp_rw [show ∀ j, ((B : ℤ) - 1) * (B : ℤ) ^ j = (B : ℤ) ^ (j + 1) - (B : ℤ) ^ j from
        fun _ => by ring]; rw [Finset.sum_range_sub (fun j => (B : ℤ) ^ j), pow_zero]
  rw [heq_neg, abs_neg] at habs_lhs; omega

private theorem leviDefiningHopfIdeal_identityComponent_eq_centralizer
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : FiniteTypeCommHopfAlgCat.{u, u} C) {r : ℕ}
    (q_T : H.obj →ₐc[C] MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights q_T, ψ χ ≠ 1) :
    (centralizerHopfIdeal q_T).identityComponent =
      (TauCeti.Cocharacter.leviDefiningHopfIdeal (q_T.cocharacter ψ)).identityComponent := by
  let l := q_T.cocharacter ψ; let I_Z := centralizerHopfIdeal q_T
  let I_L := TauCeti.Cocharacter.leviDefiningHopfIdeal l
  let uliftZ : Multiplicative ℤ ≃* Multiplicative (ULift.{u} ℤ) := AddEquiv.toMultiplicative
    (⟨⟨ULift.up, ULift.down, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩ : ℤ ≃+ ULift.{u} ℤ)
  let ψu := uliftZ.toMonoidHom.comp ψ
  have hIL_eq : I_L = centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom C ψu).comp q_T) := by
    dsimp [I_L, l]; rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
      BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter]
    have hcomp : (MonoidAlgebra.mapDomainBialgHom C ψ).comp q_T =
        (MonoidAlgebra.mapDomainBialgHom C uliftZ.symm.toMonoidHom).comp
          ((MonoidAlgebra.mapDomainBialgHom C ψu).comp q_T) := by
      rw [← BialgHom.comp_assoc (MonoidAlgebra.mapDomainBialgHom C uliftZ.symm.toMonoidHom),
        ← MonoidAlgebra.mapDomainBialgHom_comp,
        show uliftZ.symm.toMonoidHom.comp ψu = ψ from MonoidHom.ext fun _ => rfl]
    rw [hcomp]; exact BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_leftInverse _
      uliftZ.symm.toMonoidHom uliftZ.toMonoidHom (by ext; rfl)
  have hIL_le_IZ : I_L ≤ I_Z :=
    hIL_eq ▸ BialgHom.centralizerHopfIdeal_comp_le q_T (MonoidAlgebra.mapDomainBialgHom C ψu)
  let IZ0 := I_Z.identityComponent; let IL0 := I_L.identityComponent
  have hIL0_le_IZ0 := HopfIdeal.identityComponent_le_of_le
    (hIL_le_IZ.trans (HopfIdeal.le_identityComponent I_Z))
    (HopfIdeal.geometricallyConnected_identityComponent I_Z)
  have hlie_le : (IL0.lieSubalgebra (B := C)).toSubmodule ≤
      (IZ0.lieSubalgebra (B := C)).toSubmodule := by
    intro d hd; rw [LieSubalgebra.mem_toSubmodule, HopfIdeal.lieSubalgebra_identityComponent,
      hIL_eq] at hd; rw [LieSubalgebra.mem_toSubmodule, HopfIdeal.lieSubalgebra_identityComponent]
    let x := (Derivation.cotangentLinearEquiv (R := C) (A := H.obj) (B := C)).symm d
    have hx : Derivation.cotangentLinearEquiv (R := C) (A := H.obj) (B := C) x = d :=
      LinearEquiv.apply_symm_apply _ _
    rw [← hx,
      cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_mapDomainBialgHom_comp_iff]
      at hd
    rw [← hx, BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff]
    refine le_iff_mem_imp_mem.mp (iSup₂_le fun χ hχ => ?_) hd
    by_cases h1 : χ = 1; · subst h1; exact le_rfl
    · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h1 fun hmem =>
        hψ χ hmem (uliftZ.injective (MonoidHom.mem_ker.mp hχ))]; exact bot_le
  have hfinrank : Module.finrank C (Derivation C (H ⧸ IL0.toIdeal)
        (CounitAlgebra C (H ⧸ IL0.toIdeal) C)) ≤
      Module.finrank C (Derivation C (H ⧸ IZ0.toIdeal)
        (CounitAlgebra C (H ⧸ IZ0.toIdeal) C)) := by
    rw [(HopfIdeal.quotientLieEquiv (B := C) IL0).toLinearEquiv.finrank_eq,
      (HopfIdeal.quotientLieEquiv (B := C) IZ0).toLinearEquiv.finrank_eq]
    exact Submodule.finrank_mono hlie_le
  let _ : Algebra.FiniteType C (H ⧸ IZ0.toIdeal) :=
    (FiniteTypeCommHopfAlgCat.quotient H IZ0).property
  let _ : Algebra.FiniteType C (H ⧸ IL0.toIdeal) :=
    (FiniteTypeCommHopfAlgCat.quotient H IL0).property
  exact (HopfIdeal.eq_of_le_of_finrank_quotientLie_le hIL0_le_IZ0
    (TauCeti.smoothCommHopfAlgProperty_of_charZero C _)
    (HopfIdeal.geometricallyConnected_identityComponent I_L).connectedSpace
    (TauCeti.smoothCommHopfAlgProperty_of_charZero C _)
    (HopfIdeal.geometricallyConnected_identityComponent I_Z).connectedSpace hfinrank).symm

private theorem isMaximalTorus_map_mkQuotient_of_le
    {C : Type u} [Field C] (H : FiniteTypeCommHopfAlgCat.{u, u} C)
    (I T : HopfIdeal C H.obj) (hI_le : I ≤ T) (hT : HopfIdeal.IsMaximalTorus C H.obj T) :
    HopfIdeal.IsMaximalTorus C (FiniteTypeCommHopfAlgCat.quotient H I).obj
      (T.map (mkQuotient H.obj I).hom) := by
  let FTQ (K : FiniteTypeCommHopfAlgCat.{u, u} C) := FiniteTypeCommHopfAlgCat.quotient K
  let H_I := FTQ H I; let q0 := (mkQuotient H.obj I).hom
  have hq0 := mkQuotient_surjective H.obj I; let T' := T.map q0
  have hT_torus := ((HopfIdeal.isMaximalTorus_iff C H.obj T).mp hT).1
  have hT'_torus : torusCommHopfAlgProperty C (FTQ H_I T') :=
    let isoFT : FTQ H T ≅ FTQ H_I T' := ObjectProperty.isoMk _
      (_root_.CommHopfAlgCat.Hom.quotientIsoQuotientQuotient (mkQuotient H.obj I) rfl hI_le)
    (torusCommHopfAlgProperty C).prop_of_iso isoFT hT_torus
  rw [HopfIdeal.isMaximalTorus_iff]; refine ⟨hT'_torus, fun J' hJ'_torus hJ'_le => ?_⟩
  let J := J'.comapOfSurjective q0 hq0; have hcomap_T' : T'.comapOfSurjective q0 hq0 = T := by
    simpa [T', q0] using HopfIdeal.comapOfSurjective_map_mkBialgHom hI_le
  have hJ_le_T : J ≤ T := hcomap_T' ▸ fun x hx => by
    rw [HopfIdeal.mem_comapOfSurjective] at hx ⊢; exact hJ'_le hx
  have hJ_torus : torusCommHopfAlgProperty C (FTQ H J) :=
    let isoFJ : FTQ H J ≅ FTQ H_I J' := ObjectProperty.isoMk _
      (_root_.CommHopfAlgCat.Hom.quotientIsoOfSurjective (mkQuotient H.obj I) hq0 J')
    (torusCommHopfAlgProperty C).prop_of_iso isoFJ.symm hJ'_torus
  rw [← HopfIdeal.map_comapOfSurjective J' q0 hq0]
  exact HopfIdeal.map_mono q0
    (((HopfIdeal.isMaximalTorus_iff C H.obj T).mp hT).2 J hJ_torus hJ_le_T)

private theorem isCentral_map_mkQuotient_of_centralizer_le
    {C : Type u} [Field C] (H : FiniteTypeCommHopfAlgCat.{u, u} C)
    (I T : HopfIdeal C H.obj) {r : ℕ}
    (isoT : TauCeti.DiagonalizableGroup.coordinateRing C
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) ≅
      FiniteTypeCommHopfAlgCat.quotient H T)
    (q_T : H.obj →ₐc[C] MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    (hq_eq : q_T = (FiniteTypeCommHopfAlgCat.toBialgHom isoT.inv).comp (mkQuotient H.obj T).hom)
    (hIZ_le : centralizerHopfIdeal q_T ≤ I) : (T.map (mkQuotient H.obj I).hom).IsCentral := by
  let toBH {X Y : FiniteTypeCommHopfAlgCat.{u, u} C} (f : X ⟶ Y) :=
    FiniteTypeCommHopfAlgCat.toBialgHom f
  let q0 := (mkQuotient H.obj I).hom
  have hq0 := mkQuotient_surjective H.obj I; rw [isCentral_iff_forall_isCentralPoint]
  intro A t' ht'; rw [mem_quotientPointsSubgroup_iff] at ht'; rw [isCentralPoint_def]
  intro B _ _ φ g'; let t : WithConv (H.obj →ₐ[C] A) := mapDomain q0 t'
  have ht_vanish : ∀ x ∈ T, t.ofConv x = 0 := fun x hx => by
    rw [mapDomain_apply_apply]; exact ht' (q0 x) (HopfIdeal.mem_map_of_mem q0 hx)
  let tLift := liftQuotientPoint H.obj T A t ht_vanish
  let s : WithConv (MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[C] A) :=
    mapDomain (toBH isoT.hom) tLift
  have hs_eq : mapDomain q_T s = t := WithConv.ofConv_injective <| AlgHom.ext fun x => by
    rw [mapDomain_apply_apply]; dsimp only [s]; rw [mapDomain_apply_apply]
    have hcomp_id : toBH isoT.hom (q_T x) = (mkQuotient H.obj T).hom x := by
      rw [hq_eq, BialgHom.comp_apply]
      change ((FiniteTypeCommHopfAlgCat.toBialgHom isoT.hom).comp
        (FiniteTypeCommHopfAlgCat.toBialgHom isoT.inv)) ((mkQuotient H.obj T).hom x) = _
      rw [← FiniteTypeCommHopfAlgCat.toBialgHom_comp, isoT.inv_hom_id,
        FiniteTypeCommHopfAlgCat.toBialgHom_id]; rfl
    rw [hcomp_id, mkQuotient_apply, ← quotientPointsHom_apply_apply H.obj T A tLift x,
      quotientPointsHom_liftQuotientPoint]
  let g : WithConv (H.obj →ₐ[C] B) := mapDomain q0 g'
  have hg_ker : (centralizerHopfIdeal q_T).toIdeal ≤ RingHom.ker (g.ofConv : H.obj →+* B) :=
    fun x hx => by
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom, mapDomain_apply_apply,
      (mkQuotient_eq_zero_iff H.obj I x).mpr (hIZ_le hx), map_zero]
  have hcomm_g := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker q_T hg_ker
    (AlgHom.id C B) (AlgHom.mapValue φ s)
  have hleft : AlgHom.mapValue (AlgHom.id C B) g = mapDomain q0 g' :=
    WithConv.ofConv_injective (AlgHom.ext fun x => by simp [g])
  have hright : mapDomain q_T (AlgHom.mapValue φ s) =
      mapDomain q0 (AlgHom.mapValue φ t') := WithConv.ofConv_injective <| AlgHom.ext fun x => by
    rw [mapDomain_apply_apply, mapDomain_apply_apply]
    change (AlgHom.mapValue φ s).ofConv (q_T x) = (AlgHom.mapValue φ t').ofConv (q0 x)
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.mapValue_apply,
      WithConv.ofConv_toConv, AlgHom.comp_apply]; congr 1; rw [mapDomain_apply_apply]
    have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv hs_eq) x
    rw [mapDomain_apply_apply,
      mapDomain_apply_apply] at h1; rw [h1]; exact mapDomain_apply_apply q0 t' x
  rw [hleft, hright] at hcomm_g
  exact BialgHom.mapDomain_injective_of_surjective q0 hq0 (by rw [map_mul, map_mul,
    hcomm_g.symm.eq])

/-- **Existence of a regular cocharacter.**
Every finite-type affine algebraic group over an algebraically closed field of
characteristic zero admits a cocharacter whose connected dynamic Levi subgroup (the identity
component of its centralizer) is geometrically solvable. -/
theorem exists_regular_cocharacter_of_connected
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : FiniteTypeCommHopfAlgCat.{u, u} C) :
    ∃ l : H.obj →ₐc[C] LaurentPolynomial C,
      geometricallySolvablePointsCommHopfAlgProperty C
        (FiniteTypeCommHopfAlgCat.quotient H
          (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent).obj := by
  let toBH {X Y : FiniteTypeCommHopfAlgCat.{u, u} C} (f : X ⟶ Y) :=
    FiniteTypeCommHopfAlgCat.toBialgHom f
  let FTQ (K : FiniteTypeCommHopfAlgCat.{u, u} C) := FiniteTypeCommHopfAlgCat.quotient K
  obtain ⟨T, hT⟩ := HopfIdeal.exists_isMaximalTorus (k := C) (H := H)
  have hT_torus := ((HopfIdeal.isMaximalTorus_iff C H.obj T).mp hT).1
  obtain ⟨r, ⟨isoT⟩⟩ := (TauCeti.splitTorusCommHopfAlgProperty_iff C _).mp
    (torusCommHopfAlgProperty.split C _ hT_torus)
  let q_T : H.obj →ₐc[C] MonoidAlgebra C (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    (toBH isoT.inv).comp (mkQuotient H.obj T).hom
  have hq_T : Function.Surjective q_T :=
    (ConcreteCategory.bijective_of_isIso isoT.inv).2.comp (mkQuotient_surjective H.obj T)
  have hker_qT : HopfIdeal.kerOfSurjective q_T hq_T = T := HopfIdeal.ext fun x => by
    rw [HopfIdeal.mem_kerOfSurjective]
    have hinj : Function.Injective (toBH isoT.inv) :=
      (ConcreteCategory.bijective_of_isIso isoT.inv).1
    change toBH isoT.inv ((mkQuotient H.obj T).hom x) = 0 ↔ x ∈ T
    rw [← map_zero (toBH isoT.inv), hinj.eq_iff, mkQuotient_eq_zero_iff]
  have hW_fin := Derivation.finite_nontrivialAdjointWeights q_T
  obtain ⟨ψ, hψ⟩ := exists_cochar_avoiding_finite hW_fin.toFinset fun χ hχ =>
    ((Derivation.mem_nontrivialAdjointWeights).mp (hW_fin.mem_toFinset.mp hχ)).1
  let I_Z := centralizerHopfIdeal q_T; let I_Z0 := I_Z.identityComponent
  have hIZ_le_T : I_Z ≤ T := hker_qT ▸ BialgHom.centralizerHopfIdeal_le_kerOfSurjective q_T hq_T
  have hIZ0_le_T := HopfIdeal.identityComponent_le_of_le hIZ_le_T
    (torusCommHopfAlgProperty.geometricallyConnected C _ hT_torus)
  have hIZ0_eq := leviDefiningHopfIdeal_identityComponent_eq_centralizer H q_T ψ fun χ hχ =>
    hψ χ (hW_fin.mem_toFinset.mpr hχ)
  let _ : ConnectedSpace (PrimeSpectrum (FTQ H I_Z0)) :=
    (HopfIdeal.geometricallyConnected_identityComponent I_Z).connectedSpace
  exact ⟨q_T.cocharacter ψ, hIZ0_eq ▸ geometricallySolvablePoints_of_central_maximalTorus
    (FTQ H I_Z0) _ (isMaximalTorus_map_mkQuotient_of_le H I_Z0 T hIZ0_le_T hT)
    (isCentral_map_mkQuotient_of_centralizer_le H I_Z0 T isoT q_T rfl
      (HopfIdeal.le_identityComponent I_Z))⟩

end RegularCocharacter

section Witnesses

private theorem not_isSolvable_of_isSl2Triple {C : Type*} [Field C] [CharZero C]
    {L : Type*} [LieRing L] [LieAlgebra C L] {h e f : L} (ht : IsSl2Triple h e f) :
    ¬ LieAlgebra.IsSolvable L := by
  intro hsolv; have hmem (k : ℕ) : h ∈ LieAlgebra.derivedSeries C L k ∧
      e ∈ LieAlgebra.derivedSeries C L k ∧ f ∈ LieAlgebra.derivedSeries C L k := by
    induction k with | zero => simp [LieAlgebra.derivedSeries_def] | succ k ih =>
      rcases ih with ⟨hh, he, hf⟩; let d := LieAlgebra.derivedSeries C L k
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def]
      refine ⟨ht.lie_e_f ▸ LieSubmodule.lie_mem_lie he hf, ?_, ?_⟩
      · have h2 : (2 : C) • e ∈ ⁅d, d⁆ := ht.lie_h_e_smul C ▸ LieSubmodule.lie_mem_lie hh he
        simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : C) ≠ 0)] using
          SMulMemClass.smul_mem (2 : C)⁻¹ h2
      · have h2f : -((2 : C) • f) ∈ ⁅d, d⁆ := ht.lie_lie_smul_f C ▸ LieSubmodule.lie_mem_lie hh hf
        simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : C) ≠ 0)] using
          SMulMemClass.smul_mem (-(2 : C)⁻¹) h2f
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable C L
  have he := (hmem k).2.1; rw [hk] at he; exact ht.e_ne_zero he

/-- **Non-solvability witness (`SL₂`).**
The Lie algebra of the special linear group `SL₂` over a field of characteristic zero is not
solvable. -/
theorem not_isSolvable_lieAlgebra_sl2 {C : Type u} [Field C] [CharZero C] :
    ¬ LieAlgebra.IsSolvable (Derivation C
      (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2)
      (CounitAlgebra C (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2) C)) := by
  intro hsolv
  have htrans : ∀ {H₁ H₂ : _root_.CommHopfAlgCat.{u} C}, H₁ = H₂ →
      LieAlgebra.IsSolvable (Derivation C H₁ (CounitAlgebra C H₁ C)) →
      LieAlgebra.IsSolvable (Derivation C H₂ (CounitAlgebra C H₂ C)) := by
    rintro H₁ _ rfl h; exact h
  have hderiv :=
    htrans (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj (R := C) 2) hsolv
  exact not_isSolvable_of_isSl2Triple (C := C) (isSl2Triple_single (R := C) (zero_ne_one :
    (0 : Fin 2) ≠ 1)) ((LieAlgebra.solvable_iff_equiv_solvable
    (TauCeti.SpecialLinear.tangentLieEquivSl (R := C) (B := C) 2)).mp hderiv)

/-- **Regular cocharacter witness (`SL₂`).**
Although `SL₂` is not solvable, it admits a regular cocharacter whose connected dynamic Levi
subgroup is geometrically solvable. -/
theorem exists_regular_cocharacter_sl2 {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ l : (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2).obj →ₐc[C]
        LaurentPolynomial C,
      geometricallySolvablePointsCommHopfAlgProperty C
        (FiniteTypeCommHopfAlgCat.quotient
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2)
          (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent).obj := by
  let SL2 := TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2
  exact exists_regular_cocharacter_of_connected SL2

private theorem gm_isMaximalTorus_and_isCentral_bot {C : Type u} [Field C] :
    let Gm := TauCeti.DiagonalizableGroup.coordinateRing C
      (TauCeti.SplitTorus.characterGroup PUnit.{1})
    ConnectedSpace (PrimeSpectrum Gm) ∧ HopfIdeal.IsMaximalTorus C Gm.obj ⊥ ∧
      (⊥ : HopfIdeal C Gm.obj).IsCentral := by
  let Gm := TauCeti.DiagonalizableGroup.coordinateRing C
    (TauCeti.SplitTorus.characterGroup PUnit.{1})
  have hGm_torus := (TauCeti.SplitTorus.splitTorus_coordinateRing C PUnit.{1}).torus C _
  exact ⟨(torusCommHopfAlgProperty.geometricallyConnected C Gm hGm_torus).connectedSpace,
    (HopfIdeal.isMaximalTorus_iff C Gm.obj ⊥).mpr ⟨(torusCommHopfAlgProperty C).prop_of_iso
      (FiniteTypeCommHopfAlgCat.quotientBotIso Gm).symm hGm_torus, fun _ _ _ => bot_le⟩,
    (HopfIdeal.isCentral_bot_iff_isCocomm).mpr (torusCommHopfAlgProperty.isCocomm C Gm hGm_torus)⟩

/-- **Central maximal torus witness (`𝔾ₘ` Lie algebra).**
The one-dimensional split torus `𝔾ₘ` satisfies the hypotheses of
`isSolvable_lieAlgebra_of_central_maximalTorus`, yielding solvability of its Lie algebra. -/
theorem isSolvable_lieAlgebra_gm {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    LieAlgebra.IsSolvable (Derivation C
      (TauCeti.DiagonalizableGroup.coordinateRing C (TauCeti.SplitTorus.characterGroup PUnit.{1}))
      (CounitAlgebra C (TauCeti.DiagonalizableGroup.coordinateRing C
        (TauCeti.SplitTorus.characterGroup PUnit.{1})) C)) :=
  let ⟨_, hBot_max, hBot_cent⟩ := gm_isMaximalTorus_and_isCentral_bot (C := C)
  isSolvable_lieAlgebra_of_central_maximalTorus _ ⊥ hBot_max hBot_cent

/-- **Central maximal torus witness (`𝔾ₘ` geometric solvability).**
The one-dimensional split torus `𝔾ₘ` satisfies
`geometricallySolvablePoints_of_central_maximalTorus`. -/
theorem geometricallySolvablePoints_gm {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    geometricallySolvablePointsCommHopfAlgProperty C
      (TauCeti.DiagonalizableGroup.coordinateRing C
        (TauCeti.SplitTorus.characterGroup PUnit.{1})).obj :=
  let ⟨_, hBot_max, hBot_cent⟩ := gm_isMaximalTorus_and_isCentral_bot (C := C)
  geometricallySolvablePoints_of_central_maximalTorus _ ⊥ hBot_max hBot_cent

end Witnesses

end PaperLib.AlgebraicGroup
