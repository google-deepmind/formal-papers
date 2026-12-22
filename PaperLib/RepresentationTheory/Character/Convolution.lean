module

public import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
public import Mathlib.Algebra.WithConv
public import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
public import TauCeti.RepresentationTheory.CharacterTable.Kernel

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.Perm.FinThree.Character

/-!
# Class-Function Convolution Algebras, Linear-Character Duality, and Normal Subgroup Reconstruction

This module formalizes the commutative convolution algebra on class functions of a finite group,
its canonical `k`-algebra isomorphism with the center $Z(k[G])$ of the group algebra, Fourier
diagonalization of irreducible characters and normalized character idempotents, the bijection
between multiplicative linear characters and degree-one irreducible characters with the commutator
index formula, and normal-subgroup and commutator reconstruction from the complex character table:

1. **Class-function convolution and center isomorphism**: group convolution `ClassFunction.conv`
   with unit `convOne = classIndicator 1`, central synthesis `toCenter`, canonical convolution
   algebra instances on `WithConv (ClassFunction k G)`, and
   `TauCeti.centerAlgEquivWithConv : Z(k[G]) ≃ₐ[k] WithConv (ClassFunction k G)`.
2. **Fourier character convolution and orthogonal idempotents**:
   $\chi_\rho \star \chi_\sigma = \delta_{[\rho], [\sigma]} (|G| / \chi_\rho(1)) \chi_\rho$ and
   orthogonal idempotents `charIdempotent ρ` summing across `irreducibleRepresentation k` to
   `convOne`.
3. **Degree-one characters and abelianization index**: `linearCharEquivDegreeOneIndex`,
   `linearCharEquivDegreeOneIrreducible`, `#\{i \mid d_i = 1\} = |G / [G, G]| = [G : [G, G]]`, and
   the four-way commutativity equivalence `isMulCommutative_tfae`.
4. **Normal subgroup and commutator reconstruction**: complex character kernels
   `irreducibleCharKer G i`, normal reconstruction `normal_eq_iInf_irreducibleCharKer`, simplicity
   criterion `isSimpleGroup_iff_forall_irreducibleCharKer_eq_bot`, commutator formula
   `commutator_eq_iInf_irreducibleCharKer_degree_one`, and $S_3$ `[Nontrivial]` witnesses.

## Main declarations

- `TauCeti.ClassFunction.convOne`, `TauCeti.ClassFunction.toCenter`,
  `TauCeti.ClassFunction.conv`, `TauCeti.ClassFunction.instCommSemiringWithConv`,
  `TauCeti.ClassFunction.instAlgebraWithConv`, `TauCeti.ClassFunction.instCommRingWithConv`,
  `TauCeti.centerAlgEquivWithConv`: convolution algebra on `WithConv (ClassFunction k G)` and
  isomorphism with $Z(k[G])$.
- `TauCeti.ClassFunction.charIdempotent`, `TauCeti.ClassFunction.conv_ofCharacter_ofCharacter`,
  `TauCeti.ClassFunction.conv_charIdempotent_charIdempotent`,
  `TauCeti.ClassFunction.sum_charIdempotent_irreducibleRepresentation`: Fourier convolution and
  idempotent resolution of `convOne`.
- `TauCeti.linearCharEquivDegreeOneIndex`, `TauCeti.linearCharEquivDegreeOneIrreducible`,
  `TauCeti.card_degreeOneIndex_eq_card_abelianization`,
  `TauCeti.card_degreeOneIndex_eq_commutator_index`, `TauCeti.isMulCommutative_tfae`:
  linear-character bijections, commutator-index count, and four-way commutativity `TFAE`.
- `TauCeti.irreducibleCharKer`, `TauCeti.normal_eq_iInf_irreducibleCharKer`,
  `TauCeti.isSimpleGroup_iff_forall_irreducibleCharKer_eq_bot`,
  `TauCeti.commutator_eq_iInf_irreducibleCharKer_degree_one`,
  `TauCeti.card_degreeOneIndex_perm_fin_three`,
  `TauCeti.exists_characterDegree_gt_one_perm_fin_three`: character kernels, normal and commutator
  reconstruction, simplicity criterion, and $S_3$ witnesses.
-/

public section

open scoped BigOperators

namespace TauCeti

/-! ### 1. Class-Function Convolution and Algebra Isomorphism with $Z(k[G])$ -/

namespace ClassFunction

section ConvUnit

variable {k G : Type*} [Semiring k] [Group G]

/-- The identity indicator class function $\delta_{\{1\}} \in \mathrm{CF}_k(G)$, serving as the
multiplicative identity for group convolution on finite groups. -/
noncomputable def convOne : ClassFunction k G := classIndicator 1

/-- Definitional unfolding of `TauCeti.ClassFunction.convOne` as `classIndicator 1`. -/
theorem convOne_def : (convOne : ClassFunction k G) = classIndicator 1 := (rfl)

/-- Pointwise evaluation of the identity indicator `convOne` at `x : G`. -/
@[simp, grind =]
theorem convOne_apply [DecidableEq G] (x : G) :
    (convOne : ClassFunction k G).val x = if x = 1 then 1 else 0 := by
  classical
  rw [convOne_def, classIndicator_apply]
  exact if_congr (ConjClasses.mk_eq_mk_iff_isConj.trans isConj_one_left) rfl rfl

/-- Group inversion leaves the identity indicator `convOne` fixed. -/
@[simp, grind =]
theorem invMap_convOne : invMap (convOne : ClassFunction k G) = convOne := by
  classical
  ext x; rw [invMap_apply, convOne_apply, convOne_apply]; exact if_congr inv_eq_one rfl rfl

end ConvUnit

section CenterOne

variable {k G : Type*} [CommSemiring k] [Group G]

/-- Reading the coefficients of `1 ∈ Z(k[G])` yields the identity indicator `convOne`. -/
@[simp, grind =]
theorem centerToClassFunction_one :
    centerToClassFunction (1 : Subalgebra.center k (MonoidAlgebra k G)) = convOne := by
  classical
  ext x
  rw [centerToClassFunction_apply, convOne_apply, Subalgebra.coe_one, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

end CenterOne

section Conv

variable {k G : Type*} [CommSemiring k] [Group G] [Fintype G]

/-- Convert a class function $f \in \mathrm{CF}_k(G)$ on a finite group $G$ to the central
group-algebra element $\sum_{g \in G} f(g)\,g \in Z(k[G])$, inverse to
`TauCeti.centerToClassFunction`. -/
noncomputable def toCenter : ClassFunction k G →ₗ[k] Subalgebra.center k (MonoidAlgebra k G) where
  toFun f := ⟨∑ g : G, MonoidAlgebra.single g (f.val g), by
    classical
    let z : Subalgebra.center k (MonoidAlgebra k G) := ofConjClassesCenter (toConjClasses f)
    suffices ∑ g : G, MonoidAlgebra.single g (f.val g) = (z : MonoidAlgebra k G) by
      rw [this]; exact z.property
    ext g; simp [z, MonoidAlgebra.coeff_sum, Finsupp.single_apply]⟩
  map_add' _ _ := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (by simp [Finset.smul_sum])

/-- Definitional expansion of `TauCeti.ClassFunction.toCenter` in `MonoidAlgebra k G`. -/
theorem toCenter_def (f : ClassFunction k G) :
    (toCenter f : MonoidAlgebra k G) = ∑ g : G, MonoidAlgebra.single g (f.val g) := (rfl)

/-- The `g`-coefficient of `toCenter f` in `MonoidAlgebra k G` is `f.1 g`. -/
@[simp, grind =]
theorem coe_toCenter_coeff (f : ClassFunction k G) (g : G) :
    (toCenter f : MonoidAlgebra k G).coeff g = f.val g := by
  classical
  rw [toCenter_def]; simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]

/-- Composing `centerToClassFunction` after `toCenter` is the identity on `ClassFunction k G`. -/
@[simp, grind =]
theorem centerToClassFunction_toCenter (f : ClassFunction k G) :
    centerToClassFunction (toCenter f) = f := by ext g; simp

/-- Composing `toCenter` after `centerToClassFunction` is the identity on
`Subalgebra.center k (MonoidAlgebra k G)`. -/
@[simp, grind =]
theorem toCenter_centerToClassFunction
    (z : Subalgebra.center k (MonoidAlgebra k G)) :
    toCenter (centerToClassFunction z) = z := by apply Subtype.ext; ext g; simp

/-- Group convolution $(f_1 \star f_2)(x) = \sum_{g \in G} f_1(g)\,f_2(g^{-1} x)$ of two class
functions on a finite group $G$ over a commutative semiring $k$. -/
def conv (f₁ f₂ : ClassFunction k G) : ClassFunction k G where
  val x := ∑ g : G, f₁.val g * f₂.val (g⁻¹ * x)
  property := mem_iff.mpr fun x h ↦ by
    calc ∑ g : G, f₁.val g * f₂.val (g⁻¹ * (h * x * h⁻¹))
        = ∑ u : G, f₁.val (h * u * h⁻¹) * f₂.val ((h * u * h⁻¹)⁻¹ * (h * x * h⁻¹)) :=
          (((Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)).sum_comp _).symm
      _ = ∑ u : G, f₁.val u * f₂.val (u⁻¹ * x) := Finset.sum_congr rfl fun u _ ↦ by
          have h₂ : (h * u * h⁻¹)⁻¹ * (h * x * h⁻¹) = h * (u⁻¹ * x) * h⁻¹ := by group
          rw [mem_iff.mp f₁.property u h, h₂, mem_iff.mp f₂.property (u⁻¹ * x) h]

/-- Definitional formula for the underlying function of `TauCeti.ClassFunction.conv`. -/
theorem conv_def (f₁ f₂ : ClassFunction k G) :
    (conv f₁ f₂).val = fun x ↦ ∑ g : G, f₁.val g * f₂.val (g⁻¹ * x) := (rfl)

/-- Pointwise evaluation of the convolution `conv f₁ f₂` at `x : G`. -/
@[simp, grind =]
theorem conv_apply (f₁ f₂ : ClassFunction k G) (x : G) :
    (conv f₁ f₂).val x = ∑ g : G, f₁.val g * f₂.val (g⁻¹ * x) := (rfl)

/-- Reading coefficients carries multiplication in $Z(k[G])$ to class-function convolution. -/
@[simp, grind =]
theorem centerToClassFunction_mul
    (z₁ z₂ : Subalgebra.center k (MonoidAlgebra k G)) :
    centerToClassFunction (z₁ * z₂) =
      conv (centerToClassFunction z₁) (centerToClassFunction z₂) := by
  classical
  ext x; rw [centerToClassFunction_apply, conv_apply, Subalgebra.coe_mul,
    MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp]; simp

/-- Converting a convolution `conv f₁ f₂` to `Z(k[G])` yields the product
`toCenter f₁ * toCenter f₂`. -/
@[simp, grind =]
theorem toCenter_conv (f₁ f₂ : ClassFunction k G) :
    toCenter (conv f₁ f₂) = toCenter f₁ * toCenter f₂ := by
  rw [← toCenter_centerToClassFunction (toCenter f₁ * toCenter f₂), centerToClassFunction_mul,
    centerToClassFunction_toCenter, centerToClassFunction_toCenter]

/-- Converting the identity indicator `convOne` to `Z(k[G])` yields `1`. -/
@[simp, grind =]
theorem toCenter_convOne : toCenter (convOne : ClassFunction k G) = 1 := by
  rw [← centerToClassFunction_one, toCenter_centerToClassFunction]

/-- Class-function convolution on a finite group is commutative. -/
theorem conv_comm (f₁ f₂ : ClassFunction k G) : conv f₁ f₂ = conv f₂ f₁ := by
  rw [← centerToClassFunction_toCenter (conv f₁ f₂), toCenter_conv, mul_comm, ← toCenter_conv,
    centerToClassFunction_toCenter]

/-- Class-function convolution on a finite group is associative. -/
theorem conv_assoc (f₁ f₂ f₃ : ClassFunction k G) :
    conv (conv f₁ f₂) f₃ = conv f₁ (conv f₂ f₃) := by
  rw [← centerToClassFunction_toCenter (conv (conv f₁ f₂) f₃), toCenter_conv, toCenter_conv,
    mul_assoc, ← toCenter_conv, ← toCenter_conv, centerToClassFunction_toCenter]

/-- Right identity law for class-function convolution: `conv f convOne = f`. -/
@[simp, grind =]
theorem conv_convOne (f : ClassFunction k G) : conv f convOne = f := by
  rw [← centerToClassFunction_toCenter (conv f convOne), toCenter_conv, toCenter_convOne, mul_one,
    centerToClassFunction_toCenter]

/-- Left identity law for class-function convolution: `conv convOne f = f`. -/
@[simp, grind =]
theorem convOne_conv (f : ClassFunction k G) : conv convOne f = f := by
  rw [conv_comm, conv_convOne]

/-- Right absorption of `0` under class-function convolution: `conv f 0 = 0`. -/
@[simp, grind =]
theorem conv_zero (f : ClassFunction k G) : conv f 0 = 0 := by ext x; simp

/-- Left absorption of `0` under class-function convolution: `conv 0 f = 0`. -/
@[simp, grind =]
theorem zero_conv (f : ClassFunction k G) : conv 0 f = 0 := by ext x; simp

/-- Right distributivity of class-function convolution over addition. -/
@[simp, grind =]
theorem conv_add (f₁ f₂ f₃ : ClassFunction k G) :
    conv f₁ (f₂ + f₃) = conv f₁ f₂ + conv f₁ f₃ := by
  rw [← centerToClassFunction_toCenter (conv f₁ (f₂ + f₃)), toCenter_conv, map_add, mul_add,
    ← toCenter_conv, ← toCenter_conv, map_add, centerToClassFunction_toCenter,
    centerToClassFunction_toCenter]

/-- Left distributivity of class-function convolution over addition. -/
@[simp, grind =]
theorem add_conv (f₁ f₂ f₃ : ClassFunction k G) :
    conv (f₁ + f₂) f₃ = conv f₁ f₃ + conv f₂ f₃ := by
  rw [conv_comm, conv_add, conv_comm f₃, conv_comm f₃]

/-- Left scalar linearity of class-function convolution. -/
@[simp, grind =]
theorem smul_conv (c : k) (f₁ f₂ : ClassFunction k G) :
    conv (c • f₁) f₂ = c • conv f₁ f₂ := by
  rw [← centerToClassFunction_toCenter (conv (c • f₁) f₂), toCenter_conv, map_smul,
    Algebra.smul_mul_assoc, ← toCenter_conv, map_smul, centerToClassFunction_toCenter]

/-- Right scalar linearity of class-function convolution. -/
@[simp, grind =]
theorem conv_smul (c : k) (f₁ f₂ : ClassFunction k G) :
    conv f₁ (c • f₂) = c • conv f₁ f₂ := by rw [conv_comm, smul_conv, conv_comm]

/-- Group-element inversion `ClassFunction.invMap` distributes over class-function convolution. -/
@[simp, grind =]
theorem invMap_conv (f₁ f₂ : ClassFunction k G) :
    invMap (conv f₁ f₂) = conv (invMap f₁) (invMap f₂) := by
  rw [conv_comm (invMap f₁)]
  ext x; rw [invMap_apply, conv_apply, conv_apply]
  refine (Equiv.sum_comp (Equiv.mulLeft x⁻¹) _).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  simp only [Equiv.coe_mulLeft, invMap_apply]
  have h₁ : (x⁻¹ * u)⁻¹ * x⁻¹ = u⁻¹ := by group
  have h₂ : x⁻¹ * u = (u⁻¹ * x)⁻¹ := by group
  rw [mul_comm, h₁, h₂]

end Conv

section WithConvInstances

section Semiring

variable {k G : Type*} [Semiring k] [Group G]

/-- Multiplicative identity `WithConv.toConv convOne` on `WithConv (ClassFunction k G)`. -/
noncomputable instance instOneWithConv : One (WithConv (ClassFunction k G)) where
  one := WithConv.toConv convOne

/-- Unwrapping `1 : WithConv (ClassFunction k G)` yields the identity indicator `convOne`. -/
@[simp]
theorem ofConv_one : (1 : WithConv (ClassFunction k G)).ofConv = convOne := (rfl)

/-- Wrapping `convOne` via `WithConv.toConv` yields `1 : WithConv (ClassFunction k G)`. -/
@[simp, grind =]
theorem toConv_convOne : WithConv.toConv (convOne : ClassFunction k G) = 1 := (rfl)

end Semiring

section CommSemiring

variable {k G : Type*} [CommSemiring k] [Group G] [Fintype G]

/-- Convolution multiplication on `WithConv (ClassFunction k G)`. -/
instance instMulWithConv : Mul (WithConv (ClassFunction k G)) where
  mul f₁ f₂ := WithConv.toConv (conv f₁.ofConv f₂.ofConv)

/-- Unwrapping a product in `WithConv (ClassFunction k G)` yields the convolution of the
unwrapped class functions. -/
@[simp, grind =]
theorem ofConv_mul (f₁ f₂ : WithConv (ClassFunction k G)) :
    (f₁ * f₂).ofConv = conv f₁.ofConv f₂.ofConv := (rfl)

/-- Wrapping `conv f₁ f₂` via `WithConv.toConv` equals the product
`WithConv.toConv f₁ * WithConv.toConv f₂`. -/
@[simp, grind =]
theorem toConv_conv (f₁ f₂ : ClassFunction k G) :
    WithConv.toConv (conv f₁ f₂) = WithConv.toConv f₁ * WithConv.toConv f₂ := (rfl)

/-- Commutative semiring structure on `WithConv (ClassFunction k G)` under group convolution. -/
noncomputable instance instCommSemiringWithConv : CommSemiring (WithConv (ClassFunction k G)) where
  __ := (inferInstance : AddCommMonoid (WithConv (ClassFunction k G)))
  mul := (· * ·)
  one := 1
  zero_mul f := WithConv.ext (by simp)
  mul_zero f := WithConv.ext (by simp)
  mul_assoc f₁ f₂ f₃ := WithConv.ext (by simp [conv_assoc])
  one_mul f := WithConv.ext (by simp)
  mul_one f := WithConv.ext (by simp)
  left_distrib f₁ f₂ f₃ := WithConv.ext (by simp)
  right_distrib f₁ f₂ f₃ := WithConv.ext (by simp)
  mul_comm f₁ f₂ := WithConv.ext (by simp [conv_comm])
  natCast n := n • 1
  natCast_zero := by simp
  natCast_succ n := by simp [add_smul]

/-- Commutative unital `k`-algebra structure on `WithConv (ClassFunction k G)` under group
convolution. -/
noncomputable instance instAlgebraWithConv : Algebra k (WithConv (ClassFunction k G)) :=
  Algebra.ofModule (fun c f₁ f₂ ↦ WithConv.ext (by simp)) (fun c f₁ f₂ ↦ WithConv.ext (by simp))

/-- Evaluating `algebraMap k (WithConv (ClassFunction k G))` on a scalar `c : k` yields `c • 1`. -/
@[simp]
theorem algebraMap_withConv_apply (c : k) :
    algebraMap k (WithConv (ClassFunction k G)) c = c • 1 := (rfl)

end CommSemiring

section CommRing

variable {k G : Type*} [CommRing k] [Group G] [Fintype G]

/-- Commutative ring structure on `WithConv (ClassFunction k G)` under group convolution. -/
noncomputable instance instCommRingWithConv : CommRing (WithConv (ClassFunction k G)) where
  __ := instCommSemiringWithConv
  __ := (inferInstance : AddCommGroup (WithConv (ClassFunction k G)))
  intCast n := n • 1
  intCast_ofNat n := by simp
  intCast_negSucc n := by simp [negSucc_zsmul]

end CommRing

end WithConvInstances

end ClassFunction

section CenterAlgEquiv

variable {k G : Type*} [CommSemiring k] [Group G] [Fintype G]

/-- Canonical `k`-algebra isomorphism $\Phi_{k, G} : Z(k[G]) \xrightarrow{\sim}
(\mathrm{CF}_k(G), \star)$ sending a central element $z = \sum_{g \in G} z_g\,g$ to its
coefficient class function $g \mapsto z_g$, with inverse $f \mapsto \sum_{g \in G} f(g)\,g$. -/
noncomputable def centerAlgEquivWithConv :
    Subalgebra.center k (MonoidAlgebra k G) ≃ₐ[k] WithConv (ClassFunction k G) :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (WithConv.linearEquiv k (ClassFunction k G)).symm.toLinearMap.comp
        centerToClassFunction
      invFun := ClassFunction.toCenter.comp
        (WithConv.linearEquiv k (ClassFunction k G)).toLinearMap
      left_inv := fun z ↦ by simp
      right_inv := fun f ↦ WithConv.ext (by simp) }
    (fun z₁ z₂ ↦ WithConv.ext (by simp))

/-- Applying `centerAlgEquivWithConv` to a central element `z` wraps `centerToClassFunction z` in
`WithConv.toConv`. -/
@[simp, grind =]
theorem centerAlgEquivWithConv_apply (z : Subalgebra.center k (MonoidAlgebra k G)) :
    centerAlgEquivWithConv z = WithConv.toConv (centerToClassFunction z) := (rfl)

/-- Applying `centerAlgEquivWithConv.symm` to `f` sends `f.ofConv` to `Z(k[G])` via
`ClassFunction.toCenter`. -/
@[simp, grind =]
theorem centerAlgEquivWithConv_symm_apply (f : WithConv (ClassFunction k G)) :
    centerAlgEquivWithConv.symm f = ClassFunction.toCenter f.ofConv := (rfl)

end CenterAlgEquiv

/-! ### 2. Fourier Character Convolution and Orthogonal Idempotents -/

namespace ClassFunction

section FourierDefs

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Normalized character idempotent class function
$e_\rho^{\mathrm{CF}} = \bigl(|G|^{-1} \chi_\rho(1)\bigr) \chi_\rho \in \mathrm{CF}_k(G)$. -/
noncomputable def charIdempotent (ρ : Representation k G V) : ClassFunction k G :=
  ((Nat.card G : k)⁻¹ * ρ.character 1) • ofCharacter ρ

/-- Definitional scalar-multiple formula for `TauCeti.ClassFunction.charIdempotent`. -/
theorem charIdempotent_def (ρ : Representation k G V) :
    charIdempotent ρ = ((Nat.card G : k)⁻¹ * ρ.character 1) • ofCharacter ρ := (rfl)

/-- Pointwise evaluation of the normalized character idempotent `charIdempotent ρ` at `g : G`. -/
@[simp, grind =]
theorem charIdempotent_apply (ρ : Representation k G V) (g : G) :
    (charIdempotent ρ).val g = (Nat.card G : k)⁻¹ * ρ.character 1 * ρ.character g := by
  rw [charIdempotent_def, SetLike.val_smul, Pi.smul_apply, ofCharacter_apply, smul_eq_mul]

end FourierDefs

section FourierFintype

variable {k G V W : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Reading the coefficients of `Representation.characterSumCenter ρ` yields the inverted
character `invMap (ofCharacter ρ)`. -/
@[simp, grind =]
theorem centerToClassFunction_characterSumCenter (ρ : Representation k G V) :
    centerToClassFunction (TauCeti.Representation.characterSumCenter ρ) =
      invMap (ofCharacter ρ) := by
  ext g
  rw [centerToClassFunction_apply, TauCeti.Representation.characterSumCenter_coe,
    TauCeti.Representation.characterSum_coeff, invMap_apply, ofCharacter_apply]

section CharConv

variable [FiniteDimensional k W] [IsAlgClosed k] [Invertible (Nat.card G : k)]

/-- Fourier convolution of two irreducible characters:
$\chi_\rho \star \chi_\sigma = \frac{|G|}{\chi_\rho(1)}\,\chi_\rho$ if $\rho \cong \sigma$ and
$0$ otherwise. -/
theorem conv_ofCharacter_ofCharacter (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (ρ.Equiv σ))] :
    conv (ofCharacter ρ) (ofCharacter σ) =
      if Nonempty (ρ.Equiv σ) then ((Nat.card G : k) / ρ.character 1) • ofCharacter ρ else 0 := by
  have hprod : TauCeti.Representation.characterSumCenter ρ *
      TauCeti.Representation.characterSumCenter σ =
      TauCeti.Representation.centralCharacter σ
        (TauCeti.Representation.characterSumCenter ρ) •
        TauCeti.Representation.characterSumCenter σ :=
    Subtype.ext (by simpa using TauCeti.Representation.characterSum_mul_characterSum ρ σ)
  have hinv := congrArg (invMap ∘ centerToClassFunction) hprod
  simp only [Function.comp_apply, centerToClassFunction_mul,
    centerToClassFunction_characterSumCenter, invMap_conv, invMap_invMap, map_smul] at hinv
  have hdeg := (_root_.Representation.isUnit_char_one σ).ne_zero
  have hscalar := TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one ρ σ
  rcases isEmpty_or_nonempty (ρ.Equiv σ) with hE | hN
  · rw [ite_eq_right (not_nonempty_iff.mpr hE)] at hscalar ⊢
    rw [mul_zero] at hscalar
    rw [(mul_eq_zero.mp hscalar).resolve_right hdeg, zero_smul] at hinv; exact hinv
  · rw [ite_eq_left hN] at hscalar ⊢; rw [mul_one] at hscalar
    have hchar : ofCharacter σ = ofCharacter ρ := by
      ext g; simp [_root_.Representation.char_iso hN.some]
    have hchar1 : σ.character 1 = ρ.character 1 := by rw [_root_.Representation.char_iso hN.some]
    rw [hchar1] at hscalar hdeg
    rw [hinv, eq_div_iff hdeg |>.mpr hscalar, hchar]

/-- Pointwise Fourier convolution formula for two irreducible characters at $x \in G$. -/
theorem conv_ofCharacter_ofCharacter_apply (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (ρ.Equiv σ))] (x : G) :
    (conv (ofCharacter ρ) (ofCharacter σ)).val x =
      if Nonempty (ρ.Equiv σ) then ((Nat.card G : k) / ρ.character 1) * ρ.character x else 0 := by
  rw [conv_ofCharacter_ofCharacter]; split <;> simp [smul_eq_mul]

end CharConv

section IrreducibleFourier

variable [IsAlgClosed k] [Invertible (Nat.card G : k)]

omit [IsAlgClosed k] [Invertible (Nat.card G : k)] in
/-- Applying `invMap ∘ centerToClassFunction` to `primitiveCentralIdempotentCenter ρ` yields the
normalized character idempotent `charIdempotent ρ`. -/
@[simp, grind =]
theorem invMap_centerToClassFunction_primitiveCentralIdempotentCenter
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    invMap (centerToClassFunction (TauCeti.Representation.primitiveCentralIdempotentCenter ρ)) =
      charIdempotent ρ := by
  ext g
  rw [invMap_apply, centerToClassFunction_apply,
    TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, inv_inv, charIdempotent_apply]

/-- Orthogonality and idempotence of normalized irreducible character idempotents under group
convolution: $e_\rho^{\mathrm{CF}} \star e_\sigma^{\mathrm{CF}} = \delta_{[\rho], [\sigma]}
e_\rho^{\mathrm{CF}}$. -/
theorem conv_charIdempotent_charIdempotent (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (ρ.Equiv σ))] :
    conv (charIdempotent ρ) (charIdempotent σ) =
      if Nonempty (ρ.Equiv σ) then charIdempotent ρ else 0 := by
  have hprod : TauCeti.Representation.primitiveCentralIdempotentCenter ρ *
      TauCeti.Representation.primitiveCentralIdempotentCenter σ =
      if Nonempty (ρ.Equiv σ) then
        TauCeti.Representation.primitiveCentralIdempotentCenter σ else 0 := by
    apply Subtype.ext; classical
    have hm := TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent ρ σ
    rw [Subalgebra.coe_mul, TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
      TauCeti.Representation.primitiveCentralIdempotentCenter_coe, hm]
    by_cases h : Nonempty (ρ.Equiv σ)
    · rw [ite_eq_left h, ite_eq_left h, TauCeti.Representation.primitiveCentralIdempotentCenter_coe]
    · rw [ite_eq_right h, ite_eq_right h, Subalgebra.coe_zero]
  have hinv := congrArg (invMap ∘ centerToClassFunction) hprod
  simp only [Function.comp_apply, centerToClassFunction_mul, invMap_conv,
    invMap_centerToClassFunction_primitiveCentralIdempotentCenter] at hinv
  rw [hinv]
  rcases isEmpty_or_nonempty (ρ.Equiv σ) with hE | hN
  · rw [ite_eq_right (not_nonempty_iff.mpr hE), ite_eq_right (not_nonempty_iff.mpr hE),
      map_zero, map_zero]
  · rw [ite_eq_left hN, ite_eq_left hN,
      invMap_centerToClassFunction_primitiveCentralIdempotentCenter]
    ext g; rw [charIdempotent_apply, charIdempotent_apply, _root_.Representation.char_iso hN.some]

/-- Each normalized character idempotent of an irreducible representation is idempotent under
group convolution. -/
@[simp, grind =]
theorem conv_charIdempotent_self (ρ : Representation k G V) [ρ.IsIrreducible] :
    conv (charIdempotent ρ) (charIdempotent ρ) = charIdempotent ρ := by
  classical
  rw [conv_charIdempotent_charIdempotent, ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩]

end IrreducibleFourier

end FourierFintype

section FourierComplete

variable {k G : Type*} [Field k] [Group G] [Finite G] [IsAlgClosed k] [Invertible (Nat.card G : k)]

/-- Fourier resolution of the convolution identity: the normalized character idempotents across
all rows of the character table sum to `convOne`. -/
theorem sum_charIdempotent_irreducibleRepresentation :
    ∑ i : Fin (Nat.card (ConjClasses G)),
      charIdempotent (TauCeti.irreducibleRepresentation k (G := G) i) = convOne := by
  let _ : Fintype G := Fintype.ofFinite G
  have hsum := TauCeti.Representation.sum_primitiveCentralIdempotentCenter
    (TauCeti.irreducibleRepresentation k (G := G))
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k (G := G)) (by simp)
  simpa only [Function.comp_apply, map_sum,
    invMap_centerToClassFunction_primitiveCentralIdempotentCenter, centerToClassFunction_one,
    invMap_convOne] using congrArg (invMap ∘ centerToClassFunction) hsum

end FourierComplete

end ClassFunction

/-! ### 3. Degree-One Irreducible Characters and Abelianization Index -/

section LinearCharacters

variable (k G : Type*) [Field k] [IsAlgClosed k] [Group G]

private theorem hasEnoughRootsOfUnity_exponent_abelianization [Invertible (Nat.card G : k)] :
    HasEnoughRootsOfUnity k (Monoid.exponent (Group.Abelianization G)) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦
    Invertible.ne_zero (Nat.card G : k) (by simp [h])
  have hdvd : Monoid.exponent (Group.Abelianization G) ∣ Nat.card G := by
    refine Group.exponent_dvd_nat_card.trans ?_
    change Nat.card (G ⧸ commutator G) ∣ Nat.card G
    exact Subgroup.card_quotient_dvd_card (commutator G)
  obtain ⟨m, hm⟩ := hdvd
  have hne : (Monoid.exponent (Group.Abelianization G) : k) ≠ 0 := fun h0 ↦
    Invertible.ne_zero (Nat.card G : k) (by rw [hm, Nat.cast_mul, h0, zero_mul])
  have : NeZero (Monoid.exponent (Group.Abelianization G) : k) := ⟨hne⟩
  exact IsSepClosed.hasEnoughRootsOfUnity k (Monoid.exponent (Group.Abelianization G))

variable [Finite G] [Invertible (Nat.card G : k)]

omit [Finite G] in
private theorem exists_linearChar_of_characterDegree_eq_one
    {i : Fin (Nat.card (ConjClasses G))} (hi : characterDegree k i = 1) :
    ∃ χ : G →* kˣ, Nonempty ((irreducibleRepresentation k i).Equiv
      (Representation.ofLinearCharacter χ)) := by
  let ρ := irreducibleRepresentation k i
  let i0 : Fin (characterDegree k i) := ⟨0, by omega⟩
  have huniq : ∀ j : Fin (characterDegree k i), j = i0 := fun j ↦ Fin.ext (by omega)
  let e1 : Fin (characterDegree k i) → k := fun _ ↦ 1
  let cHom : G →* k :=
    { toFun g := ρ g e1 i0
      map_one' := by simp [e1]
      map_mul' g h := by
        have hgh : ρ (g * h) e1 = ρ g (ρ h e1) := by rw [map_mul, mul_apply_eq_comp]
        have hh : ρ h e1 = (ρ h e1 i0) • e1 := funext fun j ↦ by
          rw [huniq j, Pi.smul_apply, smul_eq_mul]; simp [e1]
        have hstep := congrFun (hgh.trans (congrArg (ρ g) hh)) i0
        have hlin : ρ g ((ρ h e1 i0) • e1) i0 = ρ h e1 i0 * ρ g e1 i0 := by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [hstep, hlin, mul_comm] }
  refine ⟨cHom.toHomUnits, ?_⟩
  rw [(inferInstance : ρ.IsIrreducible).nonempty_equiv_ofLinearCharacter_iff]
  intro g; apply LinearMap.ext; intro v
  have hv : v = (v i0) • e1 := funext fun j ↦ by
    rw [huniq j, Pi.smul_apply, smul_eq_mul]; simp [e1]
  nth_rw 1 [hv]; rw [map_smul]; funext j
  rw [huniq j, Pi.smul_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
    MonoidHom.coe_toHomUnits, smul_eq_mul, smul_eq_mul, mul_comm]; rfl

/-- Bijection between multiplicative linear characters `G →* kˣ` and enumerated rows of the
character table of `G` of degree `1`. -/
noncomputable def linearCharEquivDegreeOneIndex :
    (G →* kˣ) ≃ {i : Fin (Nat.card (ConjClasses G)) // characterDegree k i = 1} :=
  Equiv.ofBijective
    (fun χ ↦
      let hex := ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
        (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp)
        (Representation.ofLinearCharacter χ)
      ⟨hex.choose, by
        simpa [Module.finrank_fin_fun, Module.finrank_self] using
          hex.choose_spec.some.toLinearEquiv.finrank_eq.symm⟩)
    ⟨fun χ ψ h ↦ by
      dsimp only at h; have hi := congrArg Subtype.val h; dsimp only at hi
      have heχ := (ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
        (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp)
        (Representation.ofLinearCharacter χ)).choose_spec.some
      have heψ := (ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
        (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp)
        (Representation.ofLinearCharacter ψ)).choose_spec.some
      have hc : (Representation.ofLinearCharacter χ).character =
          (Representation.ofLinearCharacter ψ).character := by
        rw [_root_.Representation.char_iso heχ, hi, ← _root_.Representation.char_iso heψ]
      ext g; simpa using congrFun hc g,
    fun ⟨i, hi⟩ ↦ by
      obtain ⟨χ, ⟨e⟩⟩ := exists_linearChar_of_characterDegree_eq_one k G hi
      refine ⟨χ, Subtype.ext ?_⟩
      have hej := (ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
        (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp)
        (Representation.ofLinearCharacter χ)).choose_spec.some
      by_contra hne
      exact (pairwise_isEmpty_equiv_irreducibleRepresentation k hne).elim (hej.symm.trans e.symm)⟩

/-- The irreducible character indexed by `linearCharEquivDegreeOneIndex k G χ` agrees pointwise
with `(χ · : k)`. -/
@[simp, grind =]
theorem irreducibleCharacter_linearCharEquivDegreeOneIndex (χ : G →* kˣ) (g : G) :
    irreducibleCharacter k (linearCharEquivDegreeOneIndex k G χ).val g = (χ g : k) := by
  have he := (ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
    (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp)
    (Representation.ofLinearCharacter χ)).choose_spec.some
  have hc := congrFun (_root_.Representation.char_iso he) g
  rw [Representation.char_ofLinearCharacter, character_irreducibleRepresentation] at hc
  exact hc.symm

/-- Coercing the multiplicative character `(linearCharEquivDegreeOneIndex k G).symm i` to `k`
recovers `irreducibleCharacter k i.1`. -/
@[simp, grind =]
theorem coe_linearCharEquivDegreeOneIndex_symm
    (i : {i : Fin (Nat.card (ConjClasses G)) // characterDegree k i = 1}) (g : G) :
    (((linearCharEquivDegreeOneIndex k G).symm i g : kˣ) : k) =
      irreducibleCharacter k i.val g := by
  have h := irreducibleCharacter_linearCharEquivDegreeOneIndex k G
    ((linearCharEquivDegreeOneIndex k G).symm i) g
  rw [(linearCharEquivDegreeOneIndex k G).apply_symm_apply] at h; exact h.symm

/-- Over an algebraically closed field of characteristic zero, multiplicative linear characters
`G →* kˣ` biject with irreducible characters `χ ∈ irreducibleCharacters k G` satisfying
`χ(1) = 1`. -/
noncomputable def linearCharEquivDegreeOneIrreducible [CharZero k] :
    (G →* kˣ) ≃ {χ : irreducibleCharacters k G // χ.val 1 = 1} :=
  (linearCharEquivDegreeOneIndex k G).trans
    (Equiv.subtypeEquiv (finEquivIrreducibleCharacters k G) fun i ↦ by
      rw [coe_finEquivIrreducibleCharacters_apply, irreducibleCharacter_one, Nat.cast_eq_one])

/-- Evaluating the degree-one irreducible character `linearCharEquivDegreeOneIrreducible k G χ` at
`g : G` yields `(χ g : k)`. -/
@[simp, grind =]
theorem coe_linearCharEquivDegreeOneIrreducible_apply [CharZero k] (χ : G →* kˣ) (g : G) :
    ((linearCharEquivDegreeOneIrreducible k G χ).val : G → k) g = (χ g : k) := by
  simp [linearCharEquivDegreeOneIrreducible]

/-- Coercing the multiplicative character `(linearCharEquivDegreeOneIrreducible k G).symm χ` to `k`
recovers the underlying function `χ.1.1`. -/
@[simp, grind =]
theorem coe_linearCharEquivDegreeOneIrreducible_symm_apply [CharZero k]
    (χ : {χ : irreducibleCharacters k G // χ.val 1 = 1}) (g : G) :
    (((linearCharEquivDegreeOneIrreducible k G).symm χ g : kˣ) : k) = χ.val.val g := by
  have h := coe_linearCharEquivDegreeOneIrreducible_apply k G
    ((linearCharEquivDegreeOneIrreducible k G).symm χ) g
  rw [(linearCharEquivDegreeOneIrreducible k G).apply_symm_apply] at h; exact h.symm

/-- The number of degree-one irreducible characters of `G` over `k` equals the order of the
abelianization `Abelianization G = G / [G, G]`. -/
theorem card_degreeOneIndex_eq_card_abelianization :
    Nat.card {i : Fin (Nat.card (ConjClasses G)) // characterDegree k i = 1} =
      Nat.card (Group.Abelianization G) := by
  have := hasEnoughRootsOfUnity_exponent_abelianization k G
  rw [← Nat.card_congr (linearCharEquivDegreeOneIndex k G),
    card_monoidHom_eq_card_abelianization G k]

/-- The number of degree-one irreducible characters of `G` over `k` equals the index
`[G : [G, G]]` of the commutator subgroup. -/
theorem card_degreeOneIndex_eq_commutator_index :
    Nat.card {i : Fin (Nat.card (ConjClasses G)) // characterDegree k i = 1} =
      (commutator G).index := by
  rw [card_degreeOneIndex_eq_card_abelianization k G, Subgroup.index_eq_card]; rfl

/-- Four-way characterization of commutativity of a finite group `G` via its commutator subgroup,
its irreducible character degrees, and its number of conjugacy classes. -/
theorem isMulCommutative_tfae :
    List.TFAE [IsMulCommutative G, commutator G = ⊥,
      ∀ i : Fin (Nat.card (ConjClasses G)), characterDegree k i = 1,
      Nat.card (ConjClasses G) = Nat.card G] := by
  tfae_have 1 ↔ 2 := by
    rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    refine ⟨fun _ y _ ↦ Subgroup.mem_centralizer_iff.mpr fun x _ ↦
      IsMulCommutative.is_comm.comm x y, fun h ↦ ⟨⟨fun x y ↦ ?_⟩⟩⟩
    exact Subgroup.mem_centralizer_iff.mp (h (Subgroup.mem_top y)) x (Subgroup.mem_top x)
  tfae_have 1 → 4 := fun _ ↦ by
    have hconj : ∀ a b : G, IsConj a b ↔ a = b := fun a b ↦ by
      rw [isConj_iff]
      exact ⟨by rintro ⟨c, rfl⟩; rw [IsMulCommutative.is_comm.comm c a, mul_inv_cancel_right],
        by rintro rfl; exact ⟨1, by simp⟩⟩
    refine (Nat.card_congr (α := G) (β := ConjClasses G)
      { toFun := ConjClasses.mk
        invFun := Quotient.lift id fun a b hab ↦
          (hconj a b).mp (ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.sound hab))
        left_inv := fun _ ↦ rfl
        right_inv := fun C ↦ by obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C; rfl }).symm
  tfae_have 4 → 3 := fun hcard i ↦ by
    have hsum : ∑ j : Fin (Nat.card (ConjClasses G)), characterDegree k j ^ 2 =
        ∑ _j : Fin (Nat.card (ConjClasses G)), 1 := by
      rw [sum_characterDegree_sq_eq_card (k := k) (G := G), ← hcard]; simp
    have hge : ∀ j : Fin (Nat.card (ConjClasses G)), 1 ≤ characterDegree k j ^ 2 := fun j ↦
      Nat.one_le_pow 2 _ (characterDegree_pos k j)
    have heq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge j).mp hsum.symm i (Finset.mem_univ i)
    nlinarith [characterDegree_pos k i]
  tfae_have 3 → 2 := fun hall ↦ by
    have hsum := sum_characterDegree_sq_eq_card (k := k) (G := G)
    simp only [hall, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    have hsub := Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    rw [card_degreeOneIndex_eq_commutator_index k G, Nat.card_fin, hsum] at hsub
    have hmul := (commutator G).index_mul_card; rw [hsub] at hmul
    have hc1 : Nat.card (commutator G) = 1 := by
      have hpos : 0 < Nat.card G := Nat.card_pos; nlinarith
    exact Subgroup.card_eq_one.mp hc1
  tfae_finish

/-- Every irreducible character degree of `G` over `k` equals `1` iff `G` has `|G|` conjugacy
classes. -/
theorem forall_characterDegree_eq_one_iff_card_conjClasses_eq_card :
    (∀ i : Fin (Nat.card (ConjClasses G)), characterDegree k i = 1) ↔
      Nat.card (ConjClasses G) = Nat.card G :=
  (isMulCommutative_tfae k G).out 3 4 (by simp) (by simp)

end LinearCharacters

section GroupCommutativityIffs

variable (G : Type*) [Group G] [Finite G]

/-- A finite group `G` is commutative iff `commutator G = ⊥`. -/
theorem isMulCommutative_iff_commutator_eq_bot : IsMulCommutative G ↔ commutator G = ⊥ :=
  (isMulCommutative_tfae ℂ G).out 1 2 (by simp) (by simp)

end GroupCommutativityIffs

/-! ### 4. Normal Subgroup and Commutator Reconstruction from Irreducible Character Kernels -/

section NormalReconstruction

variable (G : Type*) [Group G] [Finite G]

/-- Normal kernel subgroup $\ker(\chi_i) = \{g \in G \mid \chi_i(g) = \chi_i(1)\} \trianglelefteq G$
of the $i$-th complex irreducible character of a finite group $G$. -/
noncomputable def irreducibleCharKer (i : Fin (Nat.card (ConjClasses G))) : Subgroup G :=
  (irreducibleRepresentation ℂ i).ker

/-- Definitional identification of `TauCeti.irreducibleCharKer` with the representation kernel of
`TauCeti.irreducibleRepresentation ℂ i`. -/
theorem irreducibleCharKer_def (i : Fin (Nat.card (ConjClasses G))) :
    irreducibleCharKer G i = (irreducibleRepresentation ℂ i).ker := (rfl)

/-- Each complex irreducible character kernel is a normal subgroup of `G`. -/
instance instNormalIrreducibleCharKer (i : Fin (Nat.card (ConjClasses G))) :
    (irreducibleCharKer G i).Normal := by rw [irreducibleCharKer_def]; infer_instance

variable {G}

/-- An element `g : G` belongs to `irreducibleCharKer G i` if and only if
`irreducibleCharacter ℂ i g = irreducibleCharacter ℂ i 1`. -/
@[simp, grind =]
theorem mem_irreducibleCharKer_iff {i : Fin (Nat.card (ConjClasses G))} {g : G} :
    g ∈ irreducibleCharKer G i ↔
      irreducibleCharacter ℂ i g = irreducibleCharacter ℂ i 1 := by
  rw [irreducibleCharKer_def, Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g),
    character_irreducibleRepresentation]

/-- Membership in `irreducibleCharKer G i` is equivalent to attaining the character degree
`characterDegree ℂ i`. -/
theorem mem_irreducibleCharKer_iff_eq_characterDegree
    {i : Fin (Nat.card (ConjClasses G))} {g : G} :
    g ∈ irreducibleCharKer G i ↔ irreducibleCharacter ℂ i g = characterDegree ℂ i := by
  rw [mem_irreducibleCharKer_iff, irreducibleCharacter_one]

/-- Set-level carrier of `irreducibleCharKer G i` as the identity-value locus of the $i$-th
complex irreducible character. -/
theorem coe_irreducibleCharKer (i : Fin (Nat.card (ConjClasses G))) :
    (irreducibleCharKer G i : Set G) =
      {g : G | irreducibleCharacter ℂ i g = irreducibleCharacter ℂ i 1} :=
  Set.ext fun _ ↦ mem_irreducibleCharKer_iff

/-- The kernel of the $i$-th complex irreducible character is all of $G$ iff that character is the
trivial character `1`. -/
@[simp, grind =]
theorem irreducibleCharKer_eq_top_iff {i : Fin (Nat.card (ConjClasses G))} :
    irreducibleCharKer G i = ⊤ ↔ irreducibleCharacter ℂ i = 1 := by
  refine ⟨fun htop ↦ ?_, fun h1 ↦ (Subgroup.eq_top_iff' _).mpr fun g ↦ by
    rw [mem_irreducibleCharKer_iff, h1]; rfl⟩
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ G
  have hi : i = i₀ := by
    by_contra hne
    obtain ⟨g, hg⟩ := exists_irreducibleCharacter_ne_characterDegree hi₀ hne
    exact hg (mem_irreducibleCharKer_iff_eq_characterDegree.mp (htop ▸ Subgroup.mem_top g))
  rw [hi, hi₀]; rfl

/-- Every normal subgroup $N \trianglelefteq G$ of a finite group $G$ equals the intersection of
the complex irreducible character kernels containing $N$. -/
theorem normal_eq_iInf_irreducibleCharKer (N : Subgroup G) [N.Normal] :
    N = ⨅ (i : Fin (Nat.card (ConjClasses G))) (_ : N ≤ irreducibleCharKer G i),
      irreducibleCharKer G i := by
  refine le_antisymm (le_iInf₂ fun i hi ↦ hi) fun g hg ↦ ?_
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let σ : Representation ℂ G (MonoidAlgebra ℂ (G ⧸ N)) :=
    (Representation.leftRegular ℂ (G ⧸ N)).comp (QuotientGroup.mk' N)
  have hker : σ.ker = N := by
    ext x
    rw [MonoidHom.mem_ker, ← (QuotientGroup.eq_one_iff x : QuotientGroup.mk' N x = 1 ↔ x ∈ N)]
    refine ⟨fun hx ↦ ?_, fun hx ↦ LinearMap.ext fun v ↦ ?_⟩
    · have hx1 := congrArg (fun m ↦ MonoidAlgebra.coeff m (QuotientGroup.mk' N x))
        (LinearMap.congr_fun hx (MonoidAlgebra.single 1 1))
      simp only [σ, MonoidHom.comp_apply, Representation.ofMulAction_single, smul_eq_mul, mul_one,
        one_apply_eq_self, MonoidAlgebra.coeff_single] at hx1
      classical
      rw [Finsupp.single_eq_same] at hx1
      by_contra hne
      have h0 : (Finsupp.single (1 : G ⧸ N) (1 : ℂ)) (QuotientGroup.mk' N x) = 0 :=
        Finsupp.single_eq_of_ne' (fun h ↦ hne h.symm)
      rw [h0] at hx1; exact one_ne_zero hx1
    · induction v using MonoidAlgebra.induction_on with
      | of q => simp [σ, hx]
      | add u w hu hw => simp [hu, hw]
      | smul c u hu => simp [hu]
  have hchar : σ.character g = σ.character 1 := by
    have hgexp := ClassFunction.apply_eq_sum_characterPairing_mul_character
      (irreducibleRepresentation ℂ) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
      (by simp) (ClassFunction.ofCharacter σ) g
    have h1exp := ClassFunction.apply_eq_sum_characterPairing_mul_character
      (irreducibleRepresentation ℂ) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
      (by simp) (ClassFunction.ofCharacter σ) 1
    rw [ClassFunction.ofCharacter_apply] at hgexp h1exp; rw [hgexp, h1exp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne
      (Module.finrank ℂ (Representation.IntertwiningMap σ (irreducibleRepresentation ℂ i))) 0
      with h0 | hne
    · rw [ClassFunction.characterPairing_ofCharacter_eq_finrank, h0, Nat.cast_zero,
        zero_mul, zero_mul]
    · have hNle : N ≤ irreducibleCharKer G i := by
        have _ : Nontrivial (Representation.IntertwiningMap σ (irreducibleRepresentation ℂ i)) :=
          Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨f, hf0⟩ := exists_ne (0 : Representation.IntertwiningMap σ
          (irreducibleRepresentation ℂ i))
        have hsurj :=
          (_root_.Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf0
        intro n hn; rw [← hker, MonoidHom.mem_ker] at hn
        rw [irreducibleCharKer_def, MonoidHom.mem_ker]
        apply LinearMap.ext; intro w; obtain ⟨u, rfl⟩ := hsurj w
        rw [one_apply_eq_self, ← Representation.IntertwiningMap.isIntertwining _ _ f n u,
          hn, one_apply_eq_self]
      have hgi : g ∈ irreducibleCharKer G i :=
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg i)) hNle
      rw [character_irreducibleRepresentation, mem_irreducibleCharKer_iff.mp hgi]
  rwa [← hker, Representation.mem_ker_iff_char_eq σ (isOfFinOrder_of_finite g)]

/-- Set-level character-value reconstruction of any normal subgroup $N \trianglelefteq G$ from the
complex character table. -/
theorem coe_normal_eq_setOf_forall_irreducibleCharacter (N : Subgroup G) [N.Normal] :
    (N : Set G) =
      {g : G | ∀ i : Fin (Nat.card (ConjClasses G)),
        (∀ n ∈ N, irreducibleCharacter ℂ i n = irreducibleCharacter ℂ i 1) →
          irreducibleCharacter ℂ i g = irreducibleCharacter ℂ i 1} := by
  ext g; conv_lhs => rw [SetLike.mem_coe, normal_eq_iInf_irreducibleCharKer N]
  simp only [Subgroup.mem_iInf, le_iff_mem_imp_mem, mem_irreducibleCharKer_iff, Set.mem_ofPred_eq]

/-- Character-table simplicity criterion: a finite group $G$ is simple iff $G$ is nontrivial and
every nontrivial complex irreducible character $\chi_i \neq \mathbf{1}_G$ has trivial kernel. -/
theorem isSimpleGroup_iff_forall_irreducibleCharKer_eq_bot :
    IsSimpleGroup G ↔
      Nontrivial G ∧ ∀ i : Fin (Nat.card (ConjClasses G)),
        irreducibleCharacter ℂ i ≠ 1 → irreducibleCharKer G i = ⊥ := by
  rw [isSimpleGroup_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦
    (h (irreducibleCharKer G i)).resolve_right (mt irreducibleCharKer_eq_top_iff.mp hi),
    fun h N _ ↦ ?_⟩
  by_contra! hboth; rcases hboth with ⟨hbot, htop⟩
  have hinf := normal_eq_iInf_irreducibleCharKer N
  have hex : ∃ i, N ≤ irreducibleCharKer G i ∧ irreducibleCharKer G i ≠ ⊤ := by
    by_contra! hall; exact htop (eq_top_iff.mpr (hinf ▸ le_iInf₂ fun i hi ↦ (hall i hi).ge))
  obtain ⟨i, hNi, hitop⟩ := hex
  exact hbot (le_bot_iff.mp (h i (mt irreducibleCharKer_eq_top_iff.mpr hitop) ▸ hNi))

/-- The commutator subgroup $[G, G]$ of a finite group $G$ equals the common kernel of all
degree-one complex irreducible characters of $G$. -/
theorem commutator_eq_iInf_irreducibleCharKer_degree_one :
    commutator G = ⨅ (i : Fin (Nat.card (ConjClasses G))) (_ : characterDegree ℂ i = 1),
      irreducibleCharKer G i := by
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Group.Abelianization G)) :=
    hasEnoughRootsOfUnity_exponent_abelianization ℂ G
  ext g; simp only [Subgroup.mem_iInf, mem_irreducibleCharKer_iff_eq_characterDegree]
  rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker]
  refine ⟨fun hg1 i hi ↦ ?_, fun hall ↦ ?_⟩
  · rw [hi, Nat.cast_one, ← coe_linearCharEquivDegreeOneIndex_symm ℂ G ⟨i, hi⟩ g]
    set ψ := (linearCharEquivDegreeOneIndex ℂ G).symm ⟨i, hi⟩
    have hker : commutator G ≤ ψ.ker := Group.Abelianization.commutator_le_ker ψ
    have hgmem : g ∈ commutator G := by rwa [← Group.Abelianization.ker_of G, MonoidHom.mem_ker]
    rw [MonoidHom.mem_ker.mp (hker hgmem), Units.val_one]
  · by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Group.Abelianization G) ℂ hne
    let ψ : G →* ℂˣ := φ.comp (Group.Abelianization.of (G := G))
    let idx := linearCharEquivDegreeOneIndex ℂ G ψ
    have hval := hall idx.val idx.property
    rw [irreducibleCharacter_linearCharEquivDegreeOneIndex ℂ G ψ g,
      idx.property, Nat.cast_one] at hval
    exact hφ (Units.ext hval)

end NormalReconstruction

/-! ### 5. Concrete `[Nontrivial]` Witness on $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ -/

section PermFinThreeWitness

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ (which has
`[Nontrivial (Equiv.Perm (Fin 3))]`), there are exactly `2` complex irreducible characters of
degree `1` (the trivial character and the sign character), matching $|S_3 / [S_3, S_3]| = 2$. -/
theorem card_degreeOneIndex_perm_fin_three :
    Nat.card {i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))) //
      characterDegree ℂ i = 1} = 2 := by
  have : HasEnoughRootsOfUnity ℂ 2 := IsSepClosed.hasEnoughRootsOfUnity ℂ 2
  rw [← Nat.card_congr (linearCharEquivDegreeOneIndex ℂ (Equiv.Perm (Fin 3))),
    card_monoidHom_perm_fin_three ℂ]

/-- Nontriviality separation witness on $S_3$: `Equiv.Perm (Fin 3)` is nontrivial and non-abelian,
so it admits an irreducible complex character of degree strictly greater than `1`. -/
theorem exists_characterDegree_gt_one_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))), 1 < characterDegree ℂ i := by
  refine ⟨inferInstance, ?_⟩
  by_contra! hle
  have hall : ∀ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))), characterDegree ℂ i = 1 :=
    fun i ↦ le_antisymm (hle i) (characterDegree_pos ℂ i)
  have hcomm : IsMulCommutative (Equiv.Perm (Fin 3)) :=
    (isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ)).mpr hall
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by decide
  exact hne (IsMulCommutative.is_comm.comm _ _)

end PermFinThreeWitness

end TauCeti
