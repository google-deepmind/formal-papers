/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.TensorProduct.LegEmbedding
public import PaperLib.Algebra.Bialgebra.ModuleCoalgebra.Basic
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Linear and Algebraic Braid and Yang–Baxter Operators on Tensor Products

This module develops the unified theory of linear and algebraic braid and Yang–Baxter operators on
tensor squares $V \otimes_R V$ over a commutative semiring $R$, together with separation witnesses
and right module-coalgebra witnesses. All results are proved unconditionally under standard Lean
axioms.

1. **Linear braid and Yang–Baxter operators (`PaperLib.LinearMap`, `PaperLib.LinearEquiv`)**:
   partial leg extensions `PaperLib.LinearMap.ybLeft`, `PaperLib.LinearMap.ybRight`, and
   `PaperLib.LinearMap.yb13` on $V \otimes_R (V \otimes_R V)$, the predicates
   `PaperLib.LinearMap.IsBraidOperator` and `PaperLib.LinearMap.IsYangBaxter`, leg-flip
   involutions, Coxeter braid relations, swap conjugation identities, exact equivalence under
   composition with `TensorProduct.comm`, invariance under automorphism inversion and
   `TensorProduct.congr e e` conjugation, and diagonal tensor-square solutions.
2. **Algebraic braid and Yang–Baxter operators (`PaperLib.AlgHom`, `PaperLib.AlgEquiv`)**:
   the algebraic predicates `PaperLib.AlgHom.IsYangBaxter` and `PaperLib.AlgHom.IsBraided` on
   $V \otimes_R V \to_R V \otimes_R V$, linear-map bridges identifying `AlgHom.leg12`,
   `AlgHom.leg23`, and `AlgHom.leg13` with `ybLeft`, `ybRight`, and `yb13`, and the resulting
   equivalences, Coxeter relations, swap conjugations, inversion/conjugation invariance, and
   diagonal square solutions.
3. **Separation and module-coalgebra witnesses**:
   * `PaperLib.LinearMap.exists_isYangBaxter_and_not_isBraidOperator_prod` and
     `PaperLib.LinearMap.exists_isBraidOperator_and_not_isYangBaxter_prod` on `ℚ × ℚ`.
   * `PaperLib.AlgHom.exists_nontrivial_isYangBaxter_and_not_isBraided` and
     `PaperLib.AlgHom.exists_nontrivial_isBraided_and_not_isYangBaxter` on `Polynomial ℤ`.
   * `PaperLib.Bialgebra.RightReg.isRightModuleCoalgebra_sweedlerFour`,
     `PaperLib.Bialgebra.TensorRightModule.isRightModuleCoalgebra_permFinThree`, and
     `PaperLib.Bialgebra.TensorRightModule.not_isActionComulCompatible_sweedlerFour` separating
     cocommutative and non-cocommutative right module coalgebras.

## Main definitions

- `PaperLib.LinearMap.ybLeft`, `PaperLib.LinearMap.ybRight`, `PaperLib.LinearMap.yb13`:
  partial $(1, 2)$-, $(2, 3)$-, and $(1, 3)$-leg extensions of linear endomorphisms of
  `V ⊗[R] V` to `V ⊗[R] (V ⊗[R] V)`.
- `PaperLib.LinearMap.IsBraidOperator`, `PaperLib.LinearMap.IsYangBaxter`:
  linear braid and quantum Yang–Baxter predicates on `V ⊗[R] V →ₗ[R] V ⊗[R] V`.
- `PaperLib.AlgHom.IsYangBaxter`, `PaperLib.AlgHom.IsBraided`:
  algebraic quantum Yang–Baxter and braid predicates on `V ⊗[R] V →ₐ[R] V ⊗[R] V`.

## Main results

- `PaperLib.LinearMap.isBraidOperator_swap_comp_iff_isYangBaxter`,
  `PaperLib.LinearMap.isYangBaxter_swap_comp_iff_isBraidOperator`,
  `PaperLib.LinearEquiv.isBraidOperator_symm_iff`,
  `PaperLib.LinearEquiv.isYangBaxter_symm_iff`,
  `PaperLib.LinearMap.isBraidOperator_congr_iff`,
  `PaperLib.LinearMap.isYangBaxter_congr_iff`,
  `PaperLib.LinearMap.isYangBaxter_tensorProduct_map_self`.
- `PaperLib.AlgHom.toLinearMap_leg12`, `PaperLib.AlgHom.toLinearMap_leg23`,
  `PaperLib.AlgHom.toLinearMap_leg13`, `PaperLib.AlgHom.isYangBaxter_iff_toLinearMap`,
  `PaperLib.AlgHom.isBraided_iff_toLinearMap`.
- `PaperLib.AlgHom.isBraided_comm_comp_iff_isYangBaxter`,
  `PaperLib.AlgHom.isYangBaxter_comm_comp_iff_isBraided`,
  `PaperLib.AlgEquiv.isYangBaxter_symm_iff`, `PaperLib.AlgEquiv.isBraided_symm_iff`,
  `PaperLib.AlgHom.isYangBaxter_congr_iff`, `PaperLib.AlgHom.isBraided_congr_iff`,
  `PaperLib.AlgHom.isYangBaxter_map_self`, `PaperLib.AlgHom.isBraided_comm_comp_map_self`.
- `PaperLib.LinearMap.exists_isYangBaxter_and_not_isBraidOperator_prod`,
  `PaperLib.LinearMap.exists_isBraidOperator_and_not_isYangBaxter_prod`,
  `PaperLib.AlgHom.exists_nontrivial_isYangBaxter_and_not_isBraided`,
  `PaperLib.AlgHom.exists_nontrivial_isBraided_and_not_isYangBaxter`.
- `PaperLib.Bialgebra.RightReg.isRightModuleCoalgebra_sweedlerFour`,
  `PaperLib.Bialgebra.TensorRightModule.isRightModuleCoalgebra_permFinThree`,
  `PaperLib.Bialgebra.TensorRightModule.not_isActionComulCompatible_sweedlerFour`.

## References

* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Springer-Verlag, New York, Ch. VIII,
  doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* [M. Jimbo, *A $q$-difference analogue of $U(\mathfrak{g})$ and the Yang–Baxter
  equation*][Jimbo1985], Lett. Math. Phys. 10 (1985), 63–69, doi:10.1007/bf00704588.
* [P. P. Kulish, N. Yu. Reshetikhin, E. K. Sklyanin, *Yang–Baxter equation and representation
  theory: I*][KRS1981], Lett. Math. Phys. 5 (1981), 393–403, doi:10.1007/bf02285311.
* [P. Etingof, T. Schedler, A. Soloviev, *Set-theoretical solutions to the quantum Yang–Baxter
  equation*][ESS1999], Duke Math. J. 100 (1999), 169–209, doi:10.1215/s0012-7094-99-10007-x.
* [S. Montgomery, *Hopf algebras and their actions on rings*][Montgomery1993] (1993),
  CBMS Regional Conf. Ser. in Math. 82, AMS, doi:10.1090/cbms/082.
* [A. Klimyk, K. Schmüdgen, *Quantum groups and their representations*][KlimykSchmudgen1997]
  (1997), Springer-Verlag, Berlin, doi:10.1007/978-3-642-60896-4.

## Tags

Yang-Baxter equation, braid operator, tensor product, leg embedding, algebra endomorphism,
module coalgebra
-/

public section

open scoped TensorProduct Coalgebra

/-! ### 1. Linear braid and Yang–Baxter operators on `V ⊗[R] (V ⊗[R] V)` -/

namespace PaperLib.LinearMap

section YangBaxter

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Left $(1, 2)$-leg action of a linear map `f : V ⊗[R] V →ₗ[R] V ⊗[R] V` on
`V ⊗[R] (V ⊗[R] V)`, defined by `assoc ∘ₗ f.rTensor V ∘ₗ assoc⁻¹`. -/
@[expose]
def ybLeft (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) : V ⊗[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ f.rTensor V ∘ₗ
    (_root_.TensorProduct.assoc R V V V).symm.toLinearMap

/-- Definitional equation for `PaperLib.LinearMap.ybLeft`. -/
theorem ybLeft_def (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybLeft f =
      (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ f.rTensor V ∘ₗ
        (_root_.TensorProduct.assoc R V V V).symm.toLinearMap := rfl

/-- Pure-tensor action of `PaperLib.LinearMap.ybLeft` on `a ⊗ₜ (b ⊗ₜ c)`. -/
@[simp, grind =]
theorem ybLeft_tmul (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) (a b c : V) :
    ybLeft f (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      _root_.TensorProduct.assoc R V V V (f (a ⊗ₜ[R] b) ⊗ₜ[R] c) := rfl

/-- Right $(2, 3)$-leg action of a linear map `f : V ⊗[R] V →ₗ[R] V ⊗[R] V` on
`V ⊗[R] (V ⊗[R] V)`, defined by `f.lTensor V`. -/
@[expose]
def ybRight (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) : V ⊗[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  f.lTensor V

/-- Definitional equation for `PaperLib.LinearMap.ybRight`. -/
theorem ybRight_def (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) : ybRight f = f.lTensor V := rfl

/-- Pure-tensor action of `PaperLib.LinearMap.ybRight` on `a ⊗ₜ (b ⊗ₜ c)`. -/
@[simp, grind =]
theorem ybRight_tmul (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) (a b c : V) :
    ybRight f (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = a ⊗ₜ[R] f (b ⊗ₜ[R] c) := rfl

/-- Middle $(1, 3)$-leg action of a linear map `f : V ⊗[R] V →ₗ[R] V ⊗[R] V` on
`V ⊗[R] (V ⊗[R] V)`, defined by `leftComm ∘ₗ f.lTensor V ∘ₗ leftComm⁻¹`. -/
@[expose]
def yb13 (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) : V ⊗[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V) :=
  (_root_.TensorProduct.leftComm R V V V).toLinearMap ∘ₗ f.lTensor V ∘ₗ
    (_root_.TensorProduct.leftComm R V V V).symm.toLinearMap

/-- Definitional equation for `PaperLib.LinearMap.yb13`. -/
theorem yb13_def (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    yb13 f =
      (_root_.TensorProduct.leftComm R V V V).toLinearMap ∘ₗ f.lTensor V ∘ₗ
        (_root_.TensorProduct.leftComm R V V V).symm.toLinearMap := rfl

/-- Pure-tensor action of `PaperLib.LinearMap.yb13` on `a ⊗ₜ (b ⊗ₜ c)`. -/
@[simp, grind =]
theorem yb13_tmul (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) (a b c : V) :
    yb13 f (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      _root_.TensorProduct.leftComm R V V V (b ⊗ₜ[R] f (a ⊗ₜ[R] c)) := rfl

private lemma ext_three_tmul {M N P T : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid T] [Module R T]
    {g h : M ⊗[R] (N ⊗[R] P) →ₗ[R] T}
    (H : ∀ a b c, g (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = h (a ⊗ₜ[R] (b ⊗ₜ[R] c))) : g = h :=
  _root_.TensorProduct.ext' fun a bc ↦
    _root_.TensorProduct.inductionOn bc (H a) fun _ _ hx hy ↦ by
      simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]

/-- The $(1, 2)$-leg extension preserves the identity linear map. -/
@[simp]
theorem ybLeft_id : ybLeft (_root_.LinearMap.id (R := R) (M := V ⊗[R] V)) = _root_.LinearMap.id :=
  ext_three_tmul fun _ _ _ ↦ rfl

/-- The $(2, 3)$-leg extension preserves the identity linear map. -/
@[simp]
theorem ybRight_id : ybRight (_root_.LinearMap.id (R := R) (M := V ⊗[R] V)) = _root_.LinearMap.id :=
  ext_three_tmul fun _ _ _ ↦ rfl

/-- The $(1, 3)$-leg extension preserves the identity linear map. -/
@[simp]
theorem yb13_id : yb13 (_root_.LinearMap.id (R := R) (M := V ⊗[R] V)) = _root_.LinearMap.id :=
  ext_three_tmul fun _ _ _ ↦ rfl

/-- The $(1, 2)$-leg extension preserves composition of linear endomorphisms. -/
theorem ybLeft_comp (g f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybLeft (g ∘ₗ f) = ybLeft g ∘ₗ ybLeft f := by
  apply ext_three_tmul; intro a b c
  simp only [ybLeft_tmul, _root_.LinearMap.comp_apply]
  generalize f (a ⊗ₜ[R] b) = w
  induction w using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul u v => rfl

/-- The $(2, 3)$-leg extension preserves composition of linear endomorphisms. -/
theorem ybRight_comp (g f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybRight (g ∘ₗ f) = ybRight g ∘ₗ ybRight f := by
  simp only [ybRight_def, _root_.LinearMap.lTensor_comp]

/-- The $(1, 3)$-leg extension preserves composition of linear endomorphisms. -/
theorem yb13_comp (g f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    yb13 (g ∘ₗ f) = yb13 g ∘ₗ yb13 f := by
  apply ext_three_tmul; intro a b c
  simp only [yb13_tmul, _root_.LinearMap.comp_apply]
  generalize f (a ⊗ₜ[R] c) = w
  induction w using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul u v => rfl

/-- Linear braid operator predicate:
`ybLeft f ∘ₗ ybRight f ∘ₗ ybLeft f = ybRight f ∘ₗ ybLeft f ∘ₗ ybRight f`. -/
@[expose]
def IsBraidOperator (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) : Prop :=
  ybLeft f ∘ₗ ybRight f ∘ₗ ybLeft f = ybRight f ∘ₗ ybLeft f ∘ₗ ybRight f

/-- Definitional unfolding of `PaperLib.LinearMap.IsBraidOperator`. -/
theorem isBraidOperator_def (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsBraidOperator f =
      (ybLeft f ∘ₗ ybRight f ∘ₗ ybLeft f = ybRight f ∘ₗ ybLeft f ∘ₗ ybRight f) := rfl

/-- Equational characterization of `PaperLib.LinearMap.IsBraidOperator`. -/
@[grind =]
theorem isBraidOperator_iff (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsBraidOperator f ↔
      ybLeft f ∘ₗ ybRight f ∘ₗ ybLeft f = ybRight f ∘ₗ ybLeft f ∘ₗ ybRight f :=
  Iff.rfl

/-- Linear quantum Yang–Baxter predicate:
`ybLeft f ∘ₗ yb13 f ∘ₗ ybRight f = ybRight f ∘ₗ yb13 f ∘ₗ ybLeft f`. -/
@[expose]
def IsYangBaxter (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) : Prop :=
  ybLeft f ∘ₗ yb13 f ∘ₗ ybRight f = ybRight f ∘ₗ yb13 f ∘ₗ ybLeft f

/-- Definitional unfolding of `PaperLib.LinearMap.IsYangBaxter`. -/
theorem isYangBaxter_def (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsYangBaxter f =
      (ybLeft f ∘ₗ yb13 f ∘ₗ ybRight f = ybRight f ∘ₗ yb13 f ∘ₗ ybLeft f) := rfl

/-- Equational characterization of `PaperLib.LinearMap.IsYangBaxter`. -/
@[grind =]
theorem isYangBaxter_iff (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsYangBaxter f ↔
      ybLeft f ∘ₗ yb13 f ∘ₗ ybRight f = ybRight f ∘ₗ yb13 f ∘ₗ ybLeft f :=
  Iff.rfl

private lemma swap_comp_swap :
    (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R V V).toLinearMap = _root_.LinearMap.id :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

/-- The linear $(1, 2)$-leg flip is an involution on `V ⊗[R] (V ⊗[R] V)`. -/
@[simp, grind =]
theorem ybLeft_comm_comp_self :
    ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      ybLeft (_root_.TensorProduct.comm R V V).toLinearMap = _root_.LinearMap.id := by
  rw [← ybLeft_comp, swap_comp_swap, ybLeft_id]

/-- The linear $(2, 3)$-leg flip is an involution on `V ⊗[R] (V ⊗[R] V)`. -/
@[simp, grind =]
theorem ybRight_comm_comp_self :
    ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      ybRight (_root_.TensorProduct.comm R V V).toLinearMap = _root_.LinearMap.id := by
  rw [← ybRight_comp, swap_comp_swap, ybRight_id]

/-- The linear $(1, 3)$-leg flip is an involution on `V ⊗[R] (V ⊗[R] V)`. -/
@[simp, grind =]
theorem yb13_comm_comp_self :
    yb13 (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      yb13 (_root_.TensorProduct.comm R V V).toLinearMap = _root_.LinearMap.id := by
  rw [← yb13_comp, swap_comp_swap, yb13_id]

/-- Linear Coxeter braid relation $\tau_{12} \circ \tau_{23} \circ \tau_{12} = \tau_{13}$. -/
theorem ybLeft_comm_comp_ybRight_comm_comp_ybLeft_comm :
    ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      ybLeft (_root_.TensorProduct.comm R V V).toLinearMap =
      yb13 (_root_.TensorProduct.comm R V V).toLinearMap :=
  ext_three_tmul fun _ _ _ ↦ rfl

/-- Linear Coxeter braid relation $\tau_{23} \circ \tau_{12} \circ \tau_{23} = \tau_{13}$. -/
theorem ybRight_comm_comp_ybLeft_comm_comp_ybRight_comm :
    ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      ybRight (_root_.TensorProduct.comm R V V).toLinearMap =
      yb13 (_root_.TensorProduct.comm R V V).toLinearMap :=
  ext_three_tmul fun _ _ _ ↦ rfl

/-- Linear swap conjugation $\tau_{23} \circ f_{12} \circ \tau_{23} = f_{13}$. -/
theorem ybRight_comm_comp_ybLeft_comp_ybRight_comm (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ ybLeft f ∘ₗ
      ybRight (_root_.TensorProduct.comm R V V).toLinearMap = yb13 f := by
  apply ext_three_tmul; intro a b c
  simp only [_root_.LinearMap.comp_apply, ybRight_tmul, ybLeft_tmul, yb13_tmul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.comm_tmul]
  generalize f (a ⊗ₜ[R] c) = w
  induction w using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul u v => rfl

/-- Linear swap conjugation $\tau_{23} \circ f_{13} \circ \tau_{23} = f_{12}$. -/
theorem ybRight_comm_comp_yb13_comp_ybRight_comm (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ yb13 f ∘ₗ
      ybRight (_root_.TensorProduct.comm R V V).toLinearMap = ybLeft f := by
  rw [← ybRight_comm_comp_ybLeft_comp_ybRight_comm f]
  have hr : ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      (ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ ybLeft f ∘ₗ
        ybRight (_root_.TensorProduct.comm R V V).toLinearMap) ∘ₗ
      ybRight (_root_.TensorProduct.comm R V V).toLinearMap =
      (ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
        ybRight (_root_.TensorProduct.comm R V V).toLinearMap) ∘ₗ ybLeft f ∘ₗ
      (ybRight (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
        ybRight (_root_.TensorProduct.comm R V V).toLinearMap) := by
    simp only [_root_.LinearMap.comp_assoc]
  rw [hr, ybRight_comm_comp_self, _root_.LinearMap.id_comp, _root_.LinearMap.comp_id]

/-- Linear swap conjugation $\tau_{12} \circ f_{23} \circ \tau_{12} = f_{13}$. -/
theorem ybLeft_comm_comp_ybRight_comp_ybLeft_comm (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ ybRight f ∘ₗ
      ybLeft (_root_.TensorProduct.comm R V V).toLinearMap = yb13 f := by
  apply ext_three_tmul; intro a b c
  simp only [_root_.LinearMap.comp_apply, ybLeft_tmul, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.comm_tmul, _root_.TensorProduct.assoc_tmul, ybRight_tmul, yb13_tmul]
  generalize f (a ⊗ₜ[R] c) = w
  induction w using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [_root_.TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul u v => rfl

/-- Linear swap conjugation $\tau_{12} \circ f_{13} \circ \tau_{12} = f_{23}$. -/
theorem ybLeft_comm_comp_yb13_comp_ybLeft_comm (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ yb13 f ∘ₗ
      ybLeft (_root_.TensorProduct.comm R V V).toLinearMap = ybRight f := by
  rw [← ybLeft_comm_comp_ybRight_comp_ybLeft_comm f]
  have hl : ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      (ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ ybRight f ∘ₗ
        ybLeft (_root_.TensorProduct.comm R V V).toLinearMap) ∘ₗ
      ybLeft (_root_.TensorProduct.comm R V V).toLinearMap =
      (ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
        ybLeft (_root_.TensorProduct.comm R V V).toLinearMap) ∘ₗ ybRight f ∘ₗ
      (ybLeft (_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
        ybLeft (_root_.TensorProduct.comm R V V).toLinearMap) := by
    simp only [_root_.LinearMap.comp_assoc]
  rw [hl, ybLeft_comm_comp_self, _root_.LinearMap.id_comp, _root_.LinearMap.comp_id]

private lemma braid_swap_expand {T : Type*} [AddCommMonoid T] [Module R T]
    {t12 t23 t13 f12 f23 f13 : T →ₗ[R] T}
    (ht12 : t12 ∘ₗ t12 = _root_.LinearMap.id) (ht23 : t23 ∘ₗ t23 = _root_.LinearMap.id)
    (hcox : t12 ∘ₗ t23 ∘ₗ t12 = t13) (hc1 : t23 ∘ₗ f12 ∘ₗ t23 = f13)
    (hc2 : t12 ∘ₗ f13 ∘ₗ t12 = f23) (hc3 : t12 ∘ₗ f23 ∘ₗ t12 = f13) :
    (t12 ∘ₗ f12) ∘ₗ (t23 ∘ₗ f23) ∘ₗ (t12 ∘ₗ f12) = t13 ∘ₗ f23 ∘ₗ f13 ∘ₗ f12 := by
  apply _root_.LinearMap.ext; intro x
  have h12 (z : T) : t12 (t12 z) = z := _root_.LinearMap.congr_fun ht12 z
  have h23 (z : T) : t23 (t23 z) = z := _root_.LinearMap.congr_fun ht23 z
  have hcx (z : T) : t12 (t23 (t12 z)) = t13 z := _root_.LinearMap.congr_fun hcox z
  have h_c1 (z : T) : t23 (f12 (t23 z)) = f13 z := _root_.LinearMap.congr_fun hc1 z
  have h_c2 (z : T) : t12 (f13 (t12 z)) = f23 z := _root_.LinearMap.congr_fun hc2 z
  have h_c3 (z : T) : t12 (f23 (t12 z)) = f13 z := _root_.LinearMap.congr_fun hc3 z
  simp only [_root_.LinearMap.comp_apply]
  calc t12 (f12 (t23 (f23 (t12 (f12 x)))))
    _ = t12 (f12 (t23 (t12 (t12 (f23 (t12 (f12 x))))))) := by rw [h12]
    _ = t12 (f12 (t23 (t12 (f13 (f12 x))))) := by rw [h_c3]
    _ = t12 (t23 (t23 (f12 (t23 (t12 (f13 (f12 x))))))) := by rw [h23]
    _ = t12 (t23 (f13 (t12 (f13 (f12 x))))) := by rw [h_c1]
    _ = t12 (t23 (t12 (t12 (f13 (t12 (f13 (f12 x))))))) := by rw [h12]
    _ = t13 (f23 (f13 (f12 x))) := by rw [h_c2, hcx]

/-- An `R`-linear endomorphism `f` of `V ⊗[R] V` satisfies `PaperLib.LinearMap.IsYangBaxter` iff
`TensorProduct.comm R V V ∘ₗ f` satisfies `PaperLib.LinearMap.IsBraidOperator`. -/
@[simp]
theorem isBraidOperator_swap_comp_iff_isYangBaxter (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsBraidOperator ((_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ f) ↔ IsYangBaxter f := by
  let τ : V ⊗[R] V →ₗ[R] V ⊗[R] V := (_root_.TensorProduct.comm R V V).toLinearMap
  have hLHS : ybLeft (τ ∘ₗ f) ∘ₗ ybRight (τ ∘ₗ f) ∘ₗ ybLeft (τ ∘ₗ f) =
      yb13 τ ∘ₗ ybRight f ∘ₗ yb13 f ∘ₗ ybLeft f := by
    rw [ybLeft_comp, ybRight_comp]
    exact braid_swap_expand ybLeft_comm_comp_self ybRight_comm_comp_self
      ybLeft_comm_comp_ybRight_comm_comp_ybLeft_comm
      (ybRight_comm_comp_ybLeft_comp_ybRight_comm f)
      (ybLeft_comm_comp_yb13_comp_ybLeft_comm f)
      (ybLeft_comm_comp_ybRight_comp_ybLeft_comm f)
  have hRHS : ybRight (τ ∘ₗ f) ∘ₗ ybLeft (τ ∘ₗ f) ∘ₗ ybRight (τ ∘ₗ f) =
      yb13 τ ∘ₗ ybLeft f ∘ₗ yb13 f ∘ₗ ybRight f := by
    rw [ybLeft_comp, ybRight_comp]
    exact braid_swap_expand ybRight_comm_comp_self ybLeft_comm_comp_self
      ybRight_comm_comp_ybLeft_comm_comp_ybRight_comm
      (ybLeft_comm_comp_ybRight_comp_ybLeft_comm f)
      (ybRight_comm_comp_yb13_comp_ybRight_comm f)
      (ybRight_comm_comp_ybLeft_comp_ybRight_comm f)
  rw [isBraidOperator_iff, isYangBaxter_iff, hLHS, hRHS]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (yb13 τ ∘ₗ ·) h
    simpa only [← _root_.LinearMap.comp_assoc, τ, yb13_comm_comp_self,
      _root_.LinearMap.id_comp] using h'.symm
  · rw [← h]

/-- An `R`-linear endomorphism `f` of `V ⊗[R] V` satisfies `PaperLib.LinearMap.IsBraidOperator` iff
`TensorProduct.comm R V V ∘ₗ f` satisfies `PaperLib.LinearMap.IsYangBaxter`. -/
@[simp]
theorem isYangBaxter_swap_comp_iff_isBraidOperator (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsYangBaxter ((_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ f) ↔ IsBraidOperator f := by
  rw [← isBraidOperator_swap_comp_iff_isYangBaxter, ← _root_.LinearMap.comp_assoc, swap_comp_swap,
    _root_.LinearMap.id_comp]

/-- The identity linear endomorphism of `V ⊗[R] V` satisfies the linear Yang–Baxter equation. -/
@[simp]
theorem isYangBaxter_id : IsYangBaxter (_root_.LinearMap.id (R := R) (M := V ⊗[R] V)) := by
  simp [isYangBaxter_iff]

/-- The identity linear endomorphism of `V ⊗[R] V` satisfies the linear braid equation. -/
@[simp]
theorem isBraidOperator_id : IsBraidOperator (_root_.LinearMap.id (R := R) (M := V ⊗[R] V)) := by
  simp [isBraidOperator_iff]

/-- The canonical tensor flip satisfies the linear Yang–Baxter equation. -/
@[simp]
theorem isYangBaxter_comm :
    IsYangBaxter (_root_.TensorProduct.comm R V V).toLinearMap := by
  simpa only [_root_.LinearMap.comp_id] using
    (isYangBaxter_swap_comp_iff_isBraidOperator
      (_root_.LinearMap.id (R := R) (M := V ⊗[R] V))).mpr isBraidOperator_id

/-- The canonical tensor flip satisfies the linear braid equation. -/
@[simp]
theorem isBraidOperator_comm :
    IsBraidOperator (_root_.TensorProduct.comm R V V).toLinearMap := by
  simpa only [_root_.LinearMap.comp_id] using
    (isBraidOperator_swap_comp_iff_isYangBaxter
      (_root_.LinearMap.id (R := R) (M := V ⊗[R] V))).mpr isYangBaxter_id

private lemma congr_ybLeft (e : V ≃ₗ[R] W) (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybLeft ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ f ∘ₗ
      (_root_.TensorProduct.congr e e).symm.toLinearMap) =
      (_root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)).toLinearMap ∘ₗ
        ybLeft f ∘ₗ
        (_root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)).symm.toLinearMap := by
  apply ext_three_tmul; intro a b c
  simp only [ybLeft_tmul, _root_.LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.congr_symm_tmul]
  generalize f (e.symm a ⊗ₜ[R] e.symm b) = z
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul u v =>
    change e u ⊗ₜ[R] (e v ⊗ₜ[R] c) = e u ⊗ₜ[R] (e v ⊗ₜ[R] e (e.symm c))
    rw [e.apply_symm_apply]

private lemma congr_ybRight (e : V ≃ₗ[R] W) (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    ybRight ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ f ∘ₗ
      (_root_.TensorProduct.congr e e).symm.toLinearMap) =
      (_root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)).toLinearMap ∘ₗ
        ybRight f ∘ₗ
        (_root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)).symm.toLinearMap := by
  apply ext_three_tmul; intro a b c
  simp only [ybRight_tmul, _root_.LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.congr_tmul, _root_.TensorProduct.congr_symm_tmul]
  rw [e.apply_symm_apply]

private lemma congr_yb13 (e : V ≃ₗ[R] W) (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    yb13 ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ f ∘ₗ
      (_root_.TensorProduct.congr e e).symm.toLinearMap) =
      (_root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)).toLinearMap ∘ₗ
        yb13 f ∘ₗ
        (_root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)).symm.toLinearMap := by
  apply ext_three_tmul; intro a b c
  simp only [yb13_tmul, _root_.LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.congr_symm_tmul]
  generalize f (e.symm a ⊗ₜ[R] e.symm c) = z
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul u v =>
    change e u ⊗ₜ[R] (b ⊗ₜ[R] e v) = e u ⊗ₜ[R] (e (e.symm b) ⊗ₜ[R] e v)
    rw [e.apply_symm_apply]

private lemma conj_triple_linear {T₁ T₂ : Type*} [AddCommMonoid T₁] [Module R T₁]
    [AddCommMonoid T₂] [Module R T₂] (U : T₁ ≃ₗ[R] T₂) (f g h : T₁ →ₗ[R] T₁) :
    (U.toLinearMap ∘ₗ f ∘ₗ U.symm.toLinearMap) ∘ₗ
      (U.toLinearMap ∘ₗ g ∘ₗ U.symm.toLinearMap) ∘ₗ
      (U.toLinearMap ∘ₗ h ∘ₗ U.symm.toLinearMap) =
      U.toLinearMap ∘ₗ (f ∘ₗ g ∘ₗ h) ∘ₗ U.symm.toLinearMap :=
  _root_.LinearMap.ext fun x ↦ by simp

/-- Conjugation by `TensorProduct.congr e e` for `e : V ≃ₗ[R] W` preserves
`PaperLib.LinearMap.IsBraidOperator`. -/
theorem isBraidOperator_congr_iff (e : V ≃ₗ[R] W) (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsBraidOperator ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ f ∘ₗ
      (_root_.TensorProduct.congr e e).symm.toLinearMap) ↔ IsBraidOperator f := by
  let U := _root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)
  rw [isBraidOperator_iff, isBraidOperator_iff, congr_ybLeft, congr_ybRight,
    conj_triple_linear U, conj_triple_linear U]
  refine ⟨fun h ↦ _root_.LinearMap.ext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congrArg U.symm (_root_.LinearMap.congr_fun h (U x))

/-- Conjugation by `TensorProduct.congr e e` for `e : V ≃ₗ[R] W` preserves
`PaperLib.LinearMap.IsYangBaxter`. -/
theorem isYangBaxter_congr_iff (e : V ≃ₗ[R] W) (f : V ⊗[R] V →ₗ[R] V ⊗[R] V) :
    IsYangBaxter ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ f ∘ₗ
      (_root_.TensorProduct.congr e e).symm.toLinearMap) ↔ IsYangBaxter f := by
  let U := _root_.TensorProduct.congr e (_root_.TensorProduct.congr e e)
  rw [isYangBaxter_iff, isYangBaxter_iff, congr_ybLeft, congr_yb13, congr_ybRight,
    conj_triple_linear U, conj_triple_linear U]
  refine ⟨fun h ↦ _root_.LinearMap.ext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congrArg U.symm (_root_.LinearMap.congr_fun h (U x))

/-- Every diagonal tensor square `f ⊗ f` satisfies `PaperLib.LinearMap.IsYangBaxter`. -/
theorem isYangBaxter_tensorProduct_map_self (f : V →ₗ[R] V) :
    IsYangBaxter (_root_.TensorProduct.map f f) :=
  ext_three_tmul fun _ _ _ ↦ rfl

/-- Every twisted diagonal square `TensorProduct.comm R V V ∘ₗ (f ⊗ f)` satisfies
`PaperLib.LinearMap.IsBraidOperator`. -/
theorem isBraidOperator_swap_comp_tensorProduct_map_self (f : V →ₗ[R] V) :
    IsBraidOperator ((_root_.TensorProduct.comm R V V).toLinearMap ∘ₗ
      _root_.TensorProduct.map f f) :=
  (isBraidOperator_swap_comp_iff_isYangBaxter _).mpr (isYangBaxter_tensorProduct_map_self f)

end YangBaxter

end PaperLib.LinearMap

namespace PaperLib.LinearEquiv

section Inversion

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- For a linear automorphism `e` of `V ⊗[R] V`, `e.symm` satisfies
`PaperLib.LinearMap.IsBraidOperator` iff `e` does. -/
@[simp]
theorem isBraidOperator_symm_iff (e : V ⊗[R] V ≃ₗ[R] V ⊗[R] V) :
    PaperLib.LinearMap.IsBraidOperator e.symm.toLinearMap ↔
      PaperLib.LinearMap.IsBraidOperator e.toLinearMap := by
  let L : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V) :=
    (_root_.TensorProduct.assoc R V V V).symm.trans
      ((_root_.TensorProduct.congr e (.refl R V)).trans (_root_.TensorProduct.assoc R V V V))
  let R' : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V) :=
    _root_.TensorProduct.congr (.refl R V) e
  have hL : L.toLinearMap = PaperLib.LinearMap.ybLeft e.toLinearMap := rfl
  have hLs : L.symm.toLinearMap = PaperLib.LinearMap.ybLeft e.symm.toLinearMap := rfl
  have hR : R'.toLinearMap = PaperLib.LinearMap.ybRight e.toLinearMap := rfl
  have hRs : R'.symm.toLinearMap = PaperLib.LinearMap.ybRight e.symm.toLinearMap := rfl
  rw [PaperLib.LinearMap.isBraidOperator_iff, PaperLib.LinearMap.isBraidOperator_iff, ← hL, ← hLs,
    ← hR, ← hRs]
  have hconv (A B : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V)) :
      A.toLinearMap ∘ₗ B.toLinearMap ∘ₗ A.toLinearMap =
        B.toLinearMap ∘ₗ A.toLinearMap ∘ₗ B.toLinearMap ↔
      A.trans (B.trans A) = B.trans (A.trans B) :=
    ⟨fun h ↦ _root_.LinearEquiv.toLinearMap_injective h,
      fun h ↦ congrArg _root_.LinearEquiv.toLinearMap h⟩
  rw [hconv L.symm R'.symm, hconv L R']
  constructor
  · intro h
    exact (_root_.LinearEquiv.ext fun x ↦ by
      have hx := _root_.LinearEquiv.congr_fun (congrArg _root_.LinearEquiv.symm h) x
      simpa [_root_.LinearEquiv.symm_trans_apply, _root_.LinearEquiv.trans_assoc] using
        hx.symm).symm
  · intro h
    exact (_root_.LinearEquiv.ext fun x ↦ by
      have hx := _root_.LinearEquiv.congr_fun (congrArg _root_.LinearEquiv.symm h) x
      simpa [_root_.LinearEquiv.symm_trans_apply, _root_.LinearEquiv.trans_assoc] using
        hx.symm).symm

/-- For a linear automorphism `e` of `V ⊗[R] V`, `e.symm` satisfies
`PaperLib.LinearMap.IsYangBaxter` iff `e` does. -/
@[simp]
theorem isYangBaxter_symm_iff (e : V ⊗[R] V ≃ₗ[R] V ⊗[R] V) :
    PaperLib.LinearMap.IsYangBaxter e.symm.toLinearMap ↔
      PaperLib.LinearMap.IsYangBaxter e.toLinearMap := by
  let L : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V) :=
    (_root_.TensorProduct.assoc R V V V).symm.trans
      ((_root_.TensorProduct.congr e (.refl R V)).trans (_root_.TensorProduct.assoc R V V V))
  let M : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V) :=
    (_root_.TensorProduct.leftComm R V V V).symm.trans
      ((_root_.TensorProduct.congr (.refl R V) e).trans (_root_.TensorProduct.leftComm R V V V))
  let R' : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V) :=
    _root_.TensorProduct.congr (.refl R V) e
  have hL : L.toLinearMap = PaperLib.LinearMap.ybLeft e.toLinearMap := rfl
  have hLs : L.symm.toLinearMap = PaperLib.LinearMap.ybLeft e.symm.toLinearMap := rfl
  have hM : M.toLinearMap = PaperLib.LinearMap.yb13 e.toLinearMap := rfl
  have hMs : M.symm.toLinearMap = PaperLib.LinearMap.yb13 e.symm.toLinearMap := rfl
  have hR : R'.toLinearMap = PaperLib.LinearMap.ybRight e.toLinearMap := rfl
  have hRs : R'.symm.toLinearMap = PaperLib.LinearMap.ybRight e.symm.toLinearMap := rfl
  rw [PaperLib.LinearMap.isYangBaxter_iff, PaperLib.LinearMap.isYangBaxter_iff, ← hL, ← hLs, ← hM,
    ← hMs, ← hR, ← hRs]
  have hconv (A B C : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V)) :
      (A.toLinearMap ∘ₗ B.toLinearMap ∘ₗ C.toLinearMap =
        C.toLinearMap ∘ₗ B.toLinearMap ∘ₗ A.toLinearMap) ↔
      (A.trans (B.trans C) : V ⊗[R] (V ⊗[R] V) ≃ₗ[R] V ⊗[R] (V ⊗[R] V)) =
        C.trans (B.trans A) := by
    constructor
    · intro h
      exact _root_.LinearEquiv.ext fun x ↦ by
        have hx := _root_.LinearMap.congr_fun h x
        simpa [_root_.LinearEquiv.trans_apply, _root_.LinearMap.comp_apply] using hx.symm
    · intro h
      exact _root_.LinearMap.ext fun x ↦ by
        have hx := _root_.LinearEquiv.congr_fun h x
        simpa [_root_.LinearEquiv.trans_apply, _root_.LinearMap.comp_apply] using hx.symm
  rw [hconv L.symm M.symm R'.symm, hconv L M R']
  constructor
  · intro h
    have h' := congrArg _root_.LinearEquiv.symm h
    exact (_root_.LinearEquiv.ext fun x ↦ by
      have hx := _root_.LinearEquiv.congr_fun h' x
      simpa [_root_.LinearEquiv.symm_trans_apply, _root_.LinearEquiv.trans_assoc] using hx).symm
  · intro h
    have h' := congrArg _root_.LinearEquiv.symm h
    exact (_root_.LinearEquiv.ext fun x ↦ by
      have hx := _root_.LinearEquiv.congr_fun h' x
      simpa [_root_.LinearEquiv.symm_trans_apply, _root_.LinearEquiv.trans_assoc] using hx).symm

end Inversion

end PaperLib.LinearEquiv

/-! ### 2. Algebraic braid and Yang–Baxter operators and linear-map bridges -/

namespace PaperLib.AlgHom

section YangBaxterAndBraid

/-- Algebraic Yang–Baxter equation
$\Phi_{12} \circ \Phi_{13} \circ \Phi_{23} = \Phi_{23} \circ \Phi_{13} \circ \Phi_{12}$ on
`V ⊗[R] (V ⊗[R] V)` for an $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V`. -/
@[expose]
def IsYangBaxter {R V : Type*} [CommSemiring R] [Semiring V] [Algebra R V]
    (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) : Prop :=
  ((leg12 V Φ).comp (leg13 V Φ)).comp (leg23 V Φ) =
    ((leg23 V Φ).comp (leg13 V Φ)).comp (leg12 V Φ)

/-- Algebraic braid equation
$\Phi_{12} \circ \Phi_{23} \circ \Phi_{12} = \Phi_{23} \circ \Phi_{12} \circ \Phi_{23}$ on
`V ⊗[R] (V ⊗[R] V)` for an $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V`. -/
@[expose]
def IsBraided {R V : Type*} [CommSemiring R] [Semiring V] [Algebra R V]
    (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) : Prop :=
  ((leg12 V Φ).comp (leg23 V Φ)).comp (leg12 V Φ) =
    ((leg23 V Φ).comp (leg12 V Φ)).comp (leg23 V Φ)

variable {R V W : Type*} [CommSemiring R] [Semiring V] [Algebra R V] [Semiring W] [Algebra R W]

/-- Defining equivalence for `PaperLib.AlgHom.IsYangBaxter`. -/
@[grind =]
theorem isYangBaxter_iff (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsYangBaxter Φ ↔
      ((leg12 V Φ).comp (leg13 V Φ)).comp (leg23 V Φ) =
        ((leg23 V Φ).comp (leg13 V Φ)).comp (leg12 V Φ) := Iff.rfl

/-- Defining equivalence for `PaperLib.AlgHom.IsBraided`. -/
@[grind =]
theorem isBraided_iff (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsBraided Φ ↔
      ((leg12 V Φ).comp (leg23 V Φ)).comp (leg12 V Φ) =
        ((leg23 V Φ).comp (leg12 V Φ)).comp (leg23 V Φ) := Iff.rfl

private lemma linear_ext_three_tmul {g h : V ⊗[R] (V ⊗[R] V) →ₗ[R] V ⊗[R] (V ⊗[R] V)}
    (H : ∀ a b c, g (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = h (a ⊗ₜ[R] (b ⊗ₜ[R] c))) : g = h :=
  _root_.TensorProduct.ext' fun a bc ↦
    _root_.TensorProduct.inductionOn bc (H a) fun _ _ hx hy ↦ by
      simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]

/-- Underlying $R$-linear map of the $(1, 2)$-leg extension `PaperLib.AlgHom.leg12`. -/
@[simp, grind =]
theorem toLinearMap_leg12 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    (leg12 V Φ).toLinearMap = PaperLib.LinearMap.ybLeft Φ.toLinearMap :=
  linear_ext_three_tmul fun _ _ _ ↦ rfl

/-- Underlying $R$-linear map of the $(2, 3)$-leg extension `PaperLib.AlgHom.leg23`. -/
@[simp, grind =]
theorem toLinearMap_leg23 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    (leg23 V Φ).toLinearMap = PaperLib.LinearMap.ybRight Φ.toLinearMap :=
  linear_ext_three_tmul fun _ _ _ ↦ rfl

/-- Underlying $R$-linear map of the $(1, 3)$-leg extension `PaperLib.AlgHom.leg13`. -/
@[simp, grind =]
theorem toLinearMap_leg13 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    (leg13 V Φ).toLinearMap = PaperLib.LinearMap.yb13 Φ.toLinearMap :=
  linear_ext_three_tmul fun _ _ _ ↦ rfl

/-- An $R$-algebra endomorphism satisfies `PaperLib.AlgHom.IsYangBaxter` if and only if its
underlying $R$-linear map satisfies `PaperLib.LinearMap.IsYangBaxter`. -/
theorem isYangBaxter_iff_toLinearMap (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsYangBaxter Φ ↔ PaperLib.LinearMap.IsYangBaxter Φ.toLinearMap := by
  rw [isYangBaxter_iff, PaperLib.LinearMap.isYangBaxter_iff,
    ← _root_.AlgHom.toLinearMap_injective.eq_iff]
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg13,
    toLinearMap_leg23, _root_.LinearMap.comp_assoc]

/-- An $R$-algebra endomorphism satisfies `PaperLib.AlgHom.IsBraided` if and only if its
underlying $R$-linear map satisfies `PaperLib.LinearMap.IsBraidOperator`. -/
theorem isBraided_iff_toLinearMap (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsBraided Φ ↔ PaperLib.LinearMap.IsBraidOperator Φ.toLinearMap := by
  rw [isBraided_iff, PaperLib.LinearMap.isBraidOperator_iff,
    ← _root_.AlgHom.toLinearMap_injective.eq_iff]
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    _root_.LinearMap.comp_assoc]

/-- Pure-tensor action of $\tau_{12}$ on $a \otimes (b \otimes c)$ swaps $a$ and $b$. -/
@[grind =]
theorem comm_leg12_tmul (a b c : V) :
    leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      b ⊗ₜ[R] (a ⊗ₜ[R] c) := rfl

/-- Pure-tensor action of $\tau_{23}$ on $a \otimes (b \otimes c)$ swaps $b$ and $c$. -/
@[grind =]
theorem comm_leg23_tmul (a b c : V) :
    leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      a ⊗ₜ[R] (c ⊗ₜ[R] b) := rfl

/-- Pure-tensor action of $\tau_{13}$ on $a \otimes (b \otimes c)$ swaps $a$ and $c$. -/
@[grind =]
theorem comm_leg13_tmul (a b c : V) :
    leg13 V (Algebra.TensorProduct.comm R V V).toAlgHom (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      c ⊗ₜ[R] (b ⊗ₜ[R] a) := rfl

private lemma comm_toLinearMap :
    (Algebra.TensorProduct.comm R V V).toAlgHom.toLinearMap =
      (_root_.TensorProduct.comm R V V).toLinearMap :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

/-- The $(1, 2)$-leg flip $\tau_{12}$ is an involution on `V ⊗[R] (V ⊗[R] V)`. -/
@[simp, grind =]
theorem comm_leg12_comp_self :
    (leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp
      (leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom) = _root_.AlgHom.id R _ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, comm_toLinearMap,
    PaperLib.LinearMap.ybLeft_comm_comp_self]
  rfl

/-- The $(2, 3)$-leg flip $\tau_{23}$ is an involution on `V ⊗[R] (V ⊗[R] V)`. -/
@[simp, grind =]
theorem comm_leg23_comp_self :
    (leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp
      (leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom) = _root_.AlgHom.id R _ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg23, comm_toLinearMap,
    PaperLib.LinearMap.ybRight_comm_comp_self]
  rfl

/-- The $(1, 3)$-leg flip $\tau_{13}$ is an involution on `V ⊗[R] (V ⊗[R] V)`. -/
@[simp, grind =]
theorem comm_leg13_comp_self :
    (leg13 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp
      (leg13 V (Algebra.TensorProduct.comm R V V).toAlgHom) = _root_.AlgHom.id R _ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg13, comm_toLinearMap,
    PaperLib.LinearMap.yb13_comm_comp_self]
  rfl

/-- Coxeter braid relation $\tau_{12} \circ \tau_{23} \circ \tau_{12} = \tau_{13}$ on
`V ⊗[R] (V ⊗[R] V)`. -/
theorem comm_leg12_comp_comm_leg23_comp_comm_leg12 :
    ((leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp
      (leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom)).comp
      (leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom) =
      leg13 V (Algebra.TensorProduct.comm R V V).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    toLinearMap_leg13, comm_toLinearMap, _root_.LinearMap.comp_assoc,
    PaperLib.LinearMap.ybLeft_comm_comp_ybRight_comm_comp_ybLeft_comm]

/-- Coxeter braid relation $\tau_{23} \circ \tau_{12} \circ \tau_{23} = \tau_{13}$ on
`V ⊗[R] (V ⊗[R] V)`. -/
theorem comm_leg23_comp_comm_leg12_comp_comm_leg23 :
    ((leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp
      (leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom)).comp
      (leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom) =
      leg13 V (Algebra.TensorProduct.comm R V V).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    toLinearMap_leg13, comm_toLinearMap, _root_.LinearMap.comp_assoc,
    PaperLib.LinearMap.ybRight_comm_comp_ybLeft_comm_comp_ybRight_comm]

/-- Swap conjugation $\tau_{23} \circ \Phi_{12} \circ \tau_{23} = \Phi_{13}$ on
`V ⊗[R] (V ⊗[R] V)` for every $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V`. -/
theorem comm_leg23_comp_leg12_comp_comm_leg23 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    ((leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp (leg12 V Φ)).comp
      (leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom) = leg13 V Φ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    toLinearMap_leg13, comm_toLinearMap, _root_.LinearMap.comp_assoc,
    PaperLib.LinearMap.ybRight_comm_comp_ybLeft_comp_ybRight_comm]

/-- Swap conjugation $\tau_{23} \circ \Phi_{13} \circ \tau_{23} = \Phi_{12}$ on
`V ⊗[R] (V ⊗[R] V)` for every $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V`. -/
theorem comm_leg23_comp_leg13_comp_comm_leg23 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    ((leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp (leg13 V Φ)).comp
      (leg23 V (Algebra.TensorProduct.comm R V V).toAlgHom) = leg12 V Φ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    toLinearMap_leg13, comm_toLinearMap, _root_.LinearMap.comp_assoc,
    PaperLib.LinearMap.ybRight_comm_comp_yb13_comp_ybRight_comm]

/-- Swap conjugation $\tau_{12} \circ \Phi_{23} \circ \tau_{12} = \Phi_{13}$ on
`V ⊗[R] (V ⊗[R] V)` for every $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V`. -/
theorem comm_leg12_comp_leg23_comp_comm_leg12 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    ((leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp (leg23 V Φ)).comp
      (leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom) = leg13 V Φ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    toLinearMap_leg13, comm_toLinearMap, _root_.LinearMap.comp_assoc,
    PaperLib.LinearMap.ybLeft_comm_comp_ybRight_comp_ybLeft_comm]

/-- Swap conjugation $\tau_{12} \circ \Phi_{13} \circ \tau_{12} = \Phi_{23}$ on
`V ⊗[R] (V ⊗[R] V)` for every $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V`. -/
theorem comm_leg12_comp_leg13_comp_comm_leg12 (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    ((leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom).comp (leg13 V Φ)).comp
      (leg12 V (Algebra.TensorProduct.comm R V V).toAlgHom) = leg23 V Φ := by
  apply _root_.AlgHom.toLinearMap_injective
  simp only [_root_.AlgHom.comp_toLinearMap, toLinearMap_leg12, toLinearMap_leg23,
    toLinearMap_leg13, comm_toLinearMap, _root_.LinearMap.comp_assoc,
    PaperLib.LinearMap.ybLeft_comm_comp_yb13_comp_ybLeft_comm]

/-- An $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V` satisfies the algebraic Yang–Baxter equation if
and only if $\tau \circ \Phi$ satisfies the algebraic braid equation. -/
@[simp]
theorem isBraided_comm_comp_iff_isYangBaxter (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsBraided ((Algebra.TensorProduct.comm R V V).toAlgHom.comp Φ) ↔ IsYangBaxter Φ := by
  rw [isBraided_iff_toLinearMap, isYangBaxter_iff_toLinearMap, _root_.AlgHom.comp_toLinearMap,
    comm_toLinearMap]
  exact PaperLib.LinearMap.isBraidOperator_swap_comp_iff_isYangBaxter Φ.toLinearMap

/-- An $R$-algebra endomorphism $\Phi$ of `V ⊗[R] V` satisfies the algebraic braid equation if and
only if $\tau \circ \Phi$ satisfies the algebraic Yang–Baxter equation. -/
@[simp]
theorem isYangBaxter_comm_comp_iff_isBraided (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsYangBaxter ((Algebra.TensorProduct.comm R V V).toAlgHom.comp Φ) ↔ IsBraided Φ := by
  rw [isYangBaxter_iff_toLinearMap, isBraided_iff_toLinearMap, _root_.AlgHom.comp_toLinearMap,
    comm_toLinearMap]
  exact PaperLib.LinearMap.isYangBaxter_swap_comp_iff_isBraidOperator Φ.toLinearMap

/-- The identity $R$-algebra endomorphism of `V ⊗[R] V` satisfies the algebraic Yang–Baxter
equation. -/
@[simp]
theorem isYangBaxter_id : IsYangBaxter (_root_.AlgHom.id R (V ⊗[R] V)) := by
  simp [isYangBaxter_iff]

/-- The identity $R$-algebra endomorphism of `V ⊗[R] V` satisfies the algebraic braid equation. -/
@[simp]
theorem isBraided_id : IsBraided (_root_.AlgHom.id R (V ⊗[R] V)) := by
  simp [isBraided_iff]

/-- The canonical flip $\tau$ on `V ⊗[R] V` satisfies the algebraic Yang–Baxter equation. -/
@[simp]
theorem isYangBaxter_comm : IsYangBaxter (Algebra.TensorProduct.comm R V V).toAlgHom := by
  simpa only [_root_.AlgHom.comp_id] using
    (isYangBaxter_comm_comp_iff_isBraided (_root_.AlgHom.id R (V ⊗[R] V))).mpr isBraided_id

/-- The canonical flip $\tau$ on `V ⊗[R] V` satisfies the algebraic braid equation. -/
@[simp]
theorem isBraided_comm : IsBraided (Algebra.TensorProduct.comm R V V).toAlgHom := by
  simpa only [_root_.AlgHom.comp_id] using
    (isBraided_comm_comp_iff_isYangBaxter (_root_.AlgHom.id R (V ⊗[R] V))).mpr isYangBaxter_id

private lemma algCongr_toLinearMap (S : V ≃ₐ[R] W) :
    (Algebra.TensorProduct.congr S S).toAlgHom.toLinearMap =
      (_root_.TensorProduct.congr S.toLinearEquiv S.toLinearEquiv).toLinearMap :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

private lemma algCongr_symm_toLinearMap (S : V ≃ₐ[R] W) :
    (Algebra.TensorProduct.congr S S).symm.toAlgHom.toLinearMap =
      (_root_.TensorProduct.congr S.toLinearEquiv S.toLinearEquiv).symm.toLinearMap :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

/-- Conjugation by $S \otimes_R S$ for an $R$-algebra isomorphism $S \colon V \xrightarrow{\sim} W$
preserves `PaperLib.AlgHom.IsYangBaxter`. -/
theorem isYangBaxter_congr_iff (S : V ≃ₐ[R] W) (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsYangBaxter (((Algebra.TensorProduct.congr S S).toAlgHom.comp Φ).comp
      (Algebra.TensorProduct.congr S S).symm.toAlgHom) ↔ IsYangBaxter Φ := by
  rw [isYangBaxter_iff_toLinearMap, isYangBaxter_iff_toLinearMap, _root_.AlgHom.comp_toLinearMap,
    _root_.AlgHom.comp_toLinearMap, algCongr_toLinearMap, algCongr_symm_toLinearMap,
    _root_.LinearMap.comp_assoc]
  exact PaperLib.LinearMap.isYangBaxter_congr_iff S.toLinearEquiv Φ.toLinearMap

/-- Conjugation by $S \otimes_R S$ for an $R$-algebra isomorphism $S \colon V \xrightarrow{\sim} W$
preserves `PaperLib.AlgHom.IsBraided`. -/
theorem isBraided_congr_iff (S : V ≃ₐ[R] W) (Φ : V ⊗[R] V →ₐ[R] V ⊗[R] V) :
    IsBraided (((Algebra.TensorProduct.congr S S).toAlgHom.comp Φ).comp
      (Algebra.TensorProduct.congr S S).symm.toAlgHom) ↔ IsBraided Φ := by
  rw [isBraided_iff_toLinearMap, isBraided_iff_toLinearMap, _root_.AlgHom.comp_toLinearMap,
    _root_.AlgHom.comp_toLinearMap, algCongr_toLinearMap, algCongr_symm_toLinearMap,
    _root_.LinearMap.comp_assoc]
  exact PaperLib.LinearMap.isBraidOperator_congr_iff S.toLinearEquiv Φ.toLinearMap

/-- For every $R$-algebra endomorphism $f \colon V \to V$, the diagonal tensor square
$f \otimes_R f$ satisfies the algebraic Yang–Baxter equation. -/
theorem isYangBaxter_map_self (f : V →ₐ[R] V) :
    IsYangBaxter (Algebra.TensorProduct.map f f) := by
  rw [isYangBaxter_iff_toLinearMap]
  have h : (Algebra.TensorProduct.map f f).toLinearMap =
      _root_.TensorProduct.map f.toLinearMap f.toLinearMap :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  rw [h]
  exact PaperLib.LinearMap.isYangBaxter_tensorProduct_map_self f.toLinearMap

/-- For every $R$-algebra endomorphism $f \colon V \to V$, $\tau \circ (f \otimes_R f)$ satisfies
the algebraic braid equation. -/
theorem isBraided_comm_comp_map_self (f : V →ₐ[R] V) :
    IsBraided ((Algebra.TensorProduct.comm R V V).toAlgHom.comp (Algebra.TensorProduct.map f f)) :=
  (isBraided_comm_comp_iff_isYangBaxter _).mpr (isYangBaxter_map_self f)

end YangBaxterAndBraid

end PaperLib.AlgHom

namespace PaperLib.AlgEquiv

section AutomorphismInversion

variable {R V : Type*} [CommSemiring R] [Semiring V] [Algebra R V]

/-- For an $R$-algebra automorphism $E$ of `V ⊗[R] V`, $E^{-1}$ satisfies the algebraic Yang–Baxter
equation if and only if $E$ does. -/
@[simp]
theorem isYangBaxter_symm_iff (E : V ⊗[R] V ≃ₐ[R] V ⊗[R] V) :
    PaperLib.AlgHom.IsYangBaxter E.symm.toAlgHom ↔ PaperLib.AlgHom.IsYangBaxter E.toAlgHom := by
  rw [PaperLib.AlgHom.isYangBaxter_iff_toLinearMap, PaperLib.AlgHom.isYangBaxter_iff_toLinearMap]
  exact PaperLib.LinearEquiv.isYangBaxter_symm_iff E.toLinearEquiv

/-- For an $R$-algebra automorphism $E$ of `V ⊗[R] V`, $E^{-1}$ satisfies the algebraic braid
equation if and only if $E$ does. -/
@[simp]
theorem isBraided_symm_iff (E : V ⊗[R] V ≃ₐ[R] V ⊗[R] V) :
    PaperLib.AlgHom.IsBraided E.symm.toAlgHom ↔ PaperLib.AlgHom.IsBraided E.toAlgHom := by
  rw [PaperLib.AlgHom.isBraided_iff_toLinearMap, PaperLib.AlgHom.isBraided_iff_toLinearMap]
  exact PaperLib.LinearEquiv.isBraidOperator_symm_iff E.toLinearEquiv

end AutomorphismInversion

end PaperLib.AlgEquiv

/-! ### 3. Non-trivial positive, sharpness, and separation witnesses -/

namespace PaperLib.Bialgebra

section Witnesses

/-- Positive non-commutative, non-cocommutative witness: `RightReg ℚ (HopfAlgebra.SweedlerFour ℚ)`
is a nontrivial right `HopfAlgebra.SweedlerFour ℚ`-module coalgebra. -/
theorem RightReg.isRightModuleCoalgebra_sweedlerFour :
    Nontrivial (RightReg ℚ (HopfAlgebra.SweedlerFour ℚ)) ∧
      IsRightModuleCoalgebra ℚ (HopfAlgebra.SweedlerFour ℚ)
        (RightReg ℚ (HopfAlgebra.SweedlerFour ℚ)) :=
  ⟨(RightReg.equiv ℚ (HopfAlgebra.SweedlerFour ℚ)).symm.injective.nontrivial,
    inferInstance⟩

/-- Positive non-abelian group-algebra witness: `TensorRightModule ℚ ℚ[S₃] (RightReg ℚ ℚ[S₃])
(RightReg ℚ ℚ[S₃])` is a nontrivial right `ℚ[S₃]`-module coalgebra (`S₃ = Equiv.Perm (Fin 3)`). -/
theorem TensorRightModule.isRightModuleCoalgebra_permFinThree :
    Nontrivial (TensorRightModule ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
        (RightReg ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (RightReg ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))) ∧
      IsRightModuleCoalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
        (TensorRightModule ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (RightReg ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
          (RightReg ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))) := by
  let G := Equiv.Perm (Fin 3)
  let H := MonoidAlgebra ℚ G
  have hcoc : Coalgebra.IsCocomm ℚ H := by
    constructor
    refine MonoidAlgebra.lhom_ext' fun g ↦ _root_.LinearMap.ext_ring ?_
    simp
  let u : RightReg ℚ H := RightReg.ofVal (1 : H)
  have h01 : (TensorRightModule.ofVal (u ⊗ₜ[ℚ] u) :
      TensorRightModule ℚ H (RightReg ℚ H) (RightReg ℚ H)) ≠ 0 := by
    intro h0
    have hc := congrArg (Coalgebra.counit (R := ℚ)) h0
    change Coalgebra.counit (R := ℚ)
      (A := RightReg ℚ H ⊗[ℚ] RightReg ℚ H) (u ⊗ₜ[ℚ] u) = 0
      at hc
    rw [_root_.TensorProduct.counit_tmul, smul_eq_mul] at hc
    change Coalgebra.counit (R := ℚ) (1 : H) * Coalgebra.counit (R := ℚ) (1 : H) = 0 at hc
    simp at hc
  exact ⟨⟨⟨TensorRightModule.ofVal (u ⊗ₜ[ℚ] u), 0, h01⟩⟩,
    @TensorRightModule.instIsRightModuleCoalgebra ℚ H
      (RightReg ℚ H) (RightReg ℚ H)
      _ _ _ _ _ _ _ _ _ _ _ _ _ hcoc _ _⟩

private noncomputable def evalTensorPair {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (a b : A →ₗ[R] R) : (A ⊗[R] A) →ₗ[R] R :=
  _root_.TensorProduct.lift <| _root_.LinearMap.mk₂ R (fun u v ↦ a u * b v)
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm])

@[simp]
private lemma evalTensorPair_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (a b : A →ₗ[R] R) (u v : A) :
    evalTensorPair a b (u ⊗ₜ[R] v) = a u * b v := rfl

/-- Sharpness witness: over the non-cocommutative Sweedler Hopf algebra
`HopfAlgebra.SweedlerFour ℚ`, `TensorRightModule` can fail `IsActionComulCompatible` (and hence
fail `IsRightModuleCoalgebra`). -/
theorem TensorRightModule.not_isActionComulCompatible_sweedlerFour :
    ¬ IsActionComulCompatible ℚ (HopfAlgebra.SweedlerFour ℚ)
        (TensorRightModule ℚ (HopfAlgebra.SweedlerFour ℚ)
          (RightReg ℚ (HopfAlgebra.SweedlerFour ℚ))
          (RightReg ℚ (HopfAlgebra.SweedlerFour ℚ))) := by
  intro hcompat
  let H := HopfAlgebra.SweedlerFour ℚ
  let X := RightReg ℚ H
  let z : TensorRightModule ℚ H X X :=
    TensorRightModule.ofVal (RightReg.ofVal (1 : H) ⊗ₜ[ℚ] RightReg.ofVal (1 : H))
  have heq := IsActionComulCompatible.comul_op_smul (R := ℚ) (H := H)
    (X := TensorRightModule ℚ H X X) z (HopfAlgebra.SweedlerFour.x : H)
  let e : TensorRightModule ℚ H X X ≃ₗ[ℚ] X ⊗[ℚ] X :=
    TensorRightModule.linearEquiv ℚ H X X
  let eX : X ≃ₗ[ℚ] H := RightReg.linearEquiv ℚ H
  let e2 : TensorRightModule ℚ H X X ≃ₗ[ℚ] H ⊗[ℚ] H :=
    e.trans (_root_.TensorProduct.congr eX eX)
  let e4 : TensorRightModule ℚ H X X ⊗[ℚ]
      TensorRightModule ℚ H X X ≃ₗ[ℚ] (H ⊗[ℚ] H) ⊗[ℚ] (H ⊗[ℚ] H) :=
    _root_.TensorProduct.congr e2 e2
  have h4 := congrArg e4 heq
  let φ4 : ((H ⊗[ℚ] H) ⊗[ℚ] (H ⊗[ℚ] H)) →ₗ[ℚ] ℚ :=
    evalTensorPair
      (evalTensorPair HopfAlgebra.SweedlerFour.cgHom HopfAlgebra.SweedlerFour.cxHom)
      (evalTensorPair HopfAlgebra.SweedlerFour.cgHom HopfAlgebra.SweedlerFour.c1Hom)
  have hφ := congrArg φ4 h4
  have he2_comul (w : TensorRightModule ℚ H X X) :
      e4 (Coalgebra.comul (R := ℚ) w) = Coalgebra.comul (R := ℚ) (e2 w) := by
    rw [TensorRightModule.comul_ofVal]
    have he4_map (t : (TensorRightModule ℚ H X X) ⊗[ℚ] (TensorRightModule ℚ H X X)) :
        e4 t = _root_.TensorProduct.map e2.toLinearMap e2.toLinearMap t := rfl
    rw [he4_map, ← _root_.LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
    change _root_.TensorProduct.map
        ((_root_.TensorProduct.congr eX eX).toLinearMap ∘ₗ e.toLinearMap ∘ₗ e.symm.toLinearMap)
        ((_root_.TensorProduct.congr eX eX).toLinearMap ∘ₗ e.toLinearMap ∘ₗ e.symm.toLinearMap)
        (Coalgebra.comul (R := ℚ) w.val) =
      Coalgebra.comul (R := ℚ) ((_root_.TensorProduct.congr eX eX) w.val)
    simp only [_root_.LinearEquiv.comp_coe, _root_.LinearEquiv.symm_trans_self,
      _root_.LinearEquiv.refl_toLinearMap, _root_.LinearMap.comp_id]
    induction w.val using _root_.TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | tmul x₁ x₂ =>
      change _root_.TensorProduct.map (_root_.TensorProduct.congr eX eX).toLinearMap
          (_root_.TensorProduct.congr eX eX).toLinearMap
          (Coalgebra.comul (R := ℚ) (x₁ ⊗ₜ[ℚ] x₂)) =
        Coalgebra.comul (R := ℚ) (eX x₁ ⊗ₜ[ℚ] eX x₂)
      simp only [_root_.TensorProduct.comul_tmul,
        _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
      change _root_.TensorProduct.map (_root_.TensorProduct.congr eX eX).toLinearMap
          (_root_.TensorProduct.congr eX eX).toLinearMap
          (_root_.TensorProduct.tensorTensorTensorComm ℚ X X X X
            (Coalgebra.comul (R := ℚ) x₁ ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) x₂)) =
        _root_.TensorProduct.tensorTensorTensorComm ℚ H H H H
          (Coalgebra.comul (R := ℚ) (eX x₁) ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (eX x₂))
      have hc1 : Coalgebra.comul (R := ℚ) (eX x₁) =
          _root_.TensorProduct.map eX.toLinearMap eX.toLinearMap (Coalgebra.comul (R := ℚ) x₁) :=
        CoalgHomClass.map_comp_comul_apply (RightReg.coalgEquiv ℚ H) x₁ |>.symm
      have hc2 : Coalgebra.comul (R := ℚ) (eX x₂) =
          _root_.TensorProduct.map eX.toLinearMap eX.toLinearMap (Coalgebra.comul (R := ℚ) x₂) :=
        CoalgHomClass.map_comp_comul_apply (RightReg.coalgEquiv ℚ H) x₂ |>.symm
      rw [hc1, hc2]
      induction Coalgebra.comul (R := ℚ) x₁ using _root_.TensorProduct.inductionOn with
      | add u₁ v₁ hu₁ hv₁ =>
        simp only [_root_.TensorProduct.add_tmul, map_add] at hu₁ hv₁ ⊢; rw [hu₁, hv₁]
      | tmul a₁ a₂ =>
        induction Coalgebra.comul (R := ℚ) x₂ using _root_.TensorProduct.inductionOn with
        | add u₂ v₂ hu₂ hv₂ =>
          simp only [_root_.TensorProduct.tmul_add, map_add] at hu₂ hv₂ ⊢; rw [hu₂, hv₂]
        | tmul b₁ b₂ => rfl
  have hL_smul : e2 (MulOpposite.op (HopfAlgebra.SweedlerFour.x : H) • z) =
      (HopfAlgebra.SweedlerFour.g : H) ⊗ₜ[ℚ] (HopfAlgebra.SweedlerFour.x : H) +
        (HopfAlgebra.SweedlerFour.x : H) ⊗ₜ[ℚ] (1 : H) := by
    rw [TensorRightModule.op_smul_apply]
    change (_root_.TensorProduct.congr eX eX) (pairRightAction ℚ H X X
        ((RightReg.ofVal (1 : H) ⊗ₜ[ℚ] RightReg.ofVal (1 : H))
          ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (HopfAlgebra.SweedlerFour.x : H))) = _
    rw [HopfAlgebra.SweedlerFour.comul_x, _root_.TensorProduct.tmul_add, map_add, map_add,
      pairRightAction_tmul, pairRightAction_tmul]
    change ((1 : H) * HopfAlgebra.SweedlerFour.g) ⊗ₜ[ℚ] ((1 : H) * HopfAlgebra.SweedlerFour.x) +
        ((1 : H) * HopfAlgebra.SweedlerFour.x) ⊗ₜ[ℚ] ((1 : H) * (1 : H)) = _
    simp only [one_mul]
  have hg_c1 : HopfAlgebra.SweedlerFour.c1Hom (HopfAlgebra.SweedlerFour.g : H) = 0 := rfl
  have hg_cg : HopfAlgebra.SweedlerFour.cgHom (HopfAlgebra.SweedlerFour.g : H) = 1 := rfl
  have hg_cx : HopfAlgebra.SweedlerFour.cxHom (HopfAlgebra.SweedlerFour.g : H) = 0 := rfl
  have hx_c1 : HopfAlgebra.SweedlerFour.c1Hom (HopfAlgebra.SweedlerFour.x : H) = 0 := rfl
  have hx_cg : HopfAlgebra.SweedlerFour.cgHom (HopfAlgebra.SweedlerFour.x : H) = 0 := rfl
  have hx_cx : HopfAlgebra.SweedlerFour.cxHom (HopfAlgebra.SweedlerFour.x : H) = 1 := rfl
  have h1_c1 : HopfAlgebra.SweedlerFour.c1Hom (1 : H) = 1 := rfl
  have h1_cg : HopfAlgebra.SweedlerFour.cgHom (1 : H) = 0 := rfl
  have h1_cx : HopfAlgebra.SweedlerFour.cxHom (1 : H) = 0 := rfl
  have hcomul_one : Coalgebra.comul (R := ℚ) (1 : H) = (1 : H) ⊗ₜ[ℚ] (1 : H) :=
    _root_.Bialgebra.comul_one
  have hL_val : φ4 (e4 (Coalgebra.comul (R := ℚ)
      (MulOpposite.op (HopfAlgebra.SweedlerFour.x : H) • z))) = 1 := by
    rw [he2_comul, hL_smul, map_add, map_add, _root_.TensorProduct.comul_tmul,
      _root_.TensorProduct.comul_tmul, HopfAlgebra.SweedlerFour.comul_g,
      HopfAlgebra.SweedlerFour.comul_x, hcomul_one, _root_.TensorProduct.tmul_add,
      _root_.TensorProduct.add_tmul, map_add, map_add,
      _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
    simp only [map_add, _root_.TensorProduct.tensorTensorTensorComm_tmul, φ4, evalTensorPair_tmul,
      hg_cg, hg_cx, hx_c1, hx_cg, hx_cx, h1_c1, h1_cg, h1_cx]
    norm_num
  have hR_comul : Coalgebra.comul (R := ℚ) z = z ⊗ₜ[ℚ] z := by
    rw [TensorRightModule.comul_ofVal]
    change _root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
        (Coalgebra.comul (R := ℚ)
          (RightReg.ofVal (1 : H) ⊗ₜ[ℚ] RightReg.ofVal (1 : H))) = _
    rw [_root_.TensorProduct.comul_tmul]
    have h1 : Coalgebra.comul (R := ℚ) (RightReg.ofVal (1 : H) : X) =
        (RightReg.ofVal (1 : H) : X) ⊗ₜ[ℚ] (RightReg.ofVal (1 : H) : X) := by
      rw [RightReg.comul_ofVal, hcomul_one]; rfl
    rw [h1]; rfl
  have hR_val : φ4 (e4 (pairRightAction ℚ H
      (TensorRightModule ℚ H X X) (TensorRightModule ℚ H X X)
      (Coalgebra.comul (R := ℚ) z ⊗ₜ[ℚ]
        Coalgebra.comul (R := ℚ) (HopfAlgebra.SweedlerFour.x : H)))) = 0 := by
    rw [hR_comul, HopfAlgebra.SweedlerFour.comul_x, _root_.TensorProduct.tmul_add, map_add,
      pairRightAction_tmul, pairRightAction_tmul, map_add]
    have he2_op (h : H) : e2 (MulOpposite.op h • z) = Coalgebra.comul (R := ℚ) h := by
      rw [TensorRightModule.op_smul_apply]
      change (_root_.TensorProduct.congr eX eX) (pairRightAction ℚ H X X
          ((RightReg.ofVal (1 : H) ⊗ₜ[ℚ] RightReg.ofVal (1 : H)) ⊗ₜ[ℚ]
            Coalgebra.comul (R := ℚ) h)) = Coalgebra.comul (R := ℚ) h
      induction Coalgebra.comul (R := ℚ) h using _root_.TensorProduct.inductionOn with
      | add a b ha hb =>
        simp only [_root_.TensorProduct.tmul_add, map_add] at ha hb ⊢; rw [ha, hb]
      | tmul h₁ h₂ =>
        simp only [pairRightAction_tmul, _root_.TensorProduct.congr_tmul]
        change ((1 : H) * h₁) ⊗ₜ[ℚ] ((1 : H) * h₂) = h₁ ⊗ₜ[ℚ] h₂
        simp only [one_mul]
    have he4_tmul (a b : TensorRightModule ℚ H X X) :
        e4 (a ⊗ₜ[ℚ] b) = (e2 a) ⊗ₜ[ℚ] (e2 b) := rfl
    rw [he4_tmul, he4_tmul]
    change φ4 (e2 (MulOpposite.op (HopfAlgebra.SweedlerFour.g : H) • z) ⊗ₜ[ℚ]
          e2 (MulOpposite.op (HopfAlgebra.SweedlerFour.x : H) • z)) +
        φ4 (e2 (MulOpposite.op (HopfAlgebra.SweedlerFour.x : H) • z) ⊗ₜ[ℚ]
          e2 (MulOpposite.op (1 : H) • z)) = 0
    have he2_g : e2 (MulOpposite.op (HopfAlgebra.SweedlerFour.g : H) • z) =
        Coalgebra.comul (R := ℚ) (HopfAlgebra.SweedlerFour.g : H) := he2_op _
    have he2_x : e2 (MulOpposite.op (HopfAlgebra.SweedlerFour.x : H) • z) =
        Coalgebra.comul (R := ℚ) (HopfAlgebra.SweedlerFour.x : H) := he2_op _
    have he2_1 : e2 (MulOpposite.op (1 : H) • z) =
        Coalgebra.comul (R := ℚ) (1 : H) := he2_op _
    rw [he2_g, he2_x, he2_1, HopfAlgebra.SweedlerFour.comul_g,
      HopfAlgebra.SweedlerFour.comul_x, hcomul_one]
    simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add,
      φ4, evalTensorPair_tmul, hg_cg, hg_cx, hx_c1, hx_cg, hx_cx, h1_c1, h1_cg, h1_cx]
    norm_num
  rw [hL_val, hR_val] at hφ
  exact one_ne_zero hφ

end Witnesses

end PaperLib.Bialgebra

namespace PaperLib.LinearMap

section SeparationWitnesses

private def prodFlipAdd : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun p := (p.1 + p.2, p.2)
  map_add' a b := by ext <;> simp [add_assoc, add_left_comm]
  map_smul' r a := by ext <;> simp [mul_add]

private lemma prodFlipAdd_apply (a b : ℚ) : prodFlipAdd (a, b) = (a + b, b) := rfl

private noncomputable def evalTensorTriple (a b c : (ℚ × ℚ) →ₗ[ℚ] ℚ) :
    ((ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) →ₗ[ℚ] ℚ :=
  _root_.TensorProduct.lift <| _root_.LinearMap.mk₂ ℚ
    (fun u vw ↦ a u * PaperLib.Bialgebra.evalTensorPair b c vw)
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun r u vw ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun r u vw ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm])

@[simp]
private lemma evalTensorTriple_tmul (a b c : (ℚ × ℚ) →ₗ[ℚ] ℚ) (u v w : ℚ × ℚ) :
    evalTensorTriple a b c (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) = a u * (b v * c w) := rfl

/-- Non-vacuous separation witness: there exists a `ℚ`-linear endomorphism of
`(ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)` satisfying `PaperLib.LinearMap.IsYangBaxter` but not
`PaperLib.LinearMap.IsBraidOperator`. -/
theorem exists_isYangBaxter_and_not_isBraidOperator_prod :
    ∃ Φ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ),
      IsYangBaxter Φ ∧ ¬ IsBraidOperator Φ := by
  let f := prodFlipAdd
  refine ⟨_root_.TensorProduct.map f f, isYangBaxter_tensorProduct_map_self f, fun hBraid ↦ ?_⟩
  let e₁ : ℚ × ℚ := (1, 0)
  let e₂ : ℚ × ℚ := (0, 1)
  have h1 := _root_.LinearMap.congr_fun ((isBraidOperator_iff _).mp hBraid)
    (e₂ ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁))
  have hf1 : f e₁ = e₁ := by ext <;> simp [f, prodFlipAdd_apply, e₁]
  have hf2 : f e₂ = (1, 1) := by ext <;> simp [f, prodFlipAdd_apply, e₂]
  have hff2 : f (f e₂) = (2, 1) := by
    rw [hf2]; ext <;> simp [f, prodFlipAdd_apply]; norm_num
  have hL : (ybLeft (_root_.TensorProduct.map f f) ∘ₗ
      ybRight (_root_.TensorProduct.map f f) ∘ₗ
      ybLeft (_root_.TensorProduct.map f f)) (e₂ ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁)) =
      f (f e₂) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) := by
    rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply, ybLeft_tmul,
      _root_.TensorProduct.map_tmul, hf1, hf2, _root_.TensorProduct.assoc_tmul, ybRight_tmul,
      _root_.TensorProduct.map_tmul, hf1, ybLeft_tmul, _root_.TensorProduct.map_tmul, hf1, ← hf2,
      _root_.TensorProduct.assoc_tmul]
  have hR : (ybRight (_root_.TensorProduct.map f f) ∘ₗ
      ybLeft (_root_.TensorProduct.map f f) ∘ₗ
      ybRight (_root_.TensorProduct.map f f)) (e₂ ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁)) =
      f e₂ ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) := by
    rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply, ybRight_tmul,
      _root_.TensorProduct.map_tmul, hf1, ybLeft_tmul, _root_.TensorProduct.map_tmul, hf1,
      _root_.TensorProduct.assoc_tmul, ybRight_tmul, _root_.TensorProduct.map_tmul, hf1]
  rw [hL, hR, hff2, hf2] at h1
  let ev : (ℚ × ℚ) →ₗ[ℚ] ℚ := _root_.LinearMap.fst ℚ ℚ ℚ
  have hev := congrArg (evalTensorTriple ev ev ev) h1
  simp only [evalTensorTriple_tmul, ev, _root_.LinearMap.fst_apply] at hev
  norm_num at hev

/-- Non-vacuous separation witness: there exists a `ℚ`-linear endomorphism of
`(ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)` satisfying `PaperLib.LinearMap.IsBraidOperator` but not
`PaperLib.LinearMap.IsYangBaxter`. -/
theorem exists_isBraidOperator_and_not_isYangBaxter_prod :
    ∃ Ψ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ),
      IsBraidOperator Ψ ∧ ¬ IsYangBaxter Ψ := by
  obtain ⟨Φ, hYB, hnot⟩ := exists_isYangBaxter_and_not_isBraidOperator_prod
  exact ⟨(_root_.TensorProduct.comm ℚ (ℚ × ℚ) (ℚ × ℚ)).toLinearMap ∘ₗ Φ,
    (isBraidOperator_swap_comp_iff_isYangBaxter Φ).mpr hYB,
    fun h ↦ hnot ((isYangBaxter_swap_comp_iff_isBraidOperator Φ).mp h)⟩

end SeparationWitnesses

end PaperLib.LinearMap

namespace PaperLib.AlgHom

section SeparationWitnesses

private lemma not_isBraided_map_self_of_eval_ne {R V : Type*} [CommSemiring R]
    [Semiring V] [Algebra R V] (f : V →ₐ[R] V) (x : V) (ε : V →ₐ[R] R)
    (hne : ε (f (f x)) ≠ ε (f x)) : ¬ IsBraided (Algebra.TensorProduct.map f f) := by
  intro h
  have hx := DFunLike.congr_fun ((isBraided_iff _).mp h) (x ⊗ₜ[R] ((1 : V) ⊗ₜ[R] (1 : V)))
  simp only [_root_.AlgHom.comp_apply, map_leg12_tmul, map_leg23_tmul, map_one] at hx
  let hcont : V ⊗[R] (V ⊗[R] V) →ₐ[R] R :=
    Algebra.TensorProduct.productMap ε (Algebra.TensorProduct.productMap ε ε)
  have hev := congrArg hcont hx
  simp only [hcont, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one] at hev
  exact hne hev

private lemma exists_isBraided_and_not_isYangBaxter_of_eval_ne {R V : Type*} [CommSemiring R]
    [Semiring V] [Algebra R V] (f : V →ₐ[R] V) (x : V) (ε : V →ₐ[R] R)
    (hne : ε (f (f x)) ≠ ε (f x)) :
    ∃ Ψ : V ⊗[R] V →ₐ[R] V ⊗[R] V, IsBraided Ψ ∧ ¬ IsYangBaxter Ψ :=
  ⟨(Algebra.TensorProduct.comm R V V).toAlgHom.comp (Algebra.TensorProduct.map f f),
    isBraided_comm_comp_map_self f,
    fun h ↦ not_isBraided_map_self_of_eval_ne f x ε hne
      ((isYangBaxter_comm_comp_iff_isBraided _).mp h)⟩

/-- Non-vacuous separation witness on `Polynomial ℤ`: there exists a $\mathbb{Z}$-algebra
endomorphism of `Polynomial ℤ ⊗[ℤ] Polynomial ℤ` satisfying the algebraic Yang–Baxter equation but
not the algebraic braid equation. -/
theorem exists_nontrivial_isYangBaxter_and_not_isBraided :
    ∃ Φ : Polynomial ℤ ⊗[ℤ] Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ,
      IsYangBaxter Φ ∧ ¬ IsBraided Φ :=
  ⟨Algebra.TensorProduct.map (S := ℤ) (Polynomial.algEquivAevalXAddC (1 : ℤ)).toAlgHom
      (Polynomial.algEquivAevalXAddC (1 : ℤ)).toAlgHom,
    isYangBaxter_map_self _,
    not_isBraided_map_self_of_eval_ne (Polynomial.algEquivAevalXAddC (1 : ℤ)).toAlgHom
      Polynomial.X (Polynomial.aeval 0) (by simp [Polynomial.algEquivAevalXAddC_apply])⟩

/-- Non-vacuous separation witness on `Polynomial ℤ`: there exists a $\mathbb{Z}$-algebra
endomorphism of `Polynomial ℤ ⊗[ℤ] Polynomial ℤ` satisfying the algebraic braid equation but not
the algebraic Yang–Baxter equation. -/
theorem exists_nontrivial_isBraided_and_not_isYangBaxter :
    ∃ Ψ : Polynomial ℤ ⊗[ℤ] Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ,
      IsBraided Ψ ∧ ¬ IsYangBaxter Ψ :=
  exists_isBraided_and_not_isYangBaxter_of_eval_ne (Polynomial.algEquivAevalXAddC (1 : ℤ)).toAlgHom
    Polynomial.X (Polynomial.aeval 0) (by simp [Polynomial.algEquivAevalXAddC_apply])

end SeparationWitnesses

end PaperLib.AlgHom
