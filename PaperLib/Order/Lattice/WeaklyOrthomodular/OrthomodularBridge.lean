module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Lattice.WeaklyOrthomodular.Basic
public import PaperLib.Order.Lattice.WeaklyOrthomodular.LeftResiduatedGroupoid

/-!
# Orthomodular Lattice Bridges to Weakly Orthomodular Lattices and Left Residuated l-Groupoids

This module connects `ComplOrthomodularLattice`
(`PaperLib.Logic.NonClassical.OrthomodularLattice`) to the hierarchies
`PaperLib.IsWeaklyOrthomodularLattice`, `PaperLib.IsDuallyWeaklyOrthomodularLattice`, and
`PaperLib.LeftResiduatedLGroupoid`, proving that every orthomodular lattice is both weakly and
dually weakly orthomodular, forms a left residuated l-groupoid under transposed Sasaki projection
and Sasaki hook, and is separated from weak orthomodularity by the six-element benzene ortholattice
`BenzeneO6` while being inhabited on the non-distributive Hilbert-space closed-subspace lattice
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- `PaperLib.ComplOrthomodularLattice.toIsWeaklyOrthomodularLattice`,
  `PaperLib.ComplOrthomodularLattice.toIsDuallyWeaklyOrthomodularLattice`: canonical `Prop`-mixin
  instances showing that every `ComplOrthomodularLattice` is both weakly and dually weakly
  orthomodular.
- `PaperLib.ComplOrthomodularLattice.toLeftResiduatedLGroupoid`,
  `PaperLib.ComplOrthomodularLattice.toLeftResiduatedLGroupoid_mul`,
  `PaperLib.ComplOrthomodularLattice.toLeftResiduatedLGroupoid_imp`: canonical
  `PaperLib.LeftResiduatedLGroupoid` structure on any `ComplOrthomodularLattice` with
  `mul x y = Ortholattice.sasakiProj y x` and `imp x y = Ortholattice.sasakiHook x y`.
- `PaperLib.Ortholattice.not_isWeaklyOrthomodularLattice_benzeneO6`,
  `PaperLib.Ortholattice.not_isDuallyWeaklyOrthomodularLattice_benzeneO6`: separation witnesses on
  `BenzeneO6`.
- `PaperLib.ClosedSubmodule.isWeaklyOrthomodularLattice_euclideanFin2`,
  `PaperLib.ClosedSubmodule.isDuallyWeaklyOrthomodularLattice_euclideanFin2`: non-distributive
  Hilbert subspace lattice witness.

## References

- I. Chajda and H. Länger, *Orthomodular lattices can be converted into left residuated
  l-groupoids*, Miskolc Math. Notes (2017), `doi:10.18514/mmn.2017.1730`.
- I. Chajda and H. Länger, *Weakly Orthomodular and Dually Weakly Orthomodular Lattices*,
  Order **35** (2018), 527–540, `doi:10.1007/s11083-017-9448-x`.
- L. Beran, *Orthomodular Lattices*, Mathematics and Its Applications **18**, D. Reidel
  Publishing Company, Dordrecht, 1985, `doi:10.1007/978-94-009-5215-7`.
* Ivan Chajda, Helmut Länger, *Implication in weakly and dually weakly orthomodular lattices*,
  arXiv:2208.03759 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ComplOrthomodularLattice

/-- Every `ComplOrthomodularLattice` is canonically a weakly orthomodular lattice. -/
instance (priority := 100) toIsWeaklyOrthomodularLattice {L : Type*}
    [_root_.ComplOrthomodularLattice L] : IsWeaklyOrthomodularLattice L :=
  IsWeaklyOrthomodularLattice.ofLeImp fun _ _ hxy ↦
    _root_.ComplOrthomodularLattice.orthomodular hxy

/-- Every `ComplOrthomodularLattice` is canonically a dually weakly orthomodular lattice. -/
instance (priority := 100) toIsDuallyWeaklyOrthomodularLattice {L : Type*}
    [_root_.ComplOrthomodularLattice L] : IsDuallyWeaklyOrthomodularLattice L :=
  IsDuallyWeaklyOrthomodularLattice.ofLeImp fun _ _ hxy ↦
    _root_.ComplOrthomodularLattice.orthomodular_dual hxy

/-- Every `ComplOrthomodularLattice` forms a `PaperLib.LeftResiduatedLGroupoid` with
multiplication $x \odot y = \varphi_y(x) = y \sqcap (y^{\mathrm{c}} \sqcup x)$ and implication
$x \to y = x^{\mathrm{c}} \sqcup (x \sqcap y)$. -/
@[expose, instance_reducible]
def toLeftResiduatedLGroupoid {L : Type*} [_root_.ComplOrthomodularLattice L] :
    LeftResiduatedLGroupoid L where
  mul x y := _root_.Ortholattice.sasakiProj y x
  imp := _root_.Ortholattice.sasakiHook
  mul_top x := _root_.Ortholattice.sasakiProj_top_left x
  top_mul x := _root_.Ortholattice.sasakiProj_top x
  mul_le_iff_le_imp _ _ _ := _root_.Ortholattice.sasakiProj_le_iff

/-- Multiplication in `PaperLib.ComplOrthomodularLattice.toLeftResiduatedLGroupoid` is the
transposed Sasaki projection `Ortholattice.sasakiProj y x`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoid_mul {L : Type*} [_root_.ComplOrthomodularLattice L]
    (x y : L) :
    (toLeftResiduatedLGroupoid (L := L)).mul x y = _root_.Ortholattice.sasakiProj y x :=
  rfl

/-- Residual implication in `PaperLib.ComplOrthomodularLattice.toLeftResiduatedLGroupoid` is the
Sasaki hook `Ortholattice.sasakiHook x y`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoid_imp {L : Type*} [_root_.ComplOrthomodularLattice L]
    (x y : L) :
    (toLeftResiduatedLGroupoid (L := L)).imp x y = _root_.Ortholattice.sasakiHook x y :=
  rfl

end ComplOrthomodularLattice

namespace Ortholattice

/-- The six-element benzene ortholattice `BenzeneO6` fails weak orthomodularity. -/
theorem not_isWeaklyOrthomodularLattice_benzeneO6 :
    ¬ IsWeaklyOrthomodularLattice _root_.BenzeneO6 := by
  intro h
  exact _root_.Ortholattice.not_orthomodular_benzeneO6
    fun x y hxy ↦ IsWeaklyOrthomodularLattice.orthomodular hxy

/-- The six-element benzene ortholattice `BenzeneO6` fails dual weak orthomodularity. -/
theorem not_isDuallyWeaklyOrthomodularLattice_benzeneO6 :
    ¬ IsDuallyWeaklyOrthomodularLattice _root_.BenzeneO6 := by
  intro h
  have hdual : ∀ ⦃x y : _root_.BenzeneO6⦄, x ≤ y → x = y ⊓ (x ⊔ yᶜ) :=
    fun x y hxy ↦ IsDuallyWeaklyOrthomodularLattice.duallyOrthomodular hxy
  exact _root_.Ortholattice.not_orthomodular_benzeneO6
    (_root_.Ortholattice.orthomodular_iff_dual.mpr hdual)

end Ortholattice

namespace ClosedSubmodule

/-- The non-distributive orthomodular lattice of closed subspaces of `EuclideanSpace ℝ (Fin 2)`
is weakly orthomodular. -/
theorem isWeaklyOrthomodularLattice_euclideanFin2 :
    IsWeaklyOrthomodularLattice (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
  inferInstance

/-- The non-distributive orthomodular lattice of closed subspaces of `EuclideanSpace ℝ (Fin 2)`
is dually weakly orthomodular. -/
theorem isDuallyWeaklyOrthomodularLattice_euclideanFin2 :
    IsDuallyWeaklyOrthomodularLattice (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
  inferInstance

end ClosedSubmodule

end PaperLib
